import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.FibreTransports
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ClassicalPointsClasses
import Canon.Lemmas.SSet.LoopSpacesDiscrete
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.CartesianInjections

/-!
# Cartesian injections are seen on classical points

A prestack inherits cartesian injections along fully faithful maps.  When its points over ordinary
algebras are those of a prestack in groupoids, it has them as soon as the latter has.

See more: Lurie, *Higher Topos Theory*, Section 2.4.1.

## Main results

* `SatakeTheory.CoarseFunctor.HasCartesianInjections.of_isFullyFaithful`
* `SatakeTheory.CoarseFunctor.HasCartesianInjections.strictPullback`
* `SatakeTheory.CoarseFunctor.hasCartesianInjections_of_dictionary`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [CommRing k]

/-- Edges of one class have one map of algebras. -/
theorem hom_eq_of_homotopyHom_eq {P : SSet.{u + 1}} [Quasicategory P] {p : P ⟶ animatedAlgebras k}
    {x y : DiscretePoint p} {e e' : Edge x.pt y.pt} (h : homotopyHom e = homotopyHom e') :
    DiscretePoint.hom e = DiscretePoint.hom e' := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (Edge.id x.pt) e e').2
    ((congrArg (· ≫ homotopyHom e) (Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.id_comp _).trans h))
  exact ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (DiscretePoint.hom_id x).symm)).trans
    (DiscretePoint.hom_comp t)

/-- **Cartesian injections are inherited** along fully faithful maps. -/
theorem HasCartesianInjections.of_isFullyFaithful {Y Y' : Prestack k} {g : Y ⟶ Y'}
    (hg : InfinityCat.IsFullyFaithful (Hom.points g)) (h : HasCartesianInjections Y') :
    HasCartesianInjections Y := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations Y'.property
  intro a a' b u u' β hβ hu'
  have hm : ∀ {x y : DiscretePoint Y.proj} (e : Edge x.pt y.pt), DiscretePoint.hom
      (x := x.map (Hom.points g) (Hom.points_proj g))
      (y := y.map (Hom.points g) (Hom.points_proj g)) (e.map (Hom.points g)) =
        DiscretePoint.hom e := fun e => DiscretePoint.hom_map e _ _
  obtain ⟨θ, hθ, ⟨t⟩⟩ := h (a := a.map (Hom.points g) (Hom.points_proj g))
    (a' := a'.map (Hom.points g) (Hom.points_proj g))
    (b := b.map (Hom.points g) (Hom.points_proj g)) (u.map _) (u'.map _) β
    (by rw [hm, hm]; exact hβ) (by rw [hm]; exact hu')
  obtain ⟨θ', hθ'⟩ :=
    exists_homMk_map_eq_of_isFullyFaithful (f := Hom.points g) hg.toQuasicategory θ
  have := faithful_mapHomotopyCategory_of_isFullyFaithful (f := Hom.points g) hg.toQuasicategory
  refine ⟨θ', ?_, (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  · rw [← hm, hom_eq_of_homotopyHom_eq (e' := θ) hθ', hθ]
  · refine (Truncated.mapHomotopyCategory ((truncation 2).map (Hom.points g))).map_injective ?_
    rw [Functor.map_comp]
    refine Eq.trans ?_ ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩)
    exact congrArg (· ≫ homotopyHom (u'.map (Hom.points g))) hθ'

/-- Pullbacks of fully faithful maps along left fibrations are fully faithful. -/
theorem isFullyFaithful_of_isPullback {P A S X : SSet.{u}} [Quasicategory A] [Quasicategory S]
    [Quasicategory X] {g : P ⟶ S} {p : P ⟶ A} {π : S ⟶ X} {G : A ⟶ X} (h : IsPullback g p π G)
    (hπ : leftFibrations π) (hG : InfinityCat.IsFullyFaithful G) :
    InfinityCat.IsFullyFaithful g := by
  have hp : leftFibrations (pullback.snd π G) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) π G hπ
  have : Quasicategory (pullback π G : SSet.{u}) := quasicategory_of_leftFibrations hp
  have : Quasicategory P := quasicategory_of_leftFibrations
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) h hπ)
  have he := isFullyFaithful_comp_of_quasicategory
    (isEquivalence_of_isIso_map h.isoPullback.hom).isFullyFaithful_mapSpace
    (isFullyFaithful_pullback_fst hπ hG)
  rwa [h.isoPullback_hom_fst] at he

/-- **Cartesian injections of a strict pullback** are inherited along fully faithful maps of the
base. -/
theorem HasCartesianInjections.strictPullback {V N B S : Prestack k} {i : V ⟶ N}
    (hi : InfinityCat.IsFullyFaithful (Hom.points i)) {π : N ⟶ B} {σ : S ⟶ B}
    {hσ : leftFibrations (Hom.points σ)}
    (h : HasCartesianInjections (Prestack.strictPullback π σ hσ)) :
    HasCartesianInjections (Prestack.strictPullback (i ≫ π) σ hσ) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations V.property
  have := quasicategory_of_leftFibrations N.property
  have := quasicategory_of_leftFibrations (Prestack.strictPullback π σ hσ).property
  let f : pullback (Hom.points (i ≫ π)) (Hom.points σ) ⟶ pullback (Hom.points π) (Hom.points σ) :=
    pullback.lift (pullback.fst _ _ ≫ Hom.points i) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans pullback.condition)
  have hf : IsPullback f (pullback.fst (Hom.points (i ≫ π)) (Hom.points σ))
      (pullback.fst (Hom.points π) (Hom.points σ)) (Hom.points i) := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (Hom.points π) (Hom.points σ)).flip
    rw [pullback.lift_snd]
    exact (IsPullback.of_hasPullback (Hom.points (i ≫ π)) (Hom.points σ)).flip
  let g : Prestack.strictPullback (i ≫ π) σ hσ ⟶ Prestack.strictPullback π σ hσ :=
    ObjectProperty.homMk (Over.homMk f ((pullback.lift_fst_assoc _ _ _ _).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Hom.points_proj i)))))
  exact @HasCartesianInjections.of_isFullyFaithful _ _ _ _ g (isFullyFaithful_of_isPullback hf
    (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ hσ) hi) h

variable {Y : Prestack k} {P : ClassicalPrestack k} (η : P.animatedPoints ⟶ Y.obj)
  (hη : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
    (pullback.map P.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) Y.obj.hom
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
      η.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w η).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))

/-- The image of a point of a prestack in groupoids, as a point over a discrete algebra. -/
abbrev discreteImage (A : P.obj) : DiscretePoint Y.proj :=
  ⟨imagePoint η A, P.p.obj A, hom_app_imagePoint η A⟩

/-- The map of the image of a map is its map of algebras. -/
theorem hom_imageEdge {A B : P.obj} (m : A ⟶ B) :
    DiscretePoint.hom (x := discreteImage η A) (y := discreteImage η B) (imageEdge η m) =
      P.p.map m :=
  DiscretePoint.hom_eq_of_edge (x := discreteImage η A) (y := discreteImage η B)
    (hom_app_imageEdge η m)

include hη in
/-- Every point over a discrete algebra comes from the prestack in groupoids. -/
theorem exists_edge_discreteImage (x : DiscretePoint Y.proj) :
    ∃ (A : P.obj) (e : Edge (imagePoint η A) x.pt),
      IsIso (DiscretePoint.hom (x := discreteImage η A) (y := x) e) := by
  obtain ⟨pt, R, hpt⟩ := x
  have := animatedAlgebras.quasicategory k
  have := InfinityCat.kanComplex_fibre_of_leftFibration Y.property
    ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R))
  obtain ⟨z, hz⟩ := InfinityCat.exists_fibre_point (W := Y.obj) pt hpt
  obtain ⟨c, hc⟩ := (hη R).bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨v⟩ := nonempty_edge_of_π₀_eq hc
  obtain ⟨A, hA⟩ := nerveEquiv.symm.surjective ((pullback.fst P.pointsProjection
    (SSet.const (X := Δ[0]) (nerveEquiv.symm R))).app _ q)
  have hR : P.p.obj A = R := nerveEquiv.symm.injective
    ((ComposableArrows.ext₀ rfl : nerveEquiv.symm (P.p.obj A) =
      P.pointsProjection.app (op ⦋0⦌) (nerveEquiv.symm A)).trans
      ((congrArg (P.pointsProjection.app (op ⦋0⦌)) hA).trans
        (hom_app_fst (W := Over.mk P.pointsProjection) q)))
  subst hR
  have hm : pullback.map P.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm (P.p.obj A)))
      Y.obj.hom (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _
        (nerveEquiv.symm (P.p.obj A)))) η.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k)
      (Over.w η).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm) ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ η.left := pullback.lift_fst _ _ _
  let e : Edge (imagePoint η A) pt := (v.map (pullback.fst Y.obj.hom _)).ofEq
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hm (op ⦋0⦌)) q :).trans
      (congrArg (η.left.app (op ⦋0⦌)) hA.symm :)) hz
  have he : Y.proj.app _ e.edge = (discreteEdge (𝟙 (P.p.obj A))).edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := Y.obj.hom)) (op ⦋1⦌))
      v.edge :).trans ((InfinityCat.const_app_edge _ _).trans (discreteEdge_id_edge _).symm)
  refine ⟨A, e, ?_⟩
  rw [DiscretePoint.hom_eq_of_edge (x := discreteImage η A) (y := ⟨pt, P.p.obj A, hpt⟩) he]
  infer_instance

/-- Equal composites of classes have equal composites of maps of algebras. -/
theorem hom_comp_hom_eq {S : SSet.{u + 1}} [Quasicategory S] {p : S ⟶ animatedAlgebras k}
    {x y y' z : DiscretePoint p} {a : Edge x.pt y.pt} {b : Edge y.pt z.pt} {c : Edge x.pt y'.pt}
    {d : Edge y'.pt z.pt} (h : homotopyHom a ≫ homotopyHom b = homotopyHom c ≫ homotopyHom d) :
    DiscretePoint.hom a ≫ DiscretePoint.hom b = DiscretePoint.hom c ≫ DiscretePoint.hom d := by
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (homotopyHom a ≫ homotopyHom b)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff a b e).2 he.symm
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff c d e).2 (h.symm.trans he.symm)
  exact (DiscretePoint.hom_comp s).trans (DiscretePoint.hom_comp t).symm

include hη in
/-- **Dictionaries carry cartesian injections**: a prestack whose points over ordinary algebras are
those of a prestack in groupoids has them as soon as the latter has. -/
theorem hasCartesianInjections_of_dictionary
    (h : ∀ {A A' B : P.obj} (m : A ⟶ B) (m' : A' ⟶ B) (β : P.p.obj A ⟶ P.p.obj A'),
      β ≫ P.p.map m' = P.p.map m → Function.Injective (P.p.map m').hom →
        ∃ θ : A ⟶ A', P.p.map θ = β ∧ θ ≫ m' = m) :
    HasCartesianInjections Y := by
  have := animatedAlgebras.quasicategory k
  have hq : Quasicategory Y.points := quasicategory_of_leftFibrations Y.property
  have : Quasicategory Y.obj.left := hq
  have hff := isFullyFaithful_of_isWeakEquivalence_fibres Y.property η hη
  intro a a' b u u' β hβ hu'
  obtain ⟨A, α, hα⟩ := exists_edge_discreteImage η hη a
  obtain ⟨A', α', hα'⟩ := exists_edge_discreteImage η hη a'
  obtain ⟨B, γ, hγ⟩ := exists_edge_discreteImage η hη b
  have iα : IsIso (homotopyHom α) := (CoreKan.isInvertibleEdge_iff_isIso _).1
    (DiscretePoint.isInvertibleEdge Y.property (x := discreteImage η A) (y := a) α)
  have iγ : IsIso (homotopyHom γ) := (CoreKan.isInvertibleEdge_iff_isIso _).1
    (DiscretePoint.isInvertibleEdge Y.property (x := discreteImage η B) (y := b) γ)
  -- the maps of the two edges
  have key : ∀ {c : DiscretePoint Y.proj} (C : P.obj) (δ : Edge (imagePoint η C) c.pt)
      (v : Edge c.pt b.pt), ∃ m : C ⟶ B,
        homotopyHom (imageEdge η m) ≫ homotopyHom γ = homotopyHom δ ≫ homotopyHom v := by
    intro c C δ v
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (homotopyHom δ ≫ homotopyHom v ≫ inv (homotopyHom γ))
    obtain ⟨m, hm⟩ := exists_homotopyHom_imageEdge_eq hff e
    exact ⟨m, by rw [hm]; exact (congrArg (· ≫ homotopyHom γ) he).trans (by simp)⟩
  obtain ⟨m, hm⟩ := key A α u
  obtain ⟨m', hm'⟩ := key A' α' u'
  have em := hom_comp_hom_eq (x := discreteImage η A) (y := discreteImage η B) (y' := a) (z := b) hm
  have em' := hom_comp_hom_eq (x := discreteImage η A') (y := discreteImage η B) (y' := a') (z := b)
    hm'
  rw [hom_imageEdge] at em em'
  -- the map between the points of the prestack in groupoids
  have hi : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) [IsIso f], Function.Injective f.hom :=
    fun f _ => (ConcreteCategory.bijective_of_isIso f).1
  obtain ⟨θ, hθ, hθm⟩ := h m m' (DiscretePoint.hom (x := discreteImage η A) (y := a) α ≫ β ≫
      inv (DiscretePoint.hom (x := discreteImage η A') (y := a') α')) (by
    rw [← cancel_mono (DiscretePoint.hom (x := discreteImage η B) (y := b) γ)]
    simp [em, em', hβ]) (by
    rw [(IsIso.eq_comp_inv _).2 em', CommAlgCat.hom_comp, CommAlgCat.hom_comp, AlgHom.coe_comp,
      AlgHom.coe_comp]
    exact (hi _).comp (hu'.comp (hi _)))
  obtain ⟨τ, hτ⟩ := TwoCells.exists_homMk_eq
    (inv (homotopyHom α) ≫ homotopyHom (imageEdge η θ) ≫ homotopyHom α')
  have eτ : homotopyHom α ≫ homotopyHom τ = homotopyHom (imageEdge η θ) ≫ homotopyHom α' :=
    (congrArg (homotopyHom α ≫ ·) hτ).trans (by simp)
  have et : homotopyHom τ ≫ homotopyHom u' = homotopyHom u := by
    refine (cancel_epi (homotopyHom α)).1 ?_
    rw [← Category.assoc, eτ, Category.assoc, ← hm', ← Category.assoc, ← homotopyHom_imageEdge_comp,
      hθm, hm]
  refine ⟨τ, ?_, (TwoCells.nonempty_compStruct_iff τ u' u).2 et⟩
  have e := hom_comp_hom_eq (x := discreteImage η A) (y := a) (y' := discreteImage η A') (z := a')
    eτ
  rw [hom_imageEdge, hθ, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id] at e
  exact (cancel_epi _).1 e

end SatakeTheory.CoarseFunctor

end
