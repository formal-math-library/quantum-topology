import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Corepresented
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.QuotientStackAtlas
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.FramedBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PullbackValues

/-!
# Torsors of quotient stacks

Let a stack map to the classifying stack of an affine group. For the quotient of an affine scheme
the torsor of this map is the scheme, so it has an initial point. When the group is connected and
reductive, a section of a quasi-coherent sheaf is determined by its value at the image of an initial
point.

## Main results

* `SatakeTheory.MainEquivalence.exists_isStronglyInitial_torsor`: the initial point.
* `SatakeTheory.MainEquivalence.injective_sectionValue_torsor`: values of sections.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack InfinityCat.LeftLocalization

namespace SatakeTheory.MainEquivalence

/-- Left fibrations with initial vertices over one vertex have the same base changes. -/
theorem exists_isStronglyInitial_pullback {B S₁ S₂ Y : SSet.{u}} [Quasicategory B] {σ₁ : S₁ ⟶ B}
    {σ₂ : S₂ ⟶ B} (h₁ : leftFibrations σ₁) (h₂ : leftFibrations σ₂) {s₁ : S₁ _⦋0⦌} {s₂ : S₂ _⦋0⦌}
    (hs₁ : IsStronglyInitial s₁) (hs₂ : IsStronglyInitial s₂) (e : σ₂.app _ s₂ = σ₁.app _ s₁)
    {q : Y ⟶ B} (hq : leftFibrations q) {x : (pullback q σ₁ : SSet.{u}) _⦋0⦌}
    (hx : IsStronglyInitial x) : ∃ z : (pullback q σ₂ : SSet.{u}) _⦋0⦌, IsStronglyInitial z ∧
      (pullback.fst q σ₂).app _ z = (pullback.fst q σ₁).app _ x := by
  obtain ⟨g, hg, hgv⟩ := leftFibrations.exists_map_of_isStronglyInitial h₂ σ₁ hs₁ s₂ e
  have hge : InfinityCat.IsEquivalence g :=
    leftFibrations.isEquivalence_of_isStronglyInitial h₁ h₂ g hg hs₁ (hgv.symm ▸ hs₂)
  let t : pullback q σ₁ ⟶ pullback q σ₂ := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g)
    (by rw [Category.assoc, hg, pullback.condition])
  have sq : IsPullback t (pullback.snd q σ₁) (pullback.snd q σ₂) g := by
    refine IsPullback.of_right (h₁₂ := pullback.fst q σ₂) (h₂₂ := σ₂) (v₁₃ := q) ?_
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback q σ₂)
    rw [pullback.lift_fst, hg]
    exact IsPullback.of_hasPullback q σ₁
  have hs : leftFibrations (pullback.snd q σ₂) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) q σ₂ hq
  have := quasicategory_of_leftFibrations h₂
  have := quasicategory_of_leftFibrations hs
  obtain ⟨-, -, G, -, hG⟩ := id hge
  have ht := ((leftFibrations.isCoCartesianFibration hs).exists_isEquivalence_lift_of_isPullback
    sq hge hG.symm).1
  exact ⟨t.app _ x, ht.isStronglyInitial_app hx,
    congrArg (fun f : pullback q σ₁ ⟶ Y => f.app (op ⦋0⦌) x) (pullback.lift_fst _ _ _)⟩

open CoarseFunctor DerivedGeometry.PerfectStacks

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- An initial point lifts to an initial dg point over each dg point that it is over. -/
theorem exists_isStronglyInitial_dgPoint {P W : Prestack k} {q : P ⟶ W}
    (hq : leftFibrations (Hom.points q)) {z : P.points _⦋0⦌} (hz : IsStronglyInitial z)
    {w : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    (d : SSet.Edge ((Hom.points q).app _ z) ((dgPoints.point W).app _ w))
    (hd : InfinityCat.IsInvertibleEdge d) : ∃ v : (dgPoints P : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial v ∧ (dgPointsMap q).app _ v = w := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory P.points := quasicategory_of_leftFibrations P.property
  have : Quasicategory W.points := quasicategory_of_leftFibrations W.property
  obtain ⟨e, he, hed⟩ := leftFibrations.exists_lift_edge hq z d.edge d.src_eq
  have hi : SSet.IsInvertibleEdge _ e :=
    hq.isInvertibleEdge_of_map (hed.symm ▸ (isInvertibleEdge_iff_edge d).1 hd)
  let e' : SSet.Edge z (P.points.δ 0 e) := SSet.Edge.mk e he rfl
  obtain ⟨I⟩ := ((isInvertibleEdge_iff_edge e').2 hi).nonempty_invStruct
  have hz' : (Hom.points q).app _ (P.points.δ 0 e) = (dgPoints.point W).app _ w :=
    (SSet.δ_naturality_apply (Hom.points q) 0 e).trans
      ((congrArg (W.points.δ 0) hed).trans d.tgt_eq)
  let v : (dgPoints P : SSet.{u + 1}) _⦋0⦌ := ⟨(P.points.δ 0 e, w.1.2), by
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Hom.points_proj q) (op ⦋0⦌)) _).symm.trans ?_
    exact (congrArg (W.proj.app _) hz').trans w.2⟩
  exact ⟨v, (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) P).isStronglyInitial_of_app
    (hz.of_invStruct I), Subtype.ext (Prod.ext hz' rfl)⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

section Quotient

variable {A : ActedFunctor (affineGroupFunctor k H)} {BG W : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
  {η' : (ClassicalPrestack.quotient A).animatedPoints ⟶ W.obj}
  (hη' : IsUniversalMapTo IsDerivedStack η') (δ : W ⟶ BG) (hδ : leftFibrations (Hom.points δ))
  (hfac : η'.left ≫ Hom.points δ = nerveMap A.torsorFunctor ≫ η.left)

include hη hη' hδ hfac

/-- **The torsor of the quotient of an affine scheme is the scheme.** -/
theorem exists_isStronglyInitial_torsor {a : A.space.Elements} (ha : IsInitial a) :
    ∃ z : (torsor η δ).points _⦋0⦌, IsStronglyInitial z ∧
      (Hom.points (torsor.proj η δ)).app _ z =
        η'.left.app (op ⦋0⦌) (nerveEquiv.symm (A.atlasFunctor.obj a)) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have : Quasicategory BG.points := quasicategory_of_leftFibrations BG.property
  obtain ⟨ηc, e, hc, he, hcomp⟩ := exists_isEquivalenceOver_spec_quotientFibre η η' δ.hom hfac
    hη.2.1 hη' hδ (isStronglyInitial_ofAlgebraFunctor_ground k)
    (fun V hV => isDerivedStack_relativeMaps_torsorVertex hT η hη.2.1 V hV)
    (fun R => isInitialOver_torsorArrows_of_finiteType hη R) ha (isDerivedStack_spec hT _)
  let v := torsorVertex H η
  obtain ⟨s₀, hs₀, hs₀v⟩ := exists_slice_vertex v
  have : Quasicategory (slice v) := quasicategory_of_leftFibrations (leftFibrations_sliceEnd v)
  have : Quasicategory (pullback (Hom.points δ) (sliceEnd v) : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations (MorphismProperty.pullback_snd
      (P := leftHornInclusions.{u + 1}.rlp) (Hom.points δ) (sliceEnd v) hδ)
  have hx : IsStronglyInitial ((quotientFibreMap η η' δ.hom hfac).left.app (op ⦋0⦌)
      (nerveEquiv.symm a)) := by
    let F := Over.mk (pullback.snd (Hom.points δ) (sliceEnd v) ≫ sliceEnd v ≫ BG.proj)
    have : Quasicategory F.left := ‹Quasicategory (pullback (Hom.points δ) (sliceEnd v))›
    obtain ⟨d, hd⟩ := hcomp.areNaturallyEquivalent.exists_edge (nerveEquiv.symm a)
    obtain ⟨I⟩ := hd.nonempty_invStruct
    have : Quasicategory (Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ a.1))).obj.left :=
      quasicategory_of_leftFibrations (Spec _).property
    have h := he.isEquivalence.isStronglyInitial_app
      (AffineOpenPoints.isStronglyInitial_identityPoint _)
    exact IsStronglyInitial.of_invStruct (X := F.left)
      ((congrArg IsStronglyInitial (congrArg (e.left.app (op ⦋0⦌)) hc)).mpr h) I
  obtain ⟨z, hz, h⟩ := exists_isStronglyInitial_pullback (leftFibrations_sliceEnd v)
    (altSlice.leftFibrations_forget _) (isStronglyInitial_identityArrow v) hs₀
    (hs₀v.trans (sliceEnd_identityArrow v).symm) hδ hx
  refine ⟨z, hz, h.trans ?_⟩
  refine (congrArg (fun f : (ClassicalPrestack.ofFunctor A.space).animatedPoints.left ⟶ W.points =>
    f.app (op ⦋0⦌) (nerveEquiv.symm a)) (pullback.lift_fst _ _ _)).trans ?_
  exact congrArg (η'.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

end Quotient

variable {Y B : Prestack k} {η : classifyingPoints k H ⟶ B.obj} [IsAlgClosed k]
  [ConnectedSpace (PrimeSpectrum H)]

/-- **Sections are determined by their value** at a dg point that comes from an initial dg point of
a torsor. -/
theorem injective_sectionValue_torsor (hH : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k H η) (f : Y ⟶ B)
    {v : (dgPoints (torsor η f) : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v)
    {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hw : (dgPointsMap (torsor.proj η f)).app _ v = w)
    (K : StableHomotopy (isStableCategory_qcoh Y)) : Function.Injective (sectionValue K w) := by
  subst hw
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have : (hoPull (torsor.proj η f)).Faithful := faithful_sheafPullback_torsor hH hη f
  rw [← sectionValue_pullSection] at hx
  have h₁ := (bijective_eqToHom_map _).1 (hx.trans (map_zero _).symm)
  have h₂ := (bijective_sectionValue _ hv).1 (h₁.trans (map_zero _).symm)
  refine (hoPull (torsor.proj η f)).map_injective ?_
  have h : pullSection (torsor.proj η f) x = 0 := h₂
  rw [pullSection] at h
  exact ((eqToHom_comp_iff _ _ _).1 h).trans (comp_zero.trans (Functor.map_zero _ _ _).symm)

end SatakeTheory.MainEquivalence

end
