import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.DerivedGeometry.IndProper.PointsDetect
import Canon.Lemmas.DerivedGeometry.SmoothDescent.IdempotentCovers
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FiniteFibres
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.PrestackProducts

/-!
# Sections over points in fields

Let a map of functors of points have finite fibres over fields.  Its base change to the slice of a
prestack under a dg point over a field has finitely many sections, and every dg point over a
non-zero algebra lies in exactly one of them.

## Main results

* `DerivedGeometry.Prestack.exists_dgPoint_hasElementUnder`,
  `DerivedGeometry.Prestack.eq_of_hasElementUnder`: dg points of the de Rham prestack of a functor
  of points are given by elements.
* `SatakeTheory.CoarseFunctor.HasFiniteFieldFibres.exists_sections`: the sections.
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {F G : CommAlgCat.{u} k ⥤ Type u} {X : Prestack k}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Every element of a functor of points in reduced components is the one under a dg point. -/
theorem exists_dgPoint_hasElementUnder (b : F.obj (reducedComponents R)) :
    ∃ z, (dgPoints.algebra ((functorDeRham k).obj F)).app _ z = algebraVertex R ∧
      HasElementUnder (𝟙 _) z b := by
  obtain ⟨z, hz, hza⟩ := Types.exists_of_isPullback
    ((ClassicalPrestack.isPullback_classicalPoints (ClassicalPrestack.ofFunctor F)).map
      ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))
    (show (ClassicalPrestack.ofFunctor F).points _⦋0⦌ from nerveEquiv.symm (F.elementsMk _ b))
    (algebraVertex R)
    (show (ClassicalPrestack.ofFunctor F).pointsProjection.app (op ⦋0⦌)
        (nerveEquiv.symm (F.elementsMk _ b) :
          (nerve (ClassicalPrestack.ofFunctor F).obj) _⦋0⦌) =
      (ClosedSupport.dgReducedPiZero k).app (op ⦋0⦌) (algebraVertex R) from
      ComposableArrows.ext₀ rfl)
  exact ⟨z, hza, hz⟩

/-- A dg point of the de Rham prestack of a functor of points is determined by its algebra and
the element under it. -/
theorem eq_of_hasElementUnder {z z' : (dgPoints ((functorDeRham k).obj F) : SSet.{u + 1}) _⦋0⦌}
    (h : (dgPoints.algebra _).app _ z = (dgPoints.algebra _).app _ z') {B : CommAlgCat.{u} k}
    {b : F.obj B} (hz : HasElementUnder (𝟙 _) z b) (hz' : HasElementUnder (𝟙 _) z' b) : z = z' :=
  ((Types.isPullback_iff _ _ _ _).1
    ((ClassicalPrestack.isPullback_classicalPoints (ClassicalPrestack.ofFunctor F)).map
      ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.1 _ _ ⟨hz.trans hz'.symm, h⟩

/-- Maps of functors of points map the elements under dg points. -/
theorem HasElementUnder.comp_map {π : X ⟶ (functorDeRham k).obj F}
    {p : (dgPoints X : SSet.{u + 1}) _⦋0⦌} {B : CommAlgCat.{u} k} {b : F.obj B}
    (h : HasElementUnder π p b) (f : F ⟶ G) :
    HasElementUnder (π ≫ (functorDeRham k).map f) p (f.app B b) :=
  (congrArg (fun v => (nerveMap (CategoryOfElements.map f)).app (op ⦋0⦌) v) h).trans
    (ComposableArrows.ext₀ rfl)

end DerivedGeometry.Prestack

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {F G : CommAlgCat.{u} k ⥤ Type u} {f : F ⟶ G}

/-- **Sections over a field.**  Let `U` have an initial dg point, and this over a field.  The base
change to `U` of a map with finite fibres over fields has sections `σ i`, finitely many, that
together have every dg point over a non-zero algebra exactly once. -/
theorem HasFiniteFieldFibres.exists_sections (hf : HasFiniteFieldFibres f) {T U : Prestack k}
    {a : T ⟶ (functorDeRham k).obj F} {s : T ⟶ U} {t : U ⟶ (functorDeRham k).obj G}
    (sq : IsPullback (Hom.points a) (Hom.points s) (Hom.points ((functorDeRham k).map f))
      (Hom.points t)) {z : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hz : IsStronglyInitial z.1.1)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra U).app _ z = algebraVertex R) (hK : IsField (reducedComponents R)) :
    ∃ (r : ℕ) (σ : Fin r → (U ⟶ T)), (∀ i, σ i ≫ s = 𝟙 U) ∧ ∀ (n : SimplexCategoryᵒᵖ),
      ∀ x ∈ (InfinityCat.fullSubcomplex (dgPoints T : SSet.{u + 1})
        (nontrivialObjects (dgPoints.algebra T))).obj n,
          ∃! p : Σ _ : Fin r, (dgPoints U : SSet.{u + 1}).obj n,
            (dgPointsMap (σ p.1)).app n p.2 = x := by
  have w : a ≫ (functorDeRham k).map f = s ≫ t :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  have halg : ∀ {X Y : Prestack k} (g : X ⟶ Y) {n} (x : (dgPoints X : SSet.{u + 1}).obj n),
      (dgPoints.algebra Y).app n ((dgPointsMap g).app n x) = (dgPoints.algebra X).app n x :=
    fun g n x => ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra g) n) x
  have hcomp : ∀ {X Y Z : Prestack k} (g : X ⟶ Y) (h : Y ⟶ Z) {n}
      (x : (dgPoints X : SSet.{u + 1}).obj n), (dgPointsMap h).app n ((dgPointsMap g).app n x) =
        (dgPointsMap (g ≫ h)).app n x := fun g h n x =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_comp g h) n) x).symm
  obtain ⟨ξ, hξ⟩ := exists_hasElementUnder t hR
  obtain ⟨hfin, hext⟩ := hf _ ξ hK
  let _ := hfin.fintype
  let e := (Fintype.equivFin {c | f.app _ c = ξ}).symm
  have hτ : ∀ i, ∃ τ : U ⟶ (functorDeRham k).obj F, τ ≫ (functorDeRham k).map f = t ∧
      HasElementUnder τ z (e i).1 := fun i => by
    obtain ⟨y, hy, hyi⟩ := exists_dgPoint_hasElementUnder (e i).1
    have hyz : (dgPointsMap ((functorDeRham k).map f)).app _ y = (dgPointsMap t).app _ z :=
      eq_of_hasElementUnder (((halg _ y).trans hy).trans ((halg t z).trans hR).symm)
        (hyi.comp_map f) ((e i).2.symm ▸ hξ)
    have hleft := (isDiscreteLeftFibration_functorDeRham G).leftFibrations_of_comp
      (Hom.points_proj ((functorDeRham k).map f)) ((functorDeRham k).obj F).property
    obtain ⟨φ, hφ, hφz⟩ := hleft.exists_map_of_isStronglyInitial (Hom.points t) hz y.1.1
      (congrArg (fun p => p.1.1) hyz)
    refine ⟨ObjectProperty.homMk (Over.homMk φ ?_), ObjectProperty.hom_ext _
      (Over.OverMorphism.ext hφ),
        (congrArg (fun p : ((functorDeRham k).obj F).points _⦋0⦌ => p.1.1) hφz).trans hyi⟩
    exact ((congrArg (φ ≫ ·) (Hom.points_proj ((functorDeRham k).map f)).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hφ))).trans (Hom.points_proj t)
  choose τ hτ hτz using hτ
  choose σ hσa hσs using fun i =>
    exists_hom_of_isPullback sq (τ i) (𝟙 U) ((hτ i).trans (Category.id_comp t).symm)
  refine ⟨_, σ, hσs, fun n x hx => ?_⟩
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n
  -- dg points are determined by their first vertices, and these by elements
  let x₀ := vertexOf x 0
  let u₀ := (dgPointsMap s).app _ x₀
  have hx₀ : x₀ ∈ nontrivialObjects (dgPoints.algebra T) := hx _
  obtain ⟨S, hS⟩ : ∃ S, (dgPoints.algebra T).app _ x₀ = algebraVertex S :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have : Nontrivial (reducedComponents S) := by
    have : Nontrivial ↑(nerveEquiv ((dgAlgebraPiZero k).app (op ⦋0⦌) (algebraVertex S))) :=
      hS ▸ hx₀
    have : Nontrivial
        ((animatedAlgebras.piZeroChain ((toAnimated k).app _ (algebraVertex S))).obj 0) :=
      (CommAlgCat.algEquivOfIso (toAnimatedPiZeroIso (algebraVertex S))).toEquiv.symm.nontrivial
    exact Ideal.Quotient.nontrivial_iff.2 fun h =>
      not_isNilpotent_one (mem_nilradical.1 ((Ideal.eq_top_iff_one _).1 h))
  have hu : (dgPoints.algebra U).app _ u₀ = algebraVertex S := (halg s x₀).trans hS
  obtain ⟨ε⟩ := (isStronglyInitial_dgPoint_of_point
    (isEquivalence_toAnimated k) U hz).nonempty_edge u₀
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((ε.map (dgPoints.algebra U)).ofEq hR hu)
  obtain ⟨q, hq, -⟩ := exists_reducedPiZero_algebraEdge φ
  obtain ⟨α, hα⟩ := exists_hasElementUnder a hS
  have hmap : ∀ {H : CommAlgCat.{u} k ⥤ Type u} (π : U ⟶ (functorDeRham k).obj H)
      {b : H.obj (reducedComponents R)} {b' : H.obj (reducedComponents S)},
        HasElementUnder π z b → HasElementUnder π u₀ b' → H.map q b = b' := fun π _ _ hb hb' =>
    map_elementUnder π hq hφ.symm (ε.src_eq.symm ▸ hb) (ε.tgt_eq.symm ▸ hb')
  obtain ⟨c, ⟨hc, hcα⟩, hc'⟩ := hext _ q α (hmap t hξ (w ▸ hα.comp_map f :)).symm
  have hs : ∀ i y, (dgPointsMap s).app _ ((dgPointsMap (σ i)).app (op ⦋n⦌) y) = y := fun i y =>
    (hcomp (σ i) s y).trans (by rw [hσs, dgPointsMap_id]; rfl)
  have ha : ∀ i y, (dgPointsMap a).app _ ((dgPointsMap (σ i)).app (op ⦋n⦌) y) =
      (dgPointsMap (τ i)).app _ y := fun i y => (hcomp (σ i) a y).trans (by rw [hσa])
  refine ⟨⟨e.symm ⟨c, hc⟩, (dgPointsMap s).app _ x⟩, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := exists_hasElementUnder (τ (e.symm ⟨c, hc⟩)) hu
    obtain rfl : α = b := hcα.symm.trans ((congrArg (F.map q) (congrArg Subtype.val
      (e.apply_symm_apply ⟨c, hc⟩)).symm).trans (hmap _ (hτz _) hb))
    refine ((Types.isPullback_iff _ _ _ _).1 ((isPullback_dgPointsMap_of_points sq w).map
      ((CategoryTheory.evaluation _ _).obj (op ⦋n⦌)))).2.1 _ _ ⟨(ha _ _).trans
        (((isDiscreteLeftFibration_functorDeRham F).of_isPullback
          (isPullback_dgPoints _)).eq_of_app_eq
            (((halg _ _).trans (halg s x)).trans (halg a x).symm) ?_), hs _ _⟩
    refine (vertexOf_app _ _ 0).trans (((congrArg _ (vertexOf_app (dgPointsMap s) x 0)).trans
      ?_).trans (vertexOf_app (dgPointsMap a) x 0).symm)
    exact eq_of_hasElementUnder (((halg _ _).trans hu).trans ((halg a x₀).trans hS).symm) hb hα
  · rintro ⟨i, y⟩ hy
    obtain rfl : y = (dgPointsMap s).app _ x := (hs i y).symm.trans (congrArg _ hy)
    have h : (dgPointsMap (τ i)).app _ u₀ = (dgPointsMap a).app _ x₀ := by
      refine (congrArg _ (vertexOf_app (dgPointsMap s) x 0)).symm.trans
        ((vertexOf_app (dgPointsMap (τ i)) _ 0).symm.trans ?_)
      rw [← ha, hy]
      exact vertexOf_app _ _ 0
    have hi := hc' (e i).1 ⟨(e i).2, hmap (τ i) (hτz i)
      ((congrArg (fun p : (dgPoints ((functorDeRham k).obj F) : SSet.{u + 1}) _⦋0⦌ => p.1.1.1.1)
        h).trans hα)⟩
    obtain rfl : e.symm ⟨c, hc⟩ = i := e.symm_apply_eq.2 (Subtype.ext hi.symm)
    rfl

end SatakeTheory.CoarseFunctor

end
