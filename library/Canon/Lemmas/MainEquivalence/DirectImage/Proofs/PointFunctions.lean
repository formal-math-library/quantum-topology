import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionValues

/-!
# Functions at points over ordinary algebras

A function on a prestack has a value at each point over an ordinary algebra. An affine scheme is a
prestack with an initial point over its algebra, and there functions are elements of the algebra.

## Main definitions and results

* `SatakeTheory.MainEquivalence.pointFunctions`: the values of functions at a point.
* `SatakeTheory.MainEquivalence.bijective_pointFunctions`: affine schemes.
* `SatakeTheory.MainEquivalence.pointFunctions_pullFunction`: pullbacks of functions.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor
open SSet.Truncated (HomotopyCategory)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

/-- A natural equivalence gives invertible edges and squares that commute. -/
theorem InfinityCat.AreNaturallyEquivalent.exists_edges {X Y : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] {F G : X ⟶ Y} (h : AreNaturallyEquivalent F G) :
    ∃ i : ∀ x : X _⦋0⦌, Edge (F.app _ x) (G.app _ x), (∀ x, IsInvertibleEdge (i x)) ∧
      ∀ {x y : X _⦋0⦌} (m : Edge x y), ∃ c, Nonempty (Edge.CompStruct (i x) (m.map G) c) ∧
        Nonempty (Edge.CompStruct (m.map F) (i y) c) := by
  obtain ⟨η⟩ := h.nonempty_iso_hoFunctor
  obtain ⟨i, hi⟩ : ∃ i : ∀ x : X _⦋0⦌, Edge (F.app _ x) (G.app _ x), ∀ x,
      homMk (i x).toTruncated = η.hom.app (HomotopyCategory.mk x) :=
    ⟨fun x => (TwoCells.exists_homMk_eq (η.hom.app (HomotopyCategory.mk x))).choose,
      fun x => (TwoCells.exists_homMk_eq (η.hom.app (HomotopyCategory.mk x))).choose_spec⟩
  refine ⟨i, fun x => ?_, fun {x y} m => ?_⟩
  · refine (CoreKan.isInvertibleEdge_iff_isIso _).2 ?_
    exact hi x ▸ (η.app (HomotopyCategory.mk x)).isIso_hom
  · obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
      (homMk (i x).toTruncated ≫ homMk (m.map G).toTruncated)
    refine ⟨c, (TwoCells.nonempty_compStruct_iff _ _ _).2 hc.symm,
      (TwoCells.nonempty_compStruct_iff _ _ _).2 (Eq.trans ?_ hc.symm)⟩
    exact (congrArg (_ ≫ ·) (hi y)).trans ((η.hom.naturality (homMk m.toTruncated)).trans
      (congrArg (· ≫ _) (hi x).symm))

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]


/-- Algebras are equivalent to their resolutions. -/
def resolutionEdge (A : CommAlgCat.{u} k) : Edge (discreteVertex A)
    ((resolvedPoints k ≫ toAnimated k).app (op ⦋0⦌) (nerveEquiv.symm A)) :=
  have := animatedAlgebras.quasicategory k
  (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm.exists_edges.choose _

theorem isInvertibleEdge_resolutionEdge (A : CommAlgCat.{u} k) :
    IsInvertibleEdge (resolutionEdge A) :=
  have := animatedAlgebras.quasicategory k
  (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm.exists_edges.choose_spec.1 _

theorem exists_compStruct_resolutionEdge {A B : CommAlgCat.{u} k} (m : A ⟶ B) : ∃ c,
    Nonempty (Edge.CompStruct (resolutionEdge A)
        ((nerve.edgeMk m).map (resolvedPoints k ≫ toAnimated k)) c) ∧
      Nonempty (Edge.CompStruct (discreteEdge m) (resolutionEdge B) c) :=
  have := animatedAlgebras.quasicategory k
  (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm.exists_edges.choose_spec.2 _

variable {Y Y' : Prestack k}

/-- A point over an ordinary algebra is equivalent to a dg point over its resolution. -/
theorem exists_resolvedPoint (x : DiscretePoint Y.proj) :
    ∃ (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (i : Edge x.pt v.1.1), IsOverResolution v x.R ∧
      Y.proj.app _ i.edge = (resolutionEdge x.R).edge ∧
        (IsStronglyInitial x.pt → IsStronglyInitial v) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  obtain ⟨y, i, hy, hi⟩ :=
    Y.property.exists_edge_lift x.pt ((resolutionEdge x.R).ofEq x.over.symm rfl)
  refine ⟨⟨(y, (resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm x.R)), hy⟩, i, rfl, hi,
    fun hx => ?_⟩
  obtain ⟨J⟩ := ((isInvertibleEdge_iff_edge i).2 (Y.property.isInvertibleEdge_of_map
    (hi ▸ (isInvertibleEdge_iff_edge (resolutionEdge x.R)).1
      (isInvertibleEdge_resolutionEdge x.R)))).nonempty_invStruct
  exact (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) Y).isStronglyInitial_of_app
    (hx.of_invStruct J)

/-- Edges of points over ordinary algebras are edges of dg points over the maps of resolutions. -/
theorem exists_resolvedEdge {x y : DiscretePoint Y.proj} (e : Edge x.pt y.pt)
    {v w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {i : Edge x.pt v.1.1} {j : Edge y.pt w.1.1}
    (hv : IsOverResolution v x.R) (hw : IsOverResolution w y.R)
    (hi : Y.proj.app _ i.edge = (resolutionEdge x.R).edge)
    (hj : Y.proj.app _ j.edge = (resolutionEdge y.R).edge) :
    ∃ E : Edge v w, (dgPoints.algebra Y).app _ E.edge =
      (resolvedPoints k).app _ (nerve.edgeMk (DiscretePoint.hom e)).edge := by
  have := Y.property.innerFibration
  obtain ⟨e', he', -⟩ := DiscretePoint.exists_edge_over Y.property e
  obtain ⟨c, ⟨τ₁⟩, ⟨τ₂⟩⟩ := exists_compStruct_resolutionEdge (DiscretePoint.hom e)
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_triangle_over Y.proj e'.edge j.edge
    (e'.tgt_eq.trans j.src_eq.symm) τ₂.simplex (τ₂.d₂.trans he'.symm) (τ₂.d₀.trans hj.symm)
  have h₁ : Y.points.δ 1 (Y.points.δ 1 σ) = x.pt :=
    (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ).symm.trans
      ((congrArg _ hσ₂).trans e'.src_eq)
  obtain ⟨ρ, hρ₂, hρ₁, hρ⟩ := Y.property.exists_triangle i.edge (Y.points.δ 1 σ) τ₁.simplex
    (i.src_eq.trans h₁.symm) (τ₁.d₂.trans hi.symm)
    (τ₁.d₁.trans (((congrArg _ hσ).trans τ₂.d₁).symm.trans (δ_naturality_apply Y.proj 1 σ).symm))
  have h₂ : Y.points.δ 1 (Y.points.δ 0 ρ) = v.1.1 :=
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) ρ).symm.trans
      ((congrArg _ hρ₂).trans i.tgt_eq)
  have h₃ : Y.points.δ 0 (Y.points.δ 0 ρ) = w.1.1 :=
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl ρ).symm.trans ((congrArg _ hρ₁).trans
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).trans
        ((congrArg _ hσ₀).trans j.tgt_eq)))
  let f := (nerve.edgeMk (DiscretePoint.hom e)).map (resolvedPoints k)
  refine ⟨Edge.mk ⟨(Y.points.δ 0 ρ, f.edge), ?_⟩ (Subtype.ext (Prod.ext h₂ ?_))
    (Subtype.ext (Prod.ext h₃ ?_)), rfl⟩
  · exact (δ_naturality_apply Y.proj 0 ρ).trans ((congrArg _ hρ).trans τ₁.d₀)
  · exact f.src_eq.trans hv.symm
  · exact f.tgt_eq.trans hw.symm

/-- **Functions at a point** over an ordinary algebra. -/
def pointFunctions (x : DiscretePoint Y.proj) : End (unitObject Y) →+* x.R :=
  functionAt (exists_resolvedPoint x).choose_spec.choose_spec.1

/-- The functions on an affine scheme are the elements of its algebra. -/
theorem bijective_pointFunctions {x : DiscretePoint Y.proj} (hx : IsStronglyInitial x.pt) :
    Function.Bijective (pointFunctions x) :=
  bijective_functionAt ((exists_resolvedPoint x).choose_spec.choose_spec.2.2 hx) _

/-- Functions at resolutions of points are compatible with pullbacks. -/
theorem functionAt_pullFunction_of_edge (g : Y' ⟶ Y) {x : DiscretePoint Y.proj}
    {y : DiscretePoint Y'.proj} (e : Edge x.pt ((Hom.points g).app _ y.pt))
    {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {w : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌}
    {i : Edge x.pt v.1.1} {j : Edge y.pt w.1.1}
    (hv : IsOverResolution v x.R) (hw : IsOverResolution w y.R)
    (hi : Y.proj.app _ i.edge = (resolutionEdge x.R).edge)
    (hj : Y'.proj.app _ j.edge = (resolutionEdge y.R).edge) (a : End (unitObject Y)) :
    functionAt hw (pullFunction g a) = (DiscretePoint.hom (x := x)
      (y := y.map (Hom.points g) (Hom.points_proj g)) e).hom (functionAt hv a) := by
  obtain ⟨E, hE⟩ := exists_resolvedEdge (y := y.map (Hom.points g) (Hom.points_proj g)) e
    (w := (dgPointsMap g).app _ w) hv
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra g) (op ⦋0⦌)) w).trans hw)
    hi (j := j.map (Hom.points g))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj g) (op ⦋1⦌)) j.edge).trans hj)
  exact functionAt_pullFunction hv hw E hE a

/-- **Functions at points are compatible with pullbacks.** -/
theorem pointFunctions_pullFunction (g : Y' ⟶ Y) {x : DiscretePoint Y.proj}
    {y : DiscretePoint Y'.proj} (e : Edge x.pt ((Hom.points g).app _ y.pt))
    (a : End (unitObject Y)) : pointFunctions y (pullFunction g a) = (DiscretePoint.hom (x := x)
      (y := y.map (Hom.points g) (Hom.points_proj g)) e).hom (pointFunctions x a) := by
  rw [pointFunctions, pointFunctions]
  exact functionAt_pullFunction_of_edge g e _ _
    (exists_resolvedPoint x).choose_spec.choose_spec.2.1
    (exists_resolvedPoint y).choose_spec.choose_spec.2.1 a

end SatakeTheory.MainEquivalence

end
