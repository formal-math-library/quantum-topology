import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Dimension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.DetLineWeight
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.FrameEulerTrace
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.LineForm

/-!
# The closed forms of the determinant line and of its root at a point

At a point over the ground field the closed form of a generator of the determinant line is the trace
on `H⁰` of the adjoint bundle minus the trace on `H¹`, and that of a generator of a square root of
the line is half of it.

## Main results

* `SatakeTheory.CoarseFunctor.apply_lineForm`: the determinant line.
* `SatakeTheory.CoarseFunctor.two_mul_apply_rootForm`: its root.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra LanglandsStatement
open ClassicalLanglands.DetCohomology (Lattice.finite_projective_ker)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LanglandsSpectral (ChartFamily)

namespace SatakeTheory.CoarseFunctor

section Finite

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H}

attribute [local instance] AffineTorsor.rowsModule in
/-- The global sections of a twisted bundle over the ground field are spanned by finitely many. -/
theorem exists_sections_eq_sum (T : TwoChartTorsor H C k) (hc : FDComod.IsComatrix (k := k) c)
    (m : ℤ) : ∃ (N : ℕ) (w : Fin N → T.P₀.rows c × T.P₁.rows c), (∀ i, w i ∈ T.sections c m) ∧
      ∀ x ∈ T.sections c m, ∃ r : Fin N → k, ∑ i, T.baseSMul c (r i) (w i) = x := by
  obtain ⟨a, ψ, hψ⟩ := T.exists_surjective_coprod hc m
  have := T.projective_overlap hc
  obtain ⟨i, hi, hfin, hproj, h₀⟩ := T.chart₀ hc
  obtain ⟨i', hi', hfin', hproj', h₁⟩ := T.chartTwist hc m
  have hf : Module.Finite k (LinearMap.ker ((T.cechBase c m).coprod ψ)) :=
    (Lattice.finite_projective_ker h₀ h₁ ψ hψ).1
  let e : LinearMap.ker (T.cechBase c m) →ₗ[k] LinearMap.ker ((T.cechBase c m).coprod ψ) :=
    (LinearMap.inl k _ _).restrict fun x hx ↦ by simpa using hx
  have he : Function.Injective e := fun x y h ↦ Subtype.ext (congrArg (·.1.1) h)
  have := isNoetherian_of_isNoetherianRing_of_finite k
    (LinearMap.ker ((T.cechBase c m).coprod ψ))
  have := Module.Finite.of_injective e he
  obtain ⟨N, f, hf⟩ := Module.Finite.exists_fin' k (LinearMap.ker (T.cechBase c m))
  refine ⟨N, fun i ↦ (f (Pi.single i 1)).1, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · exact (T.cechBase_apply _).symm.trans (f (Pi.single i 1)).2
  · obtain ⟨r, hr⟩ := hf ⟨x, (T.cechBase_apply x).trans hx⟩
    refine ⟨r, ?_⟩
    rw [pi_eq_sum_univ' r, map_sum] at hr
    have h := congrArg Subtype.val hr
    rw [AddSubmonoidClass.coe_finsetSum] at h
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
    rw [map_smul]
    rfl

/-- The global sections of a twisted bundle over the ground field are finite-dimensional. -/
theorem finite_sections (T : TwoChartTorsor H C k) (hc : FDComod.IsComatrix (k := k) c) (m : ℤ) :
    Module.Finite k (T.sections c m) := by
  obtain ⟨N, w, hw, h⟩ := exists_sections_eq_sum T hc m
  refine Module.Finite.of_surjective (Fintype.linearCombination k fun i ↦
    (⟨w i, hw i⟩ : T.sections c m)) fun x ↦ ?_
  obtain ⟨r, hr⟩ := h x.1 x.2
  refine ⟨r, Subtype.ext (Eq.trans ?_ hr)⟩
  simp [Fintype.linearCombination_apply, baseSMul_eq_smul]

end Finite

open FamilyDerivation Presentation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {n : ℕ}
  (e : Module.Basis (Fin n) k (adjointComodule k H))
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} (hL : IsDetLine L)
  {F : TwoChartTorsor H C.toTwoChartCurve k}

include hL

/-- **The closed form of the determinant line at a point** is the Euler trace of the adjoint
bundle. -/
theorem apply_lineForm {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (B : Restriction C b) {ω : L.module b}
    (hω : Submodule.span ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj b) {ω} = ⊤)
    {z : b.algebra →ₐ[k] k} (h : TwoChartTorsor.Hom z B.family F) {x : Atiyah B.family}
    {g : Atiyah F} (hx : ofSource h x = ofTarget h g) :
    z ((lineForm B hω).1 x) = g.eulerTrace (adjointCoeff e) 0 := by
  have hc : FDComod.IsComatrix (k := k) (adjointCoeff e) :=
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  obtain ⟨E, q₀, q₁, hE⟩ := exists_isRealisation_torsor (C := C) F
  let a : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k k, E⟩
  let A : Restriction C a := ⟨F, q₀, q₁, hE⟩
  obtain ⟨t, rfl⟩ := B.exists_hom_eq A (f := CommAlgCat.ofHom z) h
  let f : b ⟶ a := ⟨CommAlgCat.ofHom z, t⟩
  have hω' := span_singleton_map_eq_top L hω f
  refine (map_lineForm B A hω f hx).trans ?_
  have := finite_sections F hc 0
  have := F.finite_quotient_cech hc 0
  obtain ⟨d, s, ε, hε, hs⟩ := exists_parameter A.obj
  obtain ⟨G, hG⟩ := FamilyDerivation.exists_smul_isShift (φ := 𝟙 A.obj) g s hε
  obtain ⟨d, D, rfl⟩ := Restriction.exists_obj_eq d
  obtain ⟨φ, rfl⟩ := (A.arrow_bijective D).surjective s
  obtain ⟨ψ, rfl⟩ := (A.arrow_bijective D).surjective G
  have h₁ := map_eq_lineForm_smul A D hω' hε hG
  have h₂ := Bundles.map_eq_smul_of_isShift e hL Function.bijective_id hG hε (L.map f ω)
  have h₃ : 1 + ε * φ.map.hom ((lineForm A hω').1 g) =
      1 + ε * algebraMap k d.algebra (g.eulerTrace (adjointCoeff e) 0) :=
    (eq_lineRatio hω' h₁.symm).trans (eq_lineRatio hω' h₂.symm).symm
  exact hs _ _ ((add_left_cancel h₃).trans (congrArg (ε * ·) (φ.map.hom.commutes _).symm))

/-- **The closed form of a square root of the determinant line at a point** is half of the Euler
trace of the adjoint bundle. -/
theorem two_mul_apply_rootForm [CharZero k] {P : SquareRootPoint L} {δ : P.root}
    (A : Restriction C P.point) (hδ : Submodule.span
      ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj P.point) {δ} = ⊤)
    {z : P.point.algebra →ₐ[k] k} (h : TwoChartTorsor.Hom z A.family F) {x : Atiyah A.family}
    {g : Atiyah F} (hx : ofSource h x = ofTarget h g) :
    2 * z ((rootForm A hδ).1 x) = g.eulerTrace (adjointCoeff e) 0 := by
  rw [← apply_lineForm e hL A (span_square_self P hδ) h hx]
  refine (congrArg (2 * ·) (map_smul z (2⁻¹ : k) _)).trans ?_
  rw [smul_eq_mul, mul_inv_cancel_left₀ two_ne_zero]

end SatakeTheory.CoarseFunctor
