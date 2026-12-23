/-
The leading coefficients of the two products of two normal curves in the skein algebra of a
smoothly triangulated surface.
-/
import Canon.Lemmas.Skein.ClosedDomain.ProductLeading

/-!
# The leading coefficients of the two products of two normal curves

Let `lam` be a smooth ideal triangulation of a surface `S` without boundary, and `C`, `C'` curve
systems in normal position with the edge numbers `k`, `k'`.  In the Kauffman bracket skein
algebra of the thickened surface at `A = w⁻²` the two products of the classes of `C` and `C'`
have the same leading term up to a power of `w`: there is a curve system `C''` in normal
position with the edge numbers `k + k'` and an invertible `a` such that `[C] [C']` is
`a • [C'']` and `[C'] [C]` is `w ^ (ω(k, k') - ω(k', k)) a • [C'']`, each up to a combination of
classes of normal curves with smaller edge numbers; here `ω` is the edge form of the
triangulation.

The quantum trace carries a product to the product of the images in the opposite order; the
greatest monomials of the images of `[C]` and `[C']` have the exponents `k` and `k'`, and their
two products differ by the factor `w ^ (ω(k, k') - ω(k', k))`.

## Main results

* `Skein.repr_eq_repr_mul_of_forall_le`: the coefficient at the greatest monomial, read through
  a linear map with triangular values on a basis.
* `Skein.exists_curveClass_mul_sub_smul_mem_span_and_swap`: the leading terms of the two
  products of two normal curves.
-/

open scoped Manifold ContDiff
open MulOpposite Set Surface

universe u v t

noncomputable section

namespace Skein

/-- **The coefficient at the greatest monomial, read through a linear map.**  Let `T` be a
linear map from a module with a basis `b` to a module with a basis `e` indexed by a partially
ordered set, such that all the terms of `T (b l)` are at indices below `κ l`, for an injective
`κ`.  If all the terms of `x` are at indices `l` with `κ l` below `κ c`, then the coefficient
of `T x` at `e (κ c)` is the product of the coefficient of `x` at `b c` and the coefficient of
`T (b c)` at `e (κ c)`. -/
theorem repr_eq_repr_mul_of_forall_le {R M N ι Λ : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [PartialOrder Λ]
    (b : Module.Basis ι R M) (e : Module.Basis Λ R N) (T : M →ₗ[R] N) (κ : ι → Λ)
    (hκ : Function.Injective κ) (hT : ∀ l a, e.repr (T (b l)) a ≠ 0 → a ≤ κ l)
    {x : M} {c : ι} (hx : ∀ l, b.repr x l ≠ 0 → κ l ≤ κ c) :
    e.repr (T x) (κ c) = b.repr x c * e.repr (T (b c)) (κ c) := by
  classical
  have hsum : e.repr (T x) (κ c) =
      ∑ l ∈ (b.repr x).support, b.repr x l * e.repr (T (b l)) (κ c) := by
    conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul]
  rw [hsum, Finset.sum_eq_single c]
  · intro l hl hne
    by_contra h0
    exact hne (hκ (le_antisymm (hx l (Finsupp.mem_support_iff.1 hl))
      (hT l _ (right_ne_zero_of_mul h0))))
  · intro hnot
    rw [Finsupp.notMem_support_iff.1 hnot, zero_mul]

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] {F : Type v} {E : Type t} [Fintype F]

/-- **The leading terms of the two products of two normal curves.**  Let `lam` be a smooth ideal
triangulation of a surface without boundary, and `C`, `C'` curve systems in normal position
which meet the edge `e` in `k e` and `k' e` points.  In the Kauffman bracket skein algebra of
the thickened surface at `A = w⁻²` there are a curve system `C''` in normal position with the
edge numbers `k + k'` and an invertible `a` such that the product of the classes of `C` and
`C'` is `a` times the class of `C''`, and the product in the other order is
`w ^ (ω k k' - ω k' k) * a` times the class of `C''`, for the edge form `ω` of the
triangulation, both up to a combination of classes of curve systems in normal position whose
edge numbers are at most `k + k'` on every edge and smaller on some edge. -/
theorem exists_curveClass_mul_sub_smul_mem_span_and_swap {R : Type*} [CommRing R] [Nontrivial R]
    (w : Rˣ) [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) {C C' : Set S}
    {k k' : E → ℤ} (hC : lam.IsNormalCurve C k) (hC' : lam.IsNormalCurve C' k') :
    ∃ (C'' : Set S) (a : R), lam.IsNormalCurve C'' (k + k') ∧ IsUnit a ∧
      curveClass o R (w⁻¹ ^ 2) C * curveClass o R (w⁻¹ ^ 2) C' -
          a • curveClass o R (w⁻¹ ^ 2) C'' ∈
        Submodule.span R {z | ∃ (D : Set S) (m : E → ℤ), lam.IsNormalCurve D m ∧ m < k + k' ∧
          z = curveClass o R (w⁻¹ ^ 2) D} ∧
      curveClass o R (w⁻¹ ^ 2) C' * curveClass o R (w⁻¹ ^ 2) C -
          (((w ^ (Surface.edgeForm lam.side k k' - Surface.edgeForm lam.side k' k) : Rˣ) : R) *
            a) • curveClass o R (w⁻¹ ^ 2) C'' ∈
        Submodule.span R {z | ∃ (D : Set S) (m : E → ℤ), lam.IsNormalCurve D m ∧ m < k + k' ∧
          z = curveClass o R (w⁻¹ ^ 2) D} := by
  obtain ⟨Tr, hTr⟩ := IsQuantumTrace.exists_forall_isFaceTrace.{u, v, t} w
  set T₀ := Tr S o F E lam h with hT₀
  have hT : IsFaceTrace w o lam T₀ := hTr S o F E lam h
  obtain ⟨B, -, hB⟩ := exists_algHom_skeinModule_coarseStatedSkein o R (w⁻¹ ^ 2)
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R (w⁻¹ ^ 2)
  let T : SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2) →ₗ[R]
      QuantumTorus R w (Surface.edgeForm lam.side) :=
    (ChekhovFock.balanced w lam.side).val.toLinearMap ∘ₗ T₀.toLinearMap ∘ₗ
      (MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ B.toLinearMap
  have hTapply : ∀ x, T x = (T₀ (op (B x)) : ChekhovFock R w lam.side) := fun _ => rfl
  have hTmul : ∀ x y, T (x * y) = T y * T x := fun x y => by
    rw [hTapply, hTapply, hTapply, map_mul, op_mul, map_mul]
    rfl
  have hex : ∀ c : Surface.SmoothMulticurveClass S, ∃ (C : Set S) (k : E → ℤ),
      C ∈ c ∧ lam.IsNormalCurve C k := fun c => by
    obtain ⟨C, hCc, k, hk⟩ := Surface.IdealTriangulation.IsNormalCurve.exists_mem h c
    exact ⟨C, k, hCc, hk⟩
  choose Cc κ hCc hκ using hex
  have hinj : Function.Injective κ := fun c c' hcc' => by
    obtain ⟨h₁, e₁⟩ := hCc c
    obtain ⟨h₂, e₂⟩ := hCc c'
    rw [← e₁, ← e₂]
    exact Surface.IdealTriangulation.IsNormalCurve.mk_eq_mk h h₁ h₂ (hκ c) (hcc' ▸ hκ c')
  set e := QuantumTorus.basis w (Surface.edgeForm lam.side) with he
  have hTb : ∀ c, IsUnit (e.repr (T (b c)) (κ c)) ∧ ∀ a, e.repr (T (b c)) a ≠ 0 → a ≤ κ c :=
    fun c => by
      rw [hb c _ (hCc c)]
      exact hT.repr_curveClass_of_isNormalCurve h B hB (hκ c)
  obtain ⟨hu, hle⟩ := hT.repr_curveClass_of_isNormalCurve h B hB hC
  obtain ⟨hu', hle'⟩ := hT.repr_curveClass_of_isNormalCurve h B hB hC'
  set x := curveClass o R (w⁻¹ ^ 2) C with hx
  set x' := curveClass o R (w⁻¹ ^ 2) C' with hx'
  -- the two products have the exponents at most `k + k'`
  have hxle : ∀ a, e.repr (T (x * x')) a ≠ 0 → a ≤ k + k' := by
    intro a ha
    rw [hTmul] at ha
    obtain ⟨p, q, hp, hq, rfl⟩ := QuantumTorus.exists_add_eq_of_repr_mul_ne_zero ha
    rw [add_comm k k']
    exact add_le_add (hle' p hp) (hle q hq)
  have hxle' : ∀ a, e.repr (T (x' * x)) a ≠ 0 → a ≤ k + k' := by
    intro a ha
    rw [hTmul] at ha
    obtain ⟨p, q, hp, hq, rfl⟩ := QuantumTorus.exists_add_eq_of_repr_mul_ne_zero ha
    exact add_le_add (hle p hp) (hle' q hq)
  -- their coefficients at `k + k'`
  have hval : e.repr (T (x * x')) (k + k') =
      e.repr (T x') k' * e.repr (T x) k * ((w ^ Surface.edgeForm lam.side k' k : Rˣ) : R) := by
    rw [hTmul, add_comm k k', QuantumTorus.repr_mul_of_forall_eq]
    intro p q hp hq hpq
    funext e'
    have h3 : p e' + q e' = k' e' + k e' := congrFun hpq e'
    have h4 : p e' ≤ k' e' := hle' p hp e'
    have h5 : q e' ≤ k e' := hle q hq e'
    omega
  have hval' : e.repr (T (x' * x)) (k + k') =
      e.repr (T x) k * e.repr (T x') k' * ((w ^ Surface.edgeForm lam.side k k' : Rˣ) : R) := by
    rw [hTmul, QuantumTorus.repr_mul_of_forall_eq]
    intro p q hp hq hpq
    funext e'
    have h3 : p e' + q e' = k e' + k' e' := congrFun hpq e'
    have h4 : p e' ≤ k e' := hle p hp e'
    have h5 : q e' ≤ k' e' := hle' q hq e'
    omega
  have hxu : IsUnit (e.repr (T (x * x')) (k + k')) := by
    rw [hval]
    exact (hu'.mul hu).mul (Units.isUnit _)
  have hxu' : IsUnit (e.repr (T (x' * x)) (k + k')) := by
    rw [hval']
    exact (hu.mul hu').mul (Units.isUnit _)
  obtain ⟨c, hc, huc, hall⟩ := exists_isUnit_repr_of_forall_le b e T κ hinj hTb hxu hxle
  obtain ⟨c', hc', -, hall'⟩ := exists_isUnit_repr_of_forall_le b e T κ hinj hTb hxu' hxle'
  obtain rfl : c = c' := hinj (hc.trans hc'.symm)
  -- the two coefficients at the class of `k + k'`
  have hcoef := repr_eq_repr_mul_of_forall_le b e T κ hinj (fun l => (hTb l).2) (x := x * x')
    (c := c) (fun l hl => hc ▸ hall l hl)
  have hcoef' := repr_eq_repr_mul_of_forall_le b e T κ hinj (fun l => (hTb l).2) (x := x' * x)
    (c := c) (fun l hl => hc ▸ hall' l hl)
  rw [hc, hval] at hcoef
  rw [hc, hval'] at hcoef'
  have hrel : b.repr (x' * x) c =
      ((w ^ (Surface.edgeForm lam.side k k' - Surface.edgeForm lam.side k' k) : Rˣ) : R) *
        b.repr (x * x') c := by
    have hunit := (hTb c).1
    rw [hc] at hunit
    refine hunit.mul_right_cancel ?_
    have hW : ((w ^ (Surface.edgeForm lam.side k k' - Surface.edgeForm lam.side k' k) : Rˣ) : R) *
        ((w ^ Surface.edgeForm lam.side k' k : Rˣ) : R) =
          ((w ^ Surface.edgeForm lam.side k k' : Rˣ) : R) := by
      rw [← Units.val_mul, ← zpow_add, sub_add_cancel]
    linear_combination (-1 : R) * hcoef' +
      ((w ^ (Surface.edgeForm lam.side k k' - Surface.edgeForm lam.side k' k) : Rˣ) : R) * hcoef -
        (e.repr (T x') k' * e.repr (T x) k) * hW
  have hspan : ∀ y : SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2),
      (∀ l, b.repr y l ≠ 0 → κ l ≤ k + k') →
      y - b.repr y c • curveClass o R (w⁻¹ ^ 2) (Cc c) ∈
        Submodule.span R {z | ∃ (D : Set S) (m : E → ℤ), lam.IsNormalCurve D m ∧ m < k + k' ∧
          z = curveClass o R (w⁻¹ ^ 2) D} := by
    intro y hy
    rw [← hb c _ (hCc c)]
    refine Submodule.span_mono ?_ (GradedDomain.sub_repr_smul_mem_span b _ c)
    rintro _ ⟨l, ⟨hl, hlc⟩, rfl⟩
    refine ⟨Cc l, κ l, hκ l,
      lt_of_le_of_ne (hy l (Finsupp.mem_support_iff.1 hl)) fun e' => hlc ?_, hb l _ (hCc l)⟩
    exact hinj (e'.trans hc.symm)
  refine ⟨Cc c, b.repr (x * x') c, hc ▸ hκ c, huc, hspan _ hall, ?_⟩
  rw [← hrel]
  exact hspan _ hall'

end Skein
