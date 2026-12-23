/-
The leading term of the product of two normal curves in the skein algebra of a smoothly
triangulated surface.
-/
import Canon.Lemmas.Skein.ClosedDomain.CurveLeading
import Canon.Lemmas.Algebra.LeadingDomain
import Canon.Lemmas.QuantumTrace.FaceTraceExists
import Canon.Lemmas.QuantumTrace.Lead.LeadingTerm
import Canon.Lemmas.Skein.Bridge.Algebra
import Canon.Lemmas.Surface.NormalCurve.Exists
import Canon.Lemmas.Surface.NormalCurve.Unique
import Canon.Lemmas.Unicity.RankCompareGe

/-!
# The leading term of a product of normal curves

Let `lam` be a smooth ideal triangulation of a surface `S` without boundary.  A curve system in
normal position has its numbers of points on the edges, a vector `k : E → ℤ`.  In the Kauffman
bracket skein algebra of the thickened surface at `A = w⁻²`, the product of the classes of two
normal curves with the vectors `k` and `k'` is an invertible multiple of the class of a normal
curve with the vector `k + k'`, plus a combination of classes of normal curves whose vectors
are below `k + k'` coordinate by coordinate and different from it.

The quantum trace sends the class of a normal curve to an element of the quantum torus with an
invertible coefficient at the monomial of its vector and all other monomials below it; these
monomials multiply, and the statement is read back on the basis of the multicurves, whose
images are triangular for the order of the vectors coordinate by coordinate.

## Main results

* `Skein.exists_isUnit_repr_of_forall_le`: an element whose image under a linear map has a
  greatest monomial with invertible coefficient, read on a basis whose images have pairwise
  different greatest monomials with invertible coefficients.
* `Skein.exists_curveClass_mul_sub_smul_mem_span`: the leading term of a product.
-/

open scoped Manifold ContDiff
open MulOpposite Set Surface

universe u v t

noncomputable section

namespace Skein

/-- **Leading terms read through a linear map.**  Let `T` be a linear map from a module with a
basis `b` to a module with a basis `e` indexed by a partially ordered set, such that `T (b c)`
has an invertible coefficient at `e (κ c)` and all its other terms at indices below `κ c`, for
an injective `κ`.  If `T x` has an invertible coefficient at `e k` and all its other terms at
indices below `k`, then `k = κ c` for an index `c` at which `x` has an invertible coefficient,
and all the terms of `x` are at indices `l` with `κ l` below `k`. -/
theorem exists_isUnit_repr_of_forall_le {R M N ι Λ : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [PartialOrder Λ]
    (b : Module.Basis ι R M) (e : Module.Basis Λ R N) (T : M →ₗ[R] N) (κ : ι → Λ)
    (hκ : Function.Injective κ)
    (hT : ∀ c, IsUnit (e.repr (T (b c)) (κ c)) ∧ ∀ a, e.repr (T (b c)) a ≠ 0 → a ≤ κ c)
    {x : M} {k : Λ} (hx : IsUnit (e.repr (T x) k)) (hx' : ∀ a, e.repr (T x) a ≠ 0 → a ≤ k) :
    ∃ c, κ c = k ∧ IsUnit (b.repr x c) ∧ ∀ l, b.repr x l ≠ 0 → κ l ≤ k := by
  classical
  have hsum : ∀ a, e.repr (T x) a =
      ∑ l ∈ (b.repr x).support, b.repr x l * e.repr (T (b l)) a := by
    intro a
    conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul]
  -- a maximal index of the support lies below `k`
  have hmax : ∀ l ∈ (b.repr x).support,
      (∀ l' ∈ (b.repr x).support, κ l ≤ κ l' → l' = l) → κ l ≤ k := by
    intro l hl hl'
    refine hx' _ ?_
    rw [hsum, Finset.sum_eq_single l]
    · exact fun h0 => Finsupp.mem_support_iff.1 hl ((hT l).1.mul_left_eq_zero.1 h0)
    · intro l' hl'S hne
      by_contra h0
      exact hne (hl' l' hl'S ((hT l').2 _ (right_ne_zero_of_mul h0)))
    · exact fun hnot => absurd hl hnot
  -- hence every index of the support does
  have hall : ∀ n, ∀ l ∈ (b.repr x).support,
      ((b.repr x).support.filter fun l' => κ l < κ l').card = n → κ l ≤ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hl hn
      by_cases hex : ∃ l' ∈ (b.repr x).support, κ l < κ l'
      · obtain ⟨l', hl', hlt⟩ := hex
        refine hlt.le.trans (ih _ ?_ l' hl' rfl)
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun m hm => ?_, fun heq => ?_⟩)
        · rw [Finset.mem_filter] at hm ⊢
          exact ⟨hm.1, hlt.trans hm.2⟩
        · have h1 : l' ∈ (b.repr x).support.filter fun m => κ l < κ m :=
            Finset.mem_filter.2 ⟨hl', hlt⟩
          rw [← heq, Finset.mem_filter] at h1
          exact lt_irrefl _ h1.2
      · refine hmax l hl fun l' hl' hle => ?_
        by_contra hne
        exact hex ⟨l', hl', lt_of_le_of_ne hle fun e' => hne (hκ e').symm⟩
  have hall' : ∀ l, b.repr x l ≠ 0 → κ l ≤ k := fun l hl =>
    hall _ l (Finsupp.mem_support_iff.2 hl) rfl
  -- the index of `k`
  have hk0 : e.repr (T x) k ≠ 0 := hx.ne_zero
  rw [hsum] at hk0
  obtain ⟨c, hcS, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk0
  have hck : κ c = k :=
    le_antisymm (hall' c (Finsupp.mem_support_iff.1 hcS)) ((hT c).2 _ (right_ne_zero_of_mul hc))
  refine ⟨c, hck, ?_, hall'⟩
  have hxc : e.repr (T x) k = b.repr x c * e.repr (T (b c)) k := by
    rw [hsum, Finset.sum_eq_single c]
    · intro l' hl'S hne
      by_contra h0
      refine hne (hκ ?_)
      rw [hck]
      exact le_antisymm (hall' l' (Finsupp.mem_support_iff.1 hl'S))
        ((hT l').2 _ (right_ne_zero_of_mul h0))
    · exact fun hnot => absurd hcS hnot
  rw [hxc] at hx
  exact isUnit_of_mul_isUnit_left hx

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] {F : Type v} {E : Type t} [Fintype F]

/-- **The leading term of a product of normal curves.**  Let `lam` be a smooth ideal
triangulation of a surface without boundary, and `C`, `C'` curve systems in normal position
which meet the edge `e` in `k e` and `k' e` points.  In the Kauffman bracket skein algebra of
the thickened surface at `A = w⁻²`, the product of the classes of `C` and `C'` is an invertible
multiple of the class of a curve system in normal position with the edge numbers `k + k'`, plus
a combination of classes of curve systems in normal position whose edge numbers are at most
`k + k'` on every edge and smaller on some edge. -/
theorem exists_curveClass_mul_sub_smul_mem_span {R : Type*} [CommRing R] [Nontrivial R]
    (w : Rˣ) [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) {C C' : Set S}
    {k k' : E → ℤ} (hC : lam.IsNormalCurve C k) (hC' : lam.IsNormalCurve C' k') :
    ∃ (C'' : Set S) (a : R), lam.IsNormalCurve C'' (k + k') ∧ IsUnit a ∧
      curveClass o R (w⁻¹ ^ 2) C * curveClass o R (w⁻¹ ^ 2) C' -
          a • curveClass o R (w⁻¹ ^ 2) C'' ∈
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
  have hTb : ∀ c, IsUnit ((QuantumTorus.basis w (Surface.edgeForm lam.side)).repr (T (b c))
      (κ c)) ∧ ∀ a, (QuantumTorus.basis w (Surface.edgeForm lam.side)).repr (T (b c)) a ≠ 0 →
        a ≤ κ c := fun c => by
    rw [hb c _ (hCc c)]
    exact hT.repr_curveClass_of_isNormalCurve h B hB (hκ c)
  obtain ⟨hu, hle⟩ := hT.repr_curveClass_of_isNormalCurve h B hB hC
  obtain ⟨hu', hle'⟩ := hT.repr_curveClass_of_isNormalCurve h B hB hC'
  have hxle : ∀ a, (QuantumTorus.basis w (Surface.edgeForm lam.side)).repr
      (T (curveClass o R (w⁻¹ ^ 2) C * curveClass o R (w⁻¹ ^ 2) C')) a ≠ 0 → a ≤ k + k' := by
    intro a ha
    rw [hTmul] at ha
    obtain ⟨p, q, hp, hq, rfl⟩ := QuantumTorus.exists_add_eq_of_repr_mul_ne_zero ha
    rw [add_comm k k']
    exact add_le_add (hle' p hp) (hle q hq)
  have hxu : IsUnit ((QuantumTorus.basis w (Surface.edgeForm lam.side)).repr
      (T (curveClass o R (w⁻¹ ^ 2) C * curveClass o R (w⁻¹ ^ 2) C')) (k + k')) := by
    rw [hTmul, add_comm k k', QuantumTorus.repr_mul_of_forall_eq]
    · exact (hu'.mul hu).mul (Units.isUnit _)
    · intro p q hp hq hpq
      funext e'
      have h3 : p e' + q e' = k' e' + k e' := congrFun hpq e'
      have h4 : p e' ≤ k' e' := hle' p hp e'
      have h5 : q e' ≤ k e' := hle q hq e'
      omega
  obtain ⟨c, hc, huc, hall⟩ := exists_isUnit_repr_of_forall_le b
    (QuantumTorus.basis w (Surface.edgeForm lam.side)) T κ hinj hTb hxu hxle
  refine ⟨Cc c, b.repr (curveClass o R (w⁻¹ ^ 2) C * curveClass o R (w⁻¹ ^ 2) C') c,
    hc ▸ hκ c, huc, ?_⟩
  rw [← hb c _ (hCc c)]
  refine Submodule.span_mono ?_ (GradedDomain.sub_repr_smul_mem_span b _ c)
  rintro _ ⟨l, ⟨hl, hlc⟩, rfl⟩
  refine ⟨Cc l, κ l, hκ l,
    lt_of_le_of_ne (hall l (Finsupp.mem_support_iff.1 hl)) fun e' => hlc ?_, hb l _ (hCc l)⟩
  exact hinj (e'.trans hc.symm)

end Skein
