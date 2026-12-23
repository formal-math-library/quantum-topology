/-
Parallel cables of the curves of a normal curve system, in the skein algebra of a smoothly
triangulated surface.
-/
import Canon.Lemmas.Skein.ClosedDomain.NormalMonomials
import Canon.Lemmas.Skein.ClosedDomain.ProductLeading
import Canon.Lemmas.Skein.ClosedDomain.TrivialComponents
import Canon.Lemmas.Skein.OrderlyGeneration.NormalGenerators
import Canon.Lemmas.Skein.Pushoff

/-!
# Cables of normal curves

Let `lam` be a smooth ideal triangulation of a surface `S` without boundary.  The quantum trace
sends the class of a curve in normal position, in the skein algebra at `A = w⁻²`, to an element
of the quantum torus with an invertible coefficient at the monomial of its edge numbers and all
other monomials below it.  Two consequences are drawn here.

## Main results

* `Skein.exists_isNormalCurve_smoothIsotopic_pushoff`: parallel copies of the curves of a
  normal curve system are smoothly isotopic to one subset in normal position, whose edge
  numbers are the combination of the edge numbers of the curves with the numbers of copies.
-/

open scoped Manifold ContDiff
open MulOpposite Set Surface

universe u v t

noncomputable section

namespace Skein

section Torus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] [PartialOrder Λ]
  [IsOrderedCancelAddMonoid Λ] {Ω : Λ →+ Λ →+ ℤ} {M : Type*} [Semiring M] [Module R M]

/-- **Greatest monomials multiply.**  Let `T` be a linear map from a ring to a quantum torus
which reverses products.  If `T x` has an invertible coefficient at the monomial `k` and all its
other monomials below `k`, and `T y` likewise with `k'`, then `T (x * y)` has an invertible
coefficient at `k + k'` and all its other monomials below it. -/
theorem isUnit_repr_map_mul {T : M →ₗ[R] QuantumTorus R q Ω} (hT : ∀ x y, T (x * y) = T y * T x)
    {x y : M} {k k' : Λ}
    (hx : IsUnit ((QuantumTorus.basis q Ω).repr (T x) k) ∧
      ∀ l, (QuantumTorus.basis q Ω).repr (T x) l ≠ 0 → l ≤ k)
    (hy : IsUnit ((QuantumTorus.basis q Ω).repr (T y) k') ∧
      ∀ l, (QuantumTorus.basis q Ω).repr (T y) l ≠ 0 → l ≤ k') :
    IsUnit ((QuantumTorus.basis q Ω).repr (T (x * y)) (k + k')) ∧
      ∀ l, (QuantumTorus.basis q Ω).repr (T (x * y)) l ≠ 0 → l ≤ k + k' := by
  constructor
  · rw [hT, add_comm k k', QuantumTorus.repr_mul_of_forall_eq]
    · exact (hy.1.mul hx.1).mul (Units.isUnit _)
    · intro p p' hp hp' hpp'
      by_contra hne
      have hlt : p < k' := lt_of_le_of_ne (hy.2 p hp) hne
      have := add_lt_add_of_lt_of_le hlt (hx.2 p' hp')
      exact lt_irrefl _ (hpp' ▸ this)
  · intro l hl
    rw [hT] at hl
    obtain ⟨p, p', hp, hp', rfl⟩ := QuantumTorus.exists_add_eq_of_repr_mul_ne_zero hl
    rw [add_comm k k']
    exact add_le_add (hy.2 p hp) (hx.2 p' hp')

/-- Greatest monomials of powers: if `T 1` has the greatest monomial `0` and `T x` the greatest
monomial `k`, with invertible coefficients, then `T (x ^ m)` has the greatest monomial
`m • k`. -/
theorem isUnit_repr_map_pow {T : M →ₗ[R] QuantumTorus R q Ω} (hT : ∀ x y, T (x * y) = T y * T x)
    (h1 : IsUnit ((QuantumTorus.basis q Ω).repr (T 1) 0) ∧
      ∀ l, (QuantumTorus.basis q Ω).repr (T 1) l ≠ 0 → l ≤ 0)
    {x : M} {k : Λ}
    (hx : IsUnit ((QuantumTorus.basis q Ω).repr (T x) k) ∧
      ∀ l, (QuantumTorus.basis q Ω).repr (T x) l ≠ 0 → l ≤ k) (m : ℕ) :
    IsUnit ((QuantumTorus.basis q Ω).repr (T (x ^ m)) (m • k)) ∧
      ∀ l, (QuantumTorus.basis q Ω).repr (T (x ^ m)) l ≠ 0 → l ≤ m • k := by
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    rw [pow_succ, succ_nsmul]
    exact isUnit_repr_map_mul hT ih hx

/-- Greatest monomials of ordered products: if `T 1` has the greatest monomial `0` and `T (x a)`
the greatest monomial `k a`, with invertible coefficients, then `T` of the ordered product of
the `x a` has the greatest monomial `∑ a, k a`. -/
theorem isUnit_repr_map_list_prod_ofFn {T : M →ₗ[R] QuantumTorus R q Ω}
    (hT : ∀ x y, T (x * y) = T y * T x)
    (h1 : IsUnit ((QuantumTorus.basis q Ω).repr (T 1) 0) ∧
      ∀ l, (QuantumTorus.basis q Ω).repr (T 1) l ≠ 0 → l ≤ 0) :
    ∀ {n : ℕ} (x : Fin n → M) (k : Fin n → Λ),
      (∀ a, IsUnit ((QuantumTorus.basis q Ω).repr (T (x a)) (k a)) ∧
        ∀ l, (QuantumTorus.basis q Ω).repr (T (x a)) l ≠ 0 → l ≤ k a) →
      IsUnit ((QuantumTorus.basis q Ω).repr (T (List.ofFn x).prod) (∑ a, k a)) ∧
        ∀ l, (QuantumTorus.basis q Ω).repr (T (List.ofFn x).prod) l ≠ 0 → l ≤ ∑ a, k a
  | 0, x, k, _ => by simpa using h1
  | n + 1, x, k, hx => by
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact isUnit_repr_map_mul hT (hx 0)
      (isUnit_repr_map_list_prod_ofFn hT h1 (fun a => x a.succ) (fun a => k a.succ)
        fun a => hx a.succ)

end Torus

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] {F : Type v} {E : Type t} [Fintype F]

end Skein

namespace Surface

namespace IdealTriangulation

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F : Type v} {E : Type t} {lam : IdealTriangulation S F E}

variable [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] [Fintype F]

end IdealTriangulation

end Surface

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {F : Type v} {E : Type t}
  [Fintype F]

/-- **Parallel copies in normal position.**  Let `lam` be a smooth ideal triangulation of a
surface without boundary, `γ` a normal curve system and `b` a family of bands around its curves.
The parallel copies of the curves, `j a` copies of the curve `γ a` on as many levels of its
band, are smoothly isotopic to a smooth multicurve in normal position which meets every edge
`e` in `∑ a, j a * #(γ a ∩ e)` points. -/
theorem exists_isNormalCurve_smoothIsotopic_pushoff (o : Manifold.Orientation (𝓡∂ 2) S)
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) {n : ℕ}
    {γ : Fin n → ℝ → S} (hγ : lam.IsNormalSystem γ) {b : Fin n → ℝ × ℝ → S}
    (hb : IsBandFamily (𝓡∂ 2) b) (hlev : ∀ a, bandLevel (b a) 0 = range (γ a))
    (j : Fin n → ℕ) :
    ∃ D : Set S,
      lam.IsNormalCurve D
        (fun e => ∑ a, (j a : ℤ) * ((range (γ a) ∩ lam.edgeSet e).ncard : ℤ)) ∧
      IsSmoothMulticurve D ∧ SmoothIsotopic (pushoff b j) D := by
  classical
  -- the quantum trace over the integers, at `w = 1`
  obtain ⟨T, hTmul, hT⟩ := exists_linearMap_isUnit_repr_curveClass (R := ℤ) 1 o lam h
  -- the parallel copies of the curves form a smooth multicurve, whose class is the product
  have hdisc : ∀ a, ¬ BoundsSmoothDisk (bandLevel (b a) 0) := fun a => by
    rw [hlev a]
    exact hγ.not_boundsSmoothDisk_range h a
  have hP := isSmoothMulticurve_pushoff hb hdisc j
  have hx : curveClass o ℤ ((1 : ℤˣ)⁻¹ ^ 2) (pushoff b j) =
      (List.ofFn fun a => curveClass o ℤ ((1 : ℤˣ)⁻¹ ^ 2) (range (γ a)) ^ j a).prod := by
    rw [curveClass_pushoff o ℤ _ hb j]
    simp only [hlev]
  -- the basis of the multicurves, and a normal representative of every class
  obtain ⟨β, hβ⟩ := exists_basis_curveClass_smoothMulticurveClass o ℤ ((1 : ℤˣ)⁻¹ ^ 2)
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
  have hTb : ∀ c, IsUnit ((QuantumTorus.basis (1 : ℤˣ) (Surface.edgeForm lam.side)).repr
      (T (β c)) (κ c)) ∧ ∀ a, (QuantumTorus.basis (1 : ℤˣ) (Surface.edgeForm lam.side)).repr
        (T (β c)) a ≠ 0 → a ≤ κ c := fun c => by
    rw [hβ c _ (hCc c)]
    exact hT _ _ (hκ c)
  -- the greatest monomial of the product
  have hone : curveClass o ℤ ((1 : ℤˣ)⁻¹ ^ 2) (∅ : Set S) = 1 := by
    rw [curveClass_of_forall_isInteriorPoint o ℤ _ (C := (∅ : Set S)) (fun _ h => h.elim),
      Set.empty_prod, FramedLink.ofSet_empty]
    rfl
  have h1 := hT _ _ (Surface.IdealTriangulation.isNormalCurve_empty (lam := lam))
  rw [hone] at h1
  have hlead := isUnit_repr_map_list_prod_ofFn hTmul h1
    (fun a => curveClass o ℤ ((1 : ℤˣ)⁻¹ ^ 2) (range (γ a)) ^ j a)
    (fun a => j a • fun e => ((range (γ a) ∩ lam.edgeSet e).ncard : ℤ))
    fun a => isUnit_repr_map_pow hTmul h1
      (hT _ _ ⟨1, fun _ => γ a, hγ.single a, (iUnion_const _).symm, fun e => rfl⟩) (j a)
  rw [← hx] at hlead
  -- the class of the parallel copies is a member of the basis
  set α := Surface.SmoothMulticurveClass.mk (pushoff b j) hP with hα
  have hαmem : pushoff b j ∈ α := ⟨hP, rfl⟩
  rw [← hβ α _ hαmem] at hlead
  obtain ⟨c, hc, huc, -⟩ := exists_isUnit_repr_of_forall_le β
    (QuantumTorus.basis (1 : ℤˣ) (Surface.edgeForm lam.side)) T κ hinj hTb hlead.1 hlead.2
  have hcα : c = α := by
    by_contra hne
    rw [Module.Basis.repr_self, Finsupp.single_apply, if_neg fun e' => hne e'.symm] at huc
    exact not_isUnit_zero huc
  rw [hcα] at hc
  refine ⟨Cc α, ?_, (hCc α).1, ?_⟩
  · have hk := hκ α
    rw [hc] at hk
    convert hk using 1
    funext e
    simp [Finset.sum_apply]
  · obtain ⟨hCα, e⟩ := hCc α
    exact (Surface.SmoothMulticurveClass.mk_eq_mk_iff hP hCα).1 e.symm

end Skein
