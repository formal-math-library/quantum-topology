import Canon.Lemmas.Subfactor.CommutantTrace
import Canon.Lemmas.VonNeumann.SimpleFactor

/-!
# The basic construction on a given Hilbert space: factor and trace

Let `N ≤ M` be von Neumann algebras on a Hilbert space `H`, `E` a conditional expectation of `M`
onto `N` with a finite Pimsner–Popa basis `b`, and `e` a projection on `H` that commutes with
`N`, implements the expectation, `e * x * e = E x * e` for `x` in `M`, and has
`∑ i, b i * e * star (b i) = 1`. Let `P` be a von Neumann algebra on `H` that contains `M` and
`e` and whose operators are finite sums of products `x * e * y` with `x`, `y` in `M`. No cyclic
vector is assumed: `H` need not be the standard form of `M`.

## Main statements

* `Subfactor.OnSpace.exists_mem_mul_mul_eq`: the compression `e * z * e` of an operator `z` of
  `P` is `a * e` for some `a` in `N`.
* `Subfactor.OnSpace.isFactor`: if `N` is a factor with a trace, then `P` is a factor.
* `Subfactor.OnSpace.isTrace`: if `E` preserves a trace `τ` of `M`,
  `∑ i, b i * star (b i) = r • 1` with `r > 0`, and finitely many vectors `ζ m` in the range of
  `e` have vector functionals adding up to `τ` on `N`, then
  `z ↦ r⁻¹ * ∑ i, ∑ m, ⟪b i (ζ m), z (b i (ζ m))⟫` is a trace of `P`.
* `Subfactor.OnSpace.exists_isTrace`: this trace restricts to `τ` on `M`, takes the value
  `r⁻¹ * τ (y * x)` at `x * e * y`, and has the Markov property `σ (x * e) = r⁻¹ * σ x` on `M`.
-/

open scoped InnerProductSpace

open ContinuousLinearMap

namespace Subfactor

namespace OnSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M P : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {e : H →L[ℂ] H}
  {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}

/-- The compression by `e` of a product `x * e * y`. -/
theorem mul_mul_mul_mul_eq (hE : IsExpectation N M E) (hep : IsStarProjection e)
    (heN : ∀ a ∈ N, e * a = a * e) (heE : ∀ x ∈ M, e * x * e = E x * e)
    {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) :
    e * (x * e * y) * e = E x * E y * e := by
  have hee : e * e = e := hep.isIdempotentElem.eq
  calc e * (x * e * y) * e = e * x * (e * e) * y * e := by rw [hee]; simp only [mul_assoc]
    _ = e * x * e * (e * y * e) := by simp only [mul_assoc]
    _ = E x * (e * E y) * e := by rw [heE x hx, heE y hy]; simp only [mul_assoc]
    _ = E x * E y * (e * e) := by rw [heN _ (hE.map_mem hy)]; simp only [mul_assoc]
    _ = E x * E y * e := by rw [hee]

/-- The compression by `e` of a sum of products `x * e * y` is `a * e` with `a` in `N`. -/
theorem exists_mem_mul_mul_eq (hE : IsExpectation N M E) (hep : IsStarProjection e)
    (heN : ∀ a ∈ N, e * a = a * e) (heE : ∀ x ∈ M, e * x * e = E x * e)
    {z : H →L[ℂ] H}
    (hz : z ∈ Submodule.span ℂ {z : H →L[ℂ] H | ∃ x ∈ M, ∃ y ∈ M, z = x * e * y}) :
    ∃ a ∈ N, e * z * e = a * e := by
  refine Submodule.span_induction (p := fun z _ => ∃ a ∈ N, e * z * e = a * e) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨E x * E y, mul_mem (hE.map_mem hx) (hE.map_mem hy),
      mul_mul_mul_mul_eq hE hep heN heE hx hy⟩
  · exact ⟨0, zero_mem N, by simp⟩
  · rintro z₁ z₂ - - ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩
    exact ⟨a₁ + a₂, add_mem ha₁ ha₂, by rw [mul_add, add_mul, h₁, h₂, add_mul]⟩
  · rintro c z - ⟨a, ha, h⟩
    exact ⟨c • a, N.smul_mem c ha, by rw [mul_smul_comm, smul_mul_assoc, h, smul_mul_assoc]⟩

/-- An operator `c` of a factor `N` with a trace such that `c * e = 0`, for a nonzero operator `e`
commuting with `N`, is zero. -/
theorem eq_zero_of_mul_eq_zero {τ : (H →L[ℂ] H) → ℂ} (hN : N.IsFactorB) (hτ : N.IsTrace τ)
    (heN : ∀ a ∈ N, e * a = a * e) (he0 : e ≠ 0) {c : H →L[ℂ] H} (hc : c ∈ N)
    (hce : c * e = 0) : c = 0 := by
  by_contra hc0
  have h1 : (1 : H →L[ℂ] H) ∈ {a : H →L[ℂ] H | a * e = 0} := by
    refine hN.one_mem_of_isTrace hτ _ ?_ ?_ ?_ ⟨c, hce, hc, hc0⟩
    · intro x hx y hy
      show (x + y) * e = 0
      rw [add_mul, show x * e = 0 from hx, show y * e = 0 from hy, add_zero]
    · intro m _ x hx
      show m * x * e = 0
      rw [mul_assoc, show x * e = 0 from hx, mul_zero]
    · intro m hm x hx
      show x * m * e = 0
      rw [mul_assoc, ← heN m hm, ← mul_assoc, show x * e = 0 from hx, zero_mul]
  exact he0 (by simpa using h1)

/-- **The basic construction on `H` is a factor.** If `N` is a factor with a trace, then a von
Neumann algebra `P` that contains `M` and `e` and consists of sums of products `x * e * y` is a
factor. -/
theorem isFactor {τ : (H →L[ℂ] H) → ℂ} (hN : N.IsFactorB) (hτ : N.IsTrace τ)
    (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b) (hep : IsStarProjection e)
    (heN : ∀ a ∈ N, e * a = a * e) (heE : ∀ x ∈ M, e * x * e = E x * e)
    (hsum : ∑ i, b i * e * star (b i) = 1) (hMP : M ≤ P) (heP : e ∈ P)
    (hspan : ∀ z ∈ P, z ∈ Submodule.span ℂ {z : H →L[ℂ] H | ∃ x ∈ M, ∃ y ∈ M, z = x * e * y}) :
    P.IsFactorB := by
  intro z hz hz'
  have hcomm : ∀ g ∈ P, g * z = z * g := VonNeumannAlgebra.mem_commutant_iff.mp hz'
  have he0 : e ≠ 0 := by
    rintro rfl
    have h1 : (1 : H →L[ℂ] H) = 0 := by rw [← hsum]; simp
    have h2 := hτ.map_one
    rw [h1, hτ.map_zero] at h2
    exact zero_ne_one h2
  obtain ⟨a, ha, hae⟩ := exists_mem_mul_mul_eq hE hep heN heE (hspan z hz)
  have hze : z * e = a * e := by
    rw [← hae, hcomm e heP, mul_assoc, hep.isIdempotentElem.eq]
  -- `a` is central in `N`
  have haN : a ∈ N.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    have h2 : g * a * e = a * g * e := by
      calc g * a * e = g * (z * e) := by rw [mul_assoc, hze]
        _ = z * (g * e) := by rw [← mul_assoc, hcomm g (hMP (hE.le hg)), mul_assoc]
        _ = z * e * g := by rw [← heN g hg, mul_assoc]
        _ = a * g * e := by rw [hze, mul_assoc, heN g hg, mul_assoc]
    have h1 : (g * a - a * g) * e = 0 := by rw [sub_mul, h2, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_mul_eq_zero hN hτ heN he0
      (sub_mem (mul_mem hg ha) (mul_mem ha hg)) h1)
  obtain ⟨c, hc⟩ := hN a ha haN
  refine ⟨c, ?_⟩
  calc z = z * ∑ i, b i * e * star (b i) := by rw [hsum, mul_one]
    _ = ∑ i, b i * (z * e) * star (b i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← mul_assoc, ← hcomm _ (hMP (hb.mem i))]
        simp only [mul_assoc]
    _ = c • ∑ i, b i * e * star (b i) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hze, hc, smul_mul_assoc, one_mul, mul_smul_comm, smul_mul_assoc]
    _ = c • (1 : H →L[ℂ] H) := by rw [hsum]

/-! ### The trace -/

variable {κ : Type*} [Fintype κ] {ζ : κ → H} {τ : (H →L[ℂ] H) → ℂ} {r : ℝ}

/-- Moving an operator out of both slots of a vector functional. -/
theorem inner_apply_apply_eq (A z : H →L[ℂ] H) (u : H) :
    ⟪A u, z (A u)⟫_ℂ = ⟪u, (star A * z * A) u⟫_ℂ := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]

/-- The sum of the vector functionals of the vectors `b i (ζ m)`, as a linear functional on the
bounded operators. -/
noncomputable def frameFunctional (b : ι → H →L[ℂ] H) (ζ : κ → H) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun z := ∑ i, ∑ m, ⟪b i (ζ m), z (b i (ζ m))⟫_ℂ
  map_add' z w := by simp only [add_apply, inner_add_right, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [smul_apply, inner_smul_right, Finset.mul_sum, RingHom.id_apply, smul_eq_mul]

omit [CompleteSpace H] in
/-- The value of the functional. -/
theorem frameFunctional_apply (b : ι → H →L[ℂ] H) (ζ : κ → H) (z : H →L[ℂ] H) :
    frameFunctional b ζ z = ∑ i, ∑ m, ⟪b i (ζ m), z (b i (ζ m))⟫_ℂ := rfl

/-- When the vectors `ζ m` lie in the range of the projection `e`, the functional is a sum of
vector functionals of the `ζ m` at compressions by `e`. -/
theorem frameFunctional_eq_sum_compression (hep : IsStarProjection e)
    (hζe : ∀ m, e (ζ m) = ζ m) (z : H →L[ℂ] H) :
    frameFunctional b ζ z = ∑ i, ∑ m, ⟪ζ m, (e * (star (b i) * z * b i) * e) (ζ m)⟫_ℂ := by
  rw [frameFunctional_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
  have h1 : b i (ζ m) = (b i * e) (ζ m) := by rw [mul_apply_eq_comp, hζe m]
  have h2 : star (b i * e) * z * (b i * e) = e * (star (b i) * z * b i) * e := by
    rw [star_mul, hep.isSelfAdjoint.star_eq]
    simp only [mul_assoc]
  rw [h1, inner_apply_apply_eq, h2]

/-- **The trace of the basic construction on products.** The functional takes the value
`τ (y * x)` at `x * e * y`, for `x`, `y` in `M`. -/
theorem frameFunctional_mul_mul (hτ : M.IsTrace τ) (hE : IsExpectation N M E)
    (hEτ : ∀ x ∈ M, τ (E x) = τ x) (hb : IsQuasiBasis M E b) (hep : IsStarProjection e)
    (heN : ∀ a ∈ N, e * a = a * e) (heE : ∀ x ∈ M, e * x * e = E x * e)
    (hζe : ∀ m, e (ζ m) = ζ m) (hζ : ∀ a ∈ N, ∑ m, ⟪ζ m, a (ζ m)⟫_ℂ = τ a)
    {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) :
    frameFunctional b ζ (x * e * y) = τ (y * x) := by
  have hterm : ∀ i, ∑ m, ⟪ζ m, (e * (star (b i) * (x * e * y) * b i) * e) (ζ m)⟫_ℂ =
      τ (y * (b i * E (star (b i) * x))) := by
    intro i
    have hbx : star (b i) * x ∈ M := mul_mem (star_mem (hb.mem i)) hx
    have hyb : y * b i ∈ M := mul_mem hy (hb.mem i)
    have h1 : e * (star (b i) * (x * e * y) * b i) * e = E (star (b i) * x) * E (y * b i) * e := by
      rw [← mul_mul_mul_mul_eq hE hep heN heE hbx hyb]
      simp only [mul_assoc]
    have h2 : ∀ m, ⟪ζ m, (e * (star (b i) * (x * e * y) * b i) * e) (ζ m)⟫_ℂ =
        ⟪ζ m, (E (star (b i) * x) * E (y * b i)) (ζ m)⟫_ℂ := fun m => by
      rw [h1, mul_apply_eq_comp (E (star (b i) * x) * E (y * b i)) e, hζe m]
    rw [Finset.sum_congr rfl fun m _ => h2 m,
      hζ _ (mul_mem (hE.map_mem hbx) (hE.map_mem hyb)),
      hτ.mul_comm (hE.map_mem' hbx) (hE.map_mem' hyb), ← hE.map_mul_right hyb (hE.map_mem hbx),
      hEτ _ (mul_mem hyb (hE.map_mem' hbx)), mul_assoc]
  rw [frameFunctional_eq_sum_compression hep hζe, Finset.sum_congr rfl fun i _ => hterm i,
    ← hτ.map_sum _ _ fun i _ => mul_mem hy (mul_mem (hb.mem i)
      (hE.map_mem' (mul_mem (star_mem (hb.mem i)) hx))), ← Finset.mul_sum, hb.expansion hx]

/-- On `M` the functional is `r` times the trace of `M`, when
`∑ i, b i * star (b i) = r • 1`. -/
theorem frameFunctional_of_mem (hτ : M.IsTrace τ) (hE : IsExpectation N M E)
    (hEτ : ∀ x ∈ M, τ (E x) = τ x) (hb : IsQuasiBasis M E b)
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) (hep : IsStarProjection e)
    (heN : ∀ a ∈ N, e * a = a * e) (heE : ∀ x ∈ M, e * x * e = E x * e)
    (hsum : ∑ i, b i * e * star (b i) = 1)
    (hζe : ∀ m, e (ζ m) = ζ m) (hζ : ∀ a ∈ N, ∑ m, ⟪ζ m, a (ζ m)⟫_ℂ = τ a)
    {x : H →L[ℂ] H} (hx : x ∈ M) : frameFunctional b ζ x = (r : ℂ) * τ x := by
  have h1 : x = ∑ i, x * b i * e * star (b i) := by
    conv_lhs => rw [← mul_one x, ← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [mul_assoc]
  have h2 : ∀ i, frameFunctional b ζ (x * b i * e * star (b i)) = τ (x * (b i * star (b i))) := by
    intro i
    rw [frameFunctional_mul_mul hτ hE hEτ hb hep heN heE hζe hζ (mul_mem hx (hb.mem i))
      (star_mem (hb.mem i)), hτ.mul_comm (star_mem (hb.mem i)) (mul_mem hx (hb.mem i)), mul_assoc]
  conv_lhs => rw [h1]
  rw [map_sum, Finset.sum_congr rfl fun i _ => h2 i,
    ← hτ.map_sum _ _ fun i _ => mul_mem hx (mul_mem (hb.mem i) (star_mem (hb.mem i))),
    ← Finset.mul_sum, hr, mul_smul_comm, mul_one, hτ.map_smul _ hx]

/-- The functional is tracial on the sums of products `x * e * y`. -/
theorem frameFunctional_mul_comm (hτ : M.IsTrace τ) (hE : IsExpectation N M E)
    (hEτ : ∀ x ∈ M, τ (E x) = τ x) (hb : IsQuasiBasis M E b) (hep : IsStarProjection e)
    (heN : ∀ a ∈ N, e * a = a * e) (heE : ∀ x ∈ M, e * x * e = E x * e)
    (hζe : ∀ m, e (ζ m) = ζ m) (hζ : ∀ a ∈ N, ∑ m, ⟪ζ m, a (ζ m)⟫_ℂ = τ a)
    {z w : H →L[ℂ] H}
    (hz : z ∈ Submodule.span ℂ {z : H →L[ℂ] H | ∃ x ∈ M, ∃ y ∈ M, z = x * e * y})
    (hw : w ∈ Submodule.span ℂ {z : H →L[ℂ] H | ∃ x ∈ M, ∃ y ∈ M, z = x * e * y}) :
    frameFunctional b ζ (z * w) = frameFunctional b ζ (w * z) := by
  -- the value of the functional at a product of two generators
  have hgen : ∀ x ∈ M, ∀ y ∈ M, ∀ x' ∈ M, ∀ y' ∈ M,
      frameFunctional b ζ (x * e * y * (x' * e * y')) = τ (E (y' * x) * E (y * x')) := by
    intro x hx y hy x' hx' y' hy'
    have h1 : x * e * y * (x' * e * y') = x * E (y * x') * e * y' := by
      calc x * e * y * (x' * e * y') = x * (e * (y * x') * e) * y' := by simp only [mul_assoc]
        _ = x * E (y * x') * e * y' := by
          rw [heE _ (mul_mem hy hx')]
          simp only [mul_assoc]
    rw [h1, frameFunctional_mul_mul hτ hE hEτ hb hep heN heE hζe hζ
      (mul_mem hx (hE.map_mem' (mul_mem hy hx'))) hy', ← mul_assoc,
      ← hEτ _ (mul_mem (mul_mem hy' hx) (hE.map_mem' (mul_mem hy hx'))),
      hE.map_mul_right (mul_mem hy' hx) (hE.map_mem (mul_mem hy hx'))]
  have hgen' : ∀ x ∈ M, ∀ y ∈ M, ∀ x' ∈ M, ∀ y' ∈ M,
      frameFunctional b ζ (x * e * y * (x' * e * y')) =
        frameFunctional b ζ (x' * e * y' * (x * e * y)) := by
    intro x hx y hy x' hx' y' hy'
    rw [hgen x hx y hy x' hx' y' hy', hgen x' hx' y' hy' x hx y hy,
      hτ.mul_comm (hE.map_mem' (mul_mem hy' hx)) (hE.map_mem' (mul_mem hy hx'))]
  -- extend in the first variable, then in the second
  have hfirst : ∀ x' ∈ M, ∀ y' ∈ M,
      frameFunctional b ζ (z * (x' * e * y')) = frameFunctional b ζ (x' * e * y' * z) := by
    intro x' hx' y' hy'
    have h := LinearMap.eqOn_span
      (f := (frameFunctional b ζ).comp (LinearMap.mulRight ℂ (x' * e * y')))
      (g := (frameFunctional b ζ).comp (LinearMap.mulLeft ℂ (x' * e * y'))) (fun u hu => by
        obtain ⟨x, hx, y, hy, rfl⟩ := hu
        exact hgen' x hx y hy x' hx' y' hy') hz
    exact h
  have h := LinearMap.eqOn_span
    (f := (frameFunctional b ζ).comp (LinearMap.mulLeft ℂ z))
    (g := (frameFunctional b ζ).comp (LinearMap.mulRight ℂ z)) (fun u hu => by
      obtain ⟨x', hx', y', hy', rfl⟩ := hu
      exact hfirst x' hx' y' hy') hw
  exact h

/-- **The trace of the basic construction on `H`.** Let `τ` be a trace of `M`, `E` the expectation
of `M` onto `N` that preserves it, `b` a Pimsner–Popa basis with `∑ i, b i * star (b i) = r • 1`
for a real number `r > 0`, and `e` a projection commuting with `N` with `e * x * e = E x * e` on
`M` and `∑ i, b i * e * star (b i) = 1`. Let `ζ` be finitely many vectors in the range of `e`
whose vector functionals add up to `τ` on `N`. Then
`z ↦ r⁻¹ * ∑ i, ∑ m, ⟪b i (ζ m), z (b i (ζ m))⟫` is a trace of every von Neumann algebra `P` that
contains `M` and consists of sums of products `x * e * y` with `x`, `y` in `M`. -/
theorem isTrace (hτ : M.IsTrace τ) (hE : IsExpectation N M E) (hEτ : ∀ x ∈ M, τ (E x) = τ x)
    (hb : IsQuasiBasis M E b) (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H))
    (hr0 : 0 < r) (hep : IsStarProjection e) (heN : ∀ a ∈ N, e * a = a * e)
    (heE : ∀ x ∈ M, e * x * e = E x * e) (hsum : ∑ i, b i * e * star (b i) = 1)
    (hMP : M ≤ P)
    (hspan : ∀ z ∈ P, z ∈ Submodule.span ℂ {z : H →L[ℂ] H | ∃ x ∈ M, ∃ y ∈ M, z = x * e * y})
    (hζe : ∀ m, e (ζ m) = ζ m) (hζ : ∀ a ∈ N, ∑ m, ⟪ζ m, a (ζ m)⟫_ℂ = τ a) :
    P.IsTrace (fun z => ((r⁻¹ : ℝ) : ℂ) * frameFunctional b ζ z) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  refine ⟨?_, ?_, fun z hz w hw => ?_, fun z hz h => ?_⟩
  · -- normality
    set c : ℝ := Real.sqrt r⁻¹ with hc
    have hcc : c * c = r⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hr0.le)
    obtain ⟨ξ, hξ, hsum'⟩ := TracialVector.exists_seq_tsum_inner_eq_sum
      (fun p : ι × κ => (c : ℂ) • b p.1 (ζ p.2))
    refine ⟨ξ, hξ, fun z _ => ?_⟩
    beta_reduce
    rw [hsum' z, Fintype.sum_prod_type, frameFunctional_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, hcc]
  · -- the unit
    show ((r⁻¹ : ℝ) : ℂ) * frameFunctional b ζ 1 = 1
    rw [frameFunctional_of_mem hτ hE hEτ hb hr hep heN heE hsum hζe hζ (one_mem M), hτ.map_one,
      mul_one, Complex.ofReal_inv, inv_mul_cancel₀ hrc]
  · -- the tracial law
    show ((r⁻¹ : ℝ) : ℂ) * _ = ((r⁻¹ : ℝ) : ℂ) * _
    rw [frameFunctional_mul_comm hτ hE hEτ hb hep heN heE hζe hζ (hspan z hz) (hspan w hw)]
  · -- faithfulness
    have h1 : ∀ i m, ⟪b i (ζ m), (star z * z) (b i (ζ m))⟫_ℂ =
        ((‖z (b i (ζ m))‖ ^ 2 : ℝ) : ℂ) := fun i m => by
      rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have h2 : ∑ i, ∑ m, ‖z (b i (ζ m))‖ ^ 2 = 0 := by
      have h3 : ((r⁻¹ : ℝ) : ℂ) * ∑ i, ∑ m, ((‖z (b i (ζ m))‖ ^ 2 : ℝ) : ℂ) = 0 := by
        rw [← Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => h1 i m]
        exact h
      simp only [← Complex.ofReal_sum] at h3
      rw [← Complex.ofReal_mul, Complex.ofReal_eq_zero] at h3
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd (inv_eq_zero.mp h4) hr0.ne'
      · exact h4
    have h5 : ∀ i m, z (b i (ζ m)) = 0 := fun i m => by
      have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun m _ => sq_nonneg ‖z (b i (ζ m))‖).mp h2 i (Finset.mem_univ i)
      have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ =>
        sq_nonneg ‖z (b i (ζ m))‖).mp h6 m (Finset.mem_univ m)
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h7)
    -- every compression `e * star (b k) * z * b i * e` vanishes
    have h8 : ∀ k i, e * (star (b k) * z * b i) * e = 0 := by
      intro k i
      obtain ⟨a, ha, hae⟩ := exists_mem_mul_mul_eq hE hep heN heE
        (hspan _ (mul_mem (mul_mem (star_mem (hMP (hb.mem k))) hz) (hMP (hb.mem i))))
      have h9 : ∀ m, a (ζ m) = 0 := fun m => by
        have h10 : a (ζ m) = (a * e) (ζ m) := by rw [mul_apply_eq_comp, hζe m]
        rw [h10, ← hae]
        simp only [mul_apply_eq_comp]
        rw [hζe m, h5 i m, map_zero, map_zero]
      have h11 : τ (star a * a) = 0 := by
        rw [← hζ _ (mul_mem (star_mem ha) ha)]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [mul_apply_eq_comp, h9 m, map_zero, inner_zero_right]
      rw [hae, hτ.eq_zero_of_star_mul_self (hE.le ha) h11, zero_mul]
    calc z = (∑ k, b k * e * star (b k)) * z * ∑ i, b i * e * star (b i) := by
          rw [hsum, one_mul, mul_one]
      _ = ∑ k, ∑ i, b k * (e * (star (b k) * z * b i) * e) * star (b i) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [mul_assoc]
      _ = 0 := by
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
          rw [h8 k i, mul_zero, zero_mul]

/-- **The trace of the basic construction on `H`, with its values.** In the situation of
`Subfactor.OnSpace.isTrace`, the algebra `P` has a trace `σ` that restricts to `τ` on `M`, takes
the value `r⁻¹ * τ (y * x)` at `x * e * y`, and has the Markov property
`σ (x * e) = r⁻¹ * σ x` for `x` in `M`. -/
theorem exists_isTrace (hτ : M.IsTrace τ) (hE : IsExpectation N M E)
    (hEτ : ∀ x ∈ M, τ (E x) = τ x) (hb : IsQuasiBasis M E b)
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr0 : 0 < r)
    (hep : IsStarProjection e) (heN : ∀ a ∈ N, e * a = a * e)
    (heE : ∀ x ∈ M, e * x * e = E x * e) (hsum : ∑ i, b i * e * star (b i) = 1)
    (hMP : M ≤ P)
    (hspan : ∀ z ∈ P, z ∈ Submodule.span ℂ {z : H →L[ℂ] H | ∃ x ∈ M, ∃ y ∈ M, z = x * e * y})
    (hζe : ∀ m, e (ζ m) = ζ m) (hζ : ∀ a ∈ N, ∑ m, ⟪ζ m, a (ζ m)⟫_ℂ = τ a) :
    ∃ σ : (H →L[ℂ] H) → ℂ, P.IsTrace σ ∧ (∀ x ∈ M, σ x = τ x) ∧
      (∀ x ∈ M, ∀ y ∈ M, σ (x * e * y) = ((r⁻¹ : ℝ) : ℂ) * τ (y * x)) ∧
      ∀ x ∈ M, σ (x * e) = ((r⁻¹ : ℝ) : ℂ) * σ x := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hM : ∀ x ∈ M, ((r⁻¹ : ℝ) : ℂ) * frameFunctional b ζ x = τ x := fun x hx => by
    rw [frameFunctional_of_mem hτ hE hEτ hb hr hep heN heE hsum hζe hζ hx, ← mul_assoc,
      Complex.ofReal_inv, inv_mul_cancel₀ hrc, one_mul]
  refine ⟨_, isTrace hτ hE hEτ hb hr hr0 hep heN heE hsum hMP hspan hζe hζ, hM,
    fun x hx y hy => ?_, fun x hx => ?_⟩
  · show ((r⁻¹ : ℝ) : ℂ) * frameFunctional b ζ (x * e * y) = _
    rw [frameFunctional_mul_mul hτ hE hEτ hb hep heN heE hζe hζ hx hy]
  · show ((r⁻¹ : ℝ) : ℂ) * frameFunctional b ζ (x * e) =
      ((r⁻¹ : ℝ) : ℂ) * (((r⁻¹ : ℝ) : ℂ) * frameFunctional b ζ x)
    have h := frameFunctional_mul_mul hτ hE hEτ hb hep heN heE hζe hζ hx (one_mem M)
    rw [mul_one, one_mul] at h
    rw [h, hM x hx]

end OnSpace

end Subfactor
