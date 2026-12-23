/-
Normal vectors of sets of representations that satisfy the surface relation are null vectors.
-/
import Canon.Lemmas.SU2Rep.StandardGenerators
import Canon.Lemmas.SU2Rep.SymplecticVolume
import Canon.Lemmas.Walker.Perturbation.Velocity

/-!
# Normal vectors are null vectors

Let `a`, `b` be elements of a group `F` and let `Q` be a set of representations of `F` in `SU(2)`
that send the product of the commutators `⁅a i, b i⁆` to `1`.  At an abelian representation the cup
form of every normal vector of `Q` with itself is zero: it is the second derivative of an entry of
the value of the product of the commutators along a curve in `Q`.

## Main results

* `ComparisonTheorems.Walker.hermitianForm_self_eq_zero`
-/

open Matrix SU2Rep Filter Topology
open scoped ComplexConjugate

namespace ComparisonTheorems.Walker

variable {F : Type*} [Group F] {g : ℕ} {χ : F →* Circle}
  {ρ : ℝ → F →* specialUnitaryGroup (Fin 2) ℂ} {X : F → Matrix (Fin 2) (Fin 2) ℂ}

/-- A character is trivial on products of commutators. -/
theorem character_commutatorProd (χ : F →* Circle) (a b : Fin g → F) (k : ℕ) :
    χ (commutatorProd a b k) = 1 := by
  rw [map_commutatorProd]
  exact commutatorProd_eq_one_of_commute _ _ (fun i => mul_comm _ _) _

/-- A function that vanishes at `0`, divided by the variable. -/
theorem tendsto_div_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' 0) (h0 : f 0 = 0) :
    Tendsto (fun t : ℝ => f t / t) (𝓝[≠] 0) (𝓝 f') := by
  refine (hasDerivAt_iff_tendsto_slope.1 hf).congr fun t => ?_
  rw [slope_def_module, h0, sub_zero, sub_zero, Complex.real_smul, div_eq_inv_mul]
  push_cast
  rfl

/-- The matrix of a value of an abelian representation. -/
theorem coe_abelianRep (χ : F →* Circle) (γ : F) :
    (abelianRep χ γ).1 = diagonal ![(χ γ : ℂ), conj (χ γ : ℂ)] := by
  rw [← Circle.coe_inv_eq_conj]
  exact Gauge.coe_torusSU2 (χ γ)

/-- The upper right entries of a curve with a velocity, divided by the time. -/
theorem HasVelocity.tendsto_upper (h : HasVelocity ρ X) (h0 : ρ 0 = abelianRep χ) (γ : F) :
    Tendsto (fun t : ℝ => (ρ t γ).1 0 1 / t) (𝓝[≠] 0) (𝓝 (conj (χ γ : ℂ) * X γ 0 1)) := by
  have h1 := h.hasDerivAt γ 0 1
  rw [h0, coe_abelianRep, mul_diagonal] at h1
  refine tendsto_div_of_hasDerivAt (by simpa [mul_comm] using h1) ?_
  rw [h0, coe_abelianRep]
  simp

/-- The lower left entries of a curve with a velocity, divided by the time. -/
theorem HasVelocity.tendsto_lower (h : HasVelocity ρ X) (h0 : ρ 0 = abelianRep χ) (γ : F) :
    Tendsto (fun t : ℝ => (ρ t γ).1 1 0 / t) (𝓝[≠] 0) (𝓝 (-((χ γ : ℂ) * conj (X γ 0 1)))) := by
  have h1 := h.hasDerivAt γ 1 0
  have h2 : conj (X γ 0 1) = -X γ 1 0 := congrFun (congrFun (h.star_eq_neg γ) 1) 0
  rw [h0, coe_abelianRep, mul_diagonal] at h1
  refine tendsto_div_of_hasDerivAt (by simpa [mul_comm, h2] using h1) ?_
  rw [h0, coe_abelianRep]
  simp

/-- The upper left entries of a curve with a velocity. -/
theorem HasVelocity.tendsto_diag (h : HasVelocity ρ X) (h0 : ρ 0 = abelianRep χ) (γ : F) :
    Tendsto (fun t : ℝ => (ρ t γ).1 0 0) (𝓝[≠] 0) (𝓝 (χ γ)) := by
  have h1 : Tendsto (fun t : ℝ => (ρ t γ).1 0 0) (𝓝[≠] 0) (𝓝 ((ρ 0 γ).1 0 0)) :=
    (h.hasDerivAt γ 0 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [h0, coe_abelianRep] at h1
  simpa using h1

/-- The second derivative of the upper left entry when a commutator is added to an element in the
kernel of the character. -/
theorem HasVelocity.tendsto_commutator (h : HasVelocity ρ X) (h0 : ρ 0 = abelianRep χ) {c : F}
    (hc : χ c = 1) (x y : F) :
    Tendsto (fun t : ℝ => ((ρ t c).1 0 0 - (ρ t (c * (x * y * x⁻¹ * y⁻¹))).1 0 0) / (t : ℂ) ^ 2)
      (𝓝[≠] 0) (𝓝 (cup χ (fun γ => X γ 0 1) (fun γ => X γ 0 1) c x -
        cup χ (fun γ => X γ 0 1) (fun γ => X γ 0 1) (c * x * y * x⁻¹) x +
        cup χ (fun γ => X γ 0 1) (fun γ => X γ 0 1) (c * x) y -
        cup χ (fun γ => X γ 0 1) (fun γ => X γ 0 1) (c * (x * y * x⁻¹ * y⁻¹)) y)) := by
  have hm : ∀ t (γ δ : F), (ρ t (γ * δ)).1 0 0 =
      (ρ t γ).1 0 0 * (ρ t δ).1 0 0 + (ρ t γ).1 0 1 * (ρ t δ).1 1 0 := fun t γ δ =>
    (congrArg (fun u => u.1 0 0) (_root_.map_mul (ρ t) γ δ)).trans
      ((Matrix.mul_apply ..).trans (Fin.sum_univ_two _))
  have e1 : c * (x * y * x⁻¹ * y⁻¹) * y = c * x * y * x⁻¹ := by group
  have e2 : c * x * y * x⁻¹ * x = c * x * y := by group
  have key : ∀ t, ((ρ t c).1 0 0 - (ρ t (c * (x * y * x⁻¹ * y⁻¹))).1 0 0) *
      ((ρ t x).1 0 0 * (ρ t y).1 0 0) =
      (ρ t (c * (x * y * x⁻¹ * y⁻¹))).1 0 1 * (ρ t y).1 1 0 * (ρ t x).1 0 0 +
        (ρ t (c * x * y * x⁻¹)).1 0 1 * (ρ t x).1 1 0 -
        (ρ t c).1 0 1 * (ρ t x).1 1 0 * (ρ t y).1 0 0 - (ρ t (c * x)).1 0 1 * (ρ t y).1 1 0 :=
    fun t => by
      have h1 := hm t (c * (x * y * x⁻¹ * y⁻¹)) y
      have h2 := hm t (c * x * y * x⁻¹) x
      have h3 := hm t (c * x) y
      have h4 := hm t c x
      rw [e1] at h1
      rw [e2, h1, h3, h4] at h2
      linear_combination h2
  have hx : (χ x : ℂ) * conj (χ x : ℂ) = 1 := by rw [Complex.mul_conj]; simp
  have hy : (χ y : ℂ) * conj (χ y : ℂ) = 1 := by rw [Complex.mul_conj]; simp
  have hn : (χ x : ℂ) * χ y ≠ 0 := mul_ne_zero (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)
  have hd := (h.tendsto_diag h0 x).mul (h.tendsto_diag h0 y)
  have hl := ((((h.tendsto_upper h0 (c * (x * y * x⁻¹ * y⁻¹))).mul (h.tendsto_lower h0 y)).mul
    (h.tendsto_diag h0 x)).add ((h.tendsto_upper h0 (c * x * y * x⁻¹)).mul
      (h.tendsto_lower h0 x))).sub (((h.tendsto_upper h0 c).mul (h.tendsto_lower h0 x)).mul
        (h.tendsto_diag h0 y)) |>.sub ((h.tendsto_upper h0 (c * x)).mul (h.tendsto_lower h0 y))
  have hq := hl.div hd hn
  refine (hq.congr' ?_).trans (le_of_eq (congrArg 𝓝 ?_))
  · filter_upwards [self_mem_nhdsWithin, hd.eventually_ne hn] with t ht htn
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    refine (div_eq_iff htn).2 ?_
    rw [div_mul_eq_mul_div, key t]
    field_simp
  · have f1 : χ (c * (x * y * x⁻¹ * y⁻¹)) = 1 := by simp [hc]
    have f2 : χ (c * x * y * x⁻¹) = χ y := by simp [hc]
    have f3 : χ (c * x) = χ x := by simp [hc]
    simp only [cup, f1, f2, f3, hc, Circle.coe_one, map_one, one_pow, one_mul,
      _root_.map_mul, map_pow]
    rw [div_eq_iff hn]
    linear_combination X (c * x * y * x⁻¹) 0 1 * conj (X x 0 1) * χ x * conj (χ y : ℂ) * hy -
      X (c * x) 0 1 * conj (X y 0 1) * χ y * conj (χ x : ℂ) * hx

/-- **Normal vectors are null vectors** of the cup form, for sets of representations that satisfy
the surface relation. -/
theorem cupForm_self_eq_zero {a b : Fin g → F} {Q : Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    (hQ : ∀ ρ ∈ Q, ρ (commutatorProd a b g) = 1) {z : F → ℂ} (hz : z ∈ normalVectors Q χ) :
    cupForm a b χ z z = 0 := by
  obtain ⟨ρ, X, hρ, h0, hX, hz⟩ := hz
  obtain rfl : z = fun γ => X γ 0 1 := funext hz
  have h1 := tendsto_finsetSum Finset.univ fun (i : Fin g) _ =>
    HasVelocity.tendsto_commutator hX h0 (character_commutatorProd χ a b i) (a i) (b i)
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun t => ?_)
  have h2 : ∀ i : Fin g, commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹) =
      commutatorProd a b (i + 1) := fun i => (commutatorProd_succ a b i).symm
  simp only [h2]
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range fun k =>
    (ρ t (commutatorProd a b k)).1 0 0 - (ρ t (commutatorProd a b (k + 1))).1 0 0,
    Finset.sum_range_sub', hQ _ (hρ t)]
  simp [commutatorProd]

/-- **Normal vectors are null vectors** of the hermitian form, for sets of representations that
satisfy the surface relation. -/
theorem hermitianForm_self_eq_zero {a b : Fin g → F}
    {Q : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} (hQ : ∀ ρ ∈ Q, ρ (commutatorProd a b g) = 1)
    {z : F → ℂ} (hz : z ∈ normalVectors Q χ) : hermitianForm a b χ z z = 0 := by
  rw [hermitianForm, cupForm_self_eq_zero hQ hz]
  simp

end ComparisonTheorems.Walker
