import Canon.Other.Proofs.Lemmas.KnotPolynomial.SymmetrisedPotential
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Specialisation
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination

/-!
# One sign for all points

A polynomial with rational exponents that vanishes at the exponentials of an open set of
logarithms is zero. So when the torsions of two complexes of Laurent polynomials differ at each
point by a sign and a fixed monomial, the sign is the same at all points.

## Main results

* `Canon.squaresHom_eq_zero_of_eventually`
* `Canon.BasedChainComplex.exists_sign_forall_torsion_eq`
* `Canon.BasedChainComplex.exists_sign_forall_torsion_eq_exp_mul`
-/

noncomputable section

open Complex Filter Topology

namespace Canon

variable {n : ℕ}

/-- The exponential of a fixed linear form, as a character of the logarithms. -/
def linearFormChar (v : Fin n → ℚ) : Multiplicative (Fin n → ℂ) →* ℂ where
  toFun u := exp (2 * ∑ j, (v j : ℂ) * u.toAdd j)
  map_one' := by simp
  map_mul' u u' := by
    rw [← exp_add, ← mul_add, ← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by simp [mul_add]

theorem linearFormChar_injective : Function.Injective (linearFormChar (n := n)) := by
  intro v v' h
  funext j
  by_contra hne
  have hd : ((v j - v' j : ℚ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hne
  -- a point where the difference of the forms is a half of `π i`
  have key : ∀ (v : Fin n → ℚ) (z : ℂ),
      linearFormChar v (Multiplicative.ofAdd (Pi.single j z)) = exp (2 * ((v j : ℂ) * z)) :=
    fun v z => by simp [linearFormChar, Pi.single_apply]
  set z : ℂ := Real.pi * I / (2 * ((v j - v' j : ℚ) : ℂ))
  have h1 := (key v z).symm.trans ((DFunLike.congr_fun h _).trans (key v' z))
  have h2 : exp (2 * (((v j - v' j : ℚ) : ℂ) * z)) = 1 := by
    rw [Rat.cast_sub, sub_mul, mul_sub, exp_sub, h1, div_self (exp_ne_zero _)]
  rw [show 2 * (((v j - v' j : ℚ) : ℂ) * z) = Real.pi * I by simp only [z]; field_simp,
    exp_pi_mul_I] at h2
  norm_num at h2

/-- A polynomial that vanishes near a point at the exponentials of the logarithms is zero. -/
theorem squaresHom_eq_zero_of_eventually {p : AddMonoidAlgebra ℤ (Fin n → ℚ)} {u₀ : Fin n → ℂ}
    (h : ∀ᶠ u in 𝓝 u₀, squaresHom u p = 0) : p = 0 := by
  classical
  have hall : ∀ u, squaresHom u p = 0 := fun u => by
    let φ : ℂ → ℂ := fun t => squaresHom (u₀ + t • (u - u₀)) p
    have hd : Differentiable ℂ φ := by
      simp only [φ, squaresHom_apply, Finsupp.sum]
      fun_prop
    have h0 : φ =ᶠ[𝓝 0] 0 := by
      have hc : Tendsto (fun t : ℂ => u₀ + t • (u - u₀)) (𝓝 0) (𝓝 u₀) := by
        simpa using (by fun_prop : Continuous fun t : ℂ => u₀ + t • (u - u₀)).tendsto 0
      exact hc.eventually h
    have h1 : φ 1 = (0 : ℂ) := congrFun
      ((Complex.analyticOnNhd_univ_iff_differentiable.2 hd).eq_of_eventuallyEq
        (g := fun _ => (0 : ℂ)) analyticOnNhd_const h0) 1
    simpa [φ] using h1
  have hli : LinearIndependent ℂ fun v : Fin n → ℚ =>
      (linearFormChar v : Multiplicative (Fin n → ℂ) → ℂ) :=
    (linearIndependent_monoidHom (Multiplicative (Fin n → ℂ)) ℂ).comp _ linearFormChar_injective
  have hsum : ∑ v ∈ p.coeff.support,
      (p.coeff v : ℂ) • (linearFormChar v : Multiplicative (Fin n → ℂ) → ℂ) = 0 := by
    funext u
    rw [Finset.sum_apply, Pi.zero_apply, ← hall u.toAdd, squaresHom_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun v _ => rfl
  ext v
  by_contra hv
  exact hv (Int.cast_eq_zero.1 (linearIndependent_iff'.1 hli _ _ hsum v
    (Finsupp.mem_support_iff.2 hv)))

namespace BasedChainComplex

/-- When two complexes of Laurent polynomials are acyclic at the same points, those of an open set
where a continuous function does not vanish, and their torsions differ there at each point by a
sign and one monomial, the sign is the same at all these points. -/
theorem exists_sign_forall_torsion_eq {C D : BasedChainComplex (AddMonoidAlgebra ℤ (Fin n → ℤ))}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {f : (Fin n → ℂ) → ℂ} (hf : ContinuousOn f U)
    (m : Fin n → ℤ)
    (hC : ∀ u ∈ U, (C.baseChange ((squaresHom u).comp castExponents)).IsAcyclic ↔ f u ≠ 0)
    (hD : ∀ u ∈ U, (D.baseChange ((squaresHom u).comp castExponents)).IsAcyclic ↔ f u ≠ 0)
    (htor : ∀ u ∈ U, ∀ (h : (C.baseChange ((squaresHom u).comp castExponents)).IsAcyclic)
      (h' : (D.baseChange ((squaresHom u).comp castExponents)).IsAcyclic), ∃ ε : ℤˣ,
        h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (m i : ℂ) * u i) * h'.torsion) :
    ∃ ε : ℤˣ, ∀ u ∈ U, ∀ (h : (C.baseChange ((squaresHom u).comp castExponents)).IsAcyclic)
      (h' : (D.baseChange ((squaresHom u).comp castExponents)).IsAcyclic),
        h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (m i : ℂ) * u i) * h'.torsion := by
  classical
  by_cases hne : ∃ u ∈ U, f u ≠ 0
  swap
  · exact ⟨1, fun u hu h _ => absurd ⟨u, hu, (hC u hu).1 h⟩ hne⟩
  obtain ⟨u₀, hu₀, hf₀⟩ := hne
  let g := algebraMap (AddMonoidAlgebra ℤ (Fin n → ℤ))
    (FractionRing (AddMonoidAlgebra ℤ (Fin n → ℤ)))
  have hg : Function.Injective g :=
    IsFractionRing.injective (AddMonoidAlgebra ℤ (Fin n → ℤ)) _
  obtain ⟨hKC, a, b, -, hb, -, hab⟩ :=
    C.exists_torsion_baseChange_eq_div _ g hg ((hC u₀ hu₀).2 hf₀)
  obtain ⟨hKD, a', b', -, hb', -, hab'⟩ :=
    D.exists_torsion_baseChange_eq_div _ g hg ((hD u₀ hu₀).2 hf₀)
  -- the fraction of the torsion, at every point
  have key : ∀ {E : BasedChainComplex (AddMonoidAlgebra ℤ (Fin n → ℤ))}
      {hKE : (E.baseChange g).IsAcyclic} {x y : AddMonoidAlgebra ℤ (Fin n → ℤ)},
      hKE.torsion * g y = g x → ∀ (u : Fin n → ℂ)
        (h : (E.baseChange ((squaresHom u).comp castExponents)).IsAcyclic),
        h.torsion * (squaresHom u).comp castExponents y = (squaresHom u).comp castExponents x := by
    intro E hKE x y hxy u h
    obtain ⟨_, x', y', -, hy', hx', hxy'⟩ := E.exists_torsion_baseChange_eq_div _ g hg h
    have hR : x' * y = x * y' := hg (by rw [map_mul, map_mul, ← hxy', ← hxy]; ring)
    have hR' := congrArg ((squaresHom u).comp castExponents) hR
    rw [map_mul, map_mul, ← hx'] at hR'
    exact mul_right_cancel₀ hy' (by linear_combination hR')
  set P : AddMonoidAlgebra ℤ (Fin n → ℚ) := castExponents (a * b')
  set Q : AddMonoidAlgebra ℤ (Fin n → ℚ) :=
    AddMonoidAlgebra.single (fun i => (m i : ℚ) / 2) 1 * castExponents (a' * b)
  have hQ : ∀ u, squaresHom u Q = exp (∑ i, (m i : ℂ) * u i) *
      ((squaresHom u).comp castExponents a' * (squaresHom u).comp castExponents b) := fun u => by
    simp only [Q, map_mul, squaresHom_single, RingHom.comp_apply]
    congr 2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hP : ∀ u, squaresHom u P =
      (squaresHom u).comp castExponents a * (squaresHom u).comp castExponents b' :=
    fun u => by simp [P]
  -- at every point the two sides agree up to sign
  have hPQ : ∀ u ∈ U, f u ≠ 0 → squaresHom u P = squaresHom u Q ∨
      squaresHom u P = -squaresHom u Q := fun u hu hfu => by
    obtain ⟨ε, hε⟩ := htor u hu ((hC u hu).2 hfu) ((hD u hu).2 hfu)
    rw [hP, hQ, ← key hab u ((hC u hu).2 hfu), ← key hab' u ((hD u hu).2 hfu), hε]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact .inl (by simp; ring)
    · exact .inr (by simp; ring)
  have hzero : (P - Q) * (P + Q) = 0 := by
    refine squaresHom_eq_zero_of_eventually (u₀ := u₀) ?_
    filter_upwards [hU.mem_nhds hu₀,
      (hf.continuousAt (hU.mem_nhds hu₀)).eventually_ne hf₀] with u hu hfu
    rw [map_mul, map_sub, map_add]
    rcases hPQ u hu hfu with e | e <;> rw [e] <;> ring
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, P = (ε : ℤ) • Q := by
    rcases mul_eq_zero.1 hzero with e | e
    · exact ⟨1, by simpa using sub_eq_zero.1 e⟩
    · exact ⟨-1, by simpa using eq_neg_of_add_eq_zero_left e⟩
  refine ⟨ε, fun u hu h h' => ?_⟩
  by_cases hbb : (squaresHom u).comp castExponents b * (squaresHom u).comp castExponents b' = 0
  swap
  · have e := congrArg (squaresHom u) hε
    rw [map_zsmul, hP, hQ, ← key hab u h, ← key hab' u h', zsmul_eq_mul] at e
    exact mul_right_cancel₀ hbb (by linear_combination e)
  -- where the fixed fraction is not defined, take the fraction of the point itself
  obtain ⟨_, a₁, b₁, -, hb₁, h₁, hab₁⟩ := C.exists_torsion_baseChange_eq_div _ g hg h
  obtain ⟨_, a₂, b₂, -, hb₂, h₂, hab₂⟩ := D.exists_torsion_baseChange_eq_div _ g hg h'
  have hP' : castExponents (a₁ * b₂) =
      (ε : ℤ) • (AddMonoidAlgebra.single (fun i => (m i : ℚ) / 2) 1 * castExponents (a₂ * b₁)) := by
    have hR₁ : a₁ * b = a * b₁ := hg (by rw [map_mul, map_mul, ← hab₁, ← hab]; ring)
    have hR₂ : a₂ * b' = a' * b₂ := hg (by rw [map_mul, map_mul, ← hab₂, ← hab']; ring)
    have hne : castExponents (b * b') ≠ (0 : AddMonoidAlgebra ℤ (Fin n → ℚ)) := fun h0 => by
      have := congrArg (squaresHom u₀) h0
      rw [map_zero, map_mul, map_mul] at this
      exact mul_ne_zero hb hb' this
    refine mul_right_cancel₀ hne ?_
    have e₁ := congrArg castExponents hR₁
    have e₂ := congrArg castExponents hR₂
    simp only [P, Q, zsmul_eq_mul, map_mul] at hε e₁ e₂ ⊢
    linear_combination (castExponents b₂ * castExponents b') * e₁ +
      (castExponents b₁ * castExponents b₂) * hε -
      (((ε : ℤ) : AddMonoidAlgebra ℤ (Fin n → ℚ)) *
        AddMonoidAlgebra.single (fun i => (m i : ℚ) / 2) 1 * castExponents b₁ *
          castExponents b) * e₂
  have e := congrArg (squaresHom u) hP'
  simp only [map_mul, map_intCast, squaresHom_single, zsmul_eq_mul, ← RingHom.comp_apply, ← h₁,
    ← h₂] at e
  have he : exp (2 * ∑ i, (((m i : ℚ) / 2 : ℚ) : ℂ) * u i) = exp (∑ i, (m i : ℂ) * u i) := by
    rw [Finset.mul_sum]
    exact congrArg exp (Finset.sum_congr rfl fun i _ => by push_cast; ring)
  rw [he] at e
  exact mul_right_cancel₀ (mul_ne_zero hb₁ hb₂) (by linear_combination e)

/-- When at each point of an open set the torsion of a complex of Laurent polynomials is, up to
sign, the monomial of exponent `k` times `f`, and that of another one is `f` times one sign and one
monomial, the sign of the first is the same at all these points. -/
theorem exists_sign_forall_torsion_eq_exp_mul
    {C D : BasedChainComplex (AddMonoidAlgebra ℤ (Fin n → ℤ))}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {f : (Fin n → ℂ) → ℂ} (hf : ContinuousOn f U)
    {k : Fin n → ℤ}
    (hC : ∀ u ∈ U, ((C.baseChange ((squaresHom u).comp castExponents)).IsAcyclic ↔ f u ≠ 0) ∧
      ∀ h : (C.baseChange ((squaresHom u).comp castExponents)).IsAcyclic, ∃ ε : ℤˣ,
        h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * u i) * f u)
    (hD : ∃ (ε : ℤˣ) (v : Fin n → ℤ), ∀ u ∈ U,
      ((D.baseChange ((squaresHom u).comp castExponents)).IsAcyclic ↔ f u ≠ 0) ∧
      ∀ h : (D.baseChange ((squaresHom u).comp castExponents)).IsAcyclic,
        h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u) :
    ∃ ε : ℤˣ, ∀ u ∈ U, ∀ h : (C.baseChange ((squaresHom u).comp castExponents)).IsAcyclic,
      h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * u i) * f u := by
  obtain ⟨ε₀, v, hD⟩ := hD
  have hexp : ∀ u : Fin n → ℂ, exp (∑ i, ((k - v) i : ℂ) * u i) * exp (∑ i, (v i : ℂ) * u i) =
      exp (∑ i, (k i : ℂ) * u i) := fun u => by
    rw [← exp_add, ← Finset.sum_add_distrib]
    exact congrArg exp (Finset.sum_congr rfl fun i _ => by simp; ring)
  obtain ⟨ε, hε⟩ := exists_sign_forall_torsion_eq hU hf (k - v) (fun u hu => (hC u hu).1)
    (fun u hu => (hD u hu).1) fun u hu h h' => by
      obtain ⟨δ, hδ⟩ := (hC u hu).2 h
      refine ⟨δ * ε₀, ?_⟩
      rw [hδ, (hD u hu).2 h', ← hexp u]
      rcases Int.units_eq_one_or ε₀ with e | e <;> subst e <;> simp <;> ring
  refine ⟨ε * ε₀, fun u hu h => ?_⟩
  have h' := (hD u hu).1.2 ((hC u hu).1.1 h)
  rw [hε u hu h h', (hD u hu).2 h', ← hexp u]
  simp only [Units.val_mul, Int.cast_mul]
  ring

end BasedChainComplex

end Canon
