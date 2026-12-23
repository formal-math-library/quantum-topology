/-
Bounded centres on retracts.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Algebras
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Comap

/-!
# Bounded centres on retracts

When every retract is generated over the ring that acts by classes of degree at most `E`, a
family that refines the retracts and has symmetric centres has its centres between `-E` and `E`.

## Main results

* `QuantumGroup.PositivityRoute.abs_centre_le_of_generators`
-/

open Finset Module HodgeRiemann

namespace QuantumGroup.PositivityRoute

/-- Symmetric centres lie between `-r` and `r` when nothing of degree below `-2 r` lies between
copies of one fibre. -/
theorem IsCentredFamily.abs_centre_le_of_fibres {K R ι W : Type*} [Field K] [Ring R] [Algebra K R]
    {𝒜 : ℤ → Submodule K R} [SetLike.GradedMonoid 𝒜] [Fintype ι] [DecidableEq W] {e : ι → R}
    {z : ι → ℤ} {pk : ι → W} (h : IsCentredFamily 𝒜 e z) (hc : CompleteOrthogonalIdempotents e)
    (hne : ∀ k, e k ≠ 0) (hsymm : HasSymmetricCentres 𝒜 e z pk) {r : ℤ}
    (hvan : ∀ w δ, δ < -(2 * r) → ∀ y ∈ 𝒜 δ,
      (∑ a with pk a = w, e a) * y * (∑ a with pk a = w, e a) = 0) (k : ι) : |z k| ≤ r := by
  classical
  refine h.abs_centre_le hsymm hne (fun k l δ hkl hδ x hx => ?_) k
  have hFl : (∑ a with pk a = pk k, e a) * e k = e k := by
    rw [sum_mul]
    exact (sum_eq_single k (fun b _ hb => hc.ortho hb) fun hk => absurd
      (by simp) hk).trans (hc.idem k).eq
  have hFr : e l * (∑ a with pk a = pk k, e a) = e l := by
    rw [mul_sum]
    exact (sum_eq_single l (fun b _ hb => hc.ortho (Ne.symm hb)) fun hk => absurd
      (by simp [hkl]) hk).trans (hc.idem l).eq
  have h0 := hvan (pk k) δ hδ _ (mem_sandwich (h.mem_zero k) (h.mem_zero l) hx)
  rwa [← mul_assoc, ← mul_assoc, hFl, mul_assoc _ (e l), hFr] at h0

variable {W : Type} [Fintype W] [DecidableEq W] {A : W → Type} [∀ w, CommRing (A w)]
  [∀ w, Algebra ℝ (A w)] (L : ∀ w, LefschetzAlgebra (A w)) {Λ : Type*} [CommRing Λ] [Algebra ℝ Λ]
  {ψ : ∀ w, Λ →ₐ[ℝ] A w} {p : ∀ w, End ℝ (A w)}

variable {κ : Type} [Fintype κ] {γ : ∀ w, κ → A w} {e : κ → ℕ} {E : ℕ}

omit [Fintype W] in
/-- A map commuting with the action that lowers the weights by more than twice the degrees of
the generators vanishes between copies of one retract. -/
theorem retractFactor_mul_mul_eq_zero (hp : ∀ w x, p w (p w x) = p w x)
    (hpψ : ∀ w q x, p w (ψ w q * x) = ψ w q * p w x) (hE : ∀ j, e j ≤ E)
    (hγ : ∀ w j, γ w j ∈ (L w).gr (e j)) (hγp : ∀ w j, p w (γ w j) = γ w j)
    (hgen : ∀ w x, ∃ t : κ → Λ, p w x = ∑ j, ψ w (t j) * γ w j) {δ : ℤ} (hδ : δ < -(2 * (E : ℤ)))
    {y : commutant (retractMul ψ p)}
    (hy : y ∈ commutantDegree (retractMul ψ p) (retractWeights L p) δ) (w : W) :
    retractFactor p w * (y : End ℝ (Retract p)) * retractFactor p w = 0 := by
  classical
  let γ' : κ → Retract p := fun j => Pi.single w ⟨γ w j, ⟨γ w j, hγp w j⟩⟩
  have hzero : ∀ j, ((y : End ℝ (Retract p)) (γ' j)) w = 0 := fun j => by
    have hγw : γ' j ∈ retractWeights L p (2 * (e j : ℤ) - (L w).dim) :=
      (mem_retractWeights_iff L p).2 fun v => by
        by_cases hv : v = w
        · subst hv
          exact Or.inr ⟨e j, rfl, by simpa [γ'] using hγ v j⟩
        · exact Or.inl (by simp [γ', Pi.single_eq_of_ne hv])
    refine Subtype.ext ?_
    rcases (mem_retractWeights_iff L p).1 (hy.2 _ _ hγw) w with h0 | ⟨n, hn, -⟩
    · exact h0
    · have := hE j
      omega
  have hval : ∀ (t : Λ) j, ((y : End ℝ (Retract p)) (retractMul ψ p t (γ' j))) w = 0 :=
    fun t j => by
    rw [commutant_apply]
    refine Subtype.ext ?_
    rw [coe_retractMul ψ p hp hpψ, hzero, ZeroMemClass.coe_zero, mul_zero]
  refine LinearMap.ext fun q => ?_
  obtain ⟨t, ht⟩ := hgen w ((q w : LinearMap.range (p w)) : A w)
  have hq : retractFactor p w q = ∑ j, retractMul ψ p (t j) (γ' j) := by
    funext v
    refine Subtype.ext ?_
    simp only [Finset.sum_apply, AddSubmonoidClass.coe_finsetSum, coe_retractMul ψ p hp hpψ]
    by_cases hv : v = w
    · subst hv
      simp only [γ', retractFactor, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.coe_single, Pi.single_eq_same]
      rw [← ht]
      obtain ⟨b, hb⟩ := (q v).2
      rw [← hb, hp]
    · simp [γ', retractFactor, Pi.single_eq_of_ne hv]
  rw [Module.End.mul_apply, Module.End.mul_apply, hq, map_sum, LinearMap.zero_apply]
  change LinearMap.single ℝ (fun w => LinearMap.range (p w)) w
    ((∑ j, (y : End ℝ (Retract p)) (retractMul ψ p (t j) (γ' j))) w) = 0
  rw [Finset.sum_apply, Finset.sum_eq_zero fun j _ => hval (t j) j, map_zero]

omit [Fintype W] in
/-- Generators of degree at most `E` bound the centres by `E`. -/
theorem abs_centre_le_of_generators (hp : ∀ w x, p w (p w x) = p w x)
    (hpψ : ∀ w q x, p w (ψ w q * x) = ψ w q * p w x) (hE : ∀ j, e j ≤ E)
    (hγ : ∀ w j, γ w j ∈ (L w).gr (e j)) (hγp : ∀ w j, p w (γ w j) = γ w j)
    (hgen : ∀ w x, ∃ t : κ → Λ, p w x = ∑ j, ψ w (t j) * γ w j)
    {ι : Type} [Fintype ι] {pk : ι → W} {z : ι → ℤ} {g : ι → commutant (retractMul ψ p)}
    (hg : IsCentredFamily (commutantDegree (retractMul ψ p) (retractWeights L p)) g z)
    (hc : CompleteOrthogonalIdempotents g) (hne : ∀ k, g k ≠ 0)
    (hfib : ∀ w, ((∑ k with pk k = w, g k : commutant (retractMul ψ p)) : End ℝ (Retract p)) =
      retractFactor p w)
    (hsymm : HasSymmetricCentres (commutantDegree (retractMul ψ p) (retractWeights L p)) g z pk)
    (k : ι) : |z k| ≤ E := by
  refine hg.abs_centre_le_of_fibres hc hne hsymm (fun w δ hδ y hy => Subtype.ext ?_) k
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, hfib, ZeroMemClass.coe_zero]
  exact retractFactor_mul_mul_eq_zero L hp hpψ hE hγ hγp hgen hδ hy w

end QuantumGroup.PositivityRoute
