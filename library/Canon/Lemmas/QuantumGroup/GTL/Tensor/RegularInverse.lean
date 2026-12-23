/-
Inverses and reflections of regular functions.
-/
import Canon.Lemmas.QuantumGroup.GTL.RegularProduct
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions

/-!
# Inverses and reflections of regular functions

The inverse of a function regular at infinity with residue `a` is regular with residue `-a`, the
reflection `u ↦ ξ (-u)` also; their regularised products are the inverse and the reflected one.
-/

noncomputable section

open Filter Topology Finset

namespace QuantumGroup.GTL

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] {ξ : ℂ → R} {a : R} {P : Finset ℂ}
  {η : ℂ}

/-- The reflection of a regular function is regular. -/
theorem IsRegular.comp_neg (h : IsRegular ξ a P) :
    IsRegular (fun u => ξ (-u)) (-a) (P.image Neg.neg) := by
  obtain ⟨φ, hφ, h0, hd, L, hL⟩ := h.atInfty
  refine ⟨fun u hu => (h.analytic (-u) fun hP => hu (mem_image.2 ⟨_, hP, neg_neg u⟩)).comp_of_eq
    (f := fun u => -u) (by fun_prop) rfl, fun t => φ (-t), ?_, by simpa using h0, ?_, L,
    fun u hu => ?_⟩
  · exact hφ.comp_of_eq (f := fun t => -t) (by fun_prop) neg_zero
  · have := HasDerivAt.scomp (0 : ℂ) (by simpa using hd : HasDerivAt φ a (-0))
      (hasDerivAt_id (0 : ℂ)).neg
    simpa [Function.comp_def] using this
  · simp [hL (-u) (by simpa using hu), inv_neg]

/-- The regularised product of a reflection. -/
theorem regProd_comp_neg (ξ : ℂ → R) (a : R) (η u : ℂ) :
    regProd η (fun z => ξ (-z)) (-a) u = regProd (-η) ξ a (-u) := by
  unfold regProd
  congr 1
  funext N
  simp only [regPartial, smul_neg, inv_neg, neg_mul, neg_smul]
  congr 1
  exact prod_congr rfl fun n _ => congrArg ξ (by ring)

variable [CompleteSpace R]

/-- The inverse of a regular function with unit values is regular. -/
theorem IsRegular.inverse (h : IsRegular ξ a P) {Q : Finset ℂ} (hPQ : P ⊆ Q)
    (hunit : ∀ u ∉ Q, IsUnit (ξ u)) : IsRegular (fun u => Ring.inverse (ξ u)) (-a) Q := by
  obtain ⟨φ, hφ, h0, hd, L, hL⟩ := h.atInfty
  refine ⟨fun u hu => ?_, fun t => Ring.inverse (φ t), ?_, by simp [h0], ?_, L,
    fun u hu => by rw [hL u hu]⟩
  · obtain ⟨x, hx⟩ := hunit u hu
    exact (analyticAt_inverse (𝕜 := ℂ) x).comp_of_eq (h.analytic u fun hP => hu (hPQ hP)) hx.symm
  · exact (analyticAt_inverse (𝕜 := ℂ) (1 : Rˣ)).comp_of_eq hφ (by simpa using h0)
  · have h1 := hasFDerivAt_ringInverse (𝕜 := ℂ) (1 : Rˣ)
    rw [Units.val_one, ← h0] at h1
    simpa [Function.comp_def] using h1.comp_hasDerivAt (0 : ℂ) hd

/-- The regularised product of the inverse is the inverse. -/
theorem IsRegular.regProd_inverse (h : IsRegular ξ a P) (hη : η = 1 ∨ η = -1) {u : ℂ}
    (hu : u ∈ regSet η P) (hunit : ∀ n : ℕ, IsUnit (ξ (u + η * (n + 1)))) :
    regProd η (fun z => Ring.inverse (ξ z)) (-a) u = Ring.inverse (regProd η ξ a u) := by
  obtain ⟨x, hx⟩ := h.isUnit_regProd hη hu hunit
  refine Tendsto.limUnder_eq ?_
  have hlim := (NormedRing.inverse_continuousAt x).tendsto.comp (hx ▸ h.tendsto_regProd hη hu)
  rw [← hx]
  refine hlim.congr fun N => ?_
  simp only [Function.comp_apply]
  have h1 : regPartial η ξ a N u * regPartial η (fun z => Ring.inverse (ξ z)) (-a) N u = 1 := by
    simp only [regPartial, smul_neg]
    rw [mul_mul_mul_comm, ← cexp_add, add_neg_cancel, NormedSpace.exp_zero, one_mul,
      ← prod_mul_distrib]
    exact prod_eq_one fun n _ => Ring.mul_inverse_cancel _ (hunit n)
  exact Ring.inverse_unit (Units.mkOfMulEqOne _ _ h1)

end QuantumGroup.GTL
