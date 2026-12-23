/-
The twisted derivations of the quantum plane and their common kernel.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Plane
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.RMatrix
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The twisted derivations of the quantum plane

The operators `δ_i` send the monomial of exponents `m` to a multiple of `[m_i]` times that of
`m - e_i`, and `δ₁ z₂ = q z₂ R₂₁ δ₁ + Ω`.  At a root of unity of order `ℓ` the only elements of
degree `ℓ` killed by all of them are the combinations of the `ℓ`-th powers of the generators.

* `QuantumGroup.QuiverFrobenius.planeDer`: the derivations, with `planeDer_gen_mul`.
* `QuantumGroup.QuiverFrobenius.exists_eq_sum_pow_tmul`, `eq_zero_of_sum_pow_tmul`: the kernel.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Finset TensorProduct

namespace QuantumGroup.QuiverFrobenius

section Ring

variable {k : Type*} [CommRing k] (q : kˣ) {N : ℕ}

/-- `[p] = 1 + q ^ 2 + ⋯ + q ^ (2 (p - 1))`. -/
def qSqInt (p : ℕ) : k := ∑ u ∈ range p, ((q : k) ^ 2) ^ u

/-- The coefficient of `δ_i` at the monomial of exponents `m`. -/
def derCoeff (m : Fin N → ℕ) (i : Fin N) : k := (q : k) ^ degAbove m i * qSqInt q (m i)

/-- The twisted derivation `δ_i` in coordinates. -/
def derOp (i : Fin N) : Module.End k ((Fin N → ℕ) →₀ k) :=
  Finsupp.linearCombination k fun m => Finsupp.single (m - Pi.single i 1) (derCoeff q m i)

/-- The lowering operator on the coordinate vector of one monomial. -/
theorem derOp_single (i : Fin N) (m : Fin N → ℕ) (r : k) :
    derOp q i (Finsupp.single m r) =
      Finsupp.single (m - Pi.single i 1) (r * derCoeff q m i) := by
  simp [derOp]

/-- The twisted derivation `δ_i` of the quantum plane. -/
def planeDer (i : Fin N) : Module.End k (PlaneAlgebra q N) :=
  (planeEquiv q).symm.toLinearMap ∘ₗ derOp q i ∘ₗ (planeEquiv q).toLinearMap

/-- Coordinates turn the derivation into the lowering operator. -/
theorem planeCoord_planeDer (i : Fin N) (f : PlaneAlgebra q N) :
    planeCoord q (planeDer q i f) = derOp q i (planeCoord q f) := by
  simp [planeDer, ← planeEquiv_apply]

/-- The derivation kills one. -/
theorem planeDer_one (i : Fin N) : planeDer q i 1 = 0 := by
  apply (planeEquiv q).injective
  simp [planeCoord_planeDer, planeCoord_one, derOp_single, derCoeff, qSqInt]

/-- The telescoping sum behind `δ_i` after `z_i`. -/
theorem sum_mul_pow_above (m : Fin N → ℕ) (x : k) (s : Finset (Fin N)) :
    ∑ n ∈ s, (x ^ m n - 1) * x ^ (∑ p ∈ s.filter (n < ·), m p) = x ^ (∑ n ∈ s, m n) - 1 := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s has ih =>
    have ha : a ∉ s := fun h => (has a h).false
    have h1 : (insert a s).filter (a < ·) = s := by
      rw [Finset.filter_insert, if_neg (lt_irrefl a), Finset.filter_true_of_mem has]
    have h2 : ∀ n ∈ s, (x ^ m n - 1) * x ^ (∑ p ∈ (insert a s).filter (n < ·), m p) =
        (x ^ m n - 1) * x ^ (∑ p ∈ s.filter (n < ·), m p) := fun n hn => by
      rw [Finset.filter_insert, if_neg (has n hn).not_gt]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, pow_add, Finset.sum_congr rfl h2, ih]
    ring

/-- The recursion of the integers in the square of `q`. -/
theorem qSqInt_succ (p : ℕ) : qSqInt q (p + 1) = 1 + (q : k) ^ 2 * qSqInt q p := by
  simp only [qSqInt, sum_range_succ', pow_zero, mul_sum, ← pow_succ', add_comm]

/-- The geometric sum formula for the integers in the square of `q`. -/
theorem sub_one_mul_qSqInt (p : ℕ) : ((q : k) ^ 2 - 1) * qSqInt q p = ((q : k) ^ 2) ^ p - 1 :=
  mul_geom_sum _ _

/-- The coefficient of lowering an absent exponent is zero. -/
theorem derCoeff_eq_zero {m : Fin N → ℕ} {i : Fin N} (h : m i = 0) : derCoeff q m i = 0 := by
  simp [derCoeff, qSqInt, h]

/-- The twisted Leibniz rule between lowering and multiplication by a generator. -/
theorem derOp_planeOp (i l : Fin N) (x : (Fin N → ℕ) →₀ k) :
    derOp q i (planeOp q l x) =
      (if i = l then x else 0) + (q : k) • (glRDiag q l i • planeOp q l (derOp q i x) +
        if i = l then ∑ n, glROff q n i • planeOp q n (derOp q n x) else 0) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
    split_ifs <;> simp only [smul_zero, add_zero, smul_add] <;> abel
  | single m r =>
    have hsub : ∀ n : Fin N, m n ≠ 0 → m - Pi.single n 1 + Pi.single n 1 = m := fun n hn =>
      funext fun a => by
        rcases eq_or_ne a n with rfl | h <;> simp [*]
        omega
    have key : ∀ n : Fin N, planeOp q n (derOp q n (Finsupp.single m r)) =
        Finsupp.single m (r * (q : k) ^ (2 * degAbove m n) * qSqInt q (m n)) := fun n => by
      rw [derOp_single, planeOp_single]
      rcases eq_or_ne (m n) 0 with h | h
      · simp [derCoeff_eq_zero q h, h, qSqInt]
      · have hd : degAbove (m - Pi.single n 1) n = degAbove m n :=
          Finset.sum_congr rfl fun a ha => by simp [(mem_Ioi.1 ha).ne']
        rw [hsub n h, hd, derCoeff, two_mul, pow_add]
        ring_nf
    rcases eq_or_ne i l with rfl | hne
    · have hoff : ∀ n, glROff q n i • Finsupp.single m
          (r * (q : k) ^ (2 * degAbove m n) * qSqInt q (m n)) =
          if i < n then Finsupp.single m
            (((q : k) - ↑q⁻¹) * (r * (q : k) ^ (2 * degAbove m n) * qSqInt q (m n))) else 0 :=
        fun n => by
          unfold glROff
          split_ifs <;> simp [Finsupp.smul_single]
      have hm : m + Pi.single i 1 - Pi.single i 1 = m := funext fun a => by simp
      have hd : degAbove (m + Pi.single i 1) i = degAbove m i := by simp [degAbove_add_single]
      simp only [key, hoff, if_pos]
      simp only [planeOp_single, derOp_single, derCoeff, hd, hm, glRDiag, if_pos]
      rw [← Finset.sum_filter, ← Finsupp.single_finsetSum]
      simp only [Finsupp.smul_single, ← Finsupp.single_add, smul_eq_mul]
      congr 1
      have hfilt : univ.filter (i < ·) = Ioi i := by ext; simp
      have hcq : (q : k) * ((q : k) - ↑q⁻¹) = (q : k) ^ 2 - 1 := by
        rw [mul_sub, Units.mul_inv]; ring
      have hsum := sum_mul_pow_above m ((q : k) ^ 2) (Ioi i)
      have hIoi : ∀ n ∈ Ioi i, (Ioi i).filter (n < ·) = Ioi n := fun n hn => by
        ext a
        simpa using fun h => (mem_Ioi.1 hn).trans h
      rw [Finset.sum_congr rfl fun n hn => by rw [hIoi n hn]] at hsum
      have hc : (q : k) * ∑ n ∈ univ.filter (i < ·),
          ((q : k) - ↑q⁻¹) * (r * (q : k) ^ (2 * degAbove m n) * qSqInt q (m n)) =
          r * (((q : k) ^ 2) ^ degAbove m i - 1) := by
        rw [hfilt, show degAbove m i = ∑ n ∈ Ioi i, m n from rfl, ← hsum, mul_sum, mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← sub_one_mul_qSqInt, ← hcq, ← pow_mul]
        simp only [degAbove]
        ring
      rw [Pi.add_apply, Pi.single_eq_same, qSqInt_succ, mul_add (q : k) _ (∑ _ ∈ _, _), hc,
        ← pow_mul, two_mul, pow_add]
      ring
    · rw [if_neg hne, if_neg hne, zero_add, add_zero, derOp_single, planeOp_single, planeOp_single,
        derOp_single, glRDiag, if_neg hne.symm, one_smul, Finsupp.smul_single]
      rcases eq_or_ne (m i) 0 with h | h
      · simp [derCoeff, qSqInt, h, hne]
      · have he : m + Pi.single l 1 - Pi.single i 1 = m - Pi.single i 1 + Pi.single l 1 :=
          funext fun a => by
            rcases eq_or_ne a i with rfl | ha
            · simp [hne]
            · rcases eq_or_ne a l with rfl | hb <;> simp [*]
        have h1 : degAbove (m - Pi.single i 1) l + (if l < i then 1 else 0) = degAbove m l := by
          rw [← degAbove_add_single, hsub i h]
        rw [he]
        congr 1
        simp only [derCoeff, degAbove_add_single, Pi.add_apply, Pi.single_eq_of_ne hne, add_zero,
          ← h1, smul_eq_mul, pow_add]
        rcases hne.lt_or_gt with h' | h' <;> simp [h', h'.not_gt] <;> ring

/-- **The cross relation** `δ₁ z₂ = q z₂ R₂₁ δ₁ + Ω`. -/
theorem planeDer_gen_mul (i l : Fin N) (f : PlaneAlgebra q N) :
    planeDer q i (planeGen q N 0 l * f) =
      (if i = l then f else 0) +
        (q : k) • ∑ n, ∑ m, glRMatrix q N (n, i) (l, m) • (planeGen q N 0 n * planeDer q m f) := by
  have hsum : ∀ g : Fin N → Fin N → PlaneAlgebra q N,
      ∑ n, ∑ m, glRMatrix q N (n, i) (l, m) • g n m =
        glRDiag q l i • g l i + if i = l then ∑ n, glROff q n i • g n n else 0 := fun g => by
    have h : ∀ n, ∑ m, glRMatrix q N (n, i) (l, m) • g n m =
        (if n = l then glRDiag q n i • g n i else 0) +
          if i = l then glROff q n i • g n n else 0 := fun n => by
      have e := sum_glRMatrix_mul q (n, i) fun y => if y.1 = l then g n y.2 else 0
      simpa [Fintype.sum_prod_type, smul_ite, eq_comm] using e
    simp [h, Finset.sum_add_distrib]
  rw [hsum]
  apply (planeEquiv q).injective
  simp only [planeEquiv_apply, planeCoord_planeDer, planeCoord_gen_mul, map_add, map_smul,
    apply_ite (planeCoord q), map_sum, map_zero]
  exact derOp_planeOp q i l _

end Ring

section Kernel

variable {k : Type*} [Field k] {q : kˣ} {N ℓ : ℕ} {R : Type*} [AddCommGroup R] [Module k R]

variable (q) in
/-- Coordinates of `plane ⊗ R`. -/
def planeTensorEquiv (N : ℕ) (R : Type*) [AddCommGroup R] [Module k R] :
    PlaneAlgebra q N ⊗[k] R ≃ₗ[k] (Fin N → ℕ) →₀ R :=
  (TensorProduct.congr (planeEquiv q) (LinearEquiv.refl k R)).trans
    (TensorProduct.finsuppScalarLeft k R (Fin N → ℕ))

/-- The coordinates with values in `R` of an elementary tensor. -/
theorem planeTensorEquiv_tmul (f : PlaneAlgebra q N) (r : R) (m : Fin N → ℕ) :
    planeTensorEquiv q N R (f ⊗ₜ r) m = planeCoord q f m • r := by
  simp [planeTensorEquiv]

/-- The coordinates of a power of a generator tensored with an element. -/
theorem planeTensorEquiv_gen_pow (i : Fin N) (r : R) :
    planeTensorEquiv q N R ((planeGen q N 0 i ^ ℓ) ⊗ₜ r) = Finsupp.single (Pi.single i ℓ) r := by
  ext m
  simp [planeTensorEquiv_tmul, planeCoord_gen_pow, Finsupp.single_apply, ite_smul]

/-- The combinations `∑ z_i ^ ℓ ⊗ c_i` determine their coefficients. -/
theorem eq_zero_of_sum_pow_tmul (hℓ : ℓ ≠ 0) {c : Fin N → R}
    (h : ∑ i, (planeGen q N 0 i ^ ℓ) ⊗ₜ[k] c i = 0) (i : Fin N) : c i = 0 := by
  have e := DFunLike.congr_fun (congrArg (planeTensorEquiv q N R) h) (Pi.single i ℓ)
  simp only [map_sum, planeTensorEquiv_gen_pow, map_zero, Finsupp.finsetSum_apply,
    Finsupp.zero_apply] at e
  rwa [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), Finsupp.single_eq_same] at e
  refine Finsupp.single_eq_of_ne fun h => hj ?_
  by_contra hne
  have := congrFun h i
  simp [Pi.single_eq_of_ne (Ne.symm hne), hℓ] at this

/-- The derivation on the tensor product, read in coordinates. -/
theorem planeTensorEquiv_rTensor_planeDer (i : Fin N) (x : PlaneAlgebra q N ⊗[k] R)
    (m : Fin N → ℕ) :
    planeTensorEquiv q N R (LinearMap.rTensor R (planeDer q i) x) m =
      derCoeff q (m + Pi.single i 1) i • planeTensorEquiv q N R x (m + Pi.single i 1) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, smul_add]
  | tmul f r =>
    rw [LinearMap.rTensor_tmul, planeTensorEquiv_tmul, planeTensorEquiv_tmul,
      planeCoord_planeDer, smul_smul]
    congr 1
    induction planeCoord q f using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb, mul_add]
    | single p s =>
      rw [derOp_single]
      rcases eq_or_ne p (m + Pi.single i 1) with rfl | hp
      · rw [show m + Pi.single i 1 - Pi.single i 1 = m from funext fun a => by simp,
          Finsupp.single_eq_same, Finsupp.single_eq_same, mul_comm]
      · rw [Finsupp.single_eq_of_ne hp.symm, mul_zero]
        rcases eq_or_ne (p i) 0 with h | h
        · simp [derCoeff, qSqInt, h]
        · refine Finsupp.single_eq_of_ne fun e => hp ?_
          funext a
          rw [e]
          rcases eq_or_ne a i with rfl | ha
          · simp; omega
          · simp [ha]

/-- **The common kernel in degree `ℓ`**: it consists of the combinations of the `ℓ`-th powers. -/
theorem exists_eq_sum_pow_tmul (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    {x : PlaneAlgebra q N ⊗[k] R}
    (hdeg : x ∈ LinearMap.range (LinearMap.rTensor R (planeDeg q ℓ).subtype))
    (hker : ∀ i : Fin N, LinearMap.rTensor R (planeDer q i) x = 0) :
    ∃ c : Fin N → R, x = ∑ i, (planeGen q N 0 i ^ ℓ) ⊗ₜ[k] c i := by
  set E := planeTensorEquiv q N R
  refine ⟨fun i => E x (Pi.single i ℓ), E.injective ?_⟩
  have hω : IsPrimitiveRoot ((q : k) ^ 2) ℓ := hq.pow_of_coprime 2 hℓ.coprime_two_left
  have hdiv : ∀ m, E x m ≠ 0 → ∀ i, ℓ ∣ m i := fun m hm i => by
    rcases eq_or_ne (m i) 0 with h | h
    · simp [h]
    have hmi : m - Pi.single i 1 + Pi.single i 1 = m := funext fun a => by
      rcases eq_or_ne a i with rfl | ha <;> simp [*]
      omega
    have e := planeTensorEquiv_rTensor_planeDer i x (m - Pi.single i 1)
    rw [hker i, map_zero, Finsupp.zero_apply, hmi, eq_comm, smul_eq_zero] at e
    have h0 := e.resolve_right hm
    rw [derCoeff, mul_eq_zero] at h0
    have h1 := sub_one_mul_qSqInt q (m i)
    rw [h0.resolve_left (pow_ne_zero _ q.ne_zero), mul_zero, eq_comm, sub_eq_zero] at h1
    exact hω.dvd_of_pow_eq_one _ h1
  have hsum : ∀ m, E x m ≠ 0 → ∑ i, m i = ℓ := fun m hm => by
    obtain ⟨y, rfl⟩ := hdeg
    by_contra hne
    refine hm ?_
    clear hm hker hdiv
    induction y using TensorProduct.induction_on with
    | zero => simp [E]
    | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb, add_zero]
    | tmul f r =>
      rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, planeTensorEquiv_tmul,
        Finsupp.notMem_support_iff.1 fun hs =>
          hne ((Finsupp.mem_supported k _).1 (planeCoord_mem_supported q f.2) hs), zero_smul]
  ext m
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [E, planeTensorEquiv_gen_pow]
  by_cases hm : E x m = 0
  · rw [hm, Finset.sum_eq_zero fun i _ => ?_]
    rcases eq_or_ne m (Pi.single i ℓ) with rfl | h
    · rw [Finsupp.single_eq_same]; exact hm
    · exact Finsupp.single_eq_of_ne h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (s := univ) (f := m) (by rw [hsum m hm]; omega)
  have hle : ℓ ≤ m i := Nat.le_of_dvd (Nat.pos_of_ne_zero hi) (hdiv m hm i)
  have hs := hsum m hm
  rw [← Finset.add_sum_erase _ _ (mem_univ i)] at hs
  have hm' : m = Pi.single i ℓ := funext fun a => by
    rcases eq_or_ne a i with rfl | ha
    · simp; omega
    · have := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (mem_erase.2 ⟨ha, mem_univ a⟩) (f := m)
      simp [ha]; omega
  subst hm'
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), Finsupp.single_eq_same]
  refine Finsupp.single_eq_of_ne fun h => hj ?_
  by_contra hne
  have := congrFun h i
  simp [Pi.single_eq_of_ne (Ne.symm hne)] at this
  omega

end Kernel

end QuantumGroup.QuiverFrobenius
