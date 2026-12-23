/-
The Goldman pairing of SU(2) in orthonormal coordinates.
-/
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.SU2Rep.Invariant
import Canon.Lemmas.SU2Rep.StandardGenerators
import Canon.Lemmas.SU2Rep.SymplecticVolume
import Canon.Lemmas.WittenVolume.HandleCup
import Canon.Lemmas.WittenVolume.SliceChart
import Canon.Lemmas.WittenVolume.SU2Haar

/-!
# The Goldman pairing in orthonormal coordinates

In coordinates that are orthonormal for `-tr (X Y)` the adjoint matrices of `SU(2)` are
orthogonal, and the Goldman pairing of two crossed homomorphisms at a representation of a surface
group is the cup product matrix of the adjoint matrices of the generators, evaluated on the
coordinates of their values at the generators.  At an irreducible representation the centraliser
is the centre.

## Main results

* `WittenVolume.goldmanForm_eq_cupMatrix`: the pairing.
* `WittenVolume.symplecticDensity_eq_cupMatrix`: the density.
* `WittenVolume.eq_one_or_eq_neg_one_of_commute`: irreducibility.
-/

open Matrix NormedSpace SymplecticVolume
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace WittenVolume


/-- `su(2)` is the Lie algebra of `SU(2)`. -/
theorem mem_su2_iff_mem_lieAlgebra (X : (Matrix (Fin 2) (Fin 2) ℂ)) :
    X ∈ SU2Rep.su2 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange
        (Submonoid.subtype (specialUnitaryGroup (Fin 2) ℂ))) := by
  rw [Submonoid.mrange_subtype, Gauge.lieAlgebra_specialUnitaryGroup_two]
  rfl

/-- The exponential coordinates of `SU(2)`. -/
theorem exists_expCoord_su2 :
    ∃ ec : (Fin 3 → ℝ) → (specialUnitaryGroup (Fin 2) ℂ), ∀ w,
        (Submonoid.subtype (specialUnitaryGroup (Fin 2) ℂ)) (ec w) = exp (ofCoordCLM su2Basis w) :=
        by
  have h : ∀ w, exp (ofCoordCLM su2Basis w) ∈ MonoidHom.mrange
      (Submonoid.subtype (specialUnitaryGroup (Fin 2) ℂ)) := fun w =>
    JonesRep.exp_mem_of_mem_lieSet (H := (MonoidHom.mrange
        (Submonoid.subtype (specialUnitaryGroup (Fin 2) ℂ)) : Set (Matrix (Fin 2) (Fin 2) ℂ)))
      ((mem_su2_iff_mem_lieAlgebra _).1 (su2Basis.equivFun.symm w).2)
  choose ec hec using h
  exact ⟨ec, hec⟩

/-- The coordinates are injective. -/
theorem ofCoordCLM_su2Basis_injective : Function.Injective (ofCoordCLM su2Basis) :=
  ofCoordCLM_injective su2Basis

/-- An element of `su(2)` is given by its coordinates. -/
theorem exists_ofCoordCLM_eq {X : (Matrix (Fin 2) (Fin 2) ℂ)} (hX : X ∈ SU2Rep.su2) :
    ∃ w, ofCoordCLM su2Basis w = X :=
  ⟨su2Basis.equivFun ⟨X, hX⟩, congrArg Subtype.val (su2Basis.equivFun.symm_apply_apply ⟨X, hX⟩)⟩

/-- Conjugation in coordinates. -/
theorem conj_ofCoordCLM (A : (specialUnitaryGroup (Fin 2) ℂ)) (w : Fin 3 → ℝ) :
    A.1 * ofCoordCLM su2Basis w * (A⁻¹).1 =
      ofCoordCLM su2Basis (adMatrix mem_su2_iff_mem_lieAlgebra su2Basis A *ᵥ w) := by
  rw [← conjCLM_ofCoord, conjCLM_apply]
  rfl

/-- The adjoint matrices of `SU(2)` in the orthonormal basis are orthogonal. -/
theorem adMatrix_mul_transpose (A : (specialUnitaryGroup (Fin 2) ℂ)) :
    adMatrix mem_su2_iff_mem_lieAlgebra su2Basis A *
      (adMatrix mem_su2_iff_mem_lieAlgebra su2Basis A)ᵀ = 1 := by
  refine mul_eq_one_comm.1 (Matrix.ext fun i j => ?_)
  set R := adMatrix mem_su2_iff_mem_lieAlgebra su2Basis A
  have h := re_trace_ofCoordCLM_mul (R *ᵥ Pi.single i 1) (R *ᵥ Pi.single j 1)
  rw [← conj_ofCoordCLM, ← conj_ofCoordCLM] at h
  have e : A.1 * ofCoordCLM su2Basis (Pi.single i 1) * (A⁻¹).1 *
      (A.1 * ofCoordCLM su2Basis (Pi.single j 1) * (A⁻¹).1) =
      A.1 * (ofCoordCLM su2Basis (Pi.single i 1) * ofCoordCLM su2Basis (Pi.single j 1)) *
        (A⁻¹).1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (A⁻¹).1 A.1, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
      Matrix.one_mul]
  rw [e, trace_mul_cycle, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, Matrix.one_mul,
    re_trace_ofCoordCLM_mul] at h
  simp only [mulVec_single_one, col_apply] at h
  simp only [Matrix.mul_apply, transpose_apply, ← h, Matrix.one_apply, Pi.single_apply]
  simp [eq_comm]

variable {Γ : Type*} [Group Γ] {g : ℕ}

/-- The generator of a group with chosen families `a`, `b` at a place of a tuple. -/
def generatorAt (a b : Fin g → Γ) (p : Fin g × Fin 2) : Γ :=
  ![a p.1, b p.1] p.2

/-- **The Goldman pairing in coordinates.** It is the cup product matrix of the adjoint matrices of
the generators. -/
theorem goldmanForm_eq_cupMatrix (a b : Fin g → Γ) (ρ : Γ →* (specialUnitaryGroup (Fin 2) ℂ))
    {u v : Γ → (Matrix (Fin 2) (Fin 2) ℂ)} (hu : u ∈ SU2Rep.cocycles ρ)
    (U V : (Fin g × Fin 2) × Fin 3 → ℝ)
    (hU : ∀ p, u (generatorAt a b p) = ofCoordCLM su2Basis fun c => U (p, c))
    (hV : ∀ p, v (generatorAt a b p) = ofCoordCLM su2Basis fun c => V (p, c)) :
    SU2Rep.goldmanForm a b ρ u v = U ⬝ᵥ cupMatrix
      (fun p => adMatrix mem_su2_iff_mem_lieAlgebra su2Basis (ρ (generatorAt a b p))) *ᵥ V := by
  choose cu hcu using fun x => exists_ofCoordCLM_eq (hu.1 x)
  set R : Γ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun x => adMatrix mem_su2_iff_mem_lieAlgebra su2Basis (ρ x) with hR
  have hRmul : ∀ x y, R (x * y) = R x * R y := fun x y => by
    simp only [hR, map_mul, adMatrix_mul]
  have hRO : ∀ x, R x * (R x)ᵀ = 1 := fun x => adMatrix_mul_transpose _
  have hRO' : ∀ x, (R x)ᵀ * R x = 1 := fun x => mul_eq_one_comm.1 (hRO x)
  have hRinv : ∀ x, R x⁻¹ = (R x)ᵀ := fun x => by
    simp only [hR, map_inv, adMatrix_inv _ _ adMatrix_mul_transpose]
  have hmul : ∀ x y, cu (x * y) = cu x + R x *ᵥ cu y := fun x y => by
    refine ofCoordCLM_su2Basis_injective ?_
    rw [hcu, map_add, hcu, ← conj_ofCoordCLM, hcu]
    exact hu.2 x y
  have hone : cu 1 = 0 := by
    refine ofCoordCLM_su2Basis_injective ?_
    rw [hcu, map_zero]
    exact SU2Rep.cocycle_one _ hu
  have hinv : ∀ x, cu x⁻¹ = -((R x)ᵀ *ᵥ cu x) := fun x => by
    have h := hmul x⁻¹ x
    rw [inv_mul_cancel, hone, hRinv] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hUa : ∀ i, cu (a i) = fun c => U ((i, 0), c) := fun i =>
    ofCoordCLM_su2Basis_injective ((hcu _).trans (hU (i, 0)))
  have hUb : ∀ i, cu (b i) = fun c => U ((i, 1), c) := fun i =>
    ofCoordCLM_su2Basis_injective ((hcu _).trans (hU (i, 1)))
  have hcup : ∀ x p, SU2Rep.cupForm ρ u v x (generatorAt a b p) =
      cu x ⬝ᵥ (R x *ᵥ fun c => V (p, c)) := fun x p => by
    rw [SU2Rep.cupForm, ← hcu x, hV p, conj_ofCoordCLM, re_trace_ofCoordCLM_mul]
    rfl
  set A : Fin g × Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun p => R (generatorAt a b p) with hA
  have hC : ∀ k ≤ g, R (SU2Rep.commutatorProd a b k) = prefixProd A k ∧
      cu (SU2Rep.commutatorProd a b k) = ∑ j : Fin g, if (j : ℕ) < k then
        ∑ x, (prefixProd A j * handleDeriv A j x) *ᵥ (fun c => U ((j, x), c)) else 0 := by
    intro k hk
    induction k with
    | zero =>
      have h1 : SU2Rep.commutatorProd a b 0 = 1 := by simp [SU2Rep.commutatorProd]
      refine ⟨?_, by simp [h1, hone]⟩
      rw [h1, prefixProd_zero]
      simp only [hR, map_one, adMatrix_one]
    | succ k IH =>
      obtain ⟨IH1, IH2⟩ := IH (Nat.le_of_succ_le hk)
      have hrec := SU2Rep.commutatorProd_succ a b ⟨k, hk⟩
      simp only at hrec
      set i : Fin g := ⟨k, hk⟩
      have hRh : R (a i * b i * (a i)⁻¹ * (b i)⁻¹) = handleComm A i := by
        simp only [hRmul, hRinv, handleComm, handleConj]
        rfl
      have hsplit : ∀ j : Fin g, (if (j : ℕ) < k + 1 then
          ∑ x, (prefixProd A j * handleDeriv A j x) *ᵥ (fun c => U ((j, x), c)) else 0) =
          (if (j : ℕ) < k then
          ∑ x, (prefixProd A j * handleDeriv A j x) *ᵥ (fun c => U ((j, x), c)) else 0) +
          if j = i then ∑ x, (prefixProd A j * handleDeriv A j x) *ᵥ (fun c => U ((j, x), c))
          else 0 := fun j => by
        by_cases h1 : (j : ℕ) < k
        · simp [h1, Nat.lt_succ_of_lt h1, Fin.ext_iff, h1.ne, i]
        · by_cases h2 : j = i
          · simp [h2, i]
          · have h3 : ¬ (j : ℕ) < k + 1 := fun h => h2 (Fin.ext (by simp [i]; omega))
            simp [h1, h2, h3]
      refine ⟨?_, ?_⟩
      · rw [hrec, hRmul, IH1, hRh]
        exact (prefixProd_succ i).symm
      · rw [hrec, hmul, IH2, IH1, Finset.sum_congr rfl fun j _ => hsplit j,
          Finset.sum_add_distrib, Finset.sum_ite_eq']
        congr 1
        simp only [hmul, hinv, hRmul, hRinv, hUa, hUb, Finset.mem_univ, if_true,
          Fin.sum_univ_two, handleDeriv, handleComm, handleConj, hA, generatorAt,
          Matrix.cons_val_zero, Matrix.cons_val_one, mulVec_add, mulVec_neg, mulVec_mulVec,
          Matrix.mul_sub, sub_mulVec, Matrix.mul_one, Matrix.mul_assoc, i]
        abel
  rw [dotProduct_cupMatrix_mulVec, SU2Rep.goldmanForm]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hP, hUc⟩ := hC i i.2.le
  simp only [← Fin.lt_def] at hUc
  rw [← hUc]
  have ha := hcup (SU2Rep.commutatorProd a b i) (i, 0)
  have ha' := hcup (SU2Rep.commutatorProd a b i * a i * b i * (a i)⁻¹) (i, 0)
  have hb := hcup (SU2Rep.commutatorProd a b i * a i) (i, 1)
  have hb' := hcup (SU2Rep.commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹)) (i, 1)
  simp only [generatorAt, Matrix.cons_val_zero, Matrix.cons_val_one] at ha ha' hb hb'
  rw [ha, ha', hb, hb']
  have hPO : (prefixProd A i)ᵀ * prefixProd A i = 1 := transpose_prefixProd_mul (fun p => hRO _) i
  have e₁ : ∀ W, (prefixProd A i)ᵀ * (prefixProd A i * W) = W := fun W => by
    rw [← Matrix.mul_assoc, hPO, Matrix.one_mul]
  have e₂ : ∀ x W, (R x)ᵀ * (R x * W) = W := fun x W => by
    rw [← Matrix.mul_assoc, hRO', Matrix.one_mul]
  have e₃ : ∀ x W, R x * ((R x)ᵀ * W) = W := fun x W => by
    rw [← Matrix.mul_assoc, hRO, Matrix.one_mul]
  set c₀ := cu (SU2Rep.commutatorProd a b i) with hc₀
  have hA0 : A (i, 0) = R (a i) := rfl
  have hA1 : A (i, 1) = R (b i) := rfl
  simp only [hmul, hinv, hRmul, hRinv, hUa, hUb, hP, Fin.sum_univ_two, handleDeriv, handleCup,
    handleComm, handleConj, hA0, hA1, ← hc₀, Matrix.cons_val_zero, Matrix.cons_val_one,
    mulVec_add, mulVec_neg, mulVec_mulVec, add_dotProduct, dotProduct_add, neg_dotProduct,
    dotProduct_neg, mulVec_dotProduct_mulVec, transpose_mul, transpose_transpose, Matrix.mul_sub,
    sub_mulVec, dotProduct_sub, neg_mulVec, Matrix.mul_assoc, Matrix.mul_one, add_mulVec, e₁, e₂,
    e₃, hRO, one_mulVec]
  ring

/-- The symplectic density of crossed homomorphisms with given values at the generators. -/
theorem symplecticDensity_eq_cupMatrix {n : ℕ} {a b : Fin g → Γ}
    (hab : SU2Rep.IsStandardGenerators a b) (ρ : Γ →* (specialUnitaryGroup (Fin 2) ℂ)) (τ : Fin n →
        SU2Rep.cocycles ρ)
    (H : Matrix ((Fin g × Fin 2) × Fin 3) (Fin n) ℝ)
    (hH : ∀ k p, (τ k : Γ → (Matrix (Fin 2) (Fin 2) ℂ)) (generatorAt a b p) =
      ofCoordCLM su2Basis fun c => H (p, c) k) :
    SU2Rep.symplecticDensity hab ρ τ = Real.sqrt |(Hᵀ * cupMatrix
      (fun p => adMatrix mem_su2_iff_mem_lieAlgebra su2Basis (ρ (generatorAt a b p))) * H).det| :=
          by
  rw [SU2Rep.symplecticDensity]
  congr 2
  refine congrArg Matrix.det (Matrix.ext fun k l => ?_)
  rw [of_apply, SU2Rep.goldmanPairing, goldmanForm_eq_cupMatrix a b ρ (τ k).2
    (fun q => H q k) (fun q => H q l) (hH k) (hH l), Matrix.mul_assoc]
  rfl

/-- The centraliser in `su(2)` of an irreducible representation is zero. -/
theorem eq_zero_of_commute_of_isIrreducible {ρ : Γ →* (specialUnitaryGroup (Fin 2) ℂ)} (hρ :
    SU2Rep.IsIrreducible ρ)
    {X : (Matrix (Fin 2) (Fin 2) ℂ)} (hX : X ∈ SU2Rep.su2) (h : ∀ γ, (ρ γ).1 * X = X * (ρ γ).1) : X
        = 0 := by
  obtain ⟨γ, δ, hne⟩ := (SU2Rep.forall_invariant_iff_exists_not_commute ρ).1 hρ
  have hne' : (ρ γ).1 * (ρ δ).1 ≠ (ρ δ).1 * (ρ γ).1 := fun e => hne (Subtype.ext e)
  rw [Ne, SU2Rep.commute_iff_vecPart_commute] at hne'
  have hγ : SU2Rep.vecPart (ρ γ).1 ≠ 0 := fun h0 => hne' (by simp [h0])
  have hδ : SU2Rep.vecPart (ρ δ).1 ≠ 0 := fun h0 => hne' (by simp [h0])
  obtain ⟨s, hs⟩ := SU2Rep.exists_smul_vecPart_of_commute _ hγ hX (h γ)
  obtain ⟨t, ht⟩ := SU2Rep.exists_smul_vecPart_of_commute _ hδ hX (h δ)
  by_contra hX0
  have hs0 : s ≠ 0 := fun h0 => hX0 (by rw [hs, h0, zero_smul])
  refine hne' ?_
  rw [show SU2Rep.vecPart (ρ γ).1 = (s⁻¹ * t) • SU2Rep.vecPart (ρ δ).1 by
    rw [mul_smul, ← ht, hs, smul_smul, inv_mul_cancel₀ hs0, one_smul]]
  rw [smul_mul_assoc, mul_smul_comm]

/-- The centraliser of an irreducible representation is the centre. -/
theorem eq_one_or_eq_neg_one_of_commute {ρ : Γ →* (specialUnitaryGroup (Fin 2) ℂ)} (hρ :
    SU2Rep.IsIrreducible ρ) {z : (specialUnitaryGroup (Fin 2) ℂ)}
    (h : ∀ γ, z * ρ γ = ρ γ * z) : z.1 = 1 ∨ z.1 = -1 :=
  (SU2Rep.vecPart_eq_zero_iff z).1 (eq_zero_of_commute_of_isIrreducible hρ (SU2Rep.vecPart_mem _)
    fun γ => ((SU2Rep.commute_iff_commute_vecPart z (ρ γ).1).1 (congrArg Subtype.val (h γ))).symm)

end WittenVolume

end
