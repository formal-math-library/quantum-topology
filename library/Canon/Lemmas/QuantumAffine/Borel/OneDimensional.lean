import Canon.Lemmas.QuantumAffine.CategoryO.BorelModes
import Canon.Lemmas.QuantumAffine.CategoryO.Degree
import Canon.QuantumGroup.QuantumAffineBorelClasses
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The one-dimensional modules of the Borel algebra

The simple module of a constant ℓ-weight is a line, and the tensor product of two of them is the
simple module of the product.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.finrank_eq_one_of_isSimpleOfLWeight_constant`.
* `QuantumGroup.QuantumAffine.CategoryO.isSimpleOfLWeight_constant_tensor`.
-/

open Module PiTensorProduct
open scoped ModuleCat TensorProduct

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)

omit [Fintype I] [DecidableEq I] in
/-- The coefficients of a constant ℓ-weight. -/
theorem coeff_constantLWeight (ω : I → ℂˣ) (i : I) (m : ℕ) :
    PowerSeries.coeff m (Borel.constantLWeight ω i) = if m = 0 then (ω i : ℂ) else 0 :=
  PowerSeries.coeff_C m _

include hC hind hq

/-- **The simple module of a constant ℓ-weight is a line.** -/
theorem finrank_eq_one_of_isSimpleOfLWeight_constant {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] {ω : I → ℂˣ}
    (hV : Borel.IsSimpleOfLWeight C q V (Borel.constantLWeight ω)) : finrank ℂ V = 1 := by
  have hqi : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h => hq (h.of_pow (C.d_pos i).ne')
  obtain ⟨hs, -, v, hgen, he, hphi⟩ := hV
  have h0 : v ≠ 0 := by
    rintro rfl
    have := IsSimpleModule.nontrivial (borel C q) V
    rw [Submodule.span_zero_singleton] at hgen
    exact bot_ne_top hgen
  have hv : IsHighestVector C q (Borel.constantLWeight ω) v :=
    ⟨he, fun i m h => (hphi i m).2⟩
  exact finrank_eq_one_of_constant (borelModes hqi hC hind) hv
    (hv.mem_weightSpace (ω := ω) (borelModes hqi hC hind)
      fun i => by simp [Borel.constantLWeight]) h0 hC hqi
    fun i m hm => by rw [coeff_constantLWeight, if_neg hm.ne']

/-- Where every `e_i` acts by zero, the `φ⁺_{i,m}`, `m > 0`, act by zero. -/
theorem phi_smul_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
    [IsScalarTower ℂ (borel C q) V] (he : ∀ i (v : V), Borel.e C q i • v = 0) (i : I) (m : ℕ)
    (h : toLoop C q (phi C q 1 i ((m + 1 : ℕ) : ℤ)) ∈ borel C q) (v : V) :
    (⟨_, h⟩ : borel C q) • v = 0 := by
  have hqi : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h => hq (h.of_pow (C.d_pos i).ne')
  have hx : toLoop C q (x C q (-1) i ((m + 1 : ℕ) : ℤ)) ∈ borel C q :=
    (borelModes hqi hC hind).negative_le (Submodule.subset_span ⟨_, _, NegMonomial.gen i m⟩)
  set δ : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)
  have hδ : δ ≠ 0 := by
    show (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0
    rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hqi i)
  have e : Borel.e C q i * ⟨_, hx⟩ - ⟨_, hx⟩ * Borel.e C q i =
      δ⁻¹ • (⟨_, h⟩ : borel C q) := Subtype.ext <| by
    have h' := map_x_commutator (toLoop_cHalf_one C q) i 0 ((m + 1 : ℕ) : ℤ)
    rw [zero_add, phi_eq_zero i (s := -1) (n := ((m + 1 : ℕ) : ℤ)) (by simp; omega), map_zero,
      sub_zero] at h'
    exact h'
  have h' := congrArg (· • v) e
  simp only [sub_smul, mul_smul, he, smul_zero, sub_self, smul_assoc] at h'
  exact (smul_eq_zero.1 h'.symm).resolve_left (inv_ne_zero hδ)

/-- **The tensor product of two one-dimensional modules.** -/
theorem isSimpleOfLWeight_constant_tensor {M N T : ModuleCat.{0} (borel C q)} {ω χ : I → ℂˣ}
    (hM : Borel.IsSimpleOfLWeight C q M (Borel.constantLWeight ω))
    (hN : Borel.IsSimpleOfLWeight C q N (Borel.constantLWeight χ))
    (hT : Borel.IsTensorProduct C q ![M, N] T) :
    Borel.IsSimpleOfLWeight C q T (Borel.constantLWeight (ω * χ)) := by
  classical
  have hfM := finrank_eq_one_of_isSimpleOfLWeight_constant hC hind hq hM
  have hfN := finrank_eq_one_of_isSimpleOfLWeight_constant hC hind hq hN
  have hne : ∀ {V : ModuleCat.{0} (borel C q)} {v : V}, IsSimpleModule (borel C q) V →
      Submodule.span (borel C q) {v} = ⊤ → v ≠ 0 := by
    rintro V v hs hgen rfl
    have := IsSimpleModule.nontrivial (borel C q) V
    rw [Submodule.span_zero_singleton] at hgen
    exact bot_ne_top hgen
  obtain ⟨hsM, -, u, hgu, heu, hpu⟩ := hM
  obtain ⟨hsN, -, w, hgw, hew, hpw⟩ := hN
  have hu0 := hne hsM hgu
  have hw0 := hne hsN hgw
  obtain ⟨φ, hφ⟩ := hT
  have hfr : ∀ r : Fin 2, finrank ℂ (![M, N] r) = 1 := by
    intro r; fin_cases r
    exacts [hfM, hfN]
  let g : (r : Fin 2) → (![M, N] r : ModuleCat.{0} (borel C q)) :=
    Fin.cons u (Fin.cons w finZeroElim)
  have hg : ∀ r, g r ≠ 0 := by
    intro r; fin_cases r
    exacts [hu0, hw0]
  have hge : ∀ r i, Borel.e C q i • g r = 0 := by
    intro r i; fin_cases r
    exacts [heu i, hew i]
  let b : (r : Fin 2) → Basis (Fin 1) ℂ (![M, N] r : ModuleCat.{0} (borel C q)) := fun r =>
    (basisUnique (Fin 1) (hfr r))
  let B : Basis (Fin 2 → Fin 1) ℂ T := (Basis.piTensorProduct b).map φ
  have hfT : finrank ℂ T = 1 := by
    rw [finrank_eq_card_basis B]
    simp
  have hline : ∀ r x, ∃ c : ℂ, c • g r = x := fun r x =>
    exists_smul_eq_of_finrank_eq_one (hfr r) (hg r) x
  set t := φ (tprod ℂ g)
  have ht : t ≠ 0 := by
    intro h
    have h' : tprod ℂ g = 0 := φ.map_eq_zero_iff.1 h
    refine one_ne_zero (α := ℂ) ?_
    have hB : ∀ p, (Basis.piTensorProduct b).repr (tprod ℂ g) p = 0 := fun p => by simp [h']
    have h1 := hB fun _ => 0
    rw [Basis.piTensorProduct_repr_tprod_apply, Finset.prod_eq_zero_iff] at h1
    obtain ⟨r, -, hr⟩ := h1
    refine absurd ?_ (hg r)
    refine (b r).ext_elem fun a => ?_
    rw [Subsingleton.elim a 0, hr]
    simp
  have hk : ∀ i, Borel.k C q 1 i • t = (((ω * χ) i : ℂˣ) : ℂ) • t := by
    intro i
    have hkg : ∀ r, Borel.k C q 1 i • g r = (![(ω i : ℂ), (χ i : ℂ)] r) • g r := by
      intro r
      have hphi0 : ∀ (V : ModuleCat.{0} (borel C q)) (z : V) (ψ : I → ℂˣ),
          (∀ (i : I) (m : ℕ), ∃ h : toLoop C q (phi C q 1 i m) ∈ borel C q,
            (⟨_, h⟩ : borel C q) • z = PowerSeries.coeff m (Borel.constantLWeight ψ i) • z) →
          Borel.k C q 1 i • z = (ψ i : ℂ) • z := by
        intro V z ψ hz
        obtain ⟨h, hz⟩ := hz i 0
        rw [coeff_constantLWeight, if_pos rfl] at hz
        rwa [show Borel.k C q 1 i = (⟨_, h⟩ : borel C q) from Subtype.ext (by
          show toLoop C q (k C q 1 i) = toLoop C q (phi C q 1 i ((0 : ℕ) : ℤ))
          rw [Nat.cast_zero, phi_zero])]
      fin_cases r
      exacts [hphi0 M u ω hpu, hphi0 N w χ hpw]
    rw [(hφ g).1 1 i, show (fun r => Borel.k C q 1 i • g r) =
      fun r => (![(ω i : ℂ), (χ i : ℂ)] r) • g r from funext hkg, MultilinearMap.map_smul_univ,
      map_smul]
    simp [t, Fin.prod_univ_two]
  have he : ∀ i (x : T), Borel.e C q i • x = 0 := by
    intro i x
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hfT ht x
    have h1 : Borel.e C q i • t = 0 := by
      rw [(hφ g).2.1 i]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [MultilinearMap.map_coord_zero _ r (by simp [hge]), map_zero]
    rw [smul_comm, h1, smul_zero]
  have hgen : ∀ x : T, x ≠ 0 → Submodule.span (borel C q) {x} = ⊤ := fun x hx => by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hfT hx y
    exact Submodule.smul_of_tower_mem _ c (Submodule.mem_span_singleton_self x)
  refine ⟨?_, fun i => by simp [Borel.constantLWeight], t, hgen t ht, fun i => he i t,
    fun i m => ?_⟩
  · have : Nontrivial T := ⟨⟨t, 0, ht⟩⟩
    exact isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨this, fun x hx y =>
      Submodule.mem_span_singleton.1 ((hgen x hx).symm ▸ Submodule.mem_top)⟩
  · have hqi : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h => hq (h.of_pow (C.d_pos i).ne')
    refine ⟨(borelModes hqi hC hind).phi_mem i m, ?_⟩
    rcases m with - | m
    · rw [coeff_constantLWeight, if_pos rfl, ← hk i]
      refine congrArg (fun b : borel C q => b • t) (Subtype.ext ?_)
      show toLoop C q (phi C q 1 i ((0 : ℕ) : ℤ)) = toLoop C q (k C q 1 i)
      rw [Nat.cast_zero, phi_zero]
    · rw [phi_smul_eq_zero hC hind hq he, coeff_constantLWeight, if_neg (Nat.succ_ne_zero m),
        zero_smul]

omit hC hind hq [Fintype I] [DecidableEq I] in
/-- The characters of the weights multiply. -/
theorem weightCharacter_add (y z : I → ℤ) :
    Borel.weightCharacter C q (y + z) =
      Borel.weightCharacter C q y * Borel.weightCharacter C q z :=
  funext fun _ => zpow_add _ _ _

end QuantumGroup.QuantumAffine.CategoryO
