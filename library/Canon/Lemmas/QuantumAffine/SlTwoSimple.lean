import Canon.Lemmas.QuantumAffine.HighestEigenvector
import Canon.Lemmas.QuantumAffine.HighestVectorMonomial
import Canon.Lemmas.QuantumAffine.Node
import Canon.Lemmas.QuantumAffine.RankOne.Existence
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.QuantumAffineRepGroup
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Simple modules of quantum affine `sl₂`

A module over the relations of the quantum loop algebra of `sl₂` is a module over the quantum
affine algebra of `sl₂`, and every finite product of factors `1 - b u` is the polynomial of the
highest vector of a simple finite-dimensional type 1 one.

## Main statements

* `QuantumGroup.QuantumAffine.exists_slTwo_simple_highest`.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine _root_.QuantumAffine.RankOne

/-- The parameter of the node of `sl₂`. -/
theorem qPow_slTwo (r : ℂˣ) (i : Fin 1) : qPow CartanDatum.slTwo r i = r := pow_one r

variable {r : ℂˣ} {W : Type*} [AddCommGroup W] [Module ℂ W] {xp xm g : ℤ → End ℂ W}
  {ψp ψm : ℕ → End ℂ W}

variable (xp xm g ψp ψm) in
/-- The operators of the generators of quantum affine `sl₂` made from rank-one operators. -/
noncomputable def slTwoGen : Gen (Fin 1) → End ℂ W
  | .inl (s, _, n) => if s = 1 then xp n else xm n
  | .inr (.inl (_, n)) => g n
  | .inr (.inr (.inl (s, _))) => if s = 1 then ψp 0 else ψm 0
  | .inr (.inr (.inr _)) => 1

/-- The powers of the central generator act as the identity. -/
theorem lift_slTwoGen_freeCPow (n : ℤ) :
    FreeAlgebra.lift ℂ (slTwoGen xp xm g ψp ψm) (freeCPow n) = 1 := by
  unfold freeCPow freeC
  split <;> simp [slTwoGen]

/-- The Cartan–Drinfeld elements act as the modes of the series. -/
theorem lift_slTwoGen_freePhi (H : SlTwoRelations (r : ℂ) xp xm g ψp ψm) (s : ℤˣ) (i : Fin 1)
    (m : ℕ) :
    FreeAlgebra.lift ℂ (slTwoGen xp xm g ψp ψm)
        (freePhi CartanDatum.slTwo r s i ((s : ℤ) * m)) =
      if s = 1 then ψp m else ψm m := by
  set w : ℂ := ((s : ℤ) : ℂ) * ((r : ℂ) - (r : ℂ)⁻¹) with hw
  set G : PowerSeries (End ℂ W) :=
    PowerSeries.mk fun t => if t = 0 then 0 else w • g ((s : ℤ) * t) with hG
  have hval : ∀ m : ℕ, FreeAlgebra.lift ℂ (slTwoGen xp xm g ψp ψm)
      (freePhi CartanDatum.slTwo r s i ((s : ℤ) * m)) =
      (if s = 1 then ψp 0 else ψm 0) * QuantumLoop.expCoeff ℂ G m := by
    intro m
    have hm : (s : ℤ) * ((s : ℤ) * m) = m := by
      rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
    rw [freePhi, hm, if_pos (by positivity), Int.toNat_natCast, map_mul, map_expCoeff]
    refine congr_arg₂ (· * ·) (by simp [freeK, slTwoGen]) ?_
    refine congrArg (fun G => QuantumLoop.expCoeff ℂ G m) (PowerSeries.ext fun l => ?_)
    by_cases hl : l = 0
    · simp [G, hl]
    · simp [G, hl, freeH, slTwoGen, w, qPow_slTwo, Units.val_inv_eq_inv_val]
  have hz : ∀ t, Commute (if s = 1 then ψp 0 else ψm 0) (g t) := fun t => by
    split_ifs <;> [exact (H.imag_plus_comm t 0).symm; exact (H.imag_minus_comm t 0).symm]
  have hrec : ∀ n : ℕ, (n : ℂ) • (if s = 1 then ψp n else ψm n) = ∑ t ∈ Finset.range n,
      (w * (t + 1 : ℕ)) • (g ((s : ℤ) * (t + 1 : ℕ)) *
        if s = 1 then ψp (n - 1 - t) else ψm (n - 1 - t)) := by
    intro n
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa [w] using H.natCast_smul_plus n
    · simpa [w] using H.natCast_smul_minus n
  rw [hval]
  induction m using Nat.strong_induction_on with | _ m ih => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [QuantumLoop.expCoeff]
  refine smul_right_injective (End ℂ W) (Nat.cast_ne_zero.2 hm.ne' : (m : ℂ) ≠ 0) ?_
  simp only
  rw [← mul_smul_comm, QuantumLoop.natCast_smul_expCoeff (K := ℂ) (G := G) (by simp [G])
    (fun l l' => by
      simp only [G, PowerSeries.coeff_mk]
      split_ifs <;> first | exact Commute.zero_left _ | exact Commute.zero_right _ |
        exact ((H.imag_comm _ _).smul_left w).smul_right w) m, hrec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← ih (m - 1 - t) (by rw [Finset.mem_range] at ht; omega), PowerSeries.coeff_mk,
    if_neg t.succ_ne_zero, mul_smul_comm, ← mul_assoc (if s = 1 then _ else _),
    mul_smul_comm, (hz _).eq, smul_mul_assoc, smul_smul, mul_assoc, mul_comm w]

/-- The rank-one operators satisfy Drinfeld's relations. -/
theorem slTwoGen_rel (H : SlTwoRelations (r : ℂ) xp xm g ψp ψm) (hk : ψp 0 * ψm 0 = 1)
    (hr : (r : ℂ) - (r : ℂ)⁻¹ ≠ 0) (u v : FreeAlgebra ℂ (Gen (Fin 1)))
    (h : Rel CartanDatum.slTwo r u v) :
    FreeAlgebra.lift ℂ (slTwoGen xp xm g ψp ψm) u =
      FreeAlgebra.lift ℂ (slTwoGen xp xm g ψp ψm) v := by
  have hq : ∀ i : Fin 1, qPow CartanDatum.slTwo r i = r := qPow_slTwo r
  have hc : ∀ i j : Fin 1, CartanDatum.slTwo.cartan i j = 2 := fun i j => by
    rw [Subsingleton.elim j i]; exact CartanDatum.slTwo.cartan_diag i
  rcases h with ⟨s, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, n, rfl, rfl⟩ | ⟨s, i, j, n, rfl, rfl⟩ | ⟨i, j, n, t, rfl, rfl⟩ |
    ⟨s, i, j, n, l, rfl, rfl⟩ | ⟨s, i, j, n, l, rfl, rfl⟩ | ⟨i, n, l, rfl, rfl⟩ |
    ⟨i, j, n, l, hij, rfl, rfl⟩ | ⟨s, i, j, n, l, hij, rfl, rfl⟩
  · simp [freeC, slTwoGen]
  · simp [freeC, slTwoGen]
  · rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [freeK, slTwoGen, hk, H.minus_zero_mul_plus_zero]
  · simp [Subsingleton.elim j i]
  · simpa [freeK, freeH, slTwoGen] using (H.imag_plus_comm n 0).symm.eq
  · rcases Int.units_eq_one_or s with rfl | rfl
    · simpa [freeK, freeX, slTwoGen, hq, hc] using H.plus_zero_raising n
    · simpa [freeK, freeX, slTwoGen, hq, hc, zpow_neg] using H.plus_zero_lowering n
  · simp [freeH, slTwoGen, apply_ite (FreeAlgebra.lift ℂ (slTwoGen xp xm g ψp ψm)),
      lift_slTwoGen_freeCPow, (H.imag_comm n t).eq]
  · have hco : ((r : ℂ) - (r : ℂ)⁻¹) * qInt r ((n : ℤ) * 2) =
        ((r : ℂ) ^ 2) ^ (n : ℤ) - ((r : ℂ) ^ 2)⁻¹ ^ (n : ℤ) := by
      rw [sub_inv_mul_qInt_eq, Units.val_zpow_eq_zpow_val, zpow_ofNat]
    have e : ((n : ℤ) : ℂ)⁻¹ * qInt r ((n : ℤ) * 2) =
        (((r : ℂ) ^ 2) ^ (n : ℤ) - ((r : ℂ) ^ 2)⁻¹ ^ (n : ℤ)) /
          (((r : ℂ) - (r : ℂ)⁻¹) * ((n : ℤ) : ℂ)) := by
      rw [← hco, mul_div_mul_left _ _ hr, inv_mul_eq_div]
    simp only [freeX, freeH, map_sub, map_mul, map_smul, lift_slTwoGen_freeCPow, one_mul,
      FreeAlgebra.lift_ι_apply, slTwoGen, hq, hc, add_comm (n : ℤ) l, mul_assoc, e]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using H.imag_raising n l n.2
    · simpa using H.imag_lowering n l n.2
  · rcases Int.units_eq_one_or s with rfl | rfl
    · simpa [freeX, slTwoGen, hq, hc] using H.raising_exchange n l
    · simpa [freeX, slTwoGen, hq, hc, zpow_neg] using H.lowering_exchange n l
  · have h0 : ∀ (s : ℤˣ) (N : ℤ), FreeAlgebra.lift ℂ (slTwoGen xp xm g ψp ψm)
        (freePhi CartanDatum.slTwo r s i N) = if 0 ≤ (s : ℤ) * N then
          (if s = 1 then ψp ((s : ℤ) * N).toNat else ψm ((s : ℤ) * N).toNat) else 0 := by
      intro s N
      split_ifs with hN hs
      · rw [← if_pos (c := s = 1) hs (t := ψp _) (e := ψm ((s : ℤ) * N).toNat),
          ← lift_slTwoGen_freePhi H s i, Int.toNat_of_nonneg hN, ← mul_assoc, ← Units.val_mul,
          Int.units_mul_self, Units.val_one, one_mul]
      · rw [← if_neg (c := s = 1) hs (t := ψp ((s : ℤ) * N).toNat) (e := ψm _),
          ← lift_slTwoGen_freePhi H s i, Int.toNat_of_nonneg hN, ← mul_assoc, ← Units.val_mul,
          Int.units_mul_self, Units.val_one, one_mul]
      · rw [freePhi, if_neg hN, map_zero]
    simp only [map_sub, map_mul, map_smul, lift_slTwoGen_freeCPow, one_mul, h0, freeX,
      FreeAlgebra.lift_ι_apply, slTwoGen, hq, Units.val_inv_eq_inv_val]
    simpa [← le_neg_iff_add_nonpos_right] using H.commutator n l
  · exact absurd (Subsingleton.elim i j) hij
  · exact absurd (Subsingleton.elim i j) hij

/-- **Simple modules of quantum affine `sl₂` with given highest polynomial.** -/
theorem exists_slTwo_simple_highest (hr : ¬ IsOfFinOrder r) (μ : Multiset ℂˣ) :
    ∃ W : TypeOneModule CartanDatum.slTwo r,
      IsSimpleModule (QuantumAffine CartanDatum.slTwo r) W ∧
      ∃ v : W, IsHighestLWeightVector CartanDatum.slTwo r W
        (fun _ => (μ.map fun b : ℂˣ => 1 - Polynomial.C (b : ℂ) * Polynomial.X).prod) v := by
  classical
  have hr' : (r : ℂ) - (r : ℂ)⁻¹ ≠ 0 := by
    simpa using sub_inv_pow_ne_zero (K := ℂ) hr Nat.one_pos
  obtain ⟨n, a, ha⟩ := exists_subsetExponent_empty_eq (q := r) (m := variablesAt () μ)
    fun b => variablesAt_nonneg () μ ((), b)
  obtain ⟨U, _, _, _, S, w, hS, hw0, hwr, hwp⟩ :=
    SlTwoModule.exists_isSimple_highest (hq := hr') hr a
  rw [ha] at hwp
  set ρ := lift (C := CartanDatum.slTwo) (q := r)
    (slTwoGen S.raise S.lower S.imag S.plus S.minus)
    (slTwoGen_rel S.relations S.plus_zero_mul_minus_zero hr') with hρ
  have hx : ∀ (s : ℤˣ) i (l : ℤ) (u : U), x CartanDatum.slTwo r s i l • RepModule.of ρ u =
      RepModule.of ρ ((if s = 1 then S.raise l else S.lower l) u) := fun s i l u => by
    simp [ρ, x, freeX, slTwoGen]
  have hk : ∀ (s : ℤˣ) i (u : U), k CartanDatum.slTwo r s i • RepModule.of ρ u =
      RepModule.of ρ ((if s = 1 then S.plus 0 else S.minus 0) u) := fun s i u => by
    simp [ρ, k, freeK, slTwoGen]
  have hphi : ∀ (s : ℤˣ) i (l : ℕ) (u : U),
      phi CartanDatum.slTwo r s i ((s : ℤ) * l) • RepModule.of ρ u =
        RepModule.of ρ ((if s = 1 then S.plus l else S.minus l) u) := fun s i l u => by
    simp [ρ, phi, lift_slTwoGen_freePhi S.relations]
  -- the span of the weight vectors is stable
  set T : Submodule ℂ U := ⨆ z : ℤ, (S.plus 0).eigenspace ((r : ℂ) ^ z) with hT
  have hTmap : ∀ (f : End ℂ U) (e : ℤ), S.plus 0 * f = (r : ℂ) ^ e • (f * S.plus 0) →
      ∀ u ∈ T, f u ∈ T := fun f e hf u hu => by
    refine (iSup_le fun z w hw => ?_ : T ≤ T.comap f) hu
    refine le_iSup (fun z : ℤ => (S.plus 0).eigenspace ((r : ℂ) ^ z)) (e + z)
      (End.mem_eigenspace_iff.2 ?_)
    have := LinearMap.congr_fun hf w
    rw [End.mem_eigenspace_iff] at hw
    simp only [End.mul_apply, LinearMap.smul_apply, hw, map_smul, smul_smul] at this
    rw [zpow_add₀ r.ne_zero]
    exact this
  have hTtop : T = ⊤ := by
    refine (hS T (fun _ l => hTmap _ 2 ?_) (fun _ l => hTmap _ (-2) ?_)
      fun y => hTmap _ 0 ?_).resolve_left fun h0 => hw0 ((Submodule.mem_bot ℂ).1 ?_)
    · exact S.relations.plus_zero_raising l
    · rw [zpow_neg, zpow_ofNat]
      exact S.relations.plus_zero_lowering l
    · rw [zpow_zero, one_smul]
      rcases y with ⟨_, l⟩ | ⟨_, l⟩
      exacts [(S.relations.plus_comm 0 l).eq, (S.relations.plus_minus_comm 0 l).eq]
    · rw [← h0]
      obtain ⟨z, hz⟩ := S.weight _ (LoopAction.lSpace_ne_bot_of_eigenvector hw0 hwp)
      exact le_iSup (fun z : ℤ => (S.plus 0).eigenspace ((r : ℂ) ^ z)) z
        (End.mem_eigenspace_iff.2 (hz ▸ hwp (.inl ((), 0))))
  have htype : IsTypeOne CartanDatum.slTwo r (RepModule ρ) := by
    refine ⟨fun u => ?_, eq_top_iff.2 fun u _ => ?_⟩
    · obtain ⟨u, rfl⟩ := (RepModule.of ρ).surjective u
      simp [ρ, cHalf, freeC, slTwoGen]
    · obtain ⟨u, rfl⟩ := (RepModule.of ρ).surjective u
      refine (iSup_le fun z w hw => ?_ :
        T ≤ (⨆ y, weightSpace CartanDatum.slTwo r (RepModule ρ) y).comap
          (RepModule.of ρ).toLinearMap) (hTtop.symm ▸ Submodule.mem_top : u ∈ T)
      refine le_iSup (weightSpace CartanDatum.slTwo r (RepModule ρ)) (fun _ => z) fun i => ?_
      change k CartanDatum.slTwo r 1 i • RepModule.of ρ w = _
      rw [hk, if_pos rfl, End.mem_eigenspace_iff.1 hw, qPow_slTwo, Units.val_zpow_eq_zpow_val,
        map_smul]
      rfl
  let M : TypeOneModule CartanDatum.slTwo r :=
    @TypeOneModule.mk _ _ _ (RepModule ρ) _ _ _ _ (inferInstanceAs (Module.Finite ℂ U)) htype
  refine ⟨M, ?_, RepModule.of ρ w, ?_⟩
  · have hnt : Nontrivial (RepModule ρ) :=
      ⟨RepModule.of ρ w, 0, fun h => hw0 ((RepModule.of ρ).map_eq_zero_iff.1 h)⟩
    suffices h : IsSimpleOrder (Submodule (QuantumAffine CartanDatum.slTwo r) (RepModule ρ)) from
      (isSimpleModule_iff _ _).2 h
    refine { eq_bot_or_eq_top := fun N => ?_ }
    let N' : Submodule ℂ U := (N.restrictScalars ℂ).comap (RepModule.of ρ).toLinearMap
    have hN : ∀ b u, u ∈ N' → ρ b u ∈ N' := fun b u hu => N.smul_mem b hu
    have hx' : ∀ (a : QuantumAffine CartanDatum.slTwo r) (f : End ℂ U), ρ a = f →
        ∀ u ∈ N', f u ∈ N' := fun a f hf u hu => hf ▸ hN a u hu
    have hp' : ∀ (s : ℤˣ) (l : ℕ), ρ (phi CartanDatum.slTwo r s 0 ((s : ℤ) * l)) =
        if s = 1 then S.plus l else S.minus l := fun s l => by
      simp [ρ, phi, lift_slTwoGen_freePhi S.relations]
    rcases hS N'
        (fun _ l => hx' (x CartanDatum.slTwo r 1 0 l) _
          (by simp [ρ, x, freeX, slTwoGen]; rfl))
        (fun _ l => hx' (x CartanDatum.slTwo r (-1) 0 l) _
          (by simp [ρ, x, freeX, slTwoGen]; rfl))
        (fun y => y.rec (fun y => hx' _ _ ((hp' 1 y.2).trans (if_pos rfl)))
          fun y => hx' _ _ ((hp' (-1) y.2).trans (if_neg (by decide)))) with h | h
    · refine .inl (eq_bot_iff.2 fun u hu => ?_)
      obtain ⟨u, rfl⟩ := (RepModule.of ρ).surjective u
      have : u ∈ N' := hu
      rw [h, Submodule.mem_bot] at this
      simp [this]
    · refine .inr (eq_top_iff.2 fun u _ => ?_)
      obtain ⟨u, rfl⟩ := (RepModule.of ρ).surjective u
      exact (h ▸ Submodule.mem_top : u ∈ N')
  refine ⟨fun h => hw0 ((RepModule.of ρ).map_eq_zero_iff.1 h), htype.1 _, fun i l => ?_,
    fun i => ?_⟩
  · rw [hx, if_pos rfl, hwr, map_zero]
  set P : Polynomial ℂ := (μ.map fun b : ℂˣ => 1 - Polynomial.C (b : ℂ) * Polynomial.X).prod
    with hP
  have hP0 : P.coeff 0 = 1 := by
    simp [hP, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod]
  refine ⟨hP0, ?_⟩
  set D : Polynomial ℂ := P.comp (Polynomial.C (r : ℂ) * Polynomial.X) with hD
  set E : Polynomial ℂ := Polynomial.C ((r : ℂ) ^ P.natDegree) *
    P.comp (Polynomial.C ((r⁻¹ : ℂˣ) : ℂ) * Polynomial.X) with hE
  set E' : Polynomial ℂ := Polynomial.C ((r : ℂ) ^ P.natDegree) *
    (P.comp (Polynomial.C ((r⁻¹ : ℂˣ) : ℂ) * Polynomial.X)).reverse with hE'
  have hD0 : D.coeff 0 = 1 := by simp [hD, Polynomial.coeff_zero_eq_eval_zero, ← hP0]
  let Ψ : ℤˣ → PowerSeries ℂ := fun s =>
    if s = 1 then (E : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹
    else (E' : PowerSeries ℂ) * (D.reverse : PowerSeries ℂ)⁻¹
  have h1 : Ψ 1 * (D : PowerSeries ℂ) = E := by
    simp only [Ψ, if_true]
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [hD0]), mul_one]
  have h2 : Ψ (-1) * (D.reverse : PowerSeries ℂ) = E' := by
    simp only [Ψ, show (-1 : ℤˣ) ≠ 1 by decide, if_false]
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ ?_, mul_one]
    have hDne : D ≠ 0 := fun h => by simp [h] at hD0
    simp [Polynomial.coeff_zero_reverse, hDne]
  obtain ⟨e1, e2⟩ := eq_series_of_highest (r := fun _ : Unit => r) (i := ()) hP h1 h2
  refine ⟨Ψ, fun s l => ?_, by rw [qPow_slTwo]; exact h1, by rw [qPow_slTwo]; exact h2⟩
  rw [hphi]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [if_pos rfl, e1]
    refine (congrArg (RepModule.of ρ) (hwp (.inl ((), l)))).trans ?_
    simp [monomialEigen, slTwoSymmetriser]
  · rw [if_neg (by decide), e2]
    refine (congrArg (RepModule.of ρ) (hwp (.inr ((), l)))).trans ?_
    simp [monomialEigen, slTwoSymmetriser]

end QuantumGroup.QuantumAffine
