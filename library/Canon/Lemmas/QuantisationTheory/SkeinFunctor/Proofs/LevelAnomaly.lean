/-
The Gauss sums and the anomaly of the category of the colours at level K.
-/
import Canon.TopologicalTheories.ConformalBlocks.Frame
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.WeylGaussSum
import Canon.Lemmas.Homfly.SUNSkein.VerlindeEquivalence
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.Proofs.LevelCategory
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.VerlindeScalars
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Lemmas.TensorCat.GaussSum

/-!
# The dimension and the anomaly at level `K`

In the Verlinde model the colour of a label has as dimension the product of sines of its diagram
over that of the empty one, and as twist the quotient of their phases.  So the Gauss sums are sums
over the alcove, conjugate numbers of one modulus `R`, the dimension of the category is `R²` and
its anomaly a phase of the central charge.

## Main results

* `QuantisationTheory.SkeinFunctor.scalars_levelColour`: twist and dimension of a colour.
* `QuantisationTheory.SkeinFunctor.exists_gaussSums_levelTwist`: the Gauss sums and the dimension.
* `QuantisationTheory.SkeinFunctor.sq_positiveRoot_levelTwist`: the positive root of the dimension.
* `QuantisationTheory.SkeinFunctor.zpow_neg_anomaly_levelTwist`: the powers of the anomaly are
  the frame factors.
-/

open CategoryTheory MonoidalCategory Finset Homfly KazhdanWenzl VerlindeSL
open FarTopology.ConformalBlocks

noncomputable section

namespace QuantisationTheory.SkeinFunctor

variable {N n K : ℕ}

/-- The product of sines of the empty diagram is positive. -/
theorem pairSines_rhoPoint_pos {κ : ℕ} (hκ : N < κ) : 0 < Skein.pairSines κ (Skein.rhoPoint N) :=
  prod_pos fun i _ => prod_pos fun j hj => mul_pos two_pos (by
    rw [← Int.cast_sub]
    have := j.isLt
    have hij : (i : ℕ) < (j : ℕ) := Fin.lt_def.1 (mem_Ioi.1 hj)
    exact sin_pos_of_lt (by simp only [Skein.rhoPoint]; omega)
      (by simp only [Skein.rhoPoint]; omega))

/-- The twist and the dimension of the object of a label. -/
theorem scalars_levelColour (hN : 2 ≤ N) (hK : 1 ≤ K) (a : LevelLabel hN K) :
    let θ := levelTwist N K
    let X := levelColour a
    TensorCat.twistScalar ℂ θ X = Skein.weightPhase (N + K) (alcovePoint N a.diagram) /
        Skein.weightPhase (N + K) (Skein.rhoPoint N) ∧
      TensorCat.ribbonScalarDim ℂ θ X =
        ((Skein.pairSines (N + K) (alcovePoint N a.diagram) /
          Skein.pairSines (N + K) (Skein.rhoPoint N) : ℝ) : ℂ) := by
  intro θ X
  obtain ⟨hx, hs⟩ := levelFraming_spec hN K
  have hnl : N < N + K := by omega
  have hsx : (levelParameter N K : ℂ) = ((levelFraming N K : ℂ) ^ N)⁻¹ := by
    rw [hs, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  have hc : (levelFraming N K : ℂ) ^ N * (levelParameter N K : ℂ) = 1 := by
    rw [hsx, mul_inv_cancel₀ (pow_ne_zero _ (Units.ne_zero _))]
  have hl : orderOf (levelParameter N K ^ 2) = N + K :=
    orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hx hsx
  have hT : TensorCat.IsTensor ℂ (Ver (levelParameter N K) N).1 :=
    Ver.isTensor _ N hN (by omega)
  obtain ⟨hrig⟩ := (Ver.isFusion (levelParameter N K) N hN (by omega)).rigid
  let _ : RightRigidCategory (Ver (levelParameter N K) N).1 := hrig.toRightRigidCategory
  let _ := Ver.braided hc
  obtain ⟨P, -, hidem, F, hFb, hFa, hFl, hFe, hFt, hFy, -, -⟩ :=
    Homfly.SUNSkeinCategory.exists_verlindeEquivalence hN hK hx hc
  obtain ⟨i⟩ := hFy _ a.diagram_admissible
  have hq : (levelParameter N K : ℂ) =
      Complex.exp (Real.pi * Complex.I / ((N + K : ℕ) : ℂ)) := by
    rw [levelParameter, Units.val_mk0, Nat.cast_add]
  constructor
  · rw [← TensorCat.twistScalar_map ℂ F hFt, TensorCat.twistScalar_eq_of_iso ℂ _ i,
      TensorCat.twistScalar, twist_app_object hN hl hnl hq
        (by rw [levelFraming, Units.val_mk0]; push_cast; rfl) hc hidem,
      TensorCat.endScalar_smul_id ℂ (P.ne_zero _ _), Alc.ofReduced_val]
  · have hpos : 0 < Skein.pairSines (N + K) (Skein.rhoPoint N) := pairSines_rhoPoint_pos hnl
    rw [← TensorCat.ribbonScalarDim_map ℂ F hFt, TensorCat.ribbonScalarDim_eq_of_iso ℂ _ i,
      Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 hpos.ne'), mul_comm]
    exact pairSines_mul_ribbonScalarDim_object hN hl hnl hq hc hidem _

/-- The coordinates of a diagram of a label lie below `N + K`, and the last is `0`. -/
theorem alcovePoint_diagram_mem {hN : 2 ≤ n + 1} (a : LevelLabel hN K) :
    (∀ i, 0 ≤ alcovePoint (n + 1) a.diagram i ∧
        alcovePoint (n + 1) a.diagram i < ((n + 1 + K : ℕ) : ℤ)) ∧
      StrictAnti (alcovePoint (n + 1) a.diagram) ∧
      alcovePoint (n + 1) a.diagram (Fin.last n) = 0 := by
  obtain ⟨h1, h2⟩ := a.diagram_admissible
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
  · have := a.diagram.rowLen_anti 0 i (Nat.zero_le _)
    have := i.isLt
    simp only [alcovePoint, Skein.rhoPoint]
    omega
  · have := a.diagram.rowLen_anti i j (le_of_lt hij)
    have : (i : ℕ) < j := hij
    simp only [alcovePoint, Skein.rhoPoint]
    omega
  · simp only [alcovePoint, Skein.rhoPoint, Fin.val_last, LevelLabel.diagram_rowLen,
      a.rowLength_eq_zero (i := n) (by omega)]
    push_cast
    ring

/-- A sum over the labels is a sum over the alcove. -/
theorem sum_label_eq_sum_alcove [NeZero (n + 1 + K)] {hN : 2 ≤ n + 1}
    [Fintype (LevelLabel hN K)] (f : (Fin (n + 1) → ℤ) → ℂ) :
    ∑ a : LevelLabel hN K, f (alcovePoint (n + 1) a.diagram) =
      ∑ x ∈ Skein.alcovePoints n (n + 1 + K), f (fun i => ((x i : ℕ) : ℤ)) := by
  have hlt : ∀ (a : LevelLabel hN K) i,
      (alcovePoint (n + 1) a.diagram i).toNat < n + 1 + K := fun a i => by
    have := (alcovePoint_diagram_mem a).1 i
    omega
  have hcast : ∀ a : LevelLabel hN K,
      (fun i => (((⟨_, hlt a i⟩ : Fin (n + 1 + K)) : ℕ) : ℤ)) = alcovePoint (n + 1) a.diagram :=
    fun a => funext fun i => Int.toNat_of_nonneg ((alcovePoint_diagram_mem a).1 i).1
  have hdiff : ∀ (a : LevelLabel hN K) (j : Fin n),
      alcovePoint (n + 1) a.diagram j.castSucc - alcovePoint (n + 1) a.diagram j.succ =
        a.weight.1 j + 1 := fun a j => by
    simp only [alcovePoint, Skein.rhoPoint, Fin.val_castSucc, Fin.val_succ,
      LevelLabel.diagram_rowLen]
    rw [a.rowLength_eq_weight_add j]
    have := a.nonneg_and_sum_le.1 j
    push_cast
    omega
  refine sum_bij (fun a _ i => (⟨_, hlt a i⟩ : Fin (n + 1 + K))) (fun a _ => ?_)
    (fun a _ b _ h => ?_) (fun x hx => ?_) (fun a _ => by rw [hcast])
  · refine mem_filter.2 ⟨mem_univ _, fun i j hij => ?_, Fin.ext ?_⟩
    · have := (alcovePoint_diagram_mem a).2.1 hij
      have := ((alcovePoint_diagram_mem a).1 j).1
      show (alcovePoint (n + 1) a.diagram j).toNat < (alcovePoint (n + 1) a.diagram i).toNat
      omega
    · simp [(alcovePoint_diagram_mem a).2.2]
  · have he : alcovePoint (n + 1) a.diagram = alcovePoint (n + 1) b.diagram := by
      rw [← hcast a, ← hcast b]
      exact funext fun i => congrArg (fun z : Fin (n + 1 + K) => ((z : ℕ) : ℤ)) (congrFun h i)
    refine Subtype.ext (funext fun (j : Fin n) => ?_)
    have := hdiff a j
    rw [he, hdiff b j] at this
    exact (add_right_cancel this).symm
  · obtain ⟨-, hanti, hlast⟩ := mem_filter.1 hx
    have hmem : (fun j : Fin n => ((x j.castSucc : ℕ) : ℤ) - (x j.succ : ℕ) - 1) ∈
        (QuantumGroup.CartanDatum.typeA n).levelWeights K := by
      refine (QuantumGroup.CartanDatum.mem_levelWeights_typeA_iff (by omega)).2 ⟨fun j => ?_, ?_⟩
      · have : (x j.succ : ℕ) < x j.castSucc := hanti Fin.castSucc_lt_succ
        omega
      · rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          sum_sub_distrib]
        have h1 := Fin.sum_univ_castSucc fun i => ((x i : ℕ) : ℤ)
        have h2 := Fin.sum_univ_succ fun i => ((x i : ℕ) : ℤ)
        simp only [hlast, Fin.val_zero, Nat.cast_zero, add_zero] at h1
        have := (x 0).isLt
        omega
    refine ⟨⟨_, hmem⟩, mem_univ _, funext fun i => Fin.ext ?_⟩
    set a : LevelLabel hN K := ⟨_, hmem⟩
    suffices h : alcovePoint (n + 1) a.diagram i = ((x i : ℕ) : ℤ) by
      show (alcovePoint (n + 1) a.diagram i).toNat = (x i : ℕ)
      rw [h, Int.toNat_natCast]
    induction i using Fin.reverseInduction with
    | last => rw [(alcovePoint_diagram_mem a).2.2, hlast, Fin.val_zero, Nat.cast_zero]
    | cast j ih =>
      have h := hdiff a j
      have hw : a.weight.1 j = ((x j.castSucc : ℕ) : ℤ) - (x j.succ : ℕ) - 1 := rfl
      omega

open Complex in
/-- **The Gauss sums and the dimension of Blanchet's category at level `K`.** -/
theorem exists_gaussSums_levelTwist {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) :
    ∃ R : ℝ, 0 < R ∧ TensorCat.premodularDim ℂ (levelTwist N K) = ((R ^ 2 : ℝ) : ℂ) ∧
      TensorCat.gaussSum ℂ (levelTwist N K) (-1) =
        R * cexp (-(Real.pi * I * centralCharge N K / 4)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set κ := n + 1 + K with hκdef
  have : NeZero κ := ⟨by omega⟩
  have := Fintype.ofFinite (LevelLabel hN K)
  have hmod := isModular_levelTwist hN hK
  obtain ⟨e, he⟩ := exists_simpleClassEquiv_levelColour hN hK
  set S := fun a : LevelLabel hN K => levelColour a
  set θ := levelTwist (n + 1) K
  have hsimple : ∀ a, Simple (S a) := fun a => Simple.of_iso (he a).some.symm
  have hsum : ∀ ε : ℤˣ, TensorCat.gaussSum ℂ θ ε =
      ∑ a : LevelLabel hN K, (Skein.weightPhase κ (alcovePoint (n + 1) a.diagram) /
          Skein.weightPhase κ (Skein.rhoPoint (n + 1))) ^ (ε : ℤ) *
        ((Skein.pairSines κ (alcovePoint (n + 1) a.diagram) /
          Skein.pairSines κ (Skein.rhoPoint (n + 1)) : ℝ) : ℂ) ^ 2 := fun ε => by
    rw [hmod.1.gaussSum_eq_sum_of_complete ℂ S (fun a b ⟨i⟩ => e.injective (by
        rw [← Quotient.out_eq (e a), ← Quotient.out_eq (e b)]
        exact Quotient.sound ⟨(he a).some ≪≫ i ≪≫ (he b).some.symm⟩))
      (fun X hX => by
        obtain ⟨i⟩ := Quotient.exact (Quotient.out_eq (⟦⟨X, hX⟩⟧ : TensorCat.SimpleClass _))
        have hj := he (e.symm ⟦⟨X, hX⟩⟧)
        erw [e.apply_symm_apply] at hj
        obtain ⟨j⟩ := hj
        exact ⟨e.symm ⟦⟨X, hX⟩⟧, ⟨i.symm ≪≫ j⟩⟩)]
    exact sum_congr rfl fun a _ => by
      rw [(scalars_levelColour hN hK a).1, (scalars_levelColour hN hK a).2]
  set P := Skein.pairSines κ (Skein.rhoPoint (n + 1)) with hP
  have hPpos : 0 < P := pairSines_rhoPoint_pos (by omega)
  have hphase : Skein.weightPhase κ (Skein.rhoPoint (n + 1)) = cexp (Real.pi * I *
      (((n : ℂ) + 1) * (((n : ℂ) + 1) ^ 2 - 1) / (12 * κ))) := by
    have hrev : Skein.rhoPoint (n + 1) =
        (fun k : Fin (n + 1) => ((k : ℕ) : ℤ)) ∘ Fin.revPerm := funext fun k => by
      simp only [Skein.rhoPoint, Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
      have := k.isLt
      omega
    rw [hrev, Skein.weightPhase_comp, Skein.weightPhase]
    congr 1
    simp only [Int.cast_natCast, Skein.sum_sq_fin, Skein.sum_id_fin]
    push_cast
    have : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne κ)
    have : (n : ℂ) + 1 ≠ 0 := n.cast_add_one_ne_zero
    field_simp
    ring
  have hplus : TensorCat.gaussSum ℂ θ 1 =
      ((√((n + 1 : ℕ) : ℝ) * √(κ : ℝ) ^ n / P : ℝ) : ℂ) *
        cexp (Real.pi * I * centralCharge (n + 1) K / 4) := by
    rw [hsum, sum_label_eq_sum_alcove fun y => (Skein.weightPhase κ y /
      Skein.weightPhase κ (Skein.rhoPoint (n + 1))) ^ ((1 : ℤˣ) : ℤ) *
        ((Skein.pairSines κ y / P : ℝ) : ℂ) ^ 2]
    have hterm : ∀ x : Fin (n + 1) → Fin κ, (Skein.weightPhase κ (fun i => ((x i : ℕ) : ℤ)) /
        Skein.weightPhase κ (Skein.rhoPoint (n + 1))) ^ ((1 : ℤˣ) : ℤ) *
          ((Skein.pairSines κ (fun i => ((x i : ℕ) : ℤ)) / P : ℝ) : ℂ) ^ 2 =
        Skein.alcoveTerm κ (fun i => ((x i : ℕ) : ℤ)) /
          (Skein.weightPhase κ (Skein.rhoPoint (n + 1)) * (P : ℂ) ^ 2) := fun x => by
      rw [Units.val_one, zpow_one, ofReal_div, div_pow, div_mul_div_comm, Skein.alcoveTerm,
        Skein.weylNormSq_eq]
    rw [sum_congr rfl fun x _ => hterm x, ← sum_div, Skein.sum_alcove_phase_mul_normSq, hphase]
    have hP0 : (P : ℂ) ≠ 0 := ofReal_ne_zero.2 hPpos.ne'
    rw [ofReal_div, ← hP, div_mul_eq_mul_div, eq_div_iff hP0, div_mul_eq_mul_div,
      div_eq_iff (mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ hP0))]
    have hexp : cexp (Real.pi * I * ((n : ℂ) / 4 + ((n : ℂ) + 1) * n / 4 -
          ((n : ℂ) + 1) * (((n : ℂ) + 1) ^ 2 - 1) / (6 * κ))) =
        cexp (Real.pi * I * centralCharge (n + 1) K / 4) *
          cexp (Real.pi * I * (((n : ℂ) + 1) * (((n : ℂ) + 1) ^ 2 - 1) / (12 * κ))) := by
      rw [← exp_add]
      congr 1
      simp only [centralCharge, hκdef]
      have : (K : ℂ) + ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : K + (n + 1) ≠ 0)
      have : (n : ℂ) + 1 + K ≠ 0 := by exact_mod_cast (by omega : n + 1 + K ≠ 0)
      push_cast
      field_simp
      ring
    rw [hexp]
    simp only [hκdef]
    push_cast
    ring
  suffices hminus : TensorCat.gaussSum ℂ θ (-1) =
      ((√((n + 1 : ℕ) : ℝ) * √(κ : ℝ) ^ n / P : ℝ) : ℂ) *
        cexp (-(Real.pi * I * centralCharge (n + 1) K / 4)) by
    refine ⟨√((n + 1 : ℕ) : ℝ) * √(κ : ℝ) ^ n / P, div_pos (mul_pos (by positivity)
      (pow_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos κ))) n)) hPpos, ?_, hminus⟩
    rw [← hmod.gaussSum_mul_gaussSum ℂ, hplus, hminus, mul_mul_mul_comm, ← exp_add,
      add_neg_cancel, exp_zero, mul_one, ofReal_pow, sq]
  have hconj : TensorCat.gaussSum ℂ θ (-1) = starRingEnd ℂ (TensorCat.gaussSum ℂ θ 1) := by
    rw [hsum, hsum, map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Units.val_neg, Units.val_one, zpow_one, zpow_neg_one, map_mul, map_pow, conj_ofReal,
      Skein.weightPhase, Skein.weightPhase, ← exp_sub, ← exp_neg, ← exp_conj]
    congr 2
    simp only [map_sub, map_div₀, map_mul, map_pow, map_sum, map_intCast, map_natCast, conj_I,
      conj_ofReal]
    ring
  rw [hconj, hplus, map_mul, conj_ofReal, ← exp_conj]
  congr 2
  simp [centralCharge, conj_I, conj_ofReal, map_div₀, map_mul, map_sub, map_pow, map_add,
    map_ofNat, neg_div]

/-- **The square of the positive root is the dimension.** -/
theorem sq_positiveRoot_levelTwist {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) :
    0 < positiveRoot (TensorCat.premodularDim ℂ (levelTwist N K)) ∧
      (positiveRoot (TensorCat.premodularDim ℂ (levelTwist N K)) : ℂ) ^ 2 =
        TensorCat.premodularDim ℂ (levelTwist N K) := by
  obtain ⟨R, hR, hd, -⟩ := exists_gaussSums_levelTwist hN hK
  rw [hd, positiveRoot, Complex.ofReal_re, Real.sqrt_sq hR.le, ← Complex.ofReal_pow]
  exact ⟨hR, rfl⟩

open Complex in
/-- **The powers of the anomaly are the frame factors**: `(id, s)` acts by
`exp(-πi c s / 4)`. -/
theorem zpow_neg_anomaly_levelTwist {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (s : ℤ) :
    ((positiveRoot (TensorCat.premodularDim ℂ (levelTwist N K)) : ℂ) /
        TensorCat.gaussSum ℂ (levelTwist N K) (-1)) ^ (-s) =
      frameFactor (centralCharge N K) 0 s := by
  obtain ⟨R, hR, hd, hg⟩ := exists_gaussSums_levelTwist hN hK
  rw [hd, hg, positiveRoot, ofReal_re, Real.sqrt_sq hR.le, ← div_div,
    div_self (ofReal_ne_zero.2 hR.ne'), one_div, ← exp_neg, neg_neg, ← exp_int_mul, frameFactor]
  congr 1
  push_cast
  ring

end QuantisationTheory.SkeinFunctor

end
