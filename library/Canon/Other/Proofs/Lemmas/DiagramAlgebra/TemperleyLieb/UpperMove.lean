import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalParallel
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.TwistedPetals
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial

/-!
# Carrying the handle round a hole by twists

Let `C` insert an innermost strand in the petal over hole `i`, let `T'` be the negative twist
along this curve, `T` its inverse, and let `U`, `U'` carry the handle round the bundles up to the
left one of that petal. Then the commutators of `T` with `U` carry the handle along the upper loop
round the hole, in both directions, up to the twist of the colour of the handle.

## Main results

* `Canon.StrandShift.PetalModel.twist_upper_false`, `Canon.StrandShift.PetalModel.twist_upper_true`
-/

noncomputable section

namespace Canon.StrandShift

open Polynomial

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] (S : StrandShift δ R)
  {V : Type*} [AddCommGroup V] [Module K V] {j g : ℕ} {A : Kˣ}

omit [Ring R] [Algebra K R] in
theorem bundleEnd_two_mul_add_one (a : Fin g → ℕ) (i : Fin g) :
    bundleEnd a (2 * i + 1) = rowOffset a i + a i := by
  have h : ∀ n ≤ g, bundleEnd a (2 * n) = rowOffset a n := by
    intro n hn
    induction n with
    | zero => simp [bundleEnd]
    | succ n ih =>
      rw [rowOffset_succ a (show n < g by omega), ← ih (by omega), bundleEnd, bundleEnd,
        show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [show 2 * n / 2 = n by omega, show (2 * n + 1) / 2 = n by omega, dif_pos,
        show n < g by omega]
      omega
  rw [← h i i.isLt.le, bundleEnd, bundleEnd, Finset.sum_range_succ]
  simp [show 2 * (i : ℕ) / 2 = i by omega]

/-- Carrying the handle along an upper loop keeps the size of the row. -/
theorem isHom_letterMove_upper (a : Fin g → ℕ) (i : Fin g) (pos : Bool) {x : R}
    (hx : S.IsHom 0 (j + rowOffset a g) x) :
    S.IsHom 0 (j + rowOffset ((HandleLetter.upper i pos).colours j a) g)
      (S.letterMove A j a (.upper i pos) * x) := by
  have hle := rowOffset_add_two_mul_le a i
  have harc : ∀ o ≤ j + rowOffset a g, S.IsHom (j + rowOffset a g) (j + rowOffset a g + 2 * j)
      (S.sh o (S.arcCup j)) := fun o ho => by
    have h := ((S.isHom_arcCup j).sh o).stable (j + rowOffset a g - o)
    rwa [show o + 0 + (j + rowOffset a g - o) = j + rowOffset a g by omega,
      show o + 2 * j + (j + rowOffset a g - o) = j + rowOffset a g + 2 * j by omega] at h
  rw [HandleLetter.colours, rowOffset_update_add, ← add_assoc]
  cases pos <;>
    exact (((S.isHom_blockBack _ (by omega)).mul (harc _ (by omega))).mul
      (S.isHom_blockOver _ (by omega))).mul hx

variable (hδ : δ = -qInt (A ^ 2) 2) {r : ℕ}
  (hq : ∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0)
include hδ hq

/-- The idempotent of a handle moves with it over a bundle. -/
theorem blockOver_mul_projection {B : Kˣ} (hB : δ = -qInt (B ^ 2) 2) (hj : j < r) (k n : ℕ) :
    S.blockOver B k j n * S.sh k (S.projection (A ^ 2) j) =
      S.sh (k + n) (S.projection (A ^ 2) j) * S.blockOver B k j n := by
  simpa [blockOver_eq_blockBack] using (isTurn_projection hδ hq hj).blockBack_mul_sh hB k n 0 0

namespace PetalModel

variable {S} (P : S.PetalModel j g V) {n : ℕ} (hr : n + 1 < r) (hj : j < r)
  (hkill : ∀ a k x y, P.v a (x * S.sh k (S.projection (A ^ 2) (n + 1)) * y) = 0)
  (i : Fin g) {C T T' U U' : Module.End K V}
  (hC : ∀ a x, S.IsHom 0 (j + rowOffset a g) x →
    C (P.v a x) = P.v (Function.update a i (a i + 1))
      (S.sh (j + rowOffset a i + a i) S.cup * x))
  (hU : ∀ a x, S.IsHom 0 (j + rowOffset a g) x →
    U (P.v a x) = P.v a (S.letterMove A j a (.lower ⟨2 * i, by omega⟩ true) * x) ∧
      U' (P.v a x) = P.v a (S.letterMove A j a (.lower ⟨2 * i, by omega⟩ false) * x))
  {η' : K}
  (hT' : T' = η' • ∑ m ∈ Finset.range (n + 1),
    twistWeight A⁻¹ m • aeval C (Chebyshev.S K (m : ℕ)))
  (hTT' : T * T' = 1)
include hkill hC hU hT' hTT' hr hj

/-- The twists carry the handle along the upper loop, one way. -/
theorem twist_upper_false {a : Fin g → ℕ} {x : R} (hx : S.IsHom 0 (j + rowOffset a g) x)
    (hP : S.projection (A ^ 2) j * x = x) :
    (T * U' * T' * U) (P.v a x) = ((-1) ^ j * (A : K) ^ (j ^ 2 + 2 * j)) •
      P.v ((HandleLetter.upper i false).colours j a)
        (S.letterMove A j a (.upper i false) * x) := by
  have hδ' : δ = -qInt (A⁻¹ ^ 2) 2 := by rwa [qInt_inv_sq_two]
  have hqeq : ∀ d : ℕ, qInt (A⁻¹ ^ 2) d = qInt (A ^ 2) d := fun d => by rw [inv_pow, qInt_inv]
  have hq' : ∀ d : ℕ, 0 < d → d < r → qInt (A⁻¹ ^ 2) d ≠ 0 := fun d => hqeq d ▸ hq d
  have hproj : ∀ l, S.projection (A⁻¹ ^ 2) l = S.projection (A ^ 2) l := fun l => by
    induction l with
    | zero => rfl
    | succ l ih => rw [projection_succ', projection_succ', ih, hqeq, hqeq]
  have hle := rowOffset_add_two_mul_le a i
  set off := rowOffset a i with hoff
  set ai := a i with hai
  set N := off + ai with hN
  set e := rowOffset a g - off - ai with he
  set Q := S.projection (A ^ 2) with hQ
  set z := S.blockOver A 0 j N * x with hz
  set L := S.blockBack A⁻¹ 0 j N with hL
  set a' := Function.update a i (ai + j) with ha'
  set y := L * (S.sh N (S.arcCup j) * z) with hy
  have hzhom : S.IsHom 0 (N + j + e) z :=
    (S.isHom_blockOver A (by omega)).mul (show S.IsHom 0 (N + j + e) x from
      (show j + rowOffset a g = N + j + e by omega) ▸ hx)
  have hzP : S.sh N (Q j) * z = z := by
    have h := S.blockOver_mul_projection hδ hq hδ hj 0 N
    rw [sh_zero, zero_add] at h
    rw [hz, ← mul_assoc, ← h, mul_assoc, hP]
  have hLhom : S.IsHom (N + j) (N + j) L := S.isHom_blockBack A⁻¹ (by omega)
  have hW := (P.slidesAt_inner a i).comp_mulLeft
    (show S.IsHom (j + off + ai) (j + off + ai) L from
      (show N + j = j + off + ai by omega) ▸ hLhom)
  have hy' : S.IsHom 0 (j + rowOffset a' g) y := by
    have h := ((S.isHom_arcCup j).sh N).stable (j + e)
    rw [show N + 0 + (j + e) = N + j + e by omega,
      show N + 2 * j + (j + e) = j + rowOffset a' g by rw [ha', hai, rowOffset_update_add]; omega]
      at h
    exact (S.isHom_blockBack A⁻¹ (by rw [ha', hai, rowOffset_update_add]; omega)).mul
      (h.mul hzhom)
  have hround : ∀ m ∈ Finset.range (n + 1),
      U' (aeval C (Chebyshev.S K (m : ℕ)) (U (P.v a x))) =
        ((P.v (Function.update a i (ai + m))).comp (LinearMap.mulLeft K L))
          (S.blockBack A⁻¹ N j m * S.blockOver A⁻¹ N j m *
            (S.sh (N + j) (Q m * S.arcCup m) * z)) := by
    intro m hm
    have hm' : m < r := by simp at hm; omega
    have hLx : S.IsHom 0 (j + rowOffset a g) (S.letterMove A j a
        (.lower ⟨2 * i, by omega⟩ true) * x) := by
      have hb := bundleEnd_two_mul_add_one a i
      exact ((S.isHom_blockBack A (by simp only [hb]; omega)).mul
        (S.isHom_blockOver A (by simp only [hb]; omega))).mul hx
    have hX : S.IsHom 0 (2 * m) (Q m * S.arcCup m) := by
      have h := (isHom_projection (A ^ 2) S m).stable m
      rw [show m + m = 2 * m by omega] at h
      exact h.mul (S.isHom_arcCup m)
    have hins : S.IsHom 0 (j + rowOffset (Function.update a i (ai + m)) g)
        (S.sh (j + off + ai) (Q m * S.arcCup m) *
          (S.letterMove A j a (.lower ⟨2 * i, by omega⟩ true) * x)) := by
      have h := (hX.sh (j + off + ai)).stable e
      rw [show j + off + ai + 0 + e = j + rowOffset a g by omega,
        show j + off + ai + 2 * m + e = j + rowOffset (Function.update a i (ai + m)) g by
          rw [hai, rowOffset_update_add]; omega] at h
      exact h.mul hLx
    rw [(hU a x hx).1, P.aeval_S_apply hδ hq i hC hLx hm', (hU _ _ hins).2]
    simp only [letterMove, bundleEnd_two_mul_add_one, Function.update_self, rowOffset_update_self,
      LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [show off + (ai + m) = N + m by omega, show j + off + ai = N + j by omega,
      blockBack_add, zero_add, blockOver_add, zero_add]
    have hc : S.blockOver A⁻¹ 0 j N * S.sh (N + j) (Q m * S.arcCup m) =
        S.sh (N + j) (Q m * S.arcCup m) * S.blockOver A⁻¹ 0 j N :=
      (S.isHom_blockOver A⁻¹ (N := N + j) (by omega)).comm _ (j := 0) rfl rfl
    have h1 : S.blockOver A⁻¹ 0 j N * S.blockBack A 0 j N = 1 := by
      simpa using S.blockOver_mul_blockBack_inv hδ' 0 j N
    refine congrArg _ ?_
    simp only [mul_assoc]
    rw [← mul_assoc (S.blockOver A⁻¹ 0 j N), hc, mul_assoc, ← mul_assoc (S.blockOver A⁻¹ 0 j N),
      h1, one_mul]
  have hsum := S.sum_twistWeight_blockRound_eq (A := A⁻¹) hδ' hq' hr hj (p := N) (e := e)
    (W := fun m => (P.v (Function.update a i (ai + m))).comp (LinearMap.mulLeft K L))
    ((show N + j = j + off + ai by omega) ▸ hW)
    (fun m k u v => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, hproj, ← mul_assoc]
      exact hkill _ _ _ _)
    hzhom (by rw [hproj]; exact hzP)
  simp only [hproj, inv_inv] at hsum
  have hspl : ∀ m ∈ Finset.range (n + 1),
      ((P.v (Function.update a i (ai + (m + j)))).comp (LinearMap.mulLeft K L))
          (S.sh (N + 2 * j) (Q m * S.arcCup m) * (S.sh N (S.arcCup j) * z)) =
        aeval C (Chebyshev.S K (m : ℕ)) (P.v a' y) := by
    intro m hm
    rw [P.aeval_S_apply hδ hq i hC hy' (by simp at hm; omega)]
    simp only [ha', Function.update_idem, Function.update_self, rowOffset_update_self,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, hy, ← mul_assoc]
    rw [show ai + (m + j) = ai + j + m by omega,
      hLhom.comm (Q m * S.arcCup m) (j := j) (i := N + 2 * j) (k := N + 2 * j)
          (by omega) (by omega),
      show j + rowOffset a i + (ai + j) = N + 2 * j by omega]
  -- the spliced handle, pushed to the upper loop
  have hfalse : P.v a' y = P.v ((HandleLetter.upper i false).colours j a)
      (S.letterMove A j a (.upper i false) * x) := by
    have harc : S.blockOver A (off + j) j ai * S.sh off (S.arcCup j) =
        S.blockBack A⁻¹ off j ai * S.sh N (S.arcCup j) := by
      have h := S.blockOver_mul_sh_arcCup hδ' off ai j
      rw [inv_inv, S.blockOver_eq_blockBack A⁻¹, ← S.blockOver_eq_blockBack A] at h
      exact h.symm
    have hturn : S.IsTurn (ai + j) (ai + j) (S.blockOver A 0 j ai) (S.blockOver A 0 j ai) := by
      rw [blockOver_eq_blockBack]
      exact S.isTurn_blockBack A ai j
    simp only [letterMove, HandleLetter.colours, ← hai, ← hoff, ← ha']
    rw [show off + 2 * ai = N + ai by omega, blockOver_add, zero_add]
    have hB : S.sh off (S.arcCup j) * S.blockOver A N j ai =
        S.blockOver A (N + 2 * j) j ai * S.sh off (S.arcCup j) := by
      rw [blockOver_eq_blockBack, blockOver_eq_blockBack, ← S.sh_blockBack A (add_zero N),
        ← S.sh_blockBack A (add_zero (N + 2 * j))]
      exact ((S.isHom_arcCup j).sh off).comm _ (j := ai) (by omega) (by omega)
    have hB' : S.blockBack A⁻¹ 0 j off * S.blockOver A (N + 2 * j) j ai =
        S.blockOver A (N + 2 * j) j ai * S.blockBack A⁻¹ 0 j off := by
      rw [blockOver_eq_blockBack, ← S.sh_blockBack A (add_zero (N + 2 * j))]
      exact (S.isHom_blockBack A⁻¹ (N := off + j) (by omega)).comm _ (j := ai + j) (by omega)
        (by omega)
    have hB'' : S.blockBack A⁻¹ 0 j off * S.blockOver A (off + j) j ai =
        S.blockOver A (off + j) j ai * S.blockBack A⁻¹ 0 j off := by
      rw [blockOver_eq_blockBack, ← S.sh_blockBack A (add_zero (off + j))]
      exact (S.isHom_blockBack A⁻¹ (N := off + j) (by omega)).comm _ (j := 0) rfl rfl
    set u := S.blockBack A⁻¹ 0 j off * (S.sh off (S.arcCup j) * z) with hu
    have hu' : S.IsHom 0 (j + rowOffset a' g) u := by
      have h := ((S.isHom_arcCup j).sh off).stable (N + j + e - off)
      rw [show off + 0 + (N + j + e - off) = N + j + e by omega,
        show off + 2 * j + (N + j + e - off) = j + rowOffset a' g by
          rw [ha', hai, rowOffset_update_add]; omega] at h
      exact (S.isHom_blockBack A⁻¹ (by rw [ha', hai, rowOffset_update_add]; omega)).mul
        (h.mul hzhom)
    have hsl := (P.slide a' i hturn u (by
      convert hu' using 1
      rw [ha', Function.update_idem, hai, rowOffset_update_add]
      have := rowOffset_update_all a i (a i)
      rw [Function.update_eq_self] at this
      omega)).2
    rw [rowOffset_update_self, ← hoff, show j + off + (ai + j) = N + 2 * j + 0 by omega,
      show j + off = off + j + 0 by omega] at hsl
    simp only [add_zero, ha', Function.update_idem,
      show ∀ k, S.sh k (S.blockOver A 0 j ai) = S.blockOver A k j ai from fun k => by
        rw [blockOver_eq_blockBack, blockOver_eq_blockBack, S.sh_blockBack A (add_zero k)]] at hsl
    rw [mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (S.sh off _) (S.blockOver A N j ai), hB,
      mul_assoc, ← mul_assoc (S.blockBack A⁻¹ 0 j off), hB', mul_assoc, ← hz, ← hu, ha', hsl, hu,
      ← mul_assoc (S.blockOver A (off + j) j ai), ← hB'', mul_assoc,
      ← mul_assoc (S.blockOver A (off + j) j ai), harc, hy, hL, hN, blockBack_add, zero_add]
    simp only [mul_assoc]
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    show U' (T' (U (P.v a x))) =
      ((-1) ^ j * (A : K) ^ (j ^ 2 + 2 * j)) • T' (P.v a' y) by
    simp only [hT', LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, Finset.smul_sum]
    rw [← Finset.smul_sum, ← Finset.smul_sum,
      Finset.sum_congr rfl fun m hm => congrArg (twistWeight A⁻¹ m • ·) (hround m hm), hsum,
      Finset.sum_congr rfl fun m hm => congrArg (twistWeight A⁻¹ m • ·) (hspl m hm), smul_comm]
    simp only [Finset.smul_sum],
    map_smul, ← Module.End.mul_apply, hTT', Module.End.one_apply, hfalse]

/-- The twists carry the handle along the upper loop, the other way. -/
theorem twist_upper_true (hT'T : T' * T = 1) (hUU' : U * U' = 1) (hU'U : U' * U = 1)
    {a : Fin g → ℕ} {x : R} (hx : S.IsHom 0 (j + rowOffset a g) x)
    (hP : S.projection (A ^ 2) j * x = x) :
    (U' * T * U * T') (P.v a x) = ((-1) ^ j * ((A⁻¹ : Kˣ) : K) ^ (j ^ 2 + 2 * j)) •
      P.v ((HandleLetter.upper i true).colours j a)
        (S.letterMove A j a (.upper i true) * x) := by
  set Q := S.projection (A ^ 2) with hQ
  set off := rowOffset a i with hoff
  set ai := a i with hai
  set a' := Function.update a i (ai + j) with ha'
  set u := S.letterMove A j a (.upper i true) * x with hu
  have hδ' : δ = -qInt (A⁻¹ ^ 2) 2 := by rwa [qInt_inv_sq_two]
  have hle := rowOffset_add_two_mul_le a i
  have hu' : S.IsHom 0 (j + rowOffset a' g) u := S.isHom_letterMove_upper a i true hx
  have hQQ := S.projection_mul_self hδ hq hj
  have hrow := rowOffset_update_all a i ai
  rw [hai, Function.update_eq_self, ← hai] at hrow
  have ht := isTurn_projection (S := S) hδ hq hj
  set B := S.blockBack A⁻¹ 0 j (off + 2 * ai + 2 * j) with hB
  have hue : u = B * (S.sh (off + j + 2 * ai) (S.arcCup j) * (S.blockOver A 0 j off * x)) := by
    rw [hu, letterMove]
    simp only [mul_assoc]
    rfl
  have harcP : S.sh (off + 2 * ai + 2 * j) (Q j) * S.sh (off + j + 2 * ai) (S.arcCup j) =
      S.sh (off + j + 2 * ai) (Q j) * S.sh (off + j + 2 * ai) (S.arcCup j) := by
    rw [← S.sh_sh (show off + j + 2 * ai + j = off + 2 * ai + 2 * j by omega), ← map_mul, ← map_mul,
      ← S.projection_mul_arcCup hδ hq hj]
  have hQB : Q j * B = B * S.sh (off + 2 * ai + 2 * j) (Q j) := by
    have h := ht.blockOver_mul_sh hδ' 0 (off + 2 * ai + 2 * j)
    rw [zero_add, sh_zero, blockOver_eq_blockBack] at h
    exact h.symm
  have hsh : ∀ s t, s + j + t = off + 2 * ai + 2 * j →
      B * S.sh s (Q j) = S.sh (j + s) (Q j) * B := fun s t hst => by
    have h := ht.blockBack_mul_sh hδ' 0 j s t
    rwa [hst, zero_add, zero_add] at h
  have hQu : Q j * u = B * (S.sh (off + j + 2 * ai) (Q j * S.arcCup j) *
      (S.blockOver A 0 j off * x)) := by
    rw [hue, ← mul_assoc, hQB, mul_assoc, ← mul_assoc (S.sh _ (Q j)), harcP, ← map_mul]
  -- the idempotent of the new handle passes through the new petal to the old handle
  have habs : P.v a' (Q j * u) = P.v a' u := by
    have hsl := (P.slide a i (ht.pad ai 0) u (by
      convert hu' using 1
      rw [ha', hai, rowOffset_update_add]
      omega)).2
    rw [sh_zero, add_zero, ← hoff, ← ha', S.sh_sh (show j + off + (ai + j) + ai =
      j + (off + j + 2 * ai) by omega)] at hsl
    have e : Q j * u = S.sh (j + (off + j + 2 * ai)) (Q j) * u := by
      rw [hQu, map_mul, mul_assoc, ← mul_assoc B, hsh _ 0 (by omega), mul_assoc, ← hue]
    rw [e, hsl, hue, ← mul_assoc, ← hsh off (2 * ai + j) (by omega), mul_assoc,
      ← mul_assoc (S.sh off (Q j))]
    have hc : S.sh off (Q j) * S.sh (off + j + 2 * ai) (S.arcCup j) =
        S.sh (off + j + 2 * ai) (S.arcCup j) * S.sh off (Q j) :=
      ((isHom_projection (A ^ 2) S j).sh off).comm (S.arcCup j) (j := 2 * ai) rfl rfl
    have hover := S.blockOver_mul_projection hδ hq hδ hj 0 off
    rw [sh_zero, zero_add] at hover
    rw [hc, mul_assoc, ← mul_assoc (S.sh off (Q j)), ← hover, mul_assoc, hP]
  -- the two loops cancel
  have hcancel : P.v ((HandleLetter.upper i false).colours j a')
      (S.letterMove A j a' (.upper i false) * (Q j * u)) = P.v a x := by
    simp only [letterMove, HandleLetter.colours, ha', Function.update_self, Function.update_idem,
      rowOffset_update_self, ← hoff]
    rw [hQu, hB, show off + 2 * (ai + j) = off + 2 * ai + 2 * j by omega]
    simp only [mul_assoc]
    rw [← mul_assoc (S.blockOver A 0 j (off + 2 * ai + 2 * j)),
      S.blockOver_mul_blockBack_inv hδ, one_mul, ← mul_assoc (S.sh off (S.arcCup j)),
      ((S.isHom_arcCup j).sh off).comm (Q j * S.arcCup j) (j := j + 2 * ai)
        (i := off + j + 2 * ai) (k := off + 3 * j + 2 * ai) (by omega) (by omega), mul_assoc,
      ← mul_assoc (S.blockBack A⁻¹ 0 j off),
      (S.isHom_blockBack A⁻¹ (N := off + j) (m := j) (n := off) (k := 0) (by omega)).comm
        (Q j * S.arcCup j) (j := 2 * j + 2 * ai) (i := off + 3 * j + 2 * ai)
        (k := off + 3 * j + 2 * ai) (by omega) (by omega), mul_assoc]
    set w := S.blockBack A⁻¹ 0 j off *
      (S.sh off (S.arcCup j) * (S.blockOver A 0 j off * x)) with hw
    have hw' : S.IsHom 0 (j + rowOffset a' g) w := by
      have h := ((S.isHom_arcCup j).sh off).stable (j + rowOffset a g - off)
      rw [show off + 0 + (j + rowOffset a g - off) = j + rowOffset a g by omega,
        show off + 2 * j + (j + rowOffset a g - off) = j + rowOffset a' g by
          rw [ha', hai, rowOffset_update_add]; omega] at h
      exact (S.isHom_blockBack A⁻¹ (by rw [ha', hai, rowOffset_update_add]; omega)).mul
        (h.mul ((S.isHom_blockOver A (by omega)).mul hx))
    have ht' := ht.pad 0 j
    rw [sh_zero, show 0 + j + j = 2 * j by omega] at ht'
    have hsl := (P.slide a i (((S.isTurn_arcCup j).comp ht').pad ai 0) w (by
      convert hw' using 1
      rw [ha', hai, rowOffset_update_add]
      omega)).2
    rw [sh_zero, ← hoff, show ai + 0 + 0 = ai by omega, show ai + 2 * j + 0 = ai + j + j by omega,
      hai, Function.update_eq_self, ← hai,
      S.sh_sh (show j + off + (ai + j + j) + ai = off + 3 * j + 2 * ai by omega)] at hsl
    rw [hsl, hw, ← mul_assoc (S.sh (j + off) _),
      ← (S.isHom_blockBack A⁻¹ (N := off + j) (m := j) (n := off) (k := 0) (by omega)).comm
        (S.arcCap j * S.sh j (Q j)) (j := 0) (i := j + off) (k := j + off) (by omega) (by omega),
      mul_assoc, ← mul_assoc (S.sh (j + off) _), ← S.sh_sh (show off + j = j + off by omega),
      ← map_mul, map_mul (S.sh j), S.sh_sh (rfl : j + j = _), mul_assoc (S.sh j _),
      ← ((S.isHom_arcCup j).comm (Q j) (j := 0) (i := 0) (k := j + j) rfl (by omega)), sh_zero,
      ← mul_assoc (S.sh j _)]
    have hz := S.sh_arcCap_add_mul_arcCup j 0
    rw [zero_add, arcCap_zero] at hz
    have hover := S.blockOver_mul_projection hδ hq hδ hj 0 off
    rw [sh_zero, zero_add] at hover
    rw [hz, one_mul, ← mul_assoc (S.sh off (Q j)), ← hover, mul_assoc (S.blockOver A 0 j off), hP,
      ← mul_assoc, S.blockBack_inv_mul_blockOver hδ, one_mul]
  have hfalse := P.twist_upper_false hδ hq hr hj hkill i hC hU hT' hTT'
    (a := a') (x := Q j * u) (((show S.IsHom (j + rowOffset a' g) (j + rowOffset a' g) (Q j) from
      (isHom_projection (A ^ 2) S j).stable _)).mul hu') (by rw [← mul_assoc, hQQ])
  rw [hcancel, habs] at hfalse
  set c : K := (-1) ^ j * (A : K) ^ (j ^ 2 + 2 * j)
  set d : K := (-1) ^ j * ((A⁻¹ : Kˣ) : K) ^ (j ^ 2 + 2 * j)
  have hdc : d * c = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, Units.inv_mul, one_pow, mul_one,
      neg_one_mul, neg_neg, one_pow]
  have h := congrArg (d • (U' * T * U * T') ·) hfalse
  simp only [map_smul, smul_smul, hdc, one_smul] at h
  rw [← Module.End.mul_apply,
    show U' * T * U * T' * (T * U' * T' * U) = U' * T * U * (T' * T)
        * U' * T' * U by simp only [mul_assoc],
    hT'T, mul_one, show U' * T * U * U' * T' * U = U' * T * (U * U')
        * T' * U by simp only [mul_assoc],
    hUU', mul_one, show U' * T * T' * U = U' * (T * T') * U by
        simp only [mul_assoc], hTT', mul_one, hU'U,
    Module.End.one_apply] at h
  exact h.symm

end PetalModel

end Canon.StrandShift

end
