import Canon.Lemmas.Montesinos.Polygon.Chord
import Canon.Lemmas.Montesinos.Polygon.Involution
import Canon.Lemmas.Montesinos.Polygon.Rigidity
import Canon.Lemmas.Montesinos.Turning.Frame

/-!
# Rigidity of polygon groups by the turning

Let an isomorphism of the groups of two cycles send the generators to odd involutions, and let
the chords of these, seen in one affine chart, turn by the excess in all.  Then exactly two
turnings are negative and each is extreme.  All vertices of the convex polygon of the image are
passed in one sense; in the wrong sense it would be a quadrilateral without acute angles, so all
its angles are `π / α i`, and the isomorphism is a conjugation after a dihedral symmetry.

## Main results

* `PolygonPlane.turn_eq_of_sum_eq`
* `PolygonPlane.IsConvexPolygon.form_eq_zero_of_nonneg`
* `PolygonPlane.exists_conj_of_turn_eq_excess`
-/

noncomputable section

open MirrorChamber Real
open FibredBoundary (Line areaFactor realPoint)
open Montesinos.Turning (Crosses turn IsStep excess)
open scoped LinearAlgebra.Projectivization

namespace PolygonPlane

/-- A chain of extreme total turning has exactly two negative turnings and each turning is
extreme. -/
theorem turn_eq_of_sum_eq {r : ℕ} [NeZero r] {α : ZMod r → ℕ} {c : ZMod r → ℝ × ℝ}
    (hA : 2 < ∑ i, (1 - 1 / (α i : ℝ))) (hs : ∀ i, IsStep (α i) (c i) (c (i + 1)))
    (hsum : ∑ i, turn (c i) (c (i + 1)) = ∑ i, (1 - 1 / (α i : ℝ)) - 2) :
    {i | turn (c i) (c (i + 1)) < 0}.ncard = 2 ∧
      ∀ i, (turn (c i) (c (i + 1)) < 0 → turn (c i) (c (i + 1)) = -(1 / (α i : ℝ))) ∧
        (¬turn (c i) (c (i + 1)) < 0 → turn (c i) (c (i + 1)) = 1 - 1 / (α i : ℝ)) := by
  classical
  set t : ZMod r → ℝ := fun i => turn (c i) (c (i + 1)) with ht
  set N := Finset.univ.filter fun i => t i < 0 with hN
  have hcard : 2 ≤ N.card := by
    by_contra hlt
    have h1 := Montesinos.Turning.sum_turn_nonpos (n := r) (c := fun j : ℕ => c (j : ZMod r))
      (α := fun j : ℕ => α (j : ZMod r)) (fun j => by simp) (fun j => by simp)
      (fun j => by push_cast; exact hs _) fun i hi j hj hti htj => by
        push_cast at hti htj
        have e := Finset.card_le_one.1 (by omega : N.card ≤ 1) (i : ZMod r) (by simp [hN, ht, hti])
          (j : ZMod r) (by simp [hN, ht, htj])
        rw [← ZMod.val_natCast_of_lt hi, e, ZMod.val_natCast_of_lt hj]
    have e : ∑ j ∈ Finset.range r, turn (c (j : ZMod r)) (c ((j + 1 : ℕ) : ZMod r)) =
        ∑ i, t i := by
      refine Finset.sum_nbij' (fun k => (k : ZMod r)) (fun i => i.val)
        (fun _ _ => Finset.mem_univ _)
        (fun i _ => Finset.mem_range.2 i.val_lt)
        (fun k hk => ZMod.val_natCast_of_lt (Finset.mem_range.1 hk))
        (fun i _ => ZMod.natCast_zmod_val i) fun k _ => ?_
      push_cast
      rfl
    rw [e] at h1
    linarith
  set m : ZMod r → ℝ := fun i => 1 - 1 / (α i : ℝ) - if t i < 0 then 1 else 0 with hm
  have hle : ∀ i, t i ≤ m i := by
    intro i
    simp only [hm]
    rcases hs i with e | ⟨-, hlo, hhi⟩
    · have h0 : t i = 0 := by simp only [ht]; rw [← e, Montesinos.Turning.turn_self]
      simp only [h0, lt_irrefl, if_false, sub_zero, sub_nonneg]
      rcases Nat.eq_zero_or_pos (α i) with h | h
      · simp [h]
      · rw [div_le_one (by positivity)]
        exact_mod_cast h
    · split_ifs with hneg
      · rw [show |turn (c i) (c (i + 1))| = -t i from abs_of_neg hneg] at hlo
        linarith
      · rw [show |turn (c i) (c (i + 1))| = t i from abs_of_nonneg (not_lt.1 hneg)] at hhi
        linarith
  have hmsum : ∑ i, m i = ∑ i, (1 - 1 / (α i : ℝ)) - N.card := by
    simp only [hm, Finset.sum_sub_distrib, Finset.sum_boole, hN]
  have hc2 : (2 : ℝ) ≤ N.card := by exact_mod_cast hcard
  have hle' : ∑ i, t i ≤ ∑ i, m i := Finset.sum_le_sum fun i _ => hle i
  have hNr : (N.card : ℝ) ≤ 2 := by linarith
  have hN2 : N.card = 2 := le_antisymm (by exact_mod_cast hNr) hcard
  have heq := (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1
    (le_antisymm hle' (by linarith))
  refine ⟨?_, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← hN2, ← Set.ncard_coe_finset N]
    congr 1
    ext i
    simp [hN, ht]
  · have e := heq i (Finset.mem_univ i)
    simp only [hm, if_pos (show t i < 0 from h)] at e
    linarith
  · have e := heq i (Finset.mem_univ i)
    simp only [hm, if_neg (show ¬t i < 0 from h), sub_zero] at e
    exact e

/-- A convex quadrilateral without acute angles has only right angles. -/
theorem IsConvexPolygon.form_eq_zero_of_nonneg {α : ZMod 4 → ℕ} {m v : ZMod 4 → Fin 3 → ℝ}
    {k : ZMod 4 → ℕ} (h : IsConvexPolygon α m v k)
    (hpos : ∀ i, 0 ≤ form (m i) (m (i + 1))) (i : ZMod 4) : form (m i) (m (i + 1)) = 0 := by
  obtain ⟨μ, hμ, j, hj⟩ := Fintype.not_linearIndependent_iff.1
    (show ¬LinearIndependent ℝ m from fun hli => by
      have := hli.fintype_card_le_finrank
      simp at this)
  have hsum : ∀ y, μ 0 * form (m 0) y + μ 1 * form (m 1) y + μ 2 * form (m 2) y +
      μ 3 * form (m 3) y = 0 := fun y => by
    have e := congrArg (fun z => form z y) hμ
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, map_zero, LinearMap.zero_apply] at e
    erw [Fin.sum_univ_four] at e
    exact e
  have hp : ∀ i : ZMod 4, 0 < form (m (i + 2)) (v i) ∧ 0 < form (m (i + 3)) (v i) := fun i => by
    have a : ∀ i : ZMod 4, i ≠ i + 2 ∧ i + 1 ≠ i + 2 ∧ i ≠ i + 3 ∧ i + 1 ≠ i + 3 := by decide
    exact ⟨h.pos _ i (a i).1 (a i).2.1, h.pos _ i (a i).2.2.1 (a i).2.2.2⟩
  -- consecutive coefficients have opposite signs
  have s23 : μ 2 * form (m 2) (v 0) + μ 3 * form (m 3) (v 0) = 0 := by
    have e := hsum (v 0)
    rw [h.orth_left 0, show form (m 1) (v 0) = 0 from h.orth_right 0] at e
    linarith
  have s30 : μ 3 * form (m 3) (v 1) + μ 0 * form (m 0) (v 1) = 0 := by
    have e := hsum (v 1)
    rw [h.orth_left 1, show form (m 2) (v 1) = 0 from h.orth_right 1] at e
    linarith
  have s01 : μ 0 * form (m 0) (v 2) + μ 1 * form (m 1) (v 2) = 0 := by
    have e := hsum (v 2)
    rw [h.orth_left 2, show form (m 3) (v 2) = 0 from h.orth_right 2] at e
    linarith
  have opp : ∀ {x y a b : ℝ}, x * a + y * b = 0 → 0 < a → 0 < b →
      (x = 0 ↔ y = 0) ∧ (0 < x → y < 0) ∧ (x < 0 → 0 < y) := by
    intro x y a b e ha hb
    refine ⟨⟨fun hx => ?_, fun hy => ?_⟩, fun hx => ?_, fun hx => ?_⟩
    · subst hx; simpa [hb.ne'] using e
    · subst hy; simpa [ha.ne'] using e
    · nlinarith [mul_pos hx ha]
    · nlinarith [mul_neg_of_neg_of_pos hx ha]
  obtain ⟨z23, p2, n2⟩ := opp s23 (hp 0).1 (hp 0).2
  obtain ⟨z30, p3, n3⟩ := opp s30 (hp 1).1 (hp 1).2
  obtain ⟨z01, p0, n0⟩ := opp s01 (hp 2).1 (hp 2).2
  have h0 : μ 0 ≠ 0 := fun e0 => hj (by
    have e1 := z01.1 e0
    have e3 := z30.2 e0
    have e2 := z23.2 e3
    have : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases this j with rfl | rfl | rfl | rfl <;> assumption)
  -- normalised coefficients
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, 0 < σ * μ 0 ∧ σ * μ 1 < 0 ∧ 0 < σ * μ 2 ∧ σ * μ 3 < 0 := by
    rcases lt_or_gt_of_ne h0 with hn | hp'
    · have e3 : 0 < μ 3 := by
        rcases lt_trichotomy (μ 3) 0 with h' | h' | h'
        · linarith [n3 h']
        · exact absurd (z30.1 h') h0
        · exact h'
      have e2 : μ 2 < 0 := by
        rcases lt_trichotomy (μ 2) 0 with h' | h' | h'
        · exact h'
        · exact absurd (z23.1 h') e3.ne'
        · linarith [p2 h']
      exact ⟨-1, by linarith, by linarith [n0 hn], by linarith, by linarith⟩
    · have e3 : μ 3 < 0 := by
        rcases lt_trichotomy (μ 3) 0 with h' | h' | h'
        · exact h'
        · exact absurd (z30.1 h') h0
        · linarith [p3 h']
      have e2 : 0 < μ 2 := by
        rcases lt_trichotomy (μ 2) 0 with h' | h' | h'
        · linarith [n2 h']
        · exact absurd (z23.1 h') e3.ne
        · exact h'
      exact ⟨1, by linarith, by linarith [p0 hp'], by linarith, by linarith⟩
  obtain ⟨q0, q1, q2, q3⟩ := hσ
  set c := form (m 0) (m 2) with hc
  have hc1 : c ≤ -1 := h.far 0 2 (by decide) (by decide) (by decide)
  have a01 := hpos 0
  have a12 := hpos 1
  have a23 := hpos 2
  have a30 := hpos 3
  rw [show (0 : ZMod 4) + 1 = 1 from rfl] at a01
  rw [show (1 : ZMod 4) + 1 = 2 from rfl] at a12
  rw [show (2 : ZMod 4) + 1 = 3 from rfl] at a23
  rw [show (3 : ZMod 4) + 1 = 0 from rfl] at a30
  have e0 := hsum (m 0)
  have e2 := hsum (m 2)
  rw [h.unit, form_comm (m 1) (m 0), form_comm (m 2) (m 0), ← hc] at e0
  rw [h.unit, ← hc, form_comm (m 3) (m 2)] at e2
  set P0 := σ * μ 0
  set P1 := σ * μ 1
  set P2 := σ * μ 2
  set P3 := σ * μ 3
  have E0 : P0 + P1 * form (m 0) (m 1) + P2 * c + P3 * form (m 3) (m 0) = 0 := by
    simp only [P0, P1, P2, P3]; linear_combination σ * e0
  have E2 : P0 * c + P1 * form (m 1) (m 2) + P2 + P3 * form (m 2) (m 3) = 0 := by
    simp only [P0, P1, P2, P3]; linear_combination σ * e2
  have k0 : P1 * form (m 0) (m 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg q1.le a01
  have k1 : P1 * form (m 1) (m 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg q1.le a12
  have k2 : P3 * form (m 2) (m 3) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg q3.le a23
  have k3 : P3 * form (m 3) (m 0) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg q3.le a30
  have r0 : P2 * c ≤ -P2 := by nlinarith
  have r2 : P0 * c ≤ -P0 := by nlinarith
  have zero : ∀ {x a : ℝ}, x < 0 → x * a = 0 → a = 0 := fun hx e =>
    (mul_eq_zero.1 e).resolve_left hx.ne
  have b01 : form (m 0) (m 1) = 0 := zero q1 (by linarith)
  have b12 : form (m 1) (m 2) = 0 := zero q1 (by linarith)
  have b23 : form (m 2) (m 3) = 0 := zero q3 (by linarith)
  have b30 : form (m 3) (m 0) = 0 := zero q3 (by linarith)
  have : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases this i with rfl | rfl | rfl | rfl
  exacts [b01, b12, b23, b30]

/-- The changes of a property that holds only at pairwise adjacent vertices of a cycle. -/
theorem exists_two_changes {r : ℕ} (hr : 4 ≤ r) (S : ZMod r → Prop)
    (hadj : ∀ i j, S i → S j → j = i ∨ j = i + 1 ∨ i = j + 1) :
    ∃ p q, ∀ i, (S i ↔ ¬S (i + 1)) → i = p ∨ i = q := by
  classical
  have : Fact (1 < r) := ⟨by omega⟩
  have h2 := add_two_ne_self (r := r) (by omega)
  have pair : ∀ a, S a → S (a + 1) → ∀ j, S j → j = a ∨ j = a + 1 := by
    intro a ha ha' j hj
    rcases hadj a j ha hj with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    rcases hadj (a + 1) j ha' hj with e' | e' | e'
    · exact Or.inr e'
    · exfalso
      have h3 : ((3 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination -e' - e
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 r).1 h3)
      omega
    · exact Or.inl (add_right_cancel e').symm
  by_cases hp : ∃ a, S a ∧ S (a + 1)
  · obtain ⟨a, ha, ha'⟩ := hp
    refine ⟨a - 1, a + 1, fun i hi => ?_⟩
    by_cases hSi : S i
    · rcases pair a ha ha' i hSi with rfl | rfl
      · exact absurd ha' (hi.1 hSi)
      · exact Or.inr rfl
    · have hS' : S (i + 1) := by_contra fun h' => hSi (hi.2 h')
      rcases pair a ha ha' _ hS' with e | e
      · exact Or.inl (eq_sub_of_add_eq e)
      · exact absurd (add_right_cancel e ▸ ha) hSi
  push Not at hp
  by_cases ha : ∃ a, S a
  swap
  · exact ⟨0, 0, fun i hi => absurd ⟨_, hi.2 fun h' => ha ⟨_, h'⟩⟩ ha⟩
  obtain ⟨a, ha⟩ := ha
  have single : ∀ j, S j → j = a := fun j hj => by
    rcases hadj a j ha hj with e | e | e
    · exact e
    · exact absurd (e ▸ hj) (hp a ha)
    · exact absurd (e ▸ ha) (hp j hj)
  refine ⟨a - 1, a, fun i hi => ?_⟩
  by_cases hSi : S i
  · exact Or.inr (single i hSi)
  · exact Or.inl (eq_sub_of_add_eq (single _ (by_contra fun h' => hSi (hi.2 h'))))

/-- The cross product is bilinear. -/
theorem cross_smul_smul (a b : ℝ) (u v : Fin 3 → ℝ) :
    cross (a • u) (b • v) = (a * b) • cross u v := by
  funext i
  fin_cases i <;> simp [cross] <;> ring

/-- A reflection of the group is the reflection in the normal of the chord that it fixes. -/
theorem rep_eq_reflect_of_fixed {B : Type*} {M : CoxeterMatrix B} {n : B → Fin 3 → ℝ}
    (hn : IsMirrorSystem form M n) (hne : (chamber form n).Nonempty)
    (F : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) {c : ℝ × ℝ} (hc : c.1 < c.2) {g : M.Group}
    (hg : ∃ w b, g = w * M.simple b * w⁻¹)
    (h1 : boundaryAction hn hne g (F⁻¹ • realPoint c.1) = F⁻¹ • realPoint c.1)
    (h2 : boundaryAction hn hne g (F⁻¹ • realPoint c.2) = F⁻¹ • realPoint c.2) :
    hn.rep g =
      reflect form
        (conjVec (linMat F.symm.toLinearMap) (linMat F.toLinearMap) (chordNormal c)) := by
  set P := linMat F.symm.toLinearMap with hP
  set Q := linMat F.toLinearMap with hQ
  have hQP : Q * P = 1 := by
    rw [hP, hQ, ← linMat_mul, ← linMat_one]
    congr 1
    exact LinearMap.ext fun v => F.apply_symm_apply v
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP
  obtain ⟨w, b, rfl⟩ := hg
  obtain ⟨l, rfl⟩ := M.toCoxeterSystem.wordProd_surjective w
  set z := hn.rep (M.toCoxeterSystem.wordProd l) (n b) with hz
  have hzz : form z z = 1 := by rw [hz, hn.pairing_rep, hn.unit]
  have hzmat : toMat z = (-1 : ℝ) ^ l.length • matProd n (l ++ b :: l.reverse) := by
    rw [hz, toMat_rep_wordProd hn]
    simp [matProd, mul_assoc]
  have hword : M.toCoxeterSystem.wordProd (l ++ b :: l.reverse) =
      M.toCoxeterSystem.wordProd l * M.simple b * (M.toCoxeterSystem.wordProd l)⁻¹ := by
    rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_reverse,
      M.toCoxeterSystem_simple, mul_assoc]
  set u := conjVec Q P z with hu
  have key : ∀ x : ℝ, boundaryAction hn hne
      (M.toCoxeterSystem.wordProd l * M.simple b * (M.toCoxeterSystem.wordProd l)⁻¹)
        (F⁻¹ • realPoint x) = F⁻¹ • realPoint x →
      ∃ a : ℝ, a • (x, (1 : ℝ)) = planeMap (toMat u) (x, 1) := by
    intro x hx
    rw [← hword, boundaryAction_wordProd, FibredBoundary.realPoint, Projectivization.smul_mk,
      Projectivization.smul_mk, Projectivization.mk_eq_mk_iff'] at hx
    obtain ⟨a, ha⟩ := hx
    change a • F.symm (x, 1) = wordMap hn _ (F.symm (x, 1)) at ha
    rw [wordMap_apply] at ha
    refine ⟨(-1) ^ l.length * a, ?_⟩
    rw [hu, toMat_conjVec hPQ, planeMap_mul, planeMap_mul, Module.End.mul_apply,
      Module.End.mul_apply, hQ, hP, planeMap_linMat, planeMap_linMat]
    have hz' : ∀ v, planeMap (toMat z) v =
        (-1 : ℝ) ^ l.length • planeMap (matProd n (l ++ b :: l.reverse)) v := fun v => by
      rw [hzmat]
      refine Prod.ext ?_ ?_ <;> simp [planeMap_apply] <;> ring
    show _ = F (planeMap (toMat z) (F.symm (x, 1)))
    rw [hz', ← ha, smul_smul, map_smul, F.apply_symm_apply]
  have hback : conjVec P Q u = z := toMat_injective (by
    rw [toMat_conjVec hQP, hu, toMat_conjVec hPQ,
      show P * (Q * toMat z * P) * Q = P * Q * toMat z * (P * Q) by simp only [mul_assoc],
      hPQ, one_mul, mul_one])
  rw [rep_conj_simple hn, ← hz, ← hback]
  rcases eq_or_eq_neg_chordNormal hc (by rw [hu, form_conjVec hPQ, hzz]) (key _ h1) (key _ h2)
    with e | e
  · rw [e]
  · have eneg : conjVec P Q (-chordNormal c) = -conjVec P Q (chordNormal c) := toMat_injective (by
      have hneg : ∀ x, toMat (-x) = -toMat x := fun x => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [toMat] <;> ring
      rw [hneg, toMat_conjVec hQP, toMat_conjVec hQP, hneg, Matrix.mul_neg, Matrix.neg_mul])
    rw [e, eneg]
    exact LinearMap.ext fun y => by simp [reflect_apply]

/-- **Rigidity by the turning.**  An isomorphism of cycle groups sending the generators to odd
involutions whose chords, in the chart of `F`, turn by the excess in all is a conjugation after a
dihedral symmetry of the labels. -/
theorem exists_conj_of_turn_eq_excess {r r' : ℕ} [NeZero r] [NeZero r'] (hr : 3 ≤ r)
    (hr' : 3 ≤ r') {α : ZMod r → ℕ} {α' : ZMod r' → ℕ} (hα : ∀ i, 2 ≤ α i)
    (hα' : ∀ i, 2 ≤ α' i) (hA : 2 < ∑ i, (1 - 1 / (α i : ℝ))) {n : ZMod r' → Fin 3 → ℝ}
    (hn : IsMirrorSystem form (cycleCoxeter hr' α' hα') n) {q : Fin 3 → ℝ}
    (hq : q ∈ chamber form n) (hqf : q ∈ future)
    (hcommon : ∀ z, (∀ i, form (n i) z = 0) → z = 0)
    (g : (cycleCoxeter hr α hα).Group ≃* (cycleCoxeter hr' α' hα').Group)
    (hodd : ∀ i, (cycleCoxeter hr' α' hα').toCoxeterSystem.lengthParity
      (g ((cycleCoxeter hr α hα).simple i)) = Multiplicative.ofAdd 1)
    {F : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} (hF : 0 < areaFactor F) {c : ZMod r → ℝ × ℝ}
    (hlt : ∀ i, (c i).1 < (c i).2)
    (hfix : ∀ i, boundaryAction hn ⟨q, hq⟩ (g ((cycleCoxeter hr α hα).simple i))
        (F⁻¹ • realPoint (c i).1) = F⁻¹ • realPoint (c i).1 ∧
      boundaryAction hn ⟨q, hq⟩ (g ((cycleCoxeter hr α hα).simple i))
        (F⁻¹ • realPoint (c i).2) = F⁻¹ • realPoint (c i).2)
    (hs : ∀ i, IsStep (α i) (c i) (c (i + 1)))
    (hsum : ∑ i, turn (c i) (c (i + 1)) = ∑ i, (1 - 1 / (α i : ℝ)) - 2) :
    r = r' ∧ ∃ (w : (cycleCoxeter hr' α' hα').Group) (a : ZMod r'),
      (∀ j : ℕ, g ((cycleCoxeter hr α hα).simple j) =
          w * (cycleCoxeter hr' α' hα').simple (a + j) * w⁻¹ ∧ α' (a + j) = α j) ∨
      ∀ j : ℕ, g ((cycleCoxeter hr α hα).simple j) =
          w * (cycleCoxeter hr' α' hα').simple (a - j) * w⁻¹ ∧ α' (a - j - 1) = α j := by
  have : Fact (1 < r) := ⟨by omega⟩
  have hwalls := fun y (hy : y ∈ future) => exists_two_mirrors hr' hn ⟨q, hq⟩ hcommon hy
  set cs := (cycleCoxeter hr α hα).toCoxeterSystem with hcs
  set cs' := (cycleCoxeter hr' α' hα').toCoxeterSystem with hcs'
  have hsi : ∀ i, (cycleCoxeter hr α hα).simple i = cs.simple i := fun i =>
    (congrFun (cycleCoxeter hr α hα).toCoxeterSystem_simple i).symm
  have hsi' : ∀ b, (cycleCoxeter hr' α' hα').simple b = cs'.simple b := fun b =>
    (congrFun (cycleCoxeter hr' α' hα').toCoxeterSystem_simple b).symm
  have hrefl : ∀ i, ∃ w b, g ((cycleCoxeter hr α hα).simple i) =
      w * (cycleCoxeter hr' α' hα').simple b * w⁻¹ := fun i =>
    exists_eq_conj_simple hn hq hqf hwalls
      (by rw [← map_mul, hsi, cs.simple_mul_simple_self, map_one]) (hodd i)
  obtain ⟨n₀, hn₀, hx₀, -, hcommon₀⟩ := exists_polygon hr α hα hA
  have hrefl' : ∀ b, ∃ a i, g.symm ((cycleCoxeter hr' α' hα').simple b) =
      a * (cycleCoxeter hr α hα).simple i * a⁻¹ := by
    intro b
    refine exists_eq_conj_simple hn₀ hx₀ ⟨by simp [form_apply], by simp⟩
      (fun y hy => exists_two_mirrors hr hn₀ ⟨_, hx₀⟩ hcommon₀ hy)
      (by rw [← map_mul, hsi', cs'.simple_mul_simple_self, map_one]) ?_
    have hcomp : cs'.lengthParity.comp g.toMonoidHom = cs.lengthParity := cs.ext_simple fun i => by
      rw [MonoidHom.comp_apply, cs.lengthParity_simple, ← hsi]
      exact hodd i
    rw [← hcs, ← hcomp, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, g.apply_symm_apply, hsi',
      cs'.lengthParity_simple]
  set P := linMat F.symm.toLinearMap with hP
  set Q := linMat F.toLinearMap with hQ
  have hQP : Q * P = 1 := by
    rw [hP, hQ, ← linMat_mul, ← linMat_one]
    congr 1
    exact LinearMap.ext fun v => F.apply_symm_apply v
  set u : ZMod r → Fin 3 → ℝ := fun i => conjVec P Q (chordNormal (c i)) with hu
  set ξ := conjVec P Q infinityVec with hξ
  have huu : ∀ i, form (u i) (u i) = 1 := fun i => by
    rw [hu, form_conjVec hQP, form_chordNormal_self (hlt i)]
  have huξ : ∀ i, form (u i) ξ < 0 := fun i => by
    rw [hu, hξ, form_conjVec hQP]
    exact form_chordNormal_infinityVec (hlt i)
  have hξ2 : 0 < ξ 2 := conjVec_infinityVec_pos hQP (by
    simpa [hQ, linMat, Matrix.det_fin_two, areaFactor, CrossRatioCocycle.area, mul_comm] using hF)
  have hξξ : form ξ ξ = 0 := by rw [hξ, form_conjVec hQP, form_infinityVec_self]
  have hξ0 : ξ ≠ 0 := fun e => by simp [e] at hξ2
  have hneg : ∀ x ∈ future, form x ξ < 0 := fun x hx => by
    have := form_mul_coord_neg hx hξξ.le hξ0
    exact neg_of_mul_neg_left this hξ2.le
  have hrep : ∀ i, hn.rep (g ((cycleCoxeter hr α hα).simple i)) = reflect form (u i) := fun i =>
    rep_eq_reflect_of_fixed hn ⟨q, hq⟩ F (hlt i) (hrefl i) (hfix i).1 (hfix i).2
  obtain ⟨m, v, k, hpoly, hmrep⟩ :=
    exists_convexPolygon hr hα hA hn ⟨q, hq⟩ hcommon g hrefl
  have hsign : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ m i = ε • u i := fun i => by
    rcases eq_or_eq_neg_of_reflect_eq (hpoly.unit i) (huu i) (by rw [← hmrep, hrep]) with e | e
    · exact ⟨1, Or.inl rfl, by rw [e, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [e, neg_one_smul]⟩
  choose ε hε hmu using hsign
  obtain ⟨hN, hval⟩ := turn_eq_of_sum_eq hA hs hsum
  set t : ZMod r → ℝ := fun i => turn (c i) (c (i + 1)) with ht
  have hα1 : ∀ i, (2 : ℝ) ≤ α i := fun i => by exact_mod_cast hα i
  have hcross : ∀ i, Crosses (c i) (c (i + 1)) ∨ Crosses (c (i + 1)) (c i) := fun i => by
    rcases hs i with e | e
    · exfalso
      have h0 : t i = 0 := by simp only [ht]; rw [← e, Montesinos.Turning.turn_self]
      have e' := (hval i).2 (by
        show ¬t i < 0
        rw [h0]; exact lt_irrefl 0)
      have : 1 / (α i : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (hα1 i)
      rw [show turn (c i) (c (i + 1)) = t i from rfl, h0] at e'
      linarith
    · exact e.1
  -- products and triple products of the normals
  have hprod : ∀ i, form (m i) (m (i + 1)) =
      ε i * ε (i + 1) * (if t i < 0 then cos (π / α i) else -cos (π / α i)) := fun i => by
    rw [hmu i, hmu (i + 1)]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hu, form_conjVec hQP, form_chordNormal_eq_cos (hcross i)]
    split_ifs with h
    · rw [(hval i).1 h, mul_neg, cos_neg, mul_one_div]; ring
    · rw [(hval i).2 h, mul_sub, mul_one, cos_pi_sub, mul_one_div]; ring
  have hord : ∀ i, (t i < 0 → 0 < form ξ (cross (u i) (u (i + 1)))) ∧
      (¬t i < 0 → form ξ (cross (u i) (u (i + 1))) < 0) := fun i => by
    rw [hξ, hu, form_conjVec_cross hQP, form_infinityVec_cross]
    have hd : 0 < ((c i).1 - (c i).2) * ((c (i + 1)).1 - (c (i + 1)).2) :=
      mul_pos_of_neg_of_neg (sub_neg.2 (hlt i)) (sub_neg.2 (hlt (i + 1)))
    have htn : t i < 0 ↔ (c (i + 1)).1 < (c i).1 := Montesinos.Turning.turn_neg_iff (hs i)
    refine ⟨fun h => div_pos ?_ hd, fun h => div_neg_of_neg_of_pos ?_ hd⟩
    · rcases hcross i with e | e
      · exact absurd (htn.1 h) e.1.not_gt
      · linarith [e.1, e.2.2]
    · rcases hcross i with e | e
      · linarith [e.1, e.2.2]
      · exact absurd (htn.2 e.1) h
  have hcm : ∀ i, form ξ (cross (m i) (m (i + 1))) =
      ε i * ε (i + 1) * form ξ (cross (u i) (u (i + 1))) := fun i => by
    rw [hmu i, hmu (i + 1), cross_smul_smul, map_smul, smul_eq_mul]
  have hεε : ∀ i, ε i * ε (i + 1) = 1 ∨ ε i * ε (i + 1) = -1 := fun i => by
    rcases hε i with e | e <;> rcases hε (i + 1) with e' | e' <;> simp [e, e']
  have hcos : ∀ i, cross (m i) (m (i + 1)) ∈ future ∨ -cross (m i) (m (i + 1)) ∈ future :=
    fun i => smul_mem_future (by
      rw [form_cross_self, hpoly.unit, hpoly.unit, hprod]
      have h1 : cos (π / α i) ^ 2 < 1 := by
        have hp : 0 < π / (α i : ℝ) := div_pos pi_pos (by linarith [hα1 i])
        have hlt' : π / (α i : ℝ) < π := div_lt_self pi_pos (by linarith [hα1 i])
        nlinarith [sin_pos_of_pos_of_lt_pi hp hlt', sin_sq_add_cos_sq (π / (α i : ℝ))]
      rcases hεε i with e | e <;> rw [e] <;> split_ifs <;> linarith)
  have hk : ∀ i, k i = 1 := by
    rcases hpoly.sense hr with hz | hz
    · intro i
      have hneg' : form ξ (cross (m i) (m (i + 1))) < 0 := by
        rcases hcos i with h | h
        · rw [form_comm]; exact hneg _ h
        · have := h.2; simp only [Pi.neg_apply] at this; linarith [hz i]
      rw [hcm] at hneg'
      have hp : form (m i) (m (i + 1)) = -cos (π / α i) := by
        rw [hprod]
        split_ifs with h
        · rcases hεε i with e | e <;> rw [e] at hneg' ⊢
          · linarith [(hord i).1 h]
          · ring
        · rcases hεε i with e | e <;> rw [e] at hneg' ⊢
          · ring
          · linarith [(hord i).2 h]
      rw [hpoly.angle, neg_inj] at hp
      have hαp : (0 : ℝ) < α i := by linarith [hα1 i]
      have hki : (k i : ℝ) < α i := by exact_mod_cast (hpoly.mem_Ioo i).2
      have e := injOn_cos (Set.mem_Icc.2 ⟨by positivity, by
          rw [div_le_iff₀ hαp]; nlinarith [pi_pos]⟩)
        (Set.mem_Icc.2 ⟨by positivity, div_le_self pi_pos.le (by linarith [hα1 i])⟩) hp
      rw [div_left_inj' hαp.ne', mul_eq_right₀ pi_ne_zero] at e
      exact_mod_cast e
    · exfalso
      have hflip : ∀ i, (t i < 0 → ε i * ε (i + 1) = 1) ∧
          (¬t i < 0 → ε i * ε (i + 1) = -1) := fun i => by
        have hpos' : 0 < form ξ (cross (m i) (m (i + 1))) := by
          rcases hcos i with h | h
          · linarith [h.2, hz i]
          · have := hneg _ h
            rw [map_neg, LinearMap.neg_apply, form_comm] at this
            linarith
        rw [hcm] at hpos'
        refine ⟨fun h => (hεε i).resolve_right fun e => ?_,
          fun h => (hεε i).resolve_left fun e => ?_⟩ <;> rw [e] at hpos'
        · linarith [(hord i).1 h]
        · linarith [(hord i).2 h]
      set N := {i | t i < 0} with hNdef
      have hNc : Nᶜ.ncard = r - 2 := by
        rw [Set.ncard_compl, Nat.card_zmod, hN]
      by_cases hr3 : r = 3
      · subst hr3
        obtain ⟨i, hi⟩ := Set.ncard_eq_one.1 (show Nᶜ.ncard = 1 from hNc)
        have hother : ∀ j, j ≠ i → t j < 0 := fun j hj => by
          by_contra h
          exact hj (by simpa [hi] using (show j ∈ Nᶜ from h))
        have a := (hflip i).2 (show i ∈ Nᶜ by rw [hi]; rfl)
        have b := (hflip (i + 1)).1 (hother _ (add_one_ne_self i))
        have c' := (hflip (i + 1 + 1)).1 (hother _ (add_two_ne_self hr i))
        have h3 : ∀ x : ZMod 3, x + 1 + 1 + 1 = x := by decide
        rw [h3] at c'
        have hsq : ∀ x, ε x * ε x = 1 := fun x => by rcases hε x with e | e <;> simp [e]
        nlinarith [hsq i, hsq (i + 1), hsq (i + 1 + 1)]
      have hr4 : 4 ≤ r := by omega
      have hSadj : ∀ i j, ε i = 1 → ε j = 1 → j = i ∨ j = i + 1 ∨ i = j + 1 := by
        intro i j hi hj
        by_contra hcon
        simp only [not_or] at hcon
        obtain ⟨hji, hji1, hij1⟩ := hcon
        have hc := hpoly.far i j hji hji1 hij1
        set p := m j - form (m i) (m j) • m i with hp
        have hpp : form p p ≤ 0 := by
          simp only [hp, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
            hpoly.unit, form_comm (m j) (m i)]
          nlinarith
        have ha : 0 < form p (v i) := by
          have h' := hpoly.pos j i (Ne.symm hji) (Ne.symm hji1)
          simp [hp, hpoly.orth_left i, h']
        have hb : form p ξ < 0 := by
          have a1 : form (m i) ξ < 0 := by rw [hmu i, hi, one_smul]; exact huξ i
          have a2 : form (m j) ξ < 0 := by rw [hmu j, hj, one_smul]; exact huξ j
          simp only [hp, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          nlinarith
        set e := -form p ξ / (2 * form p (v i)) with he
        have he0 : 0 < e := div_pos (neg_pos.2 hb) (by linarith)
        have hw : ξ + e • v i ∈ future := by
          refine ⟨?_, ?_⟩
          · have h1 := (hpoly.mem_future i).1
            have h2 := hneg _ (hpoly.mem_future i)
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hξξ, form_comm ξ (v i)]
            nlinarith [mul_pos he0 he0]
          · have h1 := (hpoly.mem_future i).2
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            positivity
        have hp0 : p ≠ 0 := fun e' => by simp [e'] at ha
        have := form_mul_form_pos hpp hp0 (hpoly.mem_future i) hw
        rw [map_add, map_smul, smul_eq_mul, he, div_mul_eq_mul_div,
          mul_div_mul_right _ _ ha.ne'] at this
        nlinarith
      obtain ⟨a, b, hab⟩ := exists_two_changes hr4 (fun i => ε i = 1) hSadj
      have hsub : Nᶜ ⊆ {a, b} := fun i hi => by
        have e := (hflip i).2 hi
        refine hab i ?_
        rcases hε i with h | h <;> rcases hε (i + 1) with h' | h' <;> rw [h, h'] at e ⊢ <;>
          norm_num at e <;> norm_num
      have hle : Nᶜ.ncard ≤ 2 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by
        refine (Set.ncard_insert_le _ _).trans ?_
        simp)
      obtain rfl : r = 4 := by omega
      have hnn : ∀ i, form (m i) (m (i + 1)) = cos (π / α i) := fun i => by
        rw [hprod]
        split_ifs with h
        · rw [(hflip i).1 h, one_mul]
        · rw [(hflip i).2 h]; ring
      have hcos0 : ∀ i, α i = 2 := fun i => by
        by_contra hne
        have h3 : (3 : ℝ) ≤ α i := by
          have := hα i
          exact_mod_cast (by omega : 3 ≤ α i)
        have hp : 0 < π / (α i : ℝ) := by positivity
        have hlt' : π / (α i : ℝ) < π / 2 := div_lt_div_of_pos_left pi_pos two_pos (by linarith)
        have hzero := hpoly.form_eq_zero_of_nonneg (fun j => by
          rw [hnn]
          have hj : π / (α j : ℝ) ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le two_pos (hα1 j)
          exact cos_nonneg_of_neg_pi_div_two_le_of_le (le_trans (by linarith [pi_pos])
            (div_nonneg pi_pos.le (Nat.cast_nonneg _))) hj) i
        rw [hnn] at hzero
        exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt'⟩).ne' hzero
      simp only [hcos0, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hA
      norm_num at hA
  obtain ⟨w, σ, -, hconj, hrr, a, hside⟩ := exists_dihedral_of_angles_eq_one hr hr' hα hα' hn
    ⟨q, hq, hqf⟩ g hpoly hk hmrep hrefl hrefl'
  refine ⟨hrr, w⁻¹, a, ?_⟩
  rcases hside with h | h
  · exact Or.inl fun j => ⟨by rw [hconj, (h j).1, inv_inv], (h j).2⟩
  · exact Or.inr fun j => ⟨by rw [hconj, (h j).1, inv_inv], (h j).2⟩

end PolygonPlane

end
