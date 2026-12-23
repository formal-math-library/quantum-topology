import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Closure
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Cluster
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Levels

/-!
# Strand systems read off in blocks of letters

A strand system whose points change their order, between chosen times, as the letters of a block of
far apart letters prescribe, with the front strand of each letter on the higher level, gives the
closed link of the word made of the blocks.

## Main results

* `Canon.StrandSystem.isIsotopic_closedLink_of_blocks`: the criterion.
-/

noncomputable section

open Set Function

namespace Canon

namespace BraidWord

open BraidGroup

variable {n : ℕ}

/-- The position in front at a letter. -/
def frontPlace (l : Fin (n - 1) × Bool) : Fin n := if l.2 then right l.1 else left l.1

/-- The position behind at a letter. -/
def backPlace (l : Fin (n - 1) × Bool) : Fin n := if l.2 then left l.1 else right l.1

/-- Inside a block of far apart letters the two positions of a letter are untouched before it. -/
lemma bottom_take_frontPlace {v : BraidWord n} (hv : v.IsApart) (i : Fin v.length) :
    Layer.bottom (Layer.ofWord (v.take i)) (frontPlace (v.get i)) = frontPlace (v.get i) ∧
      Layer.bottom (Layer.ofWord (v.take i)) (backPlace (v.get i)) = backPlace (v.get i) := by
  have key : ∀ l ∈ v.take i,
      (l.1 : ℕ) + 2 ≤ (v.get i).1 ∨ ((v.get i).1 : ℕ) + 2 ≤ l.1 := fun l hl => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hl
    have hki : k < i := by simp at hk; omega
    rw [List.getElem_take]
    exact List.pairwise_iff_getElem.1 hv k i (hki.trans i.isLt) i.isLt hki
  simp only [Layer.bottom_ofWord]
  constructor <;> refine perm_track_apply_of_notTouched _ fun l hl => ?_ <;>
    obtain h | h := key l hl <;>
    simp only [frontPlace, backPlace] <;> split_ifs <;>
    simp only [ne_eq, Fin.ext_iff, left, right] <;> omega

/-- From the top of a layer until shortly before its middle the strands keep their order. -/
lemma strandX_lt_strandX (w : BraidWord n) {k : ℕ} (hk : k ≤ w.length) {u : ℝ}
    (hu : u ∈ Ico (k : ℝ) (k + 1 / 2)) {a b : Fin n}
    (h : Layer.bottom (Layer.ofWord (w.take k)) a < Layer.bottom (Layer.ofWord (w.take k)) b) :
    strandX w a u < strandX w b u := by
  by_contra hle
  have hab : a ≠ b := fun e => h.ne (by rw [e])
  have hk' : strandX w a k < strandX w b k := by
    have e := fun p => congrArg Prod.fst (track_point_natCast w hk p)
    simp only [track, StrandSystem.base] at e
    simp only [Layer.bottom_ofWord] at h
    rw [e, e]
    simpa using h
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc' hu.1
    ((contDiff_strandX w b).continuous.sub (contDiff_strandX w a).continuous).continuousOn
    (show (0 : ℝ) ∈ Icc (strandX w b u - strandX w a u) (strandX w b k - strandX w a k) from
      ⟨sub_nonpos.2 (not_lt.1 hle), (sub_pos.2 hk').le⟩)
  obtain ⟨j, rfl, -⟩ := strandX_eq_imp w hab (sub_eq_zero.1 hv0).symm
  have h₁ : (k : ℝ) < ((j : ℕ) + 1 : ℕ) := by push_cast; linarith [hv.1]
  have h₂ : ((j : ℕ) : ℝ) < k := by linarith [hv.2, hu.2]
  rw [Nat.cast_lt] at h₁ h₂
  omega

end BraidWord

namespace StrandSystem

open BraidGroup BraidWord

variable {n : ℕ}

/-- A strand system that between chosen times passes blocks of far apart letters, the front strand
of each letter on the higher level, gives the closed link of the word of the blocks. -/
theorem isIsotopic_closedLink_of_blocks (P : StrandSystem n) {m : ℕ} {τ : Fin (m + 1) → ℝ}
    (hτ : StrictMono τ) (h0 : τ 0 = 0) (h1 : τ (Fin.last m) = 1) (B : Fin m → BraidWord n)
    {h : Fin m → Fin n → ℝ} (hh : ∀ k, Injective (h k)) (hP : P.HasLevels τ h)
    (r : Fin (m + 1) → Equiv.Perm (Fin n))
    (hr : ∀ i p q, r i p < r i q → (P.point p (τ i)).1 < (P.point q (τ i)).1)
    (hB : ∀ k, (B k).IsApart)
    (hstep : ∀ k, r k.succ = Layer.bottom (Layer.ofWord (B k)) * r k.castSucc)
    (hfront : ∀ k, ∀ l ∈ B k, h k ((r k.castSucc).symm (backPlace l)) <
      h k ((r k.castSucc).symm (frontPlace l))) :
    P.toLink.IsIsotopic (closedLink (List.ofFn B).flatten) := by
  set w : BraidWord n := (List.ofFn B).flatten with hw
  let pre : ℕ → BraidWord n := fun i => ((List.ofFn B).take i).flatten
  have hpre0 : pre 0 = [] := rfl
  have hpreS : ∀ k : Fin m, pre ((k : ℕ) + 1) = pre k ++ B k := fun k => by
    simp [pre, List.take_add_one]
  have hsplit : ∀ i, w = pre i ++ ((List.ofFn B).drop i).flatten := fun i => by
    rw [← List.flatten_append, List.take_append_drop]
  have hpre_le : ∀ i, (pre i).length ≤ w.length := fun i => by
    conv_rhs => rw [hsplit i]
    simp
  have hpre_mono : ∀ {i j : ℕ}, i ≤ j → (pre i).length ≤ (pre j).length := fun {i j} hij => by
    have : (pre i).length ≤ (((List.ofFn B).take j).take i).flatten.length +
        (((List.ofFn B).take j).drop i).flatten.length := by
      rw [List.take_take, min_eq_left hij]
      exact Nat.le_add_right _ _
    rwa [← List.length_append, ← List.flatten_append, List.take_append_drop] at this
  have htake : ∀ i, w.take (pre i).length = pre i := fun i => by
    conv_lhs => arg 2; rw [hsplit i]
    rw [List.take_left]
  -- positions after the blocks
  have hpos : ∀ i : Fin (m + 1), Layer.bottom (Layer.ofWord (pre i)) * r 0 = r i := by
    intro i
    induction i using Fin.induction with
    | zero => rw [Fin.val_zero, hpre0]; exact one_mul _
    | succ k ih =>
      rw [Fin.val_succ, hpreS, hstep, ← ih, ← mul_assoc, Fin.val_castSucc]
      congr 1
      simp only [Layer.ofWord, List.map_append]
      exact Layer.bottom_append _ _
  have hlast : pre m = w := by simp [pre, hw, List.take_of_length_le]
  -- the permutation of the system
  have hperm : ∀ p, r (Fin.last m) p = r 0 (P.perm p) := by
    have hmono : StrictMono fun x => r 0 (P.perm ((r (Fin.last m)).symm x)) := fun x y hxy => by
      by_contra hle
      have hlt := hr (Fin.last m) _ _ (show r (Fin.last m) ((r (Fin.last m)).symm x) <
        r (Fin.last m) ((r (Fin.last m)).symm y) by simpa using hxy)
      rcases (not_lt.1 hle).eq_or_lt with e | hlt'
      · exact hxy.ne' ((r (Fin.last m)).symm.injective (P.perm.injective ((r 0).injective e)))
      · have h' := hr 0 _ _ hlt'
        rw [h0, ← P.point_add_one, ← P.point_add_one, zero_add] at h'
        rw [h1] at hlt
        exact lt_irrefl _ (hlt.trans h')
    intro p
    have hid := (hmono.range_inj strictMono_id).1 (by
      rw [range_id]
      exact ((r 0).surjective.comp (P.perm.surjective.comp
        (r (Fin.last m)).symm.surjective)).range_eq)
    simpa using (congrFun hid (r (Fin.last m) p)).symm
  have hCperm : ∀ p, w.closedSystem.perm p = Layer.bottom (Layer.ofWord w) p := fun p => by
    rw [Layer.bottom_ofWord]
    rfl
  let Q : StrandSystem n :=
    { perm := P.perm
      point := fun p => w.closedSystem.point (r 0 p)
      contDiff := fun p => w.closedSystem.contDiff _
      point_add_one := fun p t => by
        rw [w.closedSystem.point_add_one, hCperm, ← hperm, ← hlast]
        rw [← hpos (Fin.last m), Fin.val_last]
        rfl
      injective := fun t => (w.closedSystem.injective t).comp (r 0).injective }
  refine (Link.IsIsotopic.trans (?_ : P.toLink.IsIsotopic Q.toLink)
    (w.closedSystem.isIsotopic_relabel Q (r 0) fun _ _ => rfl).symm)
  -- the times
  set L : ℝ := (w.length : ℝ) + 1 with hL
  have hL0 : 0 < L := w.succ_length_pos
  let ε : Fin (m + 1) → ℝ := fun i => (i : ℕ) / (2 * ((m : ℝ) + 1))
  have hε0 : ∀ i, 0 ≤ ε i := fun i => by positivity
  have hε : ∀ i, ε i < 1 / 2 := fun i => by
    have h₁ : ((i : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast i.isLt
    push_cast at h₁
    simp only [ε]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  let σ : Fin (m + 1) → ℝ := fun i =>
    if i = Fin.last m then 1 else (((pre i).length : ℝ) + ε i) / L
  have hσlt : ∀ i : Fin (m + 1), ((pre i).length : ℝ) + ε i < L := fun i => by
    have : ((pre i).length : ℝ) ≤ w.length := by exact_mod_cast hpre_le i
    linarith [hε i]
  have hσ : StrictMono σ := fun i j hij => by
    have hi : i ≠ Fin.last m := (hij.trans_le (Fin.le_last j)).ne
    simp only [σ, if_neg hi]
    split_ifs
    · exact (div_lt_one hL0).2 (hσlt i)
    · refine div_lt_div_of_pos_right (add_lt_add_of_le_of_lt
        (by exact_mod_cast hpre_mono (Fin.le_def.1 hij.le)) ?_) hL0
      exact div_lt_div_of_pos_right (by exact_mod_cast (Fin.lt_def.1 hij)) (by positivity)
  have hσ0 : σ 0 = 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact absurd (h1.symm.trans h0) one_ne_zero
    · have : (0 : Fin (m + 1)) ≠ Fin.last m := fun e => by
        have := congrArg Fin.val e
        simp at this
        omega
      simp [σ, this, ε, hpre0]
  have hσ1 : σ (Fin.last m) = 1 := by simp [σ]
  have hσmem : ∀ i, σ i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨hσ0 ▸ hσ.monotone (Fin.zero_le i), hσ1 ▸ hσ.monotone (Fin.le_last i)⟩
  -- the orders at these times
  have hQx : ∀ i p q, r i p < r i q → (Q.point p (σ i)).1 < (Q.point q (σ i)).1 := by
    intro i p q hpq
    rcases eq_or_ne i (Fin.last m) with rfl | hi
    · simp only [Q, hσ1, closedSystem_point w _ (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp), track,
        one_mul, ← Layer.x_ofWord]
      rw [Layer.x_below _ _ (by simp [Layer.ofWord]), Layer.x_below _ _ (by simp [Layer.ofWord]),
        ← hlast]
      have hp := congrArg (· p) (hpos (Fin.last m))
      have hq := congrArg (· q) (hpos (Fin.last m))
      simp only [Fin.val_last, Equiv.Perm.mul_apply] at hp hq
      rw [hp, hq]
      simpa using hpq
    · simp only [Q, closedSystem_point w _ (hσmem i), track]
      simp only [σ, if_neg hi, ← hL, div_mul_cancel₀ _ hL0.ne']
      refine strandX_lt_strandX w (hpre_le i) ⟨by linarith [hε0 i], by linarith [hε i]⟩ ?_
      rwa [htake, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, hpos]
  refine P.isIsotopic_of_levels Q rfl hτ hσ h0 h1 hσ0 hσ1 hh hP ⟨fun i p q e => ?_,
    fun k t ht p q hpq e => ?_⟩ fun i p q hlt => hQx i p q ?_
  · rcases lt_trichotomy (r i p) (r i q) with h' | h' | h'
    · exact absurd e (hQx i p q h').ne
    · exact (r i).injective h'
    · exact absurd e.symm (hQx i q p h').ne
  · have htm : t ∈ Icc (0 : ℝ) 1 :=
      ⟨(hσmem _).1.trans ht.1.le, ht.2.le.trans (hσmem _).2⟩
    simp only [Q, closedSystem_point w _ htm, track, ← hL] at e ⊢
    obtain ⟨j, hj, hab⟩ := strandX_eq_imp w ((r 0).injective.ne hpq) e
    have hk : (k.castSucc : Fin (m + 1)) ≠ Fin.last m := (Fin.castSucc_lt_last k).ne
    have hlo : (pre k).length ≤ (j : ℕ) := by
      have h₁ := ht.1
      simp only [σ, if_neg hk, Fin.val_castSucc, div_lt_iff₀ hL0, hj] at h₁
      have : ((pre k).length : ℝ) < ((j : ℕ) + 1 : ℕ) := by
        push_cast
        linarith [hε0 k.castSucc]
      rw [Nat.cast_lt] at this
      omega
    have hhi : (j : ℕ) < (pre ((k : ℕ) + 1)).length := by
      have h₂ := ht.2
      rcases eq_or_ne k.succ (Fin.last m) with e' | e'
      · have : (k : ℕ) + 1 = m := by simpa [Fin.ext_iff] using e'
        rw [this, hlast]
        exact j.isLt
      · simp only [σ, if_neg e', Fin.val_succ, lt_div_iff₀ hL0, hj] at h₂
        have : ((j : ℕ) : ℝ) < (pre ((k : ℕ) + 1)).length := by linarith [hε k.succ]
        exact_mod_cast this
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hlo
    have hlt : i < (B k).length := by
      rw [hpreS, List.length_append] at hhi
      omega
    have hw' : w = pre k ++ (B k ++ ((List.ofFn B).drop ((k : ℕ) + 1)).flatten) := by
      rw [← List.append_assoc, ← hpreS]
      exact hsplit _
    have hget : w.get j = (B k).get ⟨i, hlt⟩ := by
      simp only [List.get_eq_getElem]
      conv_lhs => rw [List.getElem_of_eq hw']
      rw [List.getElem_append_right hlo, List.getElem_append_left (by omega)]
      simp [hi]
    have hposj : ∀ x, posAbove w j (r 0 x) =
        Layer.bottom (Layer.ofWord ((B k).take i)) (r k.castSucc x) := fun x => by
      have : w.take j = pre k ++ (B k).take i := by
        conv_lhs => arg 2; rw [hw']
        rw [hi, List.take_length_add_append, List.take_append_of_le_length hlt.le]
      rw [posAbove, this, Layer.ofWord, List.map_append]
      rw [show Layer.bottom (_ ++ _) = _ from Layer.bottom_append _ _, ← hpos k.castSucc,
        Fin.val_castSucc]
      rfl
    obtain ⟨hF, hG⟩ := bottom_take_frontPlace (hB k) ⟨i, hlt⟩
    have hplace : ∀ x, r 0 x = frontStrand w j →
        x = (r k.castSucc).symm (frontPlace (w.get j)) := by
      intro x hx
      rw [frontStrand, Equiv.eq_symm_apply, hposj] at hx
      rw [Equiv.eq_symm_apply]
      refine (Layer.bottom (Layer.ofWord ((B k).take i))).injective ?_
      rw [hx, hget]
      exact hF.symm
    have hplace' : ∀ x, r 0 x = backStrand w j →
        x = (r k.castSucc).symm (backPlace (w.get j)) := by
      intro x hx
      rw [backStrand, Equiv.eq_symm_apply, hposj] at hx
      rw [Equiv.eq_symm_apply]
      refine (Layer.bottom (Layer.ofWord ((B k).take i))).injective ?_
      rw [hx, hget]
      exact hG.symm
    have hfr := hfront k (w.get j) (hget ▸ List.get_mem (B k) ⟨i, hlt⟩)
    have hy := (strand_middle w j).2.1
    rw [← hj] at hy
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [← hplace p ha, ← hplace' q hb] at hfr
      rw [ha, hb]
      exact mul_pos (by linarith) (by linarith)
    · rw [← hplace' p ha, ← hplace q hb] at hfr
      rw [ha, hb]
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · rcases lt_trichotomy (r i p) (r i q) with h' | h' | h'
    · exact h'
    · rw [(r i).injective h'] at hlt
      exact absurd hlt (lt_irrefl _)
    · exact absurd hlt (hr i q p h').not_gt

end StrandSystem

end Canon
