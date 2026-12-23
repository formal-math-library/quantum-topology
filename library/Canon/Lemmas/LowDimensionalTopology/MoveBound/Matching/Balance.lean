/-
Functions on chords that are equal on parallel chords of one sign.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Ladder
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Potential

/-!
# Balancing along the strips

Let a function on the chords change its sign with the end, and let its signed sums along two paths
side by side agree.  Then the differences across the strips have sum zero round every cycle, so they
come from a function on the points: after adding its differences along the chords, parallel chords
of one sign have equal values.

## Main results

* `LowDimensionalTopology.Matching.Sheet.exists_balancing`.
-/

namespace LowDimensionalTopology.Matching.Sheet

open Finset

variable {n : ℕ} {R : Rim n} {S : Sheet R}

/-- **Balancing.** -/
theorem exists_balancing [NeZero n] (hgap : S.NoGapChord) {σ : Fin n × ℤ → Bool}
    (hσ : ∀ k, ∀ x ∈ S.pts, ∀ y, S.mate k (.inl x) = .inl y → σ y = !σ x)
    (H : ZMod n → Fin n × ℤ → ℤ)
    (hH : ∀ k, ∀ x ∈ S.pts, ∀ y, S.mate k (.inl x) = .inl y → H k y = -H k x)
    (hΦ : ∀ (m : ℕ) (P Q : S.Path m), P.IsBeside Q →
      (cond (σ (P.pt 0)) 1 (-1)) * ∑ i, H (P.level i) (P.pt i) =
        (cond (σ (Q.pt 0)) 1 (-1)) * ∑ i, H (Q.level i) (Q.pt i)) :
    ∃ q : Fin n × ℤ → ℤ, ∀ k, ∀ x ∈ S.pts, ∀ x' ∈ S.pts, x'.1 = x.1 → σ x' = σ x → ∀ y y',
      S.mate k (.inl x) = .inl y → S.mate k (.inl x') = .inl y' → y'.1 = y.1 →
        H k x + q x - q y = H k x' + q x' - q y' := by
  classical
  -- the strips, each at its positive end
  let E := {e : ZMod n × {x // x ∈ S.pts} // σ e.2 = true ∧
    ∃ x' y : Fin n × ℤ, S.IsSignSucc σ e.2 x' ∧ S.IsParallel e.1 (.inl e.2) (.inl x') ∧
      S.mate e.1 (.inl e.2) = .inl y}
  choose sn far hsn hpar hfar using fun e : E => e.2.2
  have hcycle : ∀ (m : ℕ) (c : Fin (m + 1) → E) (fw : Fin (m + 1) → Bool), Function.Injective c →
      Function.Injective (fun i => if fw i then (c i).1.2.1 else far (c i)) →
      (∀ i, (if fw i then far (c i) else (c i).1.2.1) =
        (if fw (i + 1) then (c (i + 1)).1.2.1 else far (c (i + 1)))) →
      ∑ i, (if fw i then H (c i).1.1 (sn (c i)) - H (c i).1.1 (c i).1.2.1
        else -(H (c i).1.1 (sn (c i)) - H (c i).1.1 (c i).1.2.1)) = 0 := by
    intro m c fw hinj htail hjoin
    let t : Fin (m + 1) → Fin n × ℤ := fun i => if fw i then (c i).1.2.1 else far (c i)
    have hσfar : ∀ e : E, σ (far e) = false := fun e => by
      rw [hσ _ _ e.1.2.2 _ (hfar e), e.2.1]; rfl
    have hσt : ∀ i, σ (t i) = fw i := fun i => by
      cases h : fw i <;> simp [t, h, (c i).2.1, hσfar]
    have hfarmem : ∀ e : E, far e ∈ S.pts := fun e => (R.inl_mem_levelPts S.pts e.1.1).1
      (hfar e ▸ S.mate_mem _ _ ((R.inl_mem_levelPts S.pts _).2 e.1.2.2))
    have hback : ∀ e : E, S.mate e.1.1 (.inl (far e)) = .inl e.1.2.1 := fun e => by
      rw [← hfar e, S.mate_mate _ _ ((R.inl_mem_levelPts S.pts _).2 e.1.2.2)]
    have hhead : ∀ i, S.mate (c i).1.1 (.inl (t i)) = .inl (t (i + 1)) := fun i => by
      show _ = Sum.inl (if fw (i + 1) then _ else _)
      rw [← hjoin i]
      cases h : fw i <;> simp [t, h, hfar, hback]
    have hflipfw : ∀ i, fw (i + 1) = !fw i := fun i => by
      rw [← hσt, ← hσt]
      refine hσ _ _ ?_ _ (hhead i)
      cases h : fw i <;> simp [t, h, (c i).1.2.2, hfarmem]
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := by
      refine ⟨m - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero ?_)).symm⟩
      rintro rfl
      have := hflipfw 0
      rw [show (0 : Fin 1) + 1 = 0 from Subsingleton.elim _ _] at this
      exact Bool.not_ne_self _ this.symm
    have hne : ∀ i, (c i).1.1 ≠ (c (i + 1)).1.1 := fun i e => by
      have hi : c i = c (i + 1) := by
        refine Subtype.ext (Prod.ext e (Subtype.ext ?_))
        have := hjoin i
        rw [hflipfw i] at this
        cases h : fw i <;> simp only [h, Bool.not_false, Bool.not_true, if_true,
          Bool.false_eq_true, if_false] at this
        · exact this
        · have h' := hback (c i)
          rw [e, this, hback (c (i + 1))] at h'
          exact (Sum.inl_injective h').symm
      have h1 := left_eq_add.1 (hinj hi)
      have := congrArg Fin.val h1
      rw [Fin.val_zero, Fin.val_one] at this
      omega
    have hsucc : ∀ i, ∃ u, S.IsSignSucc σ (t i) u ∧
        S.IsParallel (c i).1.1 (.inl (t i)) (.inl u) ∧
        (if fw i then H (c i).1.1 (sn (c i)) - H (c i).1.1 (c i).1.2.1
          else -(H (c i).1.1 (sn (c i)) - H (c i).1.1 (c i).1.2.1)) =
          H (c i).1.1 u - H (c i).1.1 (t i) := by
      intro i
      cases h : fw i
      · obtain ⟨y', h₁, h₂⟩ := (hsn (c i)).mate hgap hσ (c i).1.2.2 (hpar (c i)) (hfar (c i))
        refine ⟨y', by simpa [t, h] using h₂, ?_, ?_⟩
        · have hsm := (R.inl_mem_levelPts S.pts (c i).1.1).2 (hsn (c i)).1
          have e₂ : S.mate (c i).1.1 (.inl y') = .inl (sn (c i)) := by
            rw [← h₁, S.mate_mate _ _ hsm]
          simp only [t, h, Bool.false_eq_true, if_false, IsParallel, hback, e₂]
          exact (site_eq_inl_iff.2 ⟨_, by rw [← (hsn (c i)).2.1]⟩).symm
        · simp only [t, h, Bool.false_eq_true, if_false,
            hH _ _ (c i).1.2.2 _ (hfar (c i)), hH _ _ (hsn (c i)).1 _ h₁]
          ring
      · exact ⟨sn (c i), by simpa [t, h] using hsn (c i), by simpa [t, h] using hpar (c i),
          by simp [t, h]⟩
    choose w hw hwpar hval using hsucc
    obtain ⟨P, Q, hP, hPl, hQl, hQ⟩ := exists_ladder_of_cycle hgap hσ t (fun i => (c i).1.1)
      (fun i => by cases h : fw i <;> simp [t, h, (c i).1.2.2, hfarmem])
      htail hhead hne fun i => ⟨w i, hw i, hwpar i⟩
    have hQpt : ∀ i, Q.pt i = w i := fun i => (hQ i).right_unique (hw i)
    have key := Path.eq_of_ladder hgap hσ
      (fun P : S.Path r => (cond (σ (P.pt 0)) 1 (-1)) * ∑ i, H (P.level i) (P.pt i)) (hΦ r) P Q
      (fun i => by rw [hQl, hPl]) (fun i => hP ▸ (hQ i).2.1)
      (fun i => hP ▸ (hQ i).2.2.1 ▸ (hQ i).2.2.2.1)
      (fun i z hz hzg h₁ h₂ => by
        rw [hP] at hzg h₁
        rw [(hQ i).2.2.1] at h₁ h₂ ⊢
        exact (hQ i).2.2.2.2 z hz hzg h₁ h₂)
    simp only [hP, hPl, hQl, hQpt, (hw 0).2.2.1] at key
    rw [sum_congr rfl fun i _ => hval i, sum_sub_distrib, sub_eq_zero]
    refine (mul_left_cancel₀ ?_ key).symm
    cases σ (t 0) <;> decide
  obtain ⟨π, hπ⟩ := LowDimensionalTopology.exists_potential (fun e : E => e.1.2.1) far
    (fun e => H e.1.1 (sn e) - H e.1.1 e.1.2.1) hcycle
  -- the function on the points
  let T : Fin n × ℤ → Finset (Fin n × ℤ) := fun x => S.pts.filter fun u =>
    u.1 = x.1 ∧ σ u = σ x ∧ (u = x ∨ IsBeyond (σ x) x u)
  let q : Fin n × ℤ → ℤ := fun x => -∑ u ∈ T x, π u
  have hstep : ∀ x x', x ∈ S.pts → S.IsSignSucc σ x x' → q x' - q x = π x := by
    intro x x' hx h
    have hT : T x = insert x (T x') := by
      ext u
      simp only [T, mem_filter, mem_insert, h.2.1, h.2.2.1]
      refine ⟨fun ⟨hu, hug, hus, huo⟩ => huo.imp_right fun hbe =>
        ⟨hu, hug, hus, (em (u = x')).imp_right fun hne => ?_⟩, ?_⟩
      · rcases isBeyond_or (b := σ x) (hug.trans h.2.1.symm) hne with c | c
        · exact c
        · have := h.2.2.2.2 u hu hug hbe c
          rw [hus] at this
          exact absurd this (by cases σ x <;> decide)
      · rintro (rfl | ⟨hu, hug, hus, rfl | hbe⟩)
        · exact ⟨hx, rfl, rfl, Or.inl rfl⟩
        · exact ⟨hu, hug, hus, Or.inr h.2.2.2.1⟩
        · exact ⟨hu, hug, hus, Or.inr (h.2.2.2.1.trans hbe)⟩
    have hnot : x ∉ T x' := fun hmem => by
      simp only [T, mem_filter, h.2.2.1] at hmem
      rcases hmem.2.2.2 with e | e
      · exact not_isBeyond_self _ _ (e ▸ h.2.2.2.1)
      · exact h.2.2.2.1.asymm e
    simp only [q, hT, sum_insert hnot]
    ring
  refine ⟨q, ?_⟩
  -- one step, at a positive point
  have hone : ∀ k x x' y y', x ∈ S.pts → σ x = true → S.IsSignSucc σ x x' →
      S.mate k (.inl x) = .inl y → S.mate k (.inl x') = .inl y' → y'.1 = y.1 →
      H k x + q x - q y = H k x' + q x' - q y' := by
    intro k x x' y y' hx hsx h e e' hg
    have hp : S.IsParallel k (.inl x) (.inl x') := by
      rw [IsParallel, e, e']; exact (site_eq_inl_iff.2 ⟨_, by rw [← hg]⟩).symm
    let s : E := ⟨(k, ⟨x, hx⟩), hsx, x', y, h, hp, e⟩
    have hy : y ∈ S.pts :=
      (R.inl_mem_levelPts S.pts k).1 (e ▸ S.mate_mem k _ ((R.inl_mem_levelPts S.pts k).2 hx))
    have hs₁ : sn s = x' := (hsn s).right_unique h
    have hs₂ : far s = y := Sum.inl_injective ((hfar s).symm.trans e)
    obtain ⟨y₁, h₁, h₂⟩ := h.mate hgap hσ hx hp e
    obtain rfl : y₁ = y' := Sum.inl_injective (h₁.symm.trans e')
    have := hπ s
    simp only [hs₁, hs₂] at this
    change π y - π x = H k x' - H k x at this
    have := hstep x x' hx h
    have := hstep y y₁ hy h₂
    omega
  -- all chords of one sign to one gap
  have hpos : ∀ k x x' y y', x ∈ S.pts → x' ∈ S.pts → x'.1 = x.1 → σ x = true → σ x' = true →
      IsBeyond true x x' → S.mate k (.inl x) = .inl y → S.mate k (.inl x') = .inl y' →
      y'.1 = y.1 → H k x + q x - q y = H k x' + q x' - q y' := by
    intro k x x' y y' hx hx' hg hs hs' hb e e' hg'
    induction hd : (x'.2 - x.2).natAbs using Nat.strong_induction_on generalizing x y with
    | _ d ih =>
    obtain ⟨x₁, h₁, hlast⟩ :=
      exists_isSignSucc (σ := σ) hx' hg (hs'.trans hs.symm) (hs ▸ hb)
    rcases hlast with rfl | hlast
    · exact hone k x x' y y' hx hs h₁ e e' hg'
    rw [hs] at hlast
    have hb₁ := h₁.2.2.2.1
    rw [hs] at hb₁
    obtain ⟨u, hu, -, hug, -, -⟩ :=
      exists_mate_between hgap hx hx' hg e e' hg' h₁.1 h₁.2.1 hb₁ hlast
    rw [hone k x x₁ y u hx hs h₁ e hu hug]
    refine ih (x'.2 - x₁.2).natAbs ?_ x₁ u h₁.1 (hg.trans h₁.2.1.symm) (h₁.2.2.1.trans hs) hlast hu
      (hg'.trans hug.symm) rfl
    simp [IsBeyond] at hb₁ hlast
    omega
  have hpos' : ∀ k x x' y y', x ∈ S.pts → x' ∈ S.pts → x'.1 = x.1 → σ x = true → σ x' = true →
      S.mate k (.inl x) = .inl y → S.mate k (.inl x') = .inl y' →
      y'.1 = y.1 → H k x + q x - q y = H k x' + q x' - q y' := by
    intro k x x' y y' hx hx' hg hs hs' e e' hg'
    by_cases hxx : x' = x
    · subst hxx
      rw [Sum.inl_injective (e.symm.trans e')]
    rcases isBeyond_or (b := true) hg hxx with c | c
    · exact hpos k x x' y y' hx hx' hg hs hs' c e e' hg'
    · exact (hpos k x' x y' y hx' hx hg.symm hs' hs c e' e hg'.symm).symm
  intro k x hx x' hx' hg hs y y' e e' hg'
  by_cases hsx : σ x = true
  · exact hpos' k x x' y y' hx hx' hg hsx (hs.trans hsx) e e' hg'
  have hsy : σ y = true := by rw [hσ k x hx y e, Bool.eq_false_of_not_eq_true hsx]; rfl
  have hsy' : σ y' = true := by rw [hσ k x' hx' y' e', hs, Bool.eq_false_of_not_eq_true hsx]; rfl
  have hpx := (R.inl_mem_levelPts S.pts k).2 hx
  have hpx' := (R.inl_mem_levelPts S.pts k).2 hx'
  have := hpos' k y y' x x' ((R.inl_mem_levelPts S.pts k).1 (e ▸ S.mate_mem k _ hpx))
    ((R.inl_mem_levelPts S.pts k).1 (e' ▸ S.mate_mem k _ hpx')) hg' hsy hsy'
    (by rw [← e, S.mate_mate k _ hpx]) (by rw [← e', S.mate_mate k _ hpx']) hg
  rw [hH k x hx y e, hH k x' hx' y' e'] at this
  omega

end LowDimensionalTopology.Matching.Sheet
