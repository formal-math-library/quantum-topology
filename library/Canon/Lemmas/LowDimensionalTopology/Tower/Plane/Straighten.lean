/-
Straightening a simple polygon onto a triangle.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ConeExtension
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.Ear
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.Tent

/-!
# Straightening a polygon onto a triangle

Taking the ears off one by one by tent moves carries a simple polygon with `m` vertices onto the
rim of some triangle by a homeomorphism of the plane with `6 ^ m` affine pieces, as has its inverse,
which moves only a bounded set.

## Main results

* `LowDimensionalTopology.Tower.Plane.IsSimple.exists_bounded_straightening`.
-/

open Set Jordan

noncomputable section

namespace LowDimensionalTopology.Tower.Plane

variable {v : ℕ → ℂ} {m : ℕ}

/-- The rim of a triangle, by coordinates. -/
theorem coneLevel_eq_one_iff' (B : AffineBasis (Fin 3) ℝ ℂ) {z : ℂ} :
    coneLevel B z = 1 ↔ (∀ i, 0 ≤ B.coord i z) ∧ ∃ i, B.coord i z = 0 := by
  obtain ⟨i, hi⟩ := exists_coneLevel_eq B z
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hi
  have hle : ∀ j, 1 - 3 * B.coord j z ≤ coneLevel B z := fun j => by
    simpa using le_coneLevel B z j
  refine ⟨fun h => ⟨fun j => by linarith [hle j], i, by linarith⟩, fun ⟨h, j, hj⟩ => ?_⟩
  linarith [hle j, h i]

/-- The rim of a triangle is the polygon of its corners. -/
theorem chain_triangle (B : AffineBasis (Fin 3) ℝ ℂ) :
    segment ℝ (B 0) (B 1) ∪ segment ℝ (B 1) (B 2) ∪ segment ℝ (B 0) (B 2) =
      {z | coneLevel B z = 1} := by
  ext z
  rw [mem_ofPred_eq, coneLevel_eq_one_iff']
  have key : ∀ (p r : ℂ) (a : Fin 3), (∀ l, 0 ≤ B.coord l p) → (∀ l, 0 ≤ B.coord l r) →
      B.coord a p = 0 → B.coord a r = 0 → z ∈ segment ℝ p r →
        (∀ i, 0 ≤ B.coord i z) ∧ ∃ i, B.coord i z = 0 := by
    rintro p r a hp hr hpa hra ⟨s, t, hs, ht, hst, rfl⟩
    simp only [coord_combo B _ p r hst]
    exact ⟨fun l => add_nonneg (mul_nonneg hs (hp l)) (mul_nonneg ht (hr l)), a,
      by rw [hpa, hra, mul_zero, mul_zero, add_zero]⟩
  have hB : ∀ i l, 0 ≤ B.coord l (B i) := fun i l => by rw [B.coord_apply]; split <;> norm_num
  constructor
  · rintro ((h | h) | h)
    exacts [key _ _ 2 (hB 0) (hB 1) (by simp [B.coord_apply]) (by simp [B.coord_apply]) h,
      key _ _ 0 (hB 1) (hB 2) (by simp [B.coord_apply]) (by simp [B.coord_apply]) h,
      key _ _ 1 (hB 0) (hB 2) (by simp [B.coord_apply]) (by simp [B.coord_apply]) h]
  · rintro ⟨h, i, hi⟩
    fin_cases i
    exacts [.inl (.inr (mem_segment_of_coord_zero₀ B hi (h 1) (h 2))),
      .inr (mem_segment_of_coord_zero₁ B hi (h 0) (h 2)),
      .inl (.inl (mem_segment_of_coord_zero₂ B hi (h 0) (h 1)))]

/-- One of the edges off an ear, turned so that an end in the triangle comes first. -/
private def offEdge (w : ℕ → ℂ) (m l : ℕ) : ℂ × ℂ :=
  if l + 1 = m then (w (l + 1), w l) else (w l, w (l + 1))

namespace IsSimple

variable (hv : IsSimple m v)

include hv

/-- **A simple polygon is straightened onto some triangle** by moving only a bounded set. -/
theorem exists_bounded_straightening :
    ∃ (b : AffineBasis (Fin 3) ℝ ℂ) (h : ℂ ≃ₜ ℂ), HasPiecesOn (6 ^ m) h univ ∧
      HasPiecesOn (6 ^ m) h.symm univ ∧ Bornology.IsBounded {z | h z ≠ z} ∧
      h '' chain v 0 m = {z | coneLevel b z = 1} := by
  classical
  induction m using Nat.strong_induction_on generalizing v with
  | _ m ih =>
  rcases hv.three_le.eq_or_lt with rfl | hm
  · obtain ⟨B, h₀, h₁, h₂⟩ := exists_affineBasis (a := v 0) (b := v 1) (c := v 2)
      (fun h => by simpa using hv.eq_or_of_mem_edge (l := 0) (a := 1) h)
      (fun h => by
        have h3 : v 3 = v 0 := hv.periodic 0
        simpa using hv.eq_or_of_mem_edge (l := 1) (a := 2)
          (h3.symm ▸ segment_symm ℝ (v 0) (v 2) ▸ h))
      (fun h => by simpa using hv.eq_or_of_mem_edge (l := 2) (a := 0) h)
    have hid : HasPiecesOn (6 ^ 3) (Homeomorph.refl ℂ) univ :=
      (hasPiecesOn_affine (AffineMap.id ℝ ℂ) univ).mono (by norm_num)
    refine ⟨B, Homeomorph.refl ℂ, hid, hid, by simp, ?_⟩
    rw [chain_succ (by omega), chain_succ (by omega), chain_succ le_rfl,
      show v (2 + 1) = v 0 from hv.periodic 0, segment_symm ℝ (v 2), ← chain_triangle B,
      h₀, h₁, h₂]
    simp [chain]
  · obtain ⟨i, B, h₀, h₁, h₂, hear⟩ := hv.exists_ear (by omega)
    set w : ℕ → ℂ := fun l => v (i + l)
    have hw : IsSimple m w := hv.shift i
    have hchain : chain w 0 m = chain v 0 m := by rw [chain_shift]; exact hv.chain_period i
    have hw0 : w m = w 0 := by simpa using hw.periodic 0
    have hB₀ : B 0 = w 0 := h₀
    have hB₁ : B 1 = w 1 := h₁
    have hB₂ : B 2 = w 2 := h₂
    have hear' : ∀ x ∈ chain w 2 m, (∀ l, 0 ≤ B.coord l x) → x = w 0 ∨ x = w 2 := fun x hx hT => by
      have hxJ : x ∈ chain w 0 m := 
        chain_union (Nat.zero_le 2) (show 2 ≤ m by omega) ▸ .inr hx
      have h02 : x ∈ chain w 0 2 := by
        rw [chain_shift]
        exact hear x (hchain ▸ hxJ) hT
      have h02' : x ∈ chain w 0 2 ∩ chain w 2 m := ⟨h02, hx⟩
      rw [hw.chain_inter_chain two_pos (show 2 < m by omega)] at h02'
      simpa using h02'
    have hoff : ∀ x ∈ segment ℝ (w 0) (w 2), x ∈ chain w 0 m → x = w 0 ∨ x = w 2 := by
      intro x hx hxJ
      rw [← hB₀, ← hB₂] at hx
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
      have hc1 : B.coord 1 (s • B 0 + t • B 2) = 0 := by
        rw [coord_combo B _ _ _ hst]; simp [B.coord_apply]
      have hT : ∀ l, 0 ≤ B.coord l (s • B 0 + t • B 2) := fun l => by
        rw [coord_combo B _ _ _ hst]
        exact add_nonneg (mul_nonneg hs (by rw [B.coord_apply]; split <;> norm_num))
          (mul_nonneg ht (by rw [B.coord_apply]; split <;> norm_num))
      rcases (chain_union (Nat.zero_le 2) (show 2 ≤ m by omega) ▸ hxJ :
          _ ∈ chain w 0 2 ∪ chain w 2 m) with h | h
      · obtain ⟨l, -, hl, p, q, hp, hq, hpq, e⟩ := mem_chain.1 h
        rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
        · rw [← e, ← hB₀, ← hB₁, coord_combo B _ _ _ hpq] at hc1
          simp [B.coord_apply] at hc1
          exact .inl (by rw [← e, hc1, show p = 1 by linarith]; simp)
        · rw [← e, ← hB₁, ← hB₂, coord_combo B _ _ _ hpq] at hc1
          simp [B.coord_apply] at hc1
          exact .inr (by rw [← e, hc1, show q = 1 by linarith]; simp)
      · exact hear' _ h hT
    -- the polygon without the ear
    have hu : IsSimple m fun l => w (2 + l) := hw.shift 2
    have hum : w (2 + (m - 2)) = w 0 := by rw [show 2 + (m - 2) = m by omega, hw0]
    have hchainu : chain (fun l => w (2 + l)) 0 m = chain w 0 m := by
      rw [chain_shift]; exact hw.chain_period 2
    have hdisj : Disjoint (openSegment ℝ (w (2 + 0)) (w (2 + (m - 2))))
        (chain (fun l => w (2 + l)) 0 m) := by
      rw [hchainu, hum, disjoint_left]
      intro x hx hxJ
      have hne : w (2 + 0) ≠ w 0 := fun e => by
        have := hw.mod_eq_of_apply_eq e
        rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at this
        omega
      rcases hoff x (segment_symm ℝ (w 0) (w 2) ▸ openSegment_subset_segment ℝ _ _ hx) hxJ with
        rfl | rfl
      · exact hne (right_mem_openSegment_iff.1 hx)
      · exact hne (left_mem_openSegment_iff.1 hx)
    have hcut : IsSimple (m - 2 + 1) (Plane.cutOff (fun l => w (2 + l)) (m - 2)) :=
      hu.cutOff (by omega) (by omega) hdisj
    obtain ⟨b, h, hh, hhs, hhb, himg⟩ := ih (m - 2 + 1) (by omega) hcut
    obtain ⟨T, hT, hTs, hfix, hTimg, hTb⟩ := exists_tent B ((Finset.Ico 2 m).image (offEdge w m))
      fun e he => by
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 he
        rw [Finset.mem_Ico] at hl
        have hseg : segment ℝ (offEdge w m l).1 (offEdge w m l).2 =
            segment ℝ (w l) (w (l + 1)) := by
          unfold offEdge
          split
          exacts [segment_symm ℝ _ _, rfl]
        have hmem : ∀ c, w c ∈ segment ℝ (w l) (w (l + 1)) → c % m = l ∨ c % m = (l + 1) % m :=
          fun c hc => by simpa [Nat.mod_eq_of_lt hl.2] using hw.eq_or_of_mem_edge hc
        have hcase : ∀ x ∈ segment ℝ (w l) (w (l + 1)), (∀ a, 0 ≤ B.coord a x) →
            x = (offEdge w m l).1 ∧ ((offEdge w m l).1 = B 0 ∨ (offEdge w m l).1 = B 2) := by
          intro x hx hxT
          rw [hB₀, hB₂]
          rcases hear' x (mem_chain.2 ⟨l, hl.1, hl.2, hx⟩) hxT with rfl | rfl
          · rcases hmem 0 hx with e | e <;> rw [Nat.zero_mod] at e
            · omega
            · rcases Nat.lt_or_ge (l + 1) m with h' | h'
              · rw [Nat.mod_eq_of_lt h'] at e; omega
              · simp [offEdge, show l + 1 = m by omega, hw0]
          · rcases hmem 2 hx with e | e <;> rw [Nat.mod_eq_of_lt (show 2 < m by omega)] at e
            · subst e; simp [offEdge, show 2 + 1 ≠ m by omega]
            · rcases Nat.lt_or_ge (l + 1) m with h' | h'
              · rw [Nat.mod_eq_of_lt h'] at e; omega
              · rw [show l + 1 = m by omega, Nat.mod_self] at e; omega
        rw [hseg]
        by_cases hnone : ∀ x ∈ segment ℝ (w l) (w (l + 1)), ∃ a, B.coord a x < 0
        · exact .inl hnone
        · push Not at hnone
          obtain ⟨x, hx, hxT⟩ := hnone
          refine .inr ⟨(hcase x hx hxT).2, fun y hy => ?_⟩
          rw [or_iff_not_imp_right]
          intro hy'
          push Not at hy'
          exact (hcase y hy hy').1
    refine ⟨b, T.symm.trans h, ((hh.comp hTs fun x _ => mem_univ _).mono ?_),
      ((hT.comp hhs fun x _ => mem_univ _).mono ?_), (hTb.union hhb).subset fun x hx => ?_, ?_⟩
    · calc 6 ^ (m - 2 + 1) * 5 ≤ 6 ^ (m - 2 + 1) * 6 := Nat.mul_le_mul_left _ (by norm_num)
        _ = 6 ^ m := by rw [← pow_succ]; congr 1; omega
    · calc 5 * 6 ^ (m - 2 + 1) ≤ 6 * 6 ^ (m - 2 + 1) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 6 ^ m := by rw [← pow_succ']; congr 1; omega
    · by_contra hno
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hno
      refine hx ?_
      rw [Homeomorph.trans_apply, T.symm_apply_eq.2 hno.1.symm, hno.2]
    have hcut' : T '' chain (Plane.cutOff (fun l => w (2 + l)) (m - 2)) 0 (m - 2 + 1) =
        chain w 0 m := ?_
    · rw [← himg, ← hchain, ← hcut', ← image_comp]
      exact image_congr fun x _ => congrArg h (T.symm_apply_apply x)
    rw [chain_cutOff, chain_shift, show 2 + 0 = 2 from rfl, show 2 + (m - 2) = m by omega, hw0,
      image_union, segment_symm ℝ (w 2), ← hB₀, ← hB₂, hTimg, hB₀, hB₁, hB₂,
      ← chain_union (Nat.zero_le 2) (show 2 ≤ m by omega), union_comm (chain w 0 2)]
    congr 1
    · refine (image_congr fun x hx => ?_).trans (image_id' _)
      obtain ⟨l, hl, hlm, hxl⟩ := mem_chain.1 hx
      refine hfix _ (Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨hl, hlm⟩)) x ?_
      unfold offEdge
      split
      exacts [segment_symm ℝ (w l) _ ▸ hxl, hxl]
    · rw [chain_succ (by omega), chain_succ le_rfl]
      simp [chain]

end IsSimple

end LowDimensionalTopology.Tower.Plane
