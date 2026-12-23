import Canon.Other.Proofs.Lemmas.Knot.Polygon.KnotType

/-!
# Subdivided polygons and polygons over a parameter

Dividing the edges of an embedded polygon into equal parts gives an embedded polygon of the same
type: timed in proportion, the two have the same smoothings. A polygon is embedded when a
parameter that never decreases along it tells its points apart, with no two level edges in
succession.

## Main results

* `Canon.Polygon.IsEmbedded.subdivide`, `Canon.Polygon.isEmbedded_of_parameter`.
-/

noncomputable section

open Finset

namespace Canon.Polygon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

/-- A polygon is embedded when points that agree have one value of a parameter that is affine on
the edges, never decreases and is level on no two edges in succession. -/
theorem isEmbedded_of_parameter {V : Type*} [AddCommGroup V] [Module ℝ V] {q : ℕ → V}
    (hm : 0 < m) (hc : q m = q 0) {S : ℕ → ℝ} (hmono : ∀ k < m, S k ≤ S (k + 1))
    (halt : ∀ k, k + 1 < m → S k = S (k + 1) → S (k + 1) < S (k + 2))
    (hne : ∀ k < m, q k ≠ q (k + 1))
    (hsep : ∀ i < m, ∀ j < m, ∀ a ∈ Set.Ico (0 : ℝ) 1, ∀ b ∈ Set.Ico (0 : ℝ) 1,
      q i + a • (q (i + 1) - q i) = q j + b • (q (j + 1) - q j) →
        S i + a * (S (i + 1) - S i) = S j + b * (S (j + 1) - S j)) :
    IsEmbedded m q := by
  have hle : ∀ i j, i ≤ j → j ≤ m → S i ≤ S j := fun i j hij hj => by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (hmono j (by omega))
  have hlt : ∀ i j, i < j → j < m → ∀ a ∈ Set.Ico (0 : ℝ) 1, ∀ b ∈ Set.Ico (0 : ℝ) 1,
      q i + a • (q (i + 1) - q i) ≠ q j + b • (q (j + 1) - q j) := by
    intro i j hij hj a ha b hb e
    have hS := hsep i (hij.trans hj) j hj a ha b hb e
    have h1 := hle (i + 1) j hij hj.le
    have h2 := hmono j hj
    have h3 := hmono i (hij.trans hj)
    have ha' := mul_le_mul_of_nonneg_right ha.2.le (sub_nonneg.2 h3)
    have hb' := mul_nonneg hb.1 (sub_nonneg.2 h2)
    have hi : S i = S (i + 1) := by
      by_contra h
      have := mul_lt_mul_of_pos_right ha.2 (sub_pos.2 (lt_of_le_of_ne h3 h))
      linarith
    rw [hi, sub_self, mul_zero, add_zero] at hS
    have hrise := halt i (by omega) hi
    obtain rfl : j = i + 1 := by
      by_contra h
      have : S (i + 2) ≤ S j := hle (i + 2) j (by omega) hj.le
      linarith
    have hb0 : b = 0 := by
      have : b * (S (i + 1 + 1) - S (i + 1)) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
    rw [hb0, zero_smul, add_zero] at e
    have : (1 - a) • (q (i + 1) - q i) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact sub_eq_iff_eq_add'.2 e.symm
    rcases smul_eq_zero.1 this with h | h
    · linarith [ha.2]
    · exact hne i (hij.trans hj) (sub_eq_zero.1 h).symm
  refine ⟨hm, hc, fun i hi j hj a ha b hb e => ?_⟩
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd e (hlt i j h hj a ha b hb)
  · refine ⟨rfl, ?_⟩
    have : (a - b) • (q (i + 1) - q i) = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel e
    rcases smul_eq_zero.1 this with h | h
    · linarith
    · exact absurd (sub_eq_zero.1 h).symm (hne i hi)
  · exact absurd e.symm (hlt j i h hi b hb a ha)

/-- Dividing each edge of an embedded polygon into equal parts keeps it embedded and keeps its
type. -/
theorem IsEmbedded.subdivide {q : ℕ → E} (h : IsEmbedded m q) {p : ℕ → E} {σ : ℕ → ℕ}
    (hσ0 : σ 0 = 0) (hσ : ∀ j < m, σ j < σ (j + 1))
    (hp : ∀ j < m, ∀ l ≤ σ (j + 1) - σ j,
      p (σ j + l) = q j + ((l : ℝ) / (σ (j + 1) - σ j : ℕ)) • (q (j + 1) - q j)) :
    ∃ hp' : IsEmbedded (σ m) p, type p hp' = type q h := by
  have hm := h.pos
  set len : ℕ → ℕ := fun j => σ (j + 1) - σ j with hlen
  have hlen0 : ∀ j < m, 0 < len j := fun j hj => Nat.sub_pos_of_lt (hσ j hj)
  have hle : ∀ i j, i ≤ j → j ≤ m → σ i ≤ σ j := fun i j hij hj => by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (hσ j (by omega)).le
  have hn : 0 < σ m := (Nat.zero_le _).trans_lt ((hσ (m - 1) (by omega)).trans_le
    (hle _ _ (by omega) le_rfl))
  have split : ∀ k < σ m, ∃ j < m, ∃ l < len j, k = σ j + l := fun k hk => by
    classical
    have hex : ∃ j, k < σ (j + 1) := ⟨m - 1, by rwa [Nat.sub_add_cancel hm]⟩
    have hj : Nat.find hex < m :=
      (Nat.find_min' hex (by rwa [Nat.sub_add_cancel hm] : k < σ (m - 1 + 1))).trans_lt
        (Nat.sub_lt hm one_pos)
    have h1 := Nat.find_spec hex
    have h0 : σ (Nat.find hex) ≤ k := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with e | e
      · rw [e, hσ0]; exact Nat.zero_le k
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel e] at this
        omega
    exact ⟨_, hj, k - σ (Nat.find hex), by simp only [hlen]; omega, by omega⟩
  have uniq : ∀ j < m, ∀ j' < m, ∀ l < len j, ∀ l' < len j',
      σ j + l = σ j' + l' → j = j' ∧ l = l' := by
    intro j hj j' hj' l hl l' hl' e
    have key : ∀ i i', i < m → i' < m → ∀ a < len i, ∀ b, i < i' → σ i + a ≠ σ i' + b :=
      fun i i' hi hi' a ha b hii e => by
        have := hle (i + 1) i' hii hi'.le
        have := hσ i hi
        simp only [hlen] at ha
        omega
    rcases lt_trichotomy j j' with h' | rfl | h'
    · exact absurd e (key j j' hj hj' l hl l' h')
    · exact ⟨rfl, by omega⟩
    · exact absurd e.symm (key j' j hj' hj l' hl' l h')
  have hcast : ∀ j < m, (0 : ℝ) < len j := fun j hj => Nat.cast_pos.2 (hlen0 j hj)
  have hedge : ∀ j < m, ∀ l < len j, ∀ a : ℝ,
      p (σ j + l) + a • (p (σ j + l + 1) - p (σ j + l)) =
        q j + (((l : ℝ) + a) / len j) • (q (j + 1) - q j) := fun j hj l hl a => by
    have := (hcast j hj).ne'
    rw [show σ j + l + 1 = σ j + (l + 1) by omega, hp j hj l hl.le, hp j hj (l + 1) hl]
    show q j + ((l : ℝ) / len j) • (q (j + 1) - q j) + a • (q j + (((l + 1 : ℕ) : ℝ) / len j) •
      (q (j + 1) - q j) - (q j + ((l : ℝ) / len j) • (q (j + 1) - q j))) = _
    rw [show q j + (((l + 1 : ℕ) : ℝ) / len j) • (q (j + 1) - q j) -
        (q j + ((l : ℝ) / len j) • (q (j + 1) - q j)) =
      ((((l + 1 : ℕ) : ℝ) / len j) - (l : ℝ) / len j) • (q (j + 1) - q j) by module, smul_smul,
      add_assoc, ← add_smul]
    congr 2
    push_cast
    field_simp
    ring
  have hfrac : ∀ j < m, ∀ l < len j, ∀ a ∈ Set.Ico (0 : ℝ) 1,
      ((l : ℝ) + a) / len j ∈ Set.Ico (0 : ℝ) 1 := fun j hj l hl a ha => by
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg l) ha.1) (hcast j hj).le, ?_⟩
    rw [div_lt_one (hcast j hj)]
    have : (l : ℝ) + 1 ≤ len j := by exact_mod_cast hl
    linarith [ha.2]
  have hstart : ∀ j < m, p (σ j) = q j := fun j hj => by
    simpa using hp j hj 0 (Nat.zero_le _)
  have hend : p (σ m) = q m := by
    have := hp (m - 1) (by omega) (len (m - 1)) le_rfl
    rwa [show len (m - 1) = σ (m - 1 + 1) - σ (m - 1) from rfl, Nat.add_sub_cancel' (hσ _
      (by omega)).le, div_self (Nat.cast_ne_zero.2 (hlen0 (m - 1) (by omega)).ne'), one_smul,
      add_sub_cancel, Nat.sub_add_cancel hm] at this
  have hclosed : p (σ m) = p 0 := by
    rw [hend, h.closed, ← hstart 0 hm, hσ0]
  have hp' : IsEmbedded (σ m) p := by
    refine ⟨hn, hclosed, fun i hi i' hi' a ha b hb e => ?_⟩
    obtain ⟨j, hj, l, hl, rfl⟩ := split i hi
    obtain ⟨j', hj', l', hl', rfl⟩ := split i' hi'
    rw [hedge j hj l hl, hedge j' hj' l' hl'] at e
    obtain ⟨rfl, e'⟩ := h.injective j hj j' hj' _ (hfrac j hj l hl a ha) _
      (hfrac j' hj' l' hl' b hb) e
    rw [div_left_inj' (hcast j hj).ne'] at e'
    have hll : l = l' := by
      rcases lt_trichotomy l l' with hlt | rfl | hlt
      · have : (l : ℝ) + 1 ≤ l' := by exact_mod_cast hlt
        linarith [ha.2, hb.1]
      · rfl
      · have : (l' : ℝ) + 1 ≤ l := by exact_mod_cast hlt
        linarith [ha.1, hb.2]
    subst hll
    exact ⟨rfl, by linarith⟩
  refine ⟨hp', ?_⟩
  -- the times in proportion
  classical
  let J : ℕ → ℕ := fun k => Nat.findGreatest (fun j => σ j ≤ k) m
  let τ : ℕ → ℝ := fun k => ((J k : ℝ) + ((k - σ (J k) : ℕ) : ℝ) / len (J k)) / m
  have hJ : ∀ j < m, ∀ l < len j, J (σ j + l) = j := fun j hj l hl => by
    refine Nat.findGreatest_eq_iff.2 ⟨hj.le, fun _ => Nat.le_add_right _ _, fun i hji hi e => ?_⟩
    have := hle (j + 1) i hji hi
    have := hσ j hj
    simp only [hlen] at hl
    omega
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hτ : ∀ j < m, ∀ l ≤ len j, τ (σ j + l) = ((j : ℝ) + (l : ℝ) / len j) / m := by
    intro j hj l hl
    rcases eq_or_lt_of_le hl with rfl | hl
    · rw [div_self (hcast j hj).ne',
        show σ j + len j = σ (j + 1) by simp only [hlen]; have := hσ j hj; omega]
      rcases Nat.lt_or_ge (j + 1) m with h' | h'
      · have := hJ (j + 1) h' 0 (hlen0 _ h')
        rw [add_zero] at this
        simp [τ, this]
      · obtain rfl : j + 1 = m := by omega
        have : J (σ (j + 1)) = j + 1 :=
          le_antisymm (Nat.findGreatest_le _) (Nat.le_findGreatest le_rfl le_rfl)
        simp [τ, this]
    · simp [τ, hJ j hj l hl]
  have htimed : IsTimed (σ m) p τ := by
    refine ⟨hn, hclosed, ?_, ?_, fun k hk => ?_⟩
    · have := hτ 0 hm 0 (Nat.zero_le _)
      simpa [hσ0] using this
    · have := hτ (m - 1) (by omega) (len (m - 1)) le_rfl
      rw [show σ (m - 1) + len (m - 1) = σ m by
        have h1 := hσ (m - 1) (by omega)
        simp only [hlen]; rw [Nat.sub_add_cancel hm] at h1 ⊢; omega,
        div_self (hcast _ (by omega)).ne'] at this
      rw [this, Nat.cast_sub hm, Nat.cast_one, sub_add_cancel, div_self hm'.ne']
    · obtain ⟨j, hj, l, hl, rfl⟩ := split k hk
      rw [add_assoc, hτ j hj l hl.le, hτ j hj (l + 1) hl]
      have := hcast j hj
      push_cast
      gcongr
      linarith
  have hvel : ∀ j < m, ∀ l < len j,
      velocity (σ m) p τ (σ j + l) = velocity m q (uniformTime m) j := fun j hj l hl => by
    have hk : σ j + l < σ m := by
      have := hle (j + 1) m hj le_rfl
      have := hσ j hj
      simp only [hlen] at hl; omega
    have hj' := (hcast j hj).ne'
    rw [velocity_of_lt hk, velocity_of_lt hj, show σ j + l + 1 = σ j + (l + 1) by omega,
      hτ j hj l hl.le, hτ j hj (l + 1) hl]
    have e := hedge j hj l hl 1
    rw [one_smul, add_sub_cancel, show σ j + l + 1 = σ j + (l + 1) by omega] at e
    rw [e, hp j hj l hl.le, show q j + (((l : ℝ) + 1) / len j) • (q (j + 1) - q j) -
      (q j + ((l : ℝ) / (σ (j + 1) - σ j : ℕ)) • (q (j + 1) - q j)) =
      ((((l : ℝ) + 1) / len j) - (l : ℝ) / len j) • (q (j + 1) - q j) by simp only [hlen]; module,
      smul_smul]
    congr 1
    simp only [uniformTime]
    push_cast
    field_simp
    ring
  have hprev : ∀ j, 0 < j → j ≤ m → velocity (σ m) p τ (σ j - 1) =
      velocity m q (uniformTime m) (j - 1) := fun j hj0 hj => by
    have hs : σ (j - 1) < σ j := by
      have := hσ (j - 1) (by omega); rwa [Nat.sub_add_cancel hj0] at this
    have hl : σ j - 1 - σ (j - 1) < len (j - 1) := by
      simp only [hlen, Nat.sub_add_cancel hj0]; omega
    have := hvel (j - 1) (by omega) _ hl
    rwa [show σ (j - 1) + (σ j - 1 - σ (j - 1)) = σ j - 1 by omega] at this
  have hbend : ∀ j ≤ m, bend (σ m) p τ (σ j) = bend m q (uniformTime m) j := by
    have h0 : bend (σ m) p τ 0 = bend m q (uniformTime m) 0 := by
      rw [bend, bend, Nat.zero_add, Nat.zero_add, hprev m hm le_rfl]
      have := hvel 0 hm 0 (hlen0 0 hm)
      rw [hσ0, add_zero] at this
      rw [this]
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rwa [hσ0]
    · rcases eq_or_lt_of_le hj with rfl | hj'
      · rw [bend_self, bend_self, h0]
      · have hs : 0 < σ j := (Nat.zero_le _).trans_lt ((hσ (j - 1) (by omega)).trans_le
          (hle _ _ (by omega) hj))
        have := hvel j hj' 0 (hlen0 j hj')
        rw [add_zero] at this
        rw [bend, bend, this, show σ j + (σ m - 1) = σ j - 1 + σ m by omega,
          show j + (m - 1) = j - 1 + m by omega, velocity_add_self, velocity_add_self,
          hprev j hj0 hj]
  have hflat : ∀ k ∈ range (σ m + 1), k ∉ (range (m + 1)).image σ →
      bend (σ m) p τ k = 0 := by
    intro k hk hno
    have hne : ∀ j ≤ m, k ≠ σ j := fun j hj e =>
      hno (mem_image.2 ⟨j, mem_range.2 (Nat.lt_succ_of_le hj), e.symm⟩)
    have hk' : k < σ m := lt_of_le_of_ne (Nat.lt_succ_iff.1 (mem_range.1 hk)) (hne m le_rfl)
    obtain ⟨j, hj, l, hl, rfl⟩ := split k hk'
    have hl0 : 0 < l := Nat.pos_of_ne_zero fun e => hne j hj.le (by simp [e])
    rw [bend, show σ j + l + (σ m - 1) = σ j + (l - 1) + σ m by omega, velocity_add_self,
      hvel j hj l hl, hvel j hj (l - 1) (by omega), sub_self]
  have hcurve : ∀ r : ℝ → ℝ,
      curve (σ m) p τ r = curve m q (uniformTime m) r := fun r => funext fun t => by
    simp only [curve, hinged]
    rw [show p 0 = q 0 by rw [← hstart 0 hm, hσ0], hprev m hm le_rfl,
      ← sum_subset (s₁ := (range (m + 1)).image σ) (fun k hk => by
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
        exact mem_range.2 (Nat.lt_succ_of_le (hle j m (Nat.lt_succ_iff.1 (mem_range.1 hj)) le_rfl)))
        fun k hk hk' => by rw [hflat k hk hk', smul_zero],
      sum_image fun i hi j hj e => by
        have hi := Nat.lt_succ_iff.1 (mem_range.1 hi)
        have hj := Nat.lt_succ_iff.1 (mem_range.1 hj)
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h' | h'
        · have := hle (i + 1) j h' hj; have := hσ i (by omega); omega
        · have := hle (j + 1) i h' hi; have := hσ j (by omega); omega]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [hbend j hj]
    congr 3
    rcases eq_or_lt_of_le hj with rfl | hj'
    · rw [htimed.time_last]; simp [uniformTime, hm'.ne']
    · have := hτ j hj' 0 (Nat.zero_le _)
      simpa [uniformTime] using this
  obtain ⟨δ₁, hδ₁, H₁⟩ := exists_knot_type h (isTimed_uniformTime (p := q) hm h.closed)
  obtain ⟨δ₂, hδ₂, H₂⟩ := type_eq_of_smoothing hp' htimed
  have hpos : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨K, hK, hKt⟩ :=
    H₁ _ ⟨half_pos hpos, (half_lt_self hpos).trans_le (min_le_left _ _)⟩
  rw [← hKt, ← H₂ _ ⟨half_pos hpos, (half_lt_self hpos).trans_le (min_le_right _ _)⟩ K
    (hK.trans (hcurve _).symm)]

end Canon.Polygon
