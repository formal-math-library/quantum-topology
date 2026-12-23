/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.CrossingCut
import Canon.Lemmas.Skein.StripSurgery

/-!
# Reversing a strip of the outside of a crossing

The second strip of a decomposition of a family of bands outside the box of a standard crossing
may be run backwards and turned over: its beginning and its end are exchanged, and the result
is again such a decomposition (`Skein.KauffmanSphere.IsCrossingCut.reverse`).  For every pairing
of the four faces of the box the strips can therefore be directed so that each strip ends on a
face which is paired with a face on which a strip begins, each new strip being the old one or
the old one run backwards and turned over
(`Skein.KauffmanSphere.IsCrossingCut.exists_reverse_of_involution`).
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace KauffmanSphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Running the second strip of a cut backwards, turned over, gives a cut again: the beginning
and the end of the strip are exchanged. -/
theorem IsCrossingCut.reverse {φ : E3 → V} {m : ℕ} {bZ : Fin m → ℝ × ℝ → V}
    {Λ : Fin 2 → ℝ × ℝ → V} {len lS lE : Fin 2 → ℝ} {dS dE : Fin 2 → Fin 4}
    (h : IsCrossingCut φ bZ Λ len lS lE dS dE) :
    IsCrossingCut φ bZ ![Λ 0, fun q => Λ 1 (len 1 - q.1, -q.2)] len ![lS 0, lE 1]
      ![lE 0, lS 1] ![dS 0, dE 1] ![dE 0, dS 1] := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hrev : ∀ {x : ℝ}, 0 ≤ x → x ≤ len 1 → 0 ≤ len 1 - x ∧ len 1 - x ≤ len 1 :=
    fun h0 h1 => ⟨by linarith, by linarith⟩
  refine
    { isBandFamily := h.isBandFamily
      contDiff := ?_
      len_pos := h.len_pos
      lS_pos := ?_
      lE_pos := ?_
      start_ne_stop := ?_
      start_injective := ?_
      stop_injective := ?_
      start := ?_
      stop := ?_
      injective_fderiv := ?_
      inj := ?_
      ne_band := ?_
      band_notMem := h.band_notMem
      notMem := ?_ }
  · rw [Fin.forall_fin_two]
    refine ⟨h.contDiff 0, ?_⟩
    exact (h.contDiff 1).comp
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd.neg)
  · rw [Fin.forall_fin_two]
    exact ⟨h.lS_pos 0, h.lE_pos 1⟩
  · rw [Fin.forall_fin_two]
    exact ⟨h.lE_pos 0, h.lS_pos 1⟩
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨h.start_ne_stop 0 0, fun e => hne (h.start_injective e)⟩,
      fun e => hne (h.stop_injective e).symm, (h.start_ne_stop 1 1).symm⟩
  · intro k k' e
    fin_cases k <;> fin_cases k'
    · rfl
    · exact absurd e (h.start_ne_stop 0 1)
    · exact absurd e.symm (h.start_ne_stop 0 1)
    · rfl
  · intro k k' e
    fin_cases k <;> fin_cases k'
    · rfl
    · exact absurd e.symm (h.start_ne_stop 1 0)
    · exact absurd e (h.start_ne_stop 1 0)
    · rfl
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨h.start 0, fun x t hx ht => ?_⟩
    have := h.stop 1 x (-t) hx (by rwa [abs_neg])
    rwa [neg_neg] at this
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨h.stop 0, fun x t hx ht => ?_⟩
    have := h.start 1 x (-t) hx (by rwa [abs_neg])
    rwa [sub_sub_cancel]
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨h.injective_fderiv 0, fun x t h0 h1 ht => ?_⟩
    have hfun : (fun q : ℝ × ℝ => Λ 1 (len 1 - q.1, -q.2)) =
        fun q : ℝ × ℝ => Λ 1 ((q.1 - len 1) / (-1), (-1) * q.2) := by
      funext q
      congr 2 <;> ring
    have hpt : (((x, t) : ℝ × ℝ).1 - len 1) / (-1) = len 1 - x := by
      simp only
      ring
    have hpt' : (-1 : ℝ) * ((x, t) : ℝ × ℝ).2 = -t := by
      simp only
      ring
    rw [hfun]
    refine (StripSurgery.injective_fderiv_comp_affine (S := Λ 1) (a := len 1) (c := -1)
      (e := -1) (by norm_num) (by norm_num) (p := (x, t)) ?_ ?_).2
    · exact ((h.contDiff 1).differentiable (by simp)).differentiableAt
    · rw [hpt, hpt']
      exact h.injective_fderiv 1 (len 1 - x) (-t) (hrev h0 h1).1 (hrev h0 h1).2
        (by rwa [abs_neg])
  · intro k k' x x' t t' h0 h1 h0' h1' ht ht' e
    fin_cases k <;> fin_cases k'
    · exact h.inj 0 0 x x' t t' h0 h1 h0' h1' ht ht' e
    · exact absurd (h.inj 0 1 x (len 1 - x') t (-t') h0 h1 (hrev h0' h1').1 (hrev h0' h1').2 ht
        (by rwa [abs_neg]) e).1 hne
    · exact absurd (h.inj 1 0 (len 1 - x) x' (-t) t' (hrev h0 h1).1 (hrev h0 h1).2 h0' h1'
        (by rwa [abs_neg]) ht' e).1 hne.symm
    · obtain ⟨-, hx, ht''⟩ := h.inj 1 1 (len 1 - x) (len 1 - x') (-t) (-t') (hrev h0 h1).1
        (hrev h0 h1).2 (hrev h0' h1').1 (hrev h0' h1').2 (by rwa [abs_neg]) (by rwa [abs_neg]) e
      exact ⟨rfl, by linarith, by linarith⟩
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨h.ne_band 0, fun x t j s t' h0 h1 ht ht' =>
      h.ne_band 1 (len 1 - x) (-t) j s t' (hrev h0 h1).1 (hrev h0 h1).2 (by rwa [abs_neg]) ht'⟩
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨h.notMem 0, fun x t h0 h1 ht =>
      h.notMem 1 (len 1 - x) (-t) (by linarith) (by linarith) (by rwa [abs_neg])⟩

variable {φ : E3 → V} {m : ℕ} {bZ : Fin m → ℝ × ℝ → V} {Λ : Fin 2 → ℝ × ℝ → V}
  {len lS lE : Fin 2 → ℝ} {dS dE : Fin 2 → Fin 4}

/-- The four directions of the ends of the strips of a cut crossing are all the directions. -/
private theorem IsCrossingCut.mem_range (h : IsCrossingCut φ bZ Λ len lS lE dS dE)
    (d : Fin 4) : d ∈ Set.range dS ∨ d ∈ Set.range dE := by
  have hinj : Function.Injective (Sum.elim dS dE) := by
    rintro (k | k) (k' | k') e
    · exact congrArg _ (h.start_injective e)
    · exact absurd e (h.start_ne_stop k k')
    · exact absurd e.symm (h.start_ne_stop k' k)
    · exact congrArg _ (h.stop_injective e)
  have hbij : Function.Bijective (Sum.elim dS dE) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp⟩
  obtain ⟨k | k, hk⟩ := hbij.2 d
  · exact Or.inl ⟨k, hk⟩
  · exact Or.inr ⟨k, hk⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- A strip run through backwards sweeps out the same set. -/
private theorem image_reverse (S : ℝ × ℝ → V) (L : ℝ) :
    (fun p : ℝ × ℝ => S (L - p.1, -p.2)) '' (Set.Ioo 0 L ×ˢ Set.Icc (-1) 1) =
      S '' (Set.Ioo 0 L ×ˢ Set.Icc (-1) 1) := by
  ext x
  simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioo, Set.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨y, t, ⟨⟨hy, hy'⟩, ht, ht'⟩, rfl⟩
    exact ⟨L - y, -t, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩
  · rintro ⟨y, t, ⟨⟨hy, hy'⟩, ht, ht'⟩, rfl⟩
    exact ⟨L - y, -t, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by simp⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- A strip run through backwards has the same core. -/
private theorem core_reverse (S : ℝ × ℝ → V) (L : ℝ) (x : V) :
    (∃ y ∈ Set.Ioo 0 L, S (L - y, -0) = x) ↔ ∃ y ∈ Set.Ioo 0 L, S (y, 0) = x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨L - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by simp⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨L - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by simp⟩

/-- **Directing the strips of a cut along a pairing.**  Given a pairing `π` of the four
directions (a fixed-point-free involution), the second strip of a cut crossing can be reversed,
if necessary, so that the direction paired with the end of each strip is the beginning of a
strip.  The bands and the lengths stay the same, the strips sweep out the same sets and have the
same cores, and each new strip is the old one or the old one run through backwards and turned
over. -/
theorem IsCrossingCut.exists_reverse_of_involution
    (h : IsCrossingCut φ bZ Λ len lS lE dS dE) {π : Fin 4 → Fin 4} (hπ : ∀ d, π d ≠ d)
    (hππ : ∀ d, π (π d) = d) :
    ∃ (Λ' : Fin 2 → ℝ × ℝ → V) (lS' lE' : Fin 2 → ℝ) (dS' dE' : Fin 2 → Fin 4),
      IsCrossingCut φ bZ Λ' len lS' lE' dS' dE' ∧ (∀ k, π (dE' k) ∈ Set.range dS') ∧
      (∀ k, Λ' k '' (Set.Ioo 0 (len k) ×ˢ Set.Icc (-1) 1) =
        Λ k '' (Set.Ioo 0 (len k) ×ˢ Set.Icc (-1) 1)) ∧
      (∀ k x, (∃ y ∈ Set.Ioo 0 (len k), Λ' k (y, 0) = x) ↔
        ∃ y ∈ Set.Ioo 0 (len k), Λ k (y, 0) = x) ∧
      ∀ k, Λ' k = Λ k ∨ Λ' k = fun q => Λ k (len k - q.1, -q.2) := by
  have h01 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have hne : ∀ k k' : Fin 2, k ≠ k' → (k = 0 ∧ k' = 1) ∨ (k = 1 ∧ k' = 0) := by decide
  by_cases h0 : π (dE 0) ∈ Set.range dS
  · -- the strips are already directed along the pairing
    refine ⟨Λ, lS, lE, dS, dE, h, fun k => ?_, fun k => rfl, fun k x => Iff.rfl, fun k =>
      Or.inl rfl⟩
    rcases h.mem_range (π (dE k)) with hk | ⟨k', hk'⟩
    · exact hk
    · exfalso
      have hkk : k ≠ k' := fun e => hπ (dE k) (by rw [← hk', e])
      obtain ⟨j, hj⟩ := h0
      rcases hne k k' hkk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.start_ne_stop j 1 (hj.trans hk'.symm)
      · refine h.start_ne_stop j 1 (hj.trans ?_)
        rw [hk', hππ]
  · -- the two ends are paired with each other: the second strip is reversed
    rcases h.mem_range (π (dE 0)) with hk | ⟨k', hk'⟩
    · exact absurd hk h0
    · have hk1 : k' = 1 := by
        rcases h01 k' with rfl | rfl
        · exact absurd hk'.symm (hπ (dE 0))
        · rfl
      subst hk1
      have h10 : π (dE 1) = dE 0 := by rw [hk', hππ]
      have h1S : π (dS 1) = dS 0 := by
        rcases h.mem_range (π (dS 1)) with ⟨j, hj⟩ | ⟨j, hj⟩
        · rcases h01 j with rfl | rfl
          · exact hj.symm
          · exact absurd hj.symm (hπ (dS 1))
        · exfalso
          have h2 : dS 1 = π (dE j) := by rw [hj, hππ]
          rcases h01 j with rfl | rfl
          · exact h.start_ne_stop 1 1 (h2.trans hk'.symm)
          · exact h.start_ne_stop 1 0 (h2.trans h10)
      refine ⟨_, _, _, _, _, h.reverse, ?_, ?_, ?_, ?_⟩
      · rw [Fin.forall_fin_two]
        exact ⟨⟨1, hk'⟩, ⟨0, h1S.symm⟩⟩
      · rw [Fin.forall_fin_two]
        exact ⟨rfl, image_reverse (Λ 1) (len 1)⟩
      · rw [Fin.forall_fin_two]
        exact ⟨fun x => Iff.rfl, fun x => core_reverse (Λ 1) (len 1) x⟩
      · rw [Fin.forall_fin_two]
        exact ⟨Or.inl rfl, Or.inr rfl⟩

end KauffmanSphere

end Skein
