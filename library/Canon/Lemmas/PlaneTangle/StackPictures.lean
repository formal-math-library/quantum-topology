/-
Stacks of plane tangles that draw words.
-/
import Canon.Lemmas.PlaneTangle.Agree
import Canon.Lemmas.PlaneTangle.Framings
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Context

/-!
# Stacks of plane tangles that draw words

A framed tangle that draws one word, on top of another framed tangle that draws a second one, draws
the two words one after the other.

## Main results

* `PlaneTangle.exists_isStack_draws`: the existence of such stacks.
-/

open Set Filter Topology ShadedPlanar FurtherTheorems FurtherTheorems.FramedCurves Autonomous.WordCat
  FurtherNotions.PlanarIsotopy

noncomputable section

namespace PlaneTangle

variable {a b c : List Bool} {ω χ : List (Slab strandSig)} {X : Empty → Colour} {v : Empty → ℂ}

/-- The slices of a word fit one above the other. -/
theorem valid_of_isPath (X : Empty → Colour) (σ : Bool) (h : IsPath a ω b) :
    Valid X σ a.length (ω.map slice) b.length := by
  induction ω generalizing a with
  | nil => exact congrArg List.length h
  | cons s ω ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨l, g, r⟩ := s
    have h1 := ih h
    simp only [Slab.src, Slab.tgt, List.length_append] at h1 ⊢
    cases g with
    | box i => exact i.elim
    | cup x =>
      refine ⟨Nat.le_add_right _ _, ?_⟩
      refine (congrArg (Valid X σ · (ω.map slice) b.length) ?_).mpr h1
      change l.length + (0 + r.length) - 0 + 2 = l.length + (2 + r.length)
      omega
    | cap x =>
      refine ⟨Nat.add_le_add_left (Nat.le_add_right _ _) _, ?_⟩
      refine (congrArg (Valid X σ · (ω.map slice) b.length) ?_).mpr h1
      change l.length + (2 + r.length) - 2 + 0 = l.length + (0 + r.length)
      omega

/-- Every word has a drawing with any given ends. -/
theorem exists_isDrawing_word (h : IsPath a ω b) {s t r : ℝ} (hst : s < t) (hr : 0 < r)
    {A B : Set ℝ} (hA : A.Finite) (hAr : ∀ x ∈ A, |x| < r) (hAn : A.ncard = a.length)
    (hB : B.Finite) (hBr : ∀ x ∈ B, |x| < r) (hBn : B.ncard = b.length) :
    ∃ S, IsDrawing X v s t r A (ω.map slice) B S := by
  have hd : (discs (ω.map slice)).Nodup := by
    rw [List.nodup_iff_injective_get]
    exact fun i => ((discs (ω.map slice)).get i).elim
  obtain ⟨v', S, hS⟩ := exists_isDrawing (valid_of_isPath X false h) hd hst hr hA hAr hAn hB hBr hBn
  exact ⟨S, Subsingleton.elim v' v ▸ hS⟩

/-- A strip has room for any number of ends. -/
theorem exists_ends {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∃ A : Set ℝ, A.Finite ∧ (∀ x ∈ A, |x| < r) ∧ A.ncard = n := by
  obtain ⟨A, hA, hAf, hAn⟩ := (Ioo_infinite (neg_lt_self hr)).exists_subset_ncard_eq n
  exact ⟨A, hAf, fun x hx => abs_lt.2 (hA hx), hAn⟩

/-- The number of points on the left depends on one height only. -/
theorem leftCount_congr {S S' : Set ℂ} {z : ℂ} (h : ∀ q : ℂ, q.im = z.im → (q ∈ S ↔ q ∈ S')) :
    leftCount S z = leftCount S' z := by
  unfold leftCount
  congr 1
  ext q
  exact and_congr_left fun hq => h q hq.1

theorem isUpright_mono {M : FramedCurves 0 a b} {s s' : Set ℝ} (h : M.framing.IsUpright s)
    (hs : s' ⊆ s) : M.framing.IsUpright s' :=
  fun x hx t ht => h x (hs hx) t (hs ht)

/-- The turning points below a height, for a picture with two parts. -/
theorem ncard_turns_union {S S' T : Set ℂ} (hS : (turns S).Finite) (hS' : (turns S').Finite)
    (hd : Disjoint (turns S) (turns S')) (hT : turns T = turns S ∪ turns S') (y : ℝ) :
    (turns T ∩ Iio y).ncard = (turns S ∩ Iio y).ncard + (turns S' ∩ Iio y).ncard := by
  rw [hT, union_inter_distrib_right, ncard_union_eq (hd.mono inter_subset_left inter_subset_left)
    (hS.inter_of_left _) (hS'.inter_of_left _)]

/-- **Stacks of plane tangles that draw words.** -/
theorem exists_isStack_draws (h : IsPath a ω b) (h' : IsPath b χ c) :
    ∃ (L : FramedCurves 0 a c) (M : FramedCurves 0 a b) (N : FramedCurves 0 b c),
      L.IsStack M N ∧ Draws M ω ∧ Draws N χ ∧ Draws L (ω ++ χ) := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨A, hA, hAr, hAn⟩ := exists_ends hr a.length
  obtain ⟨B, hB, hBr, hBn⟩ := exists_ends hr b.length
  obtain ⟨C, hC, hCr, hCn⟩ := exists_ends hr c.length
  obtain ⟨S, hS⟩ := exists_isDrawing_word (X := nofun) (v := nofun) h
    (show (0 : ℝ) < 1 / 3 by norm_num) hr hA hAr hAn hB hBr hBn
  obtain ⟨S', hS'⟩ := exists_isDrawing_word (X := nofun) (v := nofun) h'
    (show (2 / 3 : ℝ) < 1 by norm_num) hr hB hBr hBn hC hCr hCn
  have hT := (hS.mono (t' := 1 / 2) le_rfl (by norm_num) le_rfl).stack
    (hS'.mono (s' := 1 / 2) (by norm_num) le_rfl le_rfl) hr.le (by norm_num)
  rw [← List.map_append] at hT
  -- between the turning points of the two parts the picture consists of vertical lines
  have hmid : ∀ z : ℂ, 1 / 3 ≤ z.im → z.im ≤ 2 / 3 → (z ∈ S ↔ z ∈ S') := fun z h1 h2 =>
    (hS.above z h1).trans (hS'.below z h2).symm
  have hlow : ∀ z : ℂ, z.im < 2 / 3 → (z ∈ stack (1 / 2) S S' ↔ z ∈ S) := fun z h1 => by
    refine ⟨fun h2 => h2.elim And.right fun h2 => (hmid z (by linarith [h2.1]) h1.le).2 h2.2,
      fun h2 => ?_⟩
    rcases le_total z.im (1 / 2) with h3 | h3
    exacts [.inl ⟨h3, h2⟩, .inr ⟨h3, (hmid z (by linarith) h1.le).1 h2⟩]
  have hhigh : ∀ z : ℂ, 1 / 3 < z.im → (z ∈ stack (1 / 2) S S' ↔ z ∈ S') := fun z h1 => by
    refine ⟨fun h2 => h2.elim (fun h2 => (hmid z h1.le (by linarith [h2.1])).1 h2.2) And.right,
      fun h2 => ?_⟩
    rcases le_total z.im (1 / 2) with h3 | h3
    exacts [.inl ⟨h3, (hmid z h1.le (by linarith)).2 h2⟩, .inr ⟨h3, h2⟩]
  obtain ⟨M, rfl, hM₁, hM⟩ :=
    exists_draws_of_isDrawing h (hS.mono le_rfl (by norm_num) le_rfl) hAn
  obtain ⟨N, rfl, hN₁, hN⟩ :=
    exists_draws_of_isDrawing h' (hS'.mono (by norm_num) le_rfl le_rfl) hBn
  obtain ⟨L, hLT, hL₁, hL⟩ := exists_draws_of_isDrawing (h.append h') hT hAn
  rw [← hLT] at hlow hhigh hL₁
  have hMt := turns_subset hS
  have hNt := turns_subset hS'
  have hLt : turns (pic L) = turns (pic M) ∪ turns (pic N) := by
    have h1 := turns_inter_eq isOpen_Iio hlow
    have h2 := turns_inter_eq isOpen_Ioi hhigh
    rw [inter_eq_left.2 (show turns (pic M) ⊆ Iio (2 / 3) from fun y hy =>
      (hMt hy).2.trans (by norm_num))] at h1
    rw [inter_eq_left.2 (show turns (pic N) ⊆ Ioi (1 / 3) from fun y hy =>
      lt_trans (by norm_num) (hNt hy).1)] at h2
    rw [← h1, ← h2, ← inter_union_distrib_left, Iio_union_Ioi_of_lt (by norm_num), inter_univ]
  have hcount := ncard_turns_union (finite_heights hS) (finite_heights hS')
    (Set.disjoint_left.2 fun y h1 h2 => by linarith [(hMt h1).2, (hNt h2).1]) hLt
  have hMall : ∀ y : ℝ, 1 / 3 < y → (turns (pic M) ∩ Iio y).ncard = ω.length := fun y hy =>
    (ncard_turns_of_ge hS hy.le).trans (List.length_map _)
  have hNnone : ∀ y : ℝ, y < 2 / 3 → (turns (pic N) ∩ Iio y).ncard = 0 := fun y hy =>
    ncard_turns_of_le hS' hy.le
  refine ⟨L, M, N, ⟨1 / 2, by norm_num, ?_, ?_, eqOn_iff.2 fun z hz => ?_,
    eqOn_iff.2 fun z hz => ?_⟩, hM, hN, hL⟩
  · refine isUpright_mono (isUpright_of_draws hM hM₁ (U := Ioi (1 / 3)) isOpen_Ioi
      (fun z hz => hS.above z (le_of_lt hz)) fun y hy => ⟨fun h => (hMt h).2.not_gt hy,
        hMall y hy⟩) fun y hy => ?_
    exact lt_of_lt_of_le (by norm_num) (mem_Ici.1 hy)
  · refine isUpright_mono (isUpright_of_draws hN hN₁ (U := Iio (2 / 3)) isOpen_Iio
      (fun z hz => hS'.below z (le_of_lt hz)) fun y hy => ⟨fun h => (hNt h).1.not_gt hy,
        hNnone y hy⟩) fun y hy => ?_
    exact lt_of_le_of_lt (mem_Iic.1 hy) (by norm_num)
  · have hz' : z.im < 2 / 3 := by
      rw [mem_ofPred_eq, point_height] at hz
      linarith
    refine ⟨hlow z hz', fun h1 _ => nor_eq_of_agree hL hM hL₁ hM₁
      (isOpen_Iio.preimage Complex.continuous_im) hlow (fun q hq _ _ s hs => ?_) z ⟨hz', h1⟩⟩
    have hq' : q.im < 2 / 3 := hq.1
    rw [hcount, hNnone _ hq', add_zero, leftCount_congr fun q' h => hlow q' (h ▸ hq'),
      row_append_of_le ((ncard_turns_le hS _).trans_eq (List.length_map _))] at hs
    exact hs
  · have hz' : 1 / 3 < z.im := by
      rw [mem_ofPred_eq, point_height] at hz
      linarith
    refine ⟨hhigh z hz', fun h1 _ => nor_eq_of_agree hL hN hL₁ hN₁
      (isOpen_Ioi.preimage Complex.continuous_im) hhigh (fun q hq _ _ s hs => ?_) z ⟨hz', h1⟩⟩
    have hq' : 1 / 3 < q.im := hq.1
    rw [hcount, hMall _ hq', leftCount_congr fun q' h => hhigh q' (h ▸ hq'),
      row_append_add h] at hs
    exact hs

end PlaneTangle
