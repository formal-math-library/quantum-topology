/-
Room between the rows of a drawing.
-/
import Canon.Lemmas.PlaneMaps.Deform.Beside

/-!
# Room between the rows of a drawing

The part of a drawing above one of its rows is moved up, and vertical strands come between.

## Main results

* `GraphMarks.exists_slack`: there is room above a drawing.
-/

open CategoryTheory MonoidalCategory StringDiagram Filter Set Topology

universe t v u

namespace CategoryTheory.PivotalCategoryB.GraphMarks

/-- The strands above a piece become vertical sooner. -/
theorem exists_steeper (p n N : ℕ) (h : ℝ) {k : ℝ} (hk : 1 ≤ k) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      (∀ x y : ℝ, y ≤ h + 1 / 2 ∨ h + 1 ≤ y → φ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ)) ∧
      ∀ i < N, ∀ s ∈ Icc (0 : ℝ) 1, φ (⟨i + (1 - s) * (midPlace p n i - i), h + (1 + s) / 2⟩ : ℂ) =
        (⟨i + (1 - min 1 (k * s)) * (midPlace p n i - i), h + (1 + s) / 2⟩ : ℂ) := by
  have hk' : 0 < k := by linarith
  have hk'' : 0 < 1 / k := by positivity
  let σ : ℝ → ℝ := fun y => ramp (2 * (y - h) - 1)
  have hσ : Continuous σ := continuous_ramp.comp (by fun_prop)
  have hσ' : ∀ s ∈ Icc (0 : ℝ) 1, σ (h + (1 + s) / 2) = s := fun s hs => by
    have : 2 * (h + (1 + s) / 2 - h) - 1 = s := by ring
    simp only [σ, this, ramp_of_mem hs]
  have hτ : ∀ s, 0 ≤ s → s / max s (1 / k) = min 1 (k * s) := fun s hs => by
    rcases le_total s (1 / k) with h | h
    · have : k * s ≤ 1 := by rwa [le_div_iff₀' hk'] at h
      rw [max_eq_right h, min_eq_right this]
      field_simp
    · have : 1 ≤ k * s := by rwa [div_le_iff₀' hk'] at h
      rw [max_eq_left h, min_eq_left this, div_self (hk''.trans_le h).ne']
  have hσ₀ : ∀ y, y ≤ h + 1 / 2 → σ y = 0 := fun y hy => ramp_of_nonpos (by linarith)
  have hσ₁ : ∀ y, h + 1 ≤ y → σ y = 1 := fun y hy => ramp_of_one_le (by linarith)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hτ' : ∀ y, min 1 (k * σ y) ∈ Icc (0 : ℝ) 1 := fun y =>
      ⟨le_min zero_le_one (mul_nonneg hk'.le (ramp_mem _).1), min_le_left _ _⟩
    obtain ⟨φ, hφ, hφ₁, hφ₂⟩ := Homeomorph.exists_slide (l := fun _ => p - 1)
      (a := fun y => p + 1 - σ y) (b := fun _ => N + 2) (r := fun _ => N + 4)
      (δ := fun y => σ y - min 1 (k * σ y)) (C := 1) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (fun y => by linarith [(ramp_mem (2 * (y - h) - 1)).2])
      (fun y => by linarith) (fun y => by linarith [(hτ' y).2])
      (fun y => by linarith [(hτ' y).1, (ramp_mem (2 * (y - h) - 1)).2])
      (fun y => abs_le.2 ⟨by linarith [(hτ' y).2, (ramp_mem (2 * (y - h) - 1)).1],
        by linarith [(hτ' y).1, (ramp_mem (2 * (y - h) - 1)).2]⟩)
    refine ⟨φ, hφ, fun x y hy => hφ₁ x y (.inr (.inr ?_)), fun i hi s hs => ?_⟩
    · rcases hy with hy | hy
      · simp [hσ₀ y hy]
      · simp [hσ₁ y hy, hk]
    · rcases lt_or_ge i p with hip | hip
      · have h₁ : midPlace p 0 i = i := by simp [midPlace, hip]
        have h₂ : (i : ℝ) + 1 ≤ p := by exact_mod_cast hip
        rw [h₁, sub_self, mul_zero, mul_zero, add_zero]
        exact hφ₁ _ _ (.inl (by linarith))
      · have h₁ : midPlace p 0 i = i + 1 := by
          unfold midPlace
          split_ifs <;> omega
        have h₂ : (p : ℝ) ≤ i := by exact_mod_cast hip
        have h₃ : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        have h₄ := hσ' s hs
        refine (hφ₂ _ _ ?_ ?_).trans (congrArg _ (Complex.ext ?_ rfl))
        · rw [h₁, h₄]
          push_cast
          linarith
        · rw [h₁]
          push_cast
          linarith [hs.1]
        · simp only [h₁, h₄]
          push_cast
          ring
  · have hn' : (0 : ℝ) ≤ n - 1 := by
      rw [sub_nonneg]
      exact_mod_cast hn
    have hκ : ∀ y, 0 ≤ 1 / max (σ y) (1 / k) - 1 := fun y => by
      rw [sub_nonneg, one_le_div (hk''.trans_le (le_max_right _ _))]
      exact max_le (ramp_mem _).2 ((div_le_one hk').2 hk)
    obtain ⟨φ, hφ, hφ₁⟩ := Homeomorph.exists_horizontal (C := (k - 1) * (n - 1)) (f := fun y x =>
      x + (1 / max (σ y) (1 / k) - 1) * max 0 (min (x - p) (σ y * (n - 1)))) (by
        have : ∀ p : ℝ × ℝ, max (σ p.1) (1 / k) ≠ 0 := fun p =>
          (hk''.trans_le (le_max_right _ _)).ne'
        fun_prop (disch := assumption)) (fun y s t hst => add_lt_add_of_lt_of_le hst
          (mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min (by linarith) le_rfl)) (hκ y)))
      fun y x => by
        have h₁ : 1 / max (σ y) (1 / k) ≤ k :=
          (one_div_le_one_div_of_le hk'' (le_max_right _ _)).trans_eq (one_div_one_div k)
        have h₂ : max 0 (min (x - p) (σ y * (n - 1))) ≤ n - 1 :=
          max_le hn' ((min_le_right _ _).trans (mul_le_of_le_one_left hn' (ramp_mem _).2))
        rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (hκ y) (le_max_left _ _))]
        exact mul_le_mul (by linarith) h₂ (le_max_left _ _) (by linarith)
    refine ⟨φ, hφ, fun x y hy => (hφ₁ x y).trans (congrArg _ (Complex.ext ?_ rfl)),
      fun i hi s hs => (hφ₁ _ _).trans (congrArg _ (Complex.ext ?_ rfl))⟩
    · rcases hy with hy | hy
      · simp [hσ₀ y hy]
      · simp only [hσ₁ y hy, max_eq_left ((div_le_one hk').2 hk)]
        simp
    · have h₁ : max 0 (min (i + (1 - s) * (midPlace p n i - i) - p) (s * (n - 1))) =
          s * (i - midPlace p n i) := by
        have h₀ := mul_nonneg hs.1 hn'
        unfold midPlace
        split_ifs with h₁ h₂
        · have : (i : ℝ) < p := by exact_mod_cast h₁
          rw [max_eq_left ((min_le_left _ _).trans (by linarith))]
          ring
        · have h₃ : (p : ℝ) ≤ i := by exact_mod_cast not_lt.1 h₁
          have h₄ : (i : ℝ) + 1 ≤ p + n := by exact_mod_cast h₂
          have h₅ := mul_le_mul_of_nonneg_left (show (i : ℝ) - p ≤ n - 1 by linarith) hs.1
          have h₆ := mul_nonneg hs.1 (sub_nonneg.2 h₃)
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]
          ring
        · have h₃ : (p : ℝ) + n ≤ i := by exact_mod_cast not_lt.1 h₂
          rw [Nat.cast_sub (by omega), min_eq_right, max_eq_right h₀]
          · push_cast
            ring
          · push_cast
            linarith
      have h₂ := hτ s hs.1
      simp only [hσ' s hs, h₁]
      rw [← h₂]
      ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} (K : Empty → SignedCoupon obj) [PivotalCategoryB C]

theorem shift_star (z w : ℂ) (v : Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a)))
    (u : ℕ → ℝ → ℝ) (s : ℝ) :
    shift z (starMarks K w v (fun j => graph (u j)) s) =
      starMarks K ((w + z : ℂ) : OnePoint ℂ) v (fun j => graph fun r => u j (r - z.im) + z.re)
        (s + z.im) := by
  refine image_starMarks K (OrderIso.addRight z.im) rfl (lt_add_one _) fun j _ r _ => ?_
  refine congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext ?_ ?_) <;> simp

omit [PivotalCategoryB C] in
theorem Mark.In.map_eq_self {φ : OnePoint ℂ → OnePoint ℂ} {S : Set (OnePoint ℂ)}
    (h : ∀ x ∈ S, φ x = x) {m : Mark obj} (hm : m.In S) : m.map φ = m :=
  (hm.map_congr (ψ := id) h).trans m.map_id

/-- There is room above a layer at the height `h`. -/
theorem exists_layerSlack (h : ℝ) (p : ℕ) (x : DrawingPiece obj Empty) (b : List (L × Bool)) {c : ℝ}
    (hc : 0 ≤ c) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      (∀ x y : ℝ, y ≤ h + 1 / 2 → φ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ)) ∧
      (∀ x y : ℝ, h + 1 ≤ y → φ (⟨x, y⟩ : ℂ) = (⟨x, y + c⟩ : ℂ)) ∧
      Mark.map φ '' shift ⟨0, h⟩ (rowMarks (obj := obj) b (fun i => graph fun y =>
          layerLine p (pieceCod K x).length i (1 - y)) (1 / 2) 1) =
        shift ⟨0, h⟩ (rowMarks b (fun i => graph fun y =>
          layerLine p (pieceCod K x).length i (1 - y)) (1 / 2) 1) ∪ upright b (h + 1) (h + 1 + c) ∧
      Mark.map φ '' shift ⟨0, h⟩ (pieceMarks K p x) = shift ⟨0, h⟩ (pieceMarks K p x) := by
  have hk : 1 ≤ 1 + 2 * c := by linarith
  have hk' : 0 < 1 + 2 * c := by linarith
  obtain ⟨φ, hφ, hφ₁, hφ₂⟩ := exists_steeper p (pieceCod K x).length
    (b.length + (p + (pieceCod K x).length)) h hk
  have hr : Monotone ramp := fun s t hst => max_le_max le_rfl (min_le_min le_rfl hst)
  obtain ⟨ψ, hψ, hψ₁⟩ := Homeomorph.exists_vertical (C := c)
    (f := fun _ y => y + c * ramp (2 * (y - h) - 1)) (by
      have := continuous_ramp
      fun_prop) (fun x s t hst => add_lt_add_of_lt_of_le hst
        (mul_le_mul_of_nonneg_left (hr (by linarith)) hc)) fun x y => by
      rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hc (ramp_mem _).1)]
      exact mul_le_of_le_one_right hc (ramp_mem _).2
  let g : ℝ ≃o ℝ := (OrderIso.mulLeft₀ (1 + 2 * c) hk').trans
    (OrderIso.addRight (-(2 * c * (h + 1 / 2))))
  have hg : ∀ y, g y = y + c * (2 * (y - h) - 1) := fun y => by
    simp [g]
    ring
  have hρ : ∀ i < b.length + (p + (pieceCod K x).length), ∀ y ∈ Icc (h + 1 / 2) (h + 1),
      (φ.trans ψ) (graph (fun y => layerLine p (pieceCod K x).length i (1 - (y - h)) + 0) y) =
        graph (fun y => layerLine p (pieceCod K x).length i (1 - min 1 (y - h)) + 0) (g y) :=
    fun i hi y hy => by
      have hs : 2 * (y - h) - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h₁ := hφ₂ i hi _ hs
      have h₂ : h + (1 + (2 * (y - h) - 1)) / 2 = y := by ring
      have h₃ : (i : ℝ) + (1 - (2 * (y - h) - 1)) * (midPlace p (pieceCod K x).length i - i) =
          layerLine p (pieceCod K x).length i (1 - (y - h)) + 0 := by
        unfold layerLine
        ring
      rw [h₂, h₃] at h₁
      rw [graph, Homeomorph.trans_apply, h₁, hψ₁, ramp_of_mem hs, ← hg]
      refine congrArg _ (Complex.ext ?_ rfl)
      have h₄ : 2 * min 1 (g y - h) = 1 + min 1 ((1 + 2 * c) * (2 * (y - h) - 1)) := by
        rw [mul_min_of_nonneg _ _ zero_le_two, ← min_add_add_left, hg]
        congr 1 <;> ring
      simp only [layerLine]
      linear_combination (midPlace p (pieceCod K x).length i - (i : ℝ)) * h₄
  have hρ₀ : ∀ x y : ℝ, y ≤ h + 1 / 2 → (φ.trans ψ) (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ) := fun x y hy => by
    rw [Homeomorph.trans_apply, hφ₁ x y (.inl hy), hψ₁, ramp_of_nonpos (by linarith), mul_zero,
      add_zero]
  refine ⟨φ.trans ψ, hφ.trans_homeomorph hψ, hρ₀, fun x y hy => ?_, ?_, ?_⟩
  · rw [Homeomorph.trans_apply, hφ₁ x y (.inr hy), hψ₁, ramp_of_one_le (by linarith), mul_one]
  · rw [shift_graph, image_rowMarks g fun i hi y hy => hρ i (by omega) y
      ⟨by linarith [hy.1], by linarith [hy.2]⟩]
    have h₁ : g (1 / 2 + h) = 1 / 2 + h := by
      rw [hg]
      ring
    have h₂ : g (1 + h) = h + 1 + c := by
      rw [hg]
      ring
    dsimp only
    rw [h₁, h₂, ← rowMarks_union (y' := h + 1) _ _ (by linarith) (by linarith), add_comm 1 h]
    refine congrArg₂ (· ∪ ·) (rowMarks_congr fun i _ y hy => ?_) (rowMarks_congr fun i _ y hy => ?_)
    · rw [graph, graph, min_eq_right (by linarith [hy.2])]
    · rw [graph, graph, min_eq_left (by linarith [hy.1])]
      simp [layerLine]
  · rcases x with v | x
    · have h₁ : g (1 / 2 + h) = 1 / 2 + h := by
        rw [hg]
        ring
      have h₂ : 0 < 1 / (2 * (1 + 2 * c)) := by positivity
      have h₃ := shift_star K ⟨0, h⟩ ⟨p, 1 / 2⟩ v
        (fun j y => layerLine p v.1.length (p + j) (1 - y)) (1 / 2)
      rw [show shift ⟨0, h⟩ (pieceMarks K p (.inl v)) = _ from h₃]
      refine (image_starMarks K g (hρ₀ _ _ ?_) (lt_add_of_pos_right (1 / 2 + h) h₂)
        fun j hj r hr => ?_).trans (congrArg _ h₁)
      · simp [add_comm]
      · have h₄ : (1 + 2 * c) * (r - (1 / 2 + h)) < 1 / 2 := by
          have := mul_lt_mul_of_pos_left (sub_lt_iff_lt_add'.2 hr.2) hk'
          rwa [show (1 + 2 * c) * (1 / (2 * (1 + 2 * c))) = 1 / 2 by field_simp] at this
        have h₅ : 0 ≤ c * (r - (1 / 2 + h)) := mul_nonneg hc (by linarith [hr.1])
        refine (hρ (p + j) (by simp [pieceCod]; omega) r
          ⟨by linarith [hr.1], by linarith⟩).trans ?_
        rw [graph, graph, min_eq_right (by rw [hg]; linarith)]
        rfl
    · exact (congrArg _ (image_empty _)).trans ((image_empty _).trans (image_empty _).symm)

/-- **There is room above a drawing**: it is deformed to itself with vertical strands above it, and
everything above the drawing is moved up. -/
theorem exists_slack {a b : Drawings K} (ha : ends K a = []) (d : a ⟶ b) {c : ℝ}
    (hc : 0 ≤ c) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      Mark.map φ '' marks K d = marks K d ∪ upright (ends K b) d.length (d.length + c) ∧
      ∀ x y : ℝ, d.length ≤ y → φ (⟨x, y⟩ : ℂ) = (⟨x, y + c⟩ : ℂ) := by
  rcases d with _ | ⟨d, l⟩
  · obtain ⟨φ, hφ, h⟩ := Homeomorph.exists_vertical (f := fun _ y => y + c) (C := |c|) (by fun_prop)
      (fun x s t hst => by dsimp only; gcongr) (fun x y => by simp)
    refine ⟨φ, hφ, ?_, fun x y _ => h x y⟩
    have h₁ : ∀ y y', upright (obj := obj) a y y' = ∅ := fun y y' => by
      rw [show upright (obj := obj) a = upright [] from congrArg upright ha]
      exact rowMarks_nil _ _ _
    exact (image_empty _).trans (Eq.symm ((congrArg (∅ ∪ ·) (h₁ _ _)).trans (union_empty _)))
  · obtain ⟨φ, hφ, h₁, h₂, h₃, h₄⟩ := exists_layerSlack K d.length l.1.1.length l.1.2.1 b hc
    refine ⟨φ, hφ, ?_, fun x y hy => h₂ x y ((Nat.cast_succ d.length).symm.trans_le hy)⟩
    have e₁ : Mark.map φ '' marks K d = marks K d := by
      refine (image_congr fun m hm => ?_).trans (image_id' _)
      refine (in_of_mem_marks K d hm).map_eq_self ?_
      rintro _ ⟨z, ⟨-, -, hz⟩, rfl⟩
      exact h₁ z.re z.im (by linarith [hz.2])
    have e₂ : ∀ (a : List (L × Bool)) (m : ℕ), Mark.map φ '' shift ⟨0, d.length⟩
        (rowMarks (obj := obj) a (fun i => graph (layerLine l.1.1.length m i)) 0 (1 / 2)) =
          shift ⟨0, d.length⟩
            (rowMarks a (fun i => graph (layerLine l.1.1.length m i)) 0 (1 / 2)) := fun a m => by
      rw [shift_graph]
      exact image_rowMarks (OrderIso.refl ℝ) fun i _ y hy => h₁ _ y (by
        have := hy.2
        simp only at this
        linarith)
    have h₅ : marks K (Quiver.Path.cons d l) = marks K d ∪ _ :=
      congrArg (marks K d ∪ ·) ((shift_union _ _ _).trans (congrArg (· ∪ _) (shift_union _ _ _)))
    have h₆ : ∀ A B X Y Z : Set (Mark obj), A ∪ (B ∪ (X ∪ Y) ∪ Z) = A ∪ (B ∪ X ∪ Z) ∪ Y :=
      fun A B X Y Z => by
        ext m
        simp only [mem_union]
        tauto
    refine ((congrArg (Mark.map φ '' ·) h₅).trans ?_).trans (congrArg₂ (· ∪ ·) h₅.symm
      (congrArg (fun h => upright b h (h + c)) (Nat.cast_succ d.length).symm))
    refine ((image_union _ _ _).trans (congrArg₂ (· ∪ ·) e₁ ((image_union _ _ _).trans
      (congrArg₂ (· ∪ ·) ((image_union _ _ _).trans (congrArg₂ (· ∪ ·) (e₂ _ _) h₃)) h₄)))).trans ?_
    exact h₆ _ _ _ _ _

end CategoryTheory.PivotalCategoryB.GraphMarks
