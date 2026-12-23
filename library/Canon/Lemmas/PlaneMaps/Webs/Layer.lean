/-
The layers of a drawing are deformed to layers of a planar web.
-/
import Canon.Lemmas.PlaneMaps.Deform.BendVertex
import Canon.Lemmas.PlaneMaps.Deform.Exchange

/-!
# Layers of drawings and of webs

In a layer of a drawing the piece stands over its first end and the strands on its right pass by at
some distance. In a planar web the piece stands in the middle and the other strands are straight. A
deformation of the plane along horizontal lines carries one picture to the other.

## Main results

* `CategoryTheory.PivotalCategoryB.GraphMarks.exists_isLayerMap`
-/

open CategoryTheory MonoidalCategory Set

universe t v u

namespace CategoryTheory.PivotalCategoryB.GraphMarks

/-- A homeomorphism of the sphere that carries the plane to the plane. -/
theorem apply_infty_of_forall {φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (h : ∀ x y : ℝ, φ (⟨x, y⟩ : ℂ) ≠ OnePoint.infty) : φ OnePoint.infty = OnePoint.infty := by
  rw [← φ.eq_symm_apply]
  induction e : φ.symm OnePoint.infty using OnePoint.rec with
  | infty => rfl
  | coe z => exact absurd (φ.symm_apply_eq.1 e).symm (h z.re z.im)

/-- At the height `y` the points on the right of `e y` are moved by `c y`, those at a distance less
than one by less. -/
theorem exists_spread {c e : ℝ → ℝ} (hc : Continuous c) (he : Continuous e)
    (h : ∀ y, -(1 / 2) ≤ c y) {M : ℝ} (hM : ∀ y, c y ≤ M) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      ∀ x y : ℝ, φ (⟨x, y⟩ : ℂ) = (⟨x + c y * ramp (x - e y), y⟩ : ℂ) := by
  have hr := continuous_ramp
  refine Homeomorph.exists_horizontal (f := fun y x => x + c y * ramp (x - e y)) (by fun_prop)
    (fun y a b hab => ?_) (C := max M (1 / 2)) fun y x => ?_
  · have h₁ := sub_nonneg.2 (ramp_mono (sub_le_sub_right hab.le (e y)))
    have h₂ := ramp_sub_le (sub_le_sub_right hab.le (e y))
    have h₃ := mul_le_mul_of_nonneg_right (h y) h₁
    have h₄ : c y * (ramp (b - e y) - ramp (a - e y)) =
      c y * ramp (b - e y) - c y * ramp (a - e y) := mul_sub _ _ _
    dsimp only
    linarith
  · obtain ⟨h₁, h₂⟩ := ramp_mem (x - e y)
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg h₁]
    refine (mul_le_of_le_one_right (abs_nonneg _) h₂).trans (abs_le.2 ⟨?_, ?_⟩)
    · linarith [h y, le_max_right M (1 / 2)]
    · exact (hM y).trans (le_max_left _ _)

/-- A map of the layer between the heights `-2` and `0`, with `p` strands on the left of a piece
that has `m` ends below and `n` above: it moves the piece to the middle of its ends, and makes the
strands on its right straight. -/
structure IsLayerMap (p m n : ℕ) (φ : OnePoint ℂ → OnePoint ℂ) : Prop where
  /-- The piece. -/
  piece : φ (⟨p, -1⟩ : ℂ) = (⟨p + (m + n - 1) / 2, -1⟩ : ℂ)
  /-- The strands. -/
  strand : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (y : ℝ) (k i : ℕ), (y = -2 + t ∧ k = m ∨ y = -t ∧ k = n) →
    (i < p → φ (⟨i, y⟩ : ℂ) = (⟨i, y⟩ : ℂ)) ∧
    (p ≤ i → i < p + k →
      φ (⟨i + t * (p - i), y⟩ : ℂ) = (⟨i + t * (p + (m + n - 1) / 2 - i), y⟩ : ℂ)) ∧
    (p + k ≤ i → φ (⟨i + t * (1 - k), y⟩ : ℂ) = (⟨i + t * ((m + n) / 2 - k), y⟩ : ℂ))

/-- The layers of drawings can be deformed to layers of webs. -/
theorem exists_isLayerMap (p m n : ℕ) : ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ,
    (Homeomorph.refl _).IsotopicB φ ∧ φ OnePoint.infty = OnePoint.infty ∧ IsLayerMap p m n φ ∧
    ∀ x y : ℝ, y ≤ -2 ∨ 0 ≤ y → φ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ) := by
  have hr := continuous_ramp
  let τ : ℝ → ℝ := fun y => ramp (1 - |y + 1|)
  have hτ : Continuous τ := by fun_prop
  have hτ' : ∀ y, τ y ∈ Icc (0 : ℝ) 1 := fun y => ramp_mem _
  have h₀ : (0 : ℝ) ≤ m + n := by positivity
  have h₁ : ∀ y, 0 ≤ τ y * (m + n) ∧ τ y * (m + n) ≤ m + n := fun y =>
    ⟨mul_nonneg (hτ' y).1 h₀, mul_le_of_le_one_left h₀ (hτ' y).2⟩
  obtain ⟨φ, hφ, hφ₁⟩ := exists_spread (c := fun y => τ y * ((m + n - 1) / 2))
    (e := fun _ => (p : ℝ) - 1) (by fun_prop) (by fun_prop) (M := (m + n) / 2)
    (fun y => by linarith [(hτ' y).2, (h₁ y).1]) fun y => by linarith [(hτ' y).1, (h₁ y).2]
  obtain ⟨ψ, hψ, hψ₁⟩ := exists_spread (c := fun y => -(τ y / 2))
    (e := fun y => (p : ℝ) - 1 + τ y + (m * max 0 (-1 - y) + n * max 0 (y + 1)) +
      τ y * ((m + n - 1) / 2)) (by fun_prop) (by fun_prop) (M := 0)
    (fun y => by linarith [(hτ' y).2]) fun y => by linarith [(hτ' y).1]
  refine ⟨φ.trans ψ, hφ.trans_homeomorph hψ, apply_infty_of_forall fun x y => by
    rw [Homeomorph.trans_apply, hφ₁, hψ₁]
    exact OnePoint.coe_ne_infty _, ⟨?_, fun t ht y k i hy => ?_⟩, fun x y hy => ?_⟩
  rotate_right
  · have h : τ y = 0 := ramp_of_nonpos (by
      rcases hy with hy | hy
      · linarith [neg_le_abs (y + 1)]
      · linarith [le_abs_self (y + 1)])
    rw [Homeomorph.trans_apply, hφ₁, hψ₁]
    simp [h]
  · have h : τ (-1) = 1 := by simp [τ, ramp]
    rw [Homeomorph.trans_apply, hφ₁, hψ₁, h, ramp_of_one_le (by linarith), ramp_of_nonpos (by simp)]
    simp
  · have h : τ y = t := by
      have h₂ : |y + 1| = 1 - t := by
        rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · rw [abs_of_nonpos] <;> linarith [ht.2]
        · rw [abs_of_nonneg] <;> linarith [ht.2]
      simp only [τ, h₂, sub_sub_cancel]
      exact ramp_of_mem ht
    have h' : (m : ℝ) * max 0 (-1 - y) + n * max 0 (y + 1) = k * (1 - t) := by
      rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [max_eq_right (by linarith [ht.2]), max_eq_left (by linarith [ht.2])]
        ring
      · rw [max_eq_left (by linarith [ht.2]), max_eq_right (by linarith [ht.2])]
        ring
    have h₂ : 0 ≤ (k : ℝ) * (1 - t) := mul_nonneg (Nat.cast_nonneg k) (by linarith [ht.2])
    have h₃ := mul_nonneg ht.1 h₀
    have h₄ : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    simp only [Homeomorph.trans_apply, hφ₁, hψ₁, h, h']
    refine ⟨fun hi => ?_, fun hi hi' => ?_, fun hi => ?_⟩
    · have hi : (i : ℝ) + 1 ≤ p := by exact_mod_cast hi
      rw [ramp_of_nonpos (by linarith : i - ((p : ℝ) - 1) ≤ 0), mul_zero, add_zero,
        ramp_of_nonpos (by linarith [ht.1]), mul_zero, add_zero]
    · have hi : (p : ℝ) ≤ i := by exact_mod_cast hi
      have hi' : (i : ℝ) + 1 ≤ p + k := by exact_mod_cast hi'
      have h₅ := mul_nonneg h₄ (sub_nonneg.2 hi)
      have h₆ := mul_nonneg h₄ (sub_nonneg.2 hi')
      rw [ramp_of_one_le (by linarith : 1 ≤ i + t * (p - i) - ((p : ℝ) - 1)), mul_one,
        ramp_of_nonpos (by linarith), mul_zero, add_zero]
      exact congrArg _ (Complex.ext (by ring) rfl)
    · have hi : (p : ℝ) + k ≤ i := by exact_mod_cast hi
      rw [ramp_of_one_le (by linarith [ht.1] : 1 ≤ i + t * (1 - k) - ((p : ℝ) - 1)), mul_one,
        ramp_of_one_le (by linarith), mul_one]
      exact congrArg _ (Complex.ext (by ring) rfl)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C}

/-- A map that carries straight strands to straight strands carries their marks. -/
theorem image_arrowMarks {φ : OnePoint ℂ → OnePoint ℂ} {w : List (L × Bool)} {f g f' g' : ℕ → ℂ}
    (h : ∀ i < w.length, f i ≠ g i) (h' : ∀ i < w.length, f' i ≠ g' i)
    (hφ : ∀ i < w.length, ∀ s ∈ Icc (0 : ℝ) 1, φ (line (f i) (g i) s) = line (f' i) (g' i) s) :
    Mark.map φ '' arrowMarks (obj := obj) (rowArrows w f g) = arrowMarks (rowArrows w f' g') := by
  rw [← rowMarks_line h, ← rowMarks_line h']
  exact image_rowMarks (OrderIso.refl ℝ) hφ

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The strands of two rows beside each other. -/
theorem rowArrows_append (a b : List (L × Bool)) (f g : ℕ → ℂ) :
    rowArrows (a ++ b) f g = rowArrows a f g ∪
      rowArrows b (fun i => f (a.length + i)) fun i => g (a.length + i) := by
  ext x
  constructor
  · rintro ⟨i, e, h, rfl⟩
    rcases lt_or_ge i a.length with hi | hi
    · exact .inl ⟨i, e, (List.getElem?_append_left hi).symm.trans h, rfl⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      refine .inr ⟨j, e, ?_, rfl⟩
      rwa [List.getElem?_append_right hi, Nat.add_sub_cancel_left] at h
  · rintro (⟨i, e, h, rfl⟩ | ⟨i, e, h, rfl⟩)
    · exact ⟨i, e, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h, rfl⟩
    · refine ⟨a.length + i, e, ?_, rfl⟩
      rwa [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The strands of a row depend on their ends. -/
theorem rowArrows_congr {w : List (L × Bool)} {f g f' g' : ℕ → ℂ} (h : ∀ i < w.length, f i = f' i)
    (h' : ∀ i < w.length, g i = g' i) : rowArrows w f g = rowArrows w f' g' := by
  have key : ∀ {i : ℕ} {e : L × Bool}, w[i]? = some e → f i = f' i ∧ g i = g' i := fun he =>
    ⟨h _ (List.getElem?_eq_some_iff.1 he).1, h' _ (List.getElem?_eq_some_iff.1 he).1⟩
  ext x
  constructor <;> rintro ⟨i, e, he, rfl⟩ <;> refine ⟨i, e, he, ?_⟩ <;> rw [(key he).1, (key he).2]

/-- The marks of straight strands that go on straight. -/
theorem arrowMarks_union_of_midpoint {w : List (L × Bool)} {A B D : ℕ → ℂ}
    (h : ∀ i < w.length, A i ≠ D i)
    (hB : ∀ i < w.length, B i = AffineMap.lineMap (A i) (D i) (1 / 2 : ℝ)) :
    arrowMarks (obj := obj) (rowArrows w A B) ∪ arrowMarks (rowArrows w B D) =
      arrowMarks (rowArrows w A D) := by
  have h₁ : ∀ i < w.length, A i ≠ B i := fun i hi => by
    rw [hB i hi]
    exact fun e => h i hi ((AffineMap.lineMap_eq_left_iff.1 e.symm).resolve_right (by norm_num))
  have h₂ : ∀ i < w.length, B i ≠ D i := fun i hi => by
    rw [hB i hi]
    exact fun e => h i hi ((AffineMap.lineMap_eq_right_iff.1 e).resolve_right (by norm_num))
  rw [← rowMarks_line h, ← rowMarks_line h₁, ← rowMarks_line h₂]
  exact rowMarks_line_union w (by norm_num) hB

/-- A point of a line. -/
theorem line_mk (x y x' y' s : ℝ) :
    line ⟨x, y⟩ ⟨x', y'⟩ s = (⟨x + s * (x' - x), y + s * (y' - y)⟩ : ℂ) :=
  congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext
    (by simp [AffineMap.lineMap_apply, add_comm]) (by simp [AffineMap.lineMap_apply, add_comm]))

section

variable {p m n : ℕ} {φ Φ : OnePoint ℂ → OnePoint ℂ} {h : ℝ}

/-- The strands below a piece. -/
theorem IsLayerMap.lower (hφ : IsLayerMap p m n φ)
    (hΦ : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, Φ (⟨x, h + s⟩ : ℂ) = φ (⟨x, 2 * s - 2⟩ : ℂ)) (i : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : Φ (line ⟨i, h⟩ ⟨midPlace p m i, h + 1 / 2⟩ s) =
      line ⟨i, -2⟩ ⟨if i < p then i else if i < p + m then p + (m + n - 1) / 2 else
        i + (n - m) / 2, -1⟩ s := by
  obtain ⟨h₁, h₂, h₃⟩ := hφ.strand s hs (-2 + s) m i (.inl ⟨rfl, rfl⟩)
  have h₀ : Φ (line ⟨i, h⟩ ⟨midPlace p m i, h + 1 / 2⟩ s) =
      φ (⟨i + s * (midPlace p m i - i), -2 + s⟩ : ℂ) := by
    rw [line_mk, show h + s * (h + 1 / 2 - h) = h + s / 2 by ring, hΦ _ _ ⟨by linarith [hs.1],
      by linarith [hs.2]⟩, show 2 * (s / 2) - 2 = -2 + s by ring]
  rw [h₀, line_mk, show -2 + s * (-1 - -2) = -2 + s by ring, midPlace]
  split_ifs with hi hi'
  · simpa using h₁ hi
  · exact h₂ (not_lt.1 hi) hi'
  · have h₄ : ((i + 1 - m : ℕ) : ℝ) = i + 1 - m := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [h₄, show (i : ℝ) + s * (i + 1 - m - i) = i + s * (1 - m) by ring, h₃ (not_lt.1 hi')]
    exact congrArg _ (Complex.ext (by ring) rfl)

/-- The strands above a piece. -/
theorem IsLayerMap.upper (hφ : IsLayerMap p m n φ)
    (hΦ : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, Φ (⟨x, h + s⟩ : ℂ) = φ (⟨x, 2 * s - 2⟩ : ℂ)) (i : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : Φ (line ⟨midPlace p n i, h + 1 / 2⟩ ⟨i, h + 1⟩ s) =
      line ⟨if i < p then i else if i < p + n then p + (m + n - 1) / 2 else
        i + (m - n) / 2, -1⟩ ⟨i, 0⟩ s := by
  obtain ⟨h₁, h₂, h₃⟩ := hφ.strand (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (-(1 - s)) n i
    (.inr ⟨rfl, rfl⟩)
  have h₀ : Φ (line ⟨midPlace p n i, h + 1 / 2⟩ ⟨i, h + 1⟩ s) =
      φ (⟨i + (1 - s) * (midPlace p n i - i), -(1 - s)⟩ : ℂ) := by
    rw [line_mk, show h + 1 / 2 + s * (h + 1 - (h + 1 / 2)) = h + (1 + s) / 2 by ring,
      hΦ _ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      show 2 * ((1 + s) / 2) - 2 = -(1 - s) by ring]
    exact congrArg (fun z : ℂ => φ z) (Complex.ext (by ring) rfl)
  rw [h₀, line_mk, show -1 + s * (0 - -1) = -(1 - s) by ring, midPlace]
  split_ifs with hi hi'
  · simpa using h₁ hi
  · rw [h₂ (not_lt.1 hi) hi']
    exact congrArg _ (Complex.ext (by ring) rfl)
  · have h₄ : ((i + 1 - n : ℕ) : ℝ) = i + 1 - n := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [h₄, show (i : ℝ) + (1 - s) * (i + 1 - n - i) = i + (1 - s) * (1 - n) by ring,
      h₃ (not_lt.1 hi')]
    exact congrArg _ (Complex.ext (by ring) rfl)

/-- A map that carries a straight strand to a straight strand carries its germs. -/
theorem map_segmentGerm {A B A' B' : ℂ} (h : A ≠ B) (h' : A' ≠ B')
    (hφ : ∀ s ∈ Icc (0 : ℝ) 1, φ (line A B s) = line A' B' s) :
    Filter.map φ (segmentGerm A B) = segmentGerm A' B' := by
  have e := segmentGerm_lineMap h 0 1
  have e' := segmentGerm_lineMap h' 0 1
  rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at e e'
  rw [e, e', Filter.map_map]
  refine Filter.map_congr (eventually_nhdsWithin_of_forall fun s hs => hφ s ?_)
  rw [openSegment_eq_Ioo one_pos] at hs
  exact Ioo_subset_Icc_self hs

/-- The strands at a vertex. -/
theorem IsLayerMap.map_segmentGerm (hφ : IsLayerMap p 0 n φ)
    (hΦ : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, Φ (⟨x, h + s⟩ : ℂ) = φ (⟨x, 2 * s - 2⟩ : ℂ)) {j : ℕ}
    (hj : j < n) : Filter.map Φ (segmentGerm ⟨p, h + 1 / 2⟩ ⟨p + j, h + 1⟩) =
      segmentGerm ⟨p + (n - 1) / 2, -1⟩ ⟨p + j, 0⟩ := by
  refine GraphMarks.map_segmentGerm (fun e => ?_) (fun e => ?_) fun s hs => ?_
  · linarith [congrArg Complex.im e]
  · linarith [congrArg Complex.im e]
  · have h₁ := hφ.upper hΦ (p + j) hs
    rw [if_neg (by omega), if_pos (by omega), midPlace, if_neg (by omega), if_pos (by omega)] at h₁
    simpa using h₁

end

/-- **A layer of a drawing is deformed to a layer of a web.** -/
theorem IsLayerMap.image_layerArrows {P M N Q : List (L × Bool)} {φ Φ : OnePoint ℂ → OnePoint ℂ}
    (hφ : IsLayerMap P.length M.length N.length φ) {h : ℝ}
    (hΦ : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, Φ (⟨x, h + s⟩ : ℂ) = φ (⟨x, 2 * s - 2⟩ : ℂ)) {c : ℂ}
    (hc : c = ⟨P.length + (M.length + N.length - 1) / 2, -1⟩) :
    Mark.map Φ '' arrowMarks (obj := obj)
        (rowArrows (P ++ (M ++ Q)) (fun i => ⟨i, h⟩)
            (fun i => ⟨midPlace P.length M.length i, h + 1 / 2⟩) ∪
          rowArrows (P ++ (N ++ Q)) (fun i => ⟨midPlace P.length N.length i, h + 1 / 2⟩)
            fun i => ⟨i, h + 1⟩) =
      arrowMarks (rowArrows P (fun i => ⟨i, -2⟩) (fun i => ⟨i, 0⟩) ∪
        rowArrows Q (fun i => ⟨P.length + M.length + i, -2⟩)
          (fun i => ⟨P.length + N.length + i, 0⟩) ∪
        rowArrows M (fun i => ⟨P.length + i, -2⟩) (fun _ => c) ∪
        rowArrows N (fun _ => c) fun i => ⟨P.length + i, 0⟩) := by
  subst hc
  have hne : ∀ {x y x' y' : ℝ}, y < y' → (⟨x, y⟩ : ℂ) ≠ ⟨x', y'⟩ := fun h e =>
    h.ne (congrArg Complex.im e)
  rw [arrowMarks_union, image_union,
    image_arrowMarks (fun i _ => hne (by linarith)) (fun i _ => hne (by norm_num))
      (fun i _ s hs => hφ.lower hΦ i hs),
    image_arrowMarks (fun i _ => hne (by linarith)) (fun i _ => hne (by norm_num))
      (fun i _ s hs => hφ.upper hΦ i hs)]
  rw [rowArrows_append P, rowArrows_append M, rowArrows_append P, rowArrows_append N]
  let q : ℕ → ℂ := fun i => ⟨P.length + M.length + i + (N.length - M.length) / 2, -1⟩
  refine (congrArg₂ (· ∪ ·) (congrArg _ (congrArg₂ (· ∪ ·)
    (rowArrows_congr (f' := fun i => ⟨i, -2⟩) (g' := fun i => ⟨i, -1⟩) (fun _ _ => rfl)
      fun i hi => by rw [if_pos hi])
    (congrArg₂ (· ∪ ·)
      (rowArrows_congr (f' := fun i => ⟨P.length + i, -2⟩)
        (g' := fun _ => ⟨P.length + (M.length + N.length - 1) / 2, -1⟩)
        (fun i _ => by push_cast; rfl) fun i hi => by rw [if_neg (by omega), if_pos (by omega)])
      (rowArrows_congr (f' := fun i => ⟨P.length + M.length + i, -2⟩) (g' := q)
        (fun i _ => by push_cast; rw [add_assoc])
        fun i hi => by
          rw [if_neg (by omega), if_neg (by omega)]
          exact Complex.ext (by push_cast; ring) rfl))))
    (congrArg _ (congrArg₂ (· ∪ ·)
      (rowArrows_congr (f' := fun i => ⟨i, -1⟩) (g' := fun i => ⟨i, 0⟩)
        (fun i hi => by rw [if_pos hi]) fun _ _ => rfl)
      (congrArg₂ (· ∪ ·)
        (rowArrows_congr (f' := fun _ => ⟨P.length + (M.length + N.length - 1) / 2, -1⟩)
          (g' := fun i => ⟨P.length + i, 0⟩)
          (fun i hi => by rw [if_neg (by omega), if_pos (by omega)]) fun i _ => by push_cast; rfl)
        (rowArrows_congr (f' := q) (g' := fun i => ⟨P.length + N.length + i, 0⟩)
          (fun i hi => by
            rw [if_neg (by omega), if_neg (by omega)]
            exact Complex.ext (by push_cast; ring) rfl)
          fun i _ => by push_cast; rw [add_assoc]))))).trans ?_
  simp only [arrowMarks_union]
  rw [← arrowMarks_union_of_midpoint (w := P) (A := fun i => ⟨i, -2⟩) (B := fun i => ⟨i, -1⟩)
      (D := fun i => ⟨i, 0⟩) (fun i _ => hne (by norm_num)) fun i _ => ?_,
    ← arrowMarks_union_of_midpoint (w := Q) (A := fun i => ⟨P.length + M.length + i, -2⟩) (B := q)
      (D := fun i => ⟨P.length + N.length + i, 0⟩) (fun i _ => hne (by norm_num)) fun i _ => ?_]
  · ac_rfl
  · exact Complex.ext (by simp [AffineMap.lineMap_apply, q]; ring)
      (by norm_num [AffineMap.lineMap_apply, q])
  · exact Complex.ext (by simp [AffineMap.lineMap_apply]) (by norm_num [AffineMap.lineMap_apply])

end CategoryTheory.PivotalCategoryB.GraphMarks
