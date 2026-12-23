/-
Books over star-like discs with decorations.
-/
import Canon.Models.FurtherTheory.Picture.StarDisc

/-!
# Decorated books

A book is a vertical line through the middle of the cube with any number of pages that end on it,
with any labels and signs; its middle square is a star-like disc with decorations.

## Main definitions and results

* `FurtherTheory.bookMark`: the book with the given line and pages.
* `FurtherTheory.exists_bookChart`, `FurtherTheory.exists_starDiscChart`: the books and their middle
  squares have charts.
-/

open Set Filter Topology DefectTQFT

noncomputable section

namespace FurtherTheory

universe u

variable {L : Fin 4 → Type u}

/-- The slope of page `j` of a book with `n` pages against the middle coordinate. -/
def pageSlope (n j : ℕ) : ℝ :=
  slot n j - 1 / 2

/-- The book over a star-like disc: the vertical line `X` of sign `σ` in the middle of the cube and
pages with the letters of `l`, which leave it towards the high end of the middle coordinate and are
met in this order counterclockwise seen from above, the regions as in a stack. -/
def bookMark (s t : L 2 → L 3) (a : L 3) (X : L 1) (σ : ℤˣ) (l : List (L 2 × ℤˣ))
    (q : Fin 3 → ℝ) : Mark L :=
  if q 1 = 1 / 2 ∧ q 0 = 1 / 2 then .line X σ
  else if 1 / 2 < q 1 then
    stackMark s t a (placed l fun j => 1 / 2 + pageSlope l.length j * (q 1 - 1 / 2)) (q 0)
  else .bulk a

variable {s t : L 2 → L 3} {a : L 3} {X : L 1} {σ : ℤˣ} {l : List (L 2 × ℤˣ)}

/-- Two pages of different numbers have different slopes. -/
theorem pageSlope_injective (n : ℕ) : Function.Injective (pageSlope n) := fun i j h => by
  simp only [pageSlope, slot] at h
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp at h
  exact_mod_cast (by linarith : (i : ℝ) = j)

/-- The pages are at most half as steep as the diagonals. -/
theorem abs_pageSlope {n j : ℕ} (hj : j < n) : |pageSlope n j| ≤ 1 / 2 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have h1 : ((j : ℝ) + 1) / (n + 1) ≤ 1 := (div_le_one hn).2 (by linarith)
  have h0 : 0 ≤ ((j : ℝ) + 1) / (n + 1) := by positivity
  simp only [pageSlope, slot, abs_le]
  constructor <;> linarith

/-- A picture with bulks only is regular. -/
theorem isRegularPicture_of_bulk {ν : (Fin 3 → ℝ) → Mark L} {S : Set (Fin 3 → ℝ)}
    (h : ∀ q ∈ S, ∃ u, ν q = .bulk u) : IsRegularPicture ν S where
  steady q hq _ := eventually_nhdsWithin_of_forall fun r hr e => by
    obtain ⟨u, hu⟩ := h q hq
    obtain ⟨u', hu'⟩ := h r hr
    rw [hu, hu'] at e ⊢
    simpa [Mark.stratum] using e
  folded q hq x hx := by
    obtain ⟨u, hu⟩ := h q hq
    rw [hu] at hx
    cases hx
  finite_surface _ _ := finite_empty.subset fun q ⟨hq, _, _, h2⟩ => by
    obtain ⟨u, hu⟩ := h q hq
    rw [hu] at h2
    simp [Mark.stratum] at h2
  finite_line _ := finite_empty.subset fun q ⟨hq, _, h1⟩ => by
    obtain ⟨u, hu⟩ := h q hq
    rw [hu] at h1
    simp [Mark.stratum] at h1
  ne_point q hq := by
    obtain ⟨u, hu⟩ := h q hq
    rw [hu]
    simp [Mark.stratum]

/-- The books are regular pictures. -/
theorem isRegularPicture_bookMark :
    IsRegularPicture (bookMark s t a X σ l) (boxWithHoles ![1, 1, 1] []) := by
  classical
  set C := boxWithHoles ![1, 1, 1] []
  set ν : (Fin 3 → ℝ) → Mark L := fun q => if 1 / 2 < q 1 then
    stackMark s t a (placed l fun j => 1 / 2 + pageSlope l.length j * (q 1 - 1 / 2)) (q 0)
    else .bulk a with hν
  have hcases : ∀ q, (ν q).stratum.1 ≠ 1 ∧ ∀ x, ν q ≠ .crease x := fun q => by
    simp only [hν]
    split_ifs with h
    · exact ⟨stratum_stackMark_ne_one a _ _, fun x => stackMark_ne_crease a _ _ x⟩
    · exact ⟨(by decide : (3 : Fin 4) ≠ 1), fun x => nofun⟩
  refine IsRegularPicture.insertPoint (1 / 2) (1 / 2) (.inl rfl) ?_ (fun q => (hcases q).1)
    fun q => (hcases q).2
  refine IsRegularPicture.union_of_isOpen (U := {q : Fin 3 → ℝ | 1 / 2 < q 1})
    (V := {q : Fin 3 → ℝ | q 1 < 1 / 2 ∨ |q 1 - 1 / 2| < |q 0 - 1 / 2|}) ?_ ?_
    (isOpen_lt continuous_const (continuous_apply 1))
    ((isOpen_lt (continuous_apply 1) continuous_const).union
      (isOpen_lt (((continuous_apply 1).sub continuous_const).abs)
        (((continuous_apply 0).sub continuous_const).abs))) ?_
  · refine (isRegularPicture_stack (s := s) (t := t) a l
      (h := fun j y => 1 / 2 + pageSlope l.length j * (y - 1 / 2)) (fun j => by fun_prop)
      (S := {q | 1 / 2 < q 1}) fun q hq i j _ _ hi hj => pageSlope_injective l.length ?_).mono
        inter_subset_right |>.congr fun q hq => if_pos hq.2
    exact mul_right_cancel₀ (sub_ne_zero.2 (ne_of_gt hq)) (by linarith)
  · refine isRegularPicture_of_bulk fun q ⟨_, hq⟩ => ?_
    split_ifs with h
    swap
    · exact ⟨a, rfl⟩
    rcases stackMark_cases (s := s) (t := t) a
      (placed l fun j => 1 / 2 + pageSlope l.length j * (q 1 - 1 / 2)) (q 0) with
      ⟨p, hp, hpx, -⟩ | hu
    · obtain ⟨j, hj, e⟩ := exists_index_of_mem_placed hp
      rcases hq with hq | hq
      · exact absurd h hq.not_gt
      have h' : q 0 - 1 / 2 = pageSlope l.length j * (q 1 - 1 / 2) := by linarith
      rw [h', abs_mul] at hq
      nlinarith [abs_pageSlope hj, abs_nonneg (q 1 - 1 / 2)]
    · exact hu
  · rintro q ⟨-, hq⟩
    rcases lt_trichotomy (q 1) (1 / 2) with h | h | h
    · exact .inr (.inl h)
    · refine .inr (.inr ?_)
      rw [h, sub_self, abs_zero, abs_pos, sub_ne_zero]
      exact fun e => hq ⟨h, e⟩
    · exact .inl h

/-- The books are semilinear. -/
theorem isSemilinear_bookMark : IsSemilinear (bookMark s t a X σ l) := by
  classical
  have hc : ∀ i, IsPiecewiseAffine fun q : Fin 3 → ℝ => q i := IsPiecewiseAffine.id.apply
  have hlt : IsSemilinear fun q : Fin 3 → ℝ => 1 / 2 < q 1 := by
    simpa only [not_le] using ((hc 1).isSemilinear_le (IsPiecewiseAffine.const (1 / 2))).map Not
  refine (((hc 1).isSemilinear_eq (.const _)).and ((hc 0).isSemilinear_eq (.const _))).ite
    (.const _) (hlt.ite (isSemilinear_stackMark s t a l (fun j => ?_) (hc 0)) (.const _))
  let A : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
    (pageSlope l.length j • LinearMap.proj 1).toAffineMap +
      AffineMap.const ℝ (Fin 3 → ℝ) (1 / 2 - pageSlope l.length j * (1 / 2))
  convert IsPiecewiseAffine.of_affine A (AffineMap.continuous_of_finiteDimensional A) using 1
  funext q
  simp [A]
  ring

/-- For every label and sign of the line and every word of pages there is a complex with a chart
on the book. -/
theorem exists_bookChart (s t : L 2 → L 3) (a : L 3) (X : L 1) (σ : ℤˣ)
    (l : List (L 2 × ℤˣ)) : ∃ P : StratifiedComplex L 0,
      Nonempty (P.PictureIso (boxWithHoles ![1, 1, 1] []) (bookMark s t a X σ l) fun _ => []) :=
  exists_chart_of_regular isRegularPicture_bookMark isSemilinear_bookMark

/-- A book is the same at every height. -/
theorem bookMark_add_vertical (q : Fin 3 → ℝ) (z : ℝ) :
    bookMark s t a X σ l (q + z • Pi.single 2 1) = bookMark s t a X σ l q := by
  simp [bookMark]

/-- For every sign of the centre and every word there is a complex of shift one with a chart on
the star-like disc, the middle square of the book. -/
theorem exists_starDiscChart (s t : L 2 → L 3) (a : L 3) (X : L 1) (σ : ℤˣ)
    (l : List (L 2 × ℤˣ)) : ∃ P : StratifiedComplex L 1,
      Nonempty (P.PictureIso middleDisc (bookMark s t a X σ l) fun _ => [Pi.single 2 1]) := by
  simpa using exists_discChart_of_regular isRegularPicture_bookMark
    (isSemilinear_bookMark (s := s) (t := t) (a := a) (X := X) (σ := σ) (l := l))
    bookMark_add_vertical one_ne_zero

end FurtherTheory

end
