/-
The picture plane of a drawn closed braid as the square of ribbon diagrams.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Closure.Straighten
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.DrawnArc
import Canon.RibbonGraph.Boundary

/-!
# A drawn closed braid in a round box

The page of a drawing on `n` slots is carried into the open square by an affine map, the height
above the page going to the first coordinate.  The round closure of the box with radius `n + 3/4`
then puts a point of the square, at a height, where the drawing puts the point of the page at the
angle of that height.

## Main definitions

* `ShortProofs.SurgeryHQFT.drawnPlace`: the place in the square of a point of the page.
* `ShortProofs.SurgeryHQFT.drawnRow`: signed colours at the places of the slots.

## Main results

* `ShortProofs.SurgeryHQFT.boxMap_drawnPlace`: the round closure at a place.
-/

open Set RibbonGraphB FieldTheoryResults.SurgeryHQFT Braid.ClosedBraid
open DefectTQFT.SurgeryHQFT.OpenBook (IsBox)
open scoped ContDiff Real

universe u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {n : ℕ}

/-- The place in the square of a point of the page of a drawing. -/
def drawnPlace (n : ℕ) (z : ℂ) : ℝ × ℝ :=
  (1 / 2 - z.im / 2, (z.re + 3 / 4) / (n + 1 / 2))

theorem drawnPlace_natCast (n j : ℕ) :
    drawnPlace n (j : ℂ) = (1 / 2, ((j : ℝ) + 3 / 4) / (n + 1 / 2)) := by
  simp [drawnPlace]

theorem contDiff_drawnPlace (n : ℕ) : ContDiff ℝ ∞ (drawnPlace n) :=
  (contDiff_const.sub (Complex.imCLM.contDiff.div_const _)).prodMk
    ((Complex.reCLM.contDiff.add contDiff_const).div_const _)

theorem drawnPlace_injective : Function.Injective (drawnPlace n) := fun z z' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have hn : ((n : ℝ) + 1 / 2) ≠ 0 := by positivity
  refine Complex.ext ?_ (by linarith)
  linarith [(div_left_inj' hn).1 h₂]

/-- The strip about the drawing lies in the square. -/
theorem drawnPlace_mem {z : ℂ} (hre : -(3 / 4) < z.re) (hre' : z.re < n - 1 / 4)
    (him : |z.im| < 1) : drawnPlace n z ∈ openSquare := by
  have hn : (0 : ℝ) < n + 1 / 2 := by positivity
  obtain ⟨h₁, h₂⟩ := abs_lt.1 him
  exact ⟨⟨by simp only [drawnPlace]; linarith, by simp only [drawnPlace]; linarith⟩,
    ⟨div_pos (by linarith) hn, (div_lt_one hn).2 (by linarith)⟩⟩

theorem strictMono_drawnPlace_slot :
    StrictMono fun j : Fin n => (drawnPlace n ((j : ℕ) : ℂ)).2 := fun i j h => by
  have h' : ((i : ℕ) : ℝ) < (j : ℕ) := Nat.cast_lt.2 h
  simp only [drawnPlace_natCast]
  exact (div_lt_div_iff_of_pos_right (by positivity)).2 (by linarith)

/-- The slots have their places in the square. -/
theorem drawnPlace_slot_mem (j : Fin n) : drawnPlace n ((j : ℕ) : ℂ) ∈ openSquare := by
  have h : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have h0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  exact drawnPlace_mem (by simp only [Complex.natCast_re]; linarith)
    (by simp only [Complex.natCast_re]; linarith) (by simp)

/-- **Signed colours at the places of the slots**, framed towards the viewer. -/
def drawnRow {A : Type u} (a : Fin n → A × Bool) : Boundary A where
  pts := range fun j : Fin n => (drawnPlace n ((j : ℕ) : ℂ), ((1 : ℝ), (0 : ℝ)), (a j).1, (a j).2)
  finite := finite_range _
  mem_openSquare := by rintro _ ⟨j, rfl⟩; exact drawnPlace_slot_mem j
  framing_ne_zero := by rintro _ ⟨j, rfl⟩; simp
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [strictMono_drawnPlace_slot.injective (congrArg Prod.snd h)]

/-- The round closure of a place at a height is the point of space over the point of the page at
the angle of the height. -/
theorem boxMap_drawnPlace (τ : ℝ → ℝ) (z : ℂ) (u : ℝ) :
    DefectTQFT.SurgeryHQFT.OpenBook.boxMap ((n : ℝ) + 3 / 4) ((n : ℝ) + 1 / 2) 2 τ
        ((drawnPlace n z).1, (drawnPlace n z).2, u) =
      Knot.coords3 (spacePoint n z (2 * π * τ u)) := by
  have hn : ((n : ℝ) + 1 / 2) ≠ 0 := by positivity
  simp only [DefectTQFT.SurgeryHQFT.OpenBook.boxMap, drawnPlace, spacePoint, Knot.coords3_apply,
    cyl_apply_zero, cyl_apply_one, cyl_apply_two, pagePos, mul_div_cancel₀ _ hn]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals ring_nf

/-- The data of the round closure of a drawing, with any time. -/
theorem isBox_drawn {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hd : ∀ u, deriv τ u < 0)
    (h4 : ∀ u, τ (u + 4) = τ u - 1) : IsBox ((n : ℝ) + 3 / 4) ((n : ℝ) + 1 / 2) 2 τ where
  pos := by positivity
  lt := by linarith
  scale_pos := two_pos
  contDiff := hτ
  deriv_neg := hd
  add_four := h4

end ShortProofs.SurgeryHQFT

end
