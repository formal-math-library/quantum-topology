import Canon.Lemmas.Skein.Stated.SquareEdgeChart

/-!
# Shrinking the cube off three of its sides

`SquareEdgeChart.shrink` is an embedding of the cube into itself which is the identity on the half
cube, keeps the bottom face at the bottom and moves the left, the right and the top side inside.
-/

noncomputable section

open Set ThickenedOrientation
open scoped Manifold ContDiff

namespace SquareEdgeChart

/-- The identity up to `3/4`, at half speed after. -/
def squeeze (x : ℝ) : ℝ := min x (3 / 4 + (x - 3 / 4) / 2)

theorem squeeze_of_le {x : ℝ} (h : x ≤ 3 / 4) : squeeze x = x :=
  min_eq_left (by linarith)

theorem strictMono_squeeze : StrictMono squeeze := fun x y h => by
  refine lt_min ?_ ?_
  · exact (min_le_left _ _).trans_lt h
  · exact (min_le_right _ _).trans_lt (by linarith)

theorem squeeze_lt_one {x : ℝ} (h : x ≤ 1) : squeeze x < 1 :=
  (min_le_right _ _).trans_lt (by linarith)

/-- Both sides squeezed. -/
def squeezeBoth (x : ℝ) : ℝ := -squeeze (-squeeze x)

theorem squeezeBoth_mem {x : ℝ} (h : x ∈ Icc (-1 : ℝ) 1) : squeezeBoth x ∈ Ioo (-1 : ℝ) 1 := by
  have h1 : -1 ≤ squeeze x := le_min h.1 (by linarith [h.1])
  refine ⟨neg_lt_neg (squeeze_lt_one (by linarith)), ?_⟩
  have h2 : -1 < squeeze (-squeeze x) := by
    have := squeeze_lt_one h.2
    refine lt_min ?_ ?_ <;> linarith
  simp only [squeezeBoth]
  linarith

/-- The shrinking of the cube, identity on the half cube, which keeps the bottom face at the
bottom and moves the other three sides inside. -/
def shrink : C(SkeinCube, SkeinCube) :=
  ⟨fun p => cubeRetract (squeezeBoth p.1.1, squeeze p.1.2.1, p.1.2.2),
    continuous_cubeRetract.comp (by unfold squeezeBoth squeeze; fun_prop)⟩

theorem shrink_coord (p : SkeinCube) : (shrink p).1.1 = squeezeBoth p.1.1 ∧
    (shrink p).1.2.1 = squeeze p.1.2.1 ∧ (shrink p).1.2.2 = p.1.2.2 := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := p.2
  simp only [Prod.fst_neg, Prod.fst_one, Prod.snd_neg, Prod.snd_one] at h1 h2 h3 h4 h5 h6
  exact ⟨coe_clamp (Ioo_subset_Icc_self (squeezeBoth_mem ⟨h1, h4⟩)),
    coe_clamp ⟨le_min h2 (by linarith), (squeeze_lt_one h5).le⟩, coe_clamp ⟨h3, h6⟩⟩

theorem strictMono_squeezeBoth : StrictMono squeezeBoth := fun _ _ h =>
  neg_lt_neg (strictMono_squeeze (neg_lt_neg (strictMono_squeeze h)))

theorem injective_shrink : Function.Injective shrink := fun p q h => by
  obtain ⟨a, b, c⟩ := shrink_coord p
  obtain ⟨a', b', c'⟩ := shrink_coord q
  rw [h] at a b c
  exact Subtype.ext (Prod.ext (strictMono_squeezeBoth.injective (a.symm.trans a'))
    (Prod.ext (strictMono_squeeze.injective (b.symm.trans b')) (c.symm.trans c')))

theorem shrink_halfBall (p : SkeinCube) :
    shrink (SkeinCube.halfBall p) = SkeinCube.halfBall p := by
  set q := SkeinCube.halfBall p with hq
  obtain ⟨a, b, c⟩ := shrink_coord q
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := p.2
  simp only [Prod.fst_neg, Prod.fst_one, Prod.snd_neg, Prod.snd_one] at h1 h2 h3 h4 h5 h6
  have ex : q.1.1 = p.1.1 / 2 := by rw [hq]; simp [SkeinCube.halfBall, div_eq_inv_mul]
  have ey : q.1.2.1 = p.1.2.1 / 2 := by rw [hq]; simp [SkeinCube.halfBall, div_eq_inv_mul]
  refine Subtype.ext (Prod.ext (a.trans ?_) (Prod.ext (b.trans ?_) c))
  · rw [squeezeBoth, squeeze_of_le (by linarith : q.1.1 ≤ 3 / 4),
      squeeze_of_le (by linarith : -q.1.1 ≤ 3 / 4), neg_neg]
  · exact squeeze_of_le (by linarith)

end SquareEdgeChart
