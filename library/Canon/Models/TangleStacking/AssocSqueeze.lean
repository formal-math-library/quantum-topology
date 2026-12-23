import Canon.Models.TangleStacking.UpperSqueeze

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

/-- The height reparametrisation of associativity. -/
def assocSqueeze (η h : ℝ) : ℝ :=
  h + 7 / 4 * corner η (h - η) - 3 / 4 * corner η (h - 3 * η) - 3 / 2 * corner η (h - 1 / 4)
    + 1 / 2 * corner η (h - (1 / 4 + η)) - 3 / 4 * corner η (h - 1 / 2)
    + 1 / 4 * corner η (h - (1 / 2 + η)) - 3 / 8 * corner η (h - (1 - 4 * η))
    + 7 / 8 * corner η (h - (1 - 2 * η))

/-- The derivative of the associativity reparametrisation. -/
theorem hasDerivAt_assocSqueeze (η h : ℝ) :
    HasDerivAt (assocSqueeze η) (1 + 7 / 4 * Real.smoothTransition ((h - η) / η)
      - 3 / 4 * Real.smoothTransition ((h - 3 * η) / η)
      - 3 / 2 * Real.smoothTransition ((h - 1 / 4) / η)
      + 1 / 2 * Real.smoothTransition ((h - (1 / 4 + η)) / η)
      - 3 / 4 * Real.smoothTransition ((h - 1 / 2) / η)
      + 1 / 4 * Real.smoothTransition ((h - (1 / 2 + η)) / η)
      - 3 / 8 * Real.smoothTransition ((h - (1 - 4 * η)) / η)
      + 7 / 8 * Real.smoothTransition ((h - (1 - 2 * η)) / η)) h := by
  have d := fun (c a : ℝ) => (hasDerivAt_corner_sub η c h).const_mul a
  exact ((((((((hasDerivAt_id h).add (d η (7 / 4))).sub (d (3 * η) (3 / 4))).sub
    (d (1 / 4) (3 / 2))).add (d (1 / 4 + η) (1 / 2))).sub (d (1 / 2) (3 / 4))).add
    (d (1 / 2 + η) (1 / 4))).sub (d (1 - 4 * η) (3 / 8))).add (d (1 - 2 * η) (7 / 8))

/-- The associativity reparametrisation is smooth. -/
theorem contDiff_assocSqueeze (η : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (assocSqueeze η) := by
  have hc : ∀ (c a : ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : ℝ => a * corner η (x - c) :=
    fun c a => contDiff_const.mul ((contDiff_corner η).comp (contDiff_id.sub contDiff_const))
  unfold assocSqueeze
  exact ((((((((contDiff_id.add (hc _ _)).sub (hc _ _)).sub (hc _ _)).add (hc _ _)).sub
    (hc _ _)).add (hc _ _)).sub (hc _ _)).add (hc _ _))

/-- The associativity reparametrisation has positive derivative. -/
theorem deriv_assocSqueeze_pos {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 64) (h : ℝ) :
    0 < deriv (assocSqueeze η) h := by
  rw [(hasDerivAt_assocSqueeze η h).deriv]
  have z := fun (c : ℝ) (hc : h - c ≤ 0) => smoothTransition_div_of_le hη hc
  have o := fun (c : ℝ) (hc : η ≤ h - c) => smoothTransition_div_of_ge hη hc
  have s1 := Real.smoothTransition.nonneg ((h - η) / η)
  have s1' := Real.smoothTransition.le_one ((h - η) / η)
  have s2 := Real.smoothTransition.nonneg ((h - 3 * η) / η)
  have s2' := Real.smoothTransition.le_one ((h - 3 * η) / η)
  have s3 := Real.smoothTransition.nonneg ((h - 1 / 4) / η)
  have s3' := Real.smoothTransition.le_one ((h - 1 / 4) / η)
  have s4 := Real.smoothTransition.nonneg ((h - (1 / 4 + η)) / η)
  have s4' := Real.smoothTransition.le_one ((h - (1 / 4 + η)) / η)
  have s5 := Real.smoothTransition.nonneg ((h - 1 / 2) / η)
  have s5' := Real.smoothTransition.le_one ((h - 1 / 2) / η)
  have s6 := Real.smoothTransition.nonneg ((h - (1 / 2 + η)) / η)
  have s6' := Real.smoothTransition.le_one ((h - (1 / 2 + η)) / η)
  have s7 := Real.smoothTransition.nonneg ((h - (1 - 4 * η)) / η)
  have s7' := Real.smoothTransition.le_one ((h - (1 - 4 * η)) / η)
  have s8 := Real.smoothTransition.nonneg ((h - (1 - 2 * η)) / η)
  have s8' := Real.smoothTransition.le_one ((h - (1 - 2 * η)) / η)
  rcases le_or_gt h (3 * η) with h1 | h1
  · rw [z (3 * η) (by linarith), z (1 / 4) (by linarith), z (1 / 4 + η) (by linarith),
      z (1 / 2) (by linarith), z (1 / 2 + η) (by linarith), z (1 - 4 * η) (by linarith),
      z (1 - 2 * η) (by linarith)]
    linarith
  rcases le_or_gt h (1 / 4) with h2 | h2
  · rw [o η (by linarith), z (1 / 4) (by linarith), z (1 / 4 + η) (by linarith),
      z (1 / 2) (by linarith), z (1 / 2 + η) (by linarith), z (1 - 4 * η) (by linarith),
      z (1 - 2 * η) (by linarith)]
    linarith
  rcases le_or_gt h (1 / 4 + η) with h3 | h3
  · rw [o η (by linarith), o (3 * η) (by linarith), z (1 / 4 + η) (by linarith),
      z (1 / 2) (by linarith), z (1 / 2 + η) (by linarith), z (1 - 4 * η) (by linarith),
      z (1 - 2 * η) (by linarith)]
    linarith
  rcases le_or_gt h (1 / 2) with h4 | h4
  · rw [o η (by linarith), o (3 * η) (by linarith), o (1 / 4) (by linarith),
      z (1 / 2) (by linarith), z (1 / 2 + η) (by linarith), z (1 - 4 * η) (by linarith),
      z (1 - 2 * η) (by linarith)]
    linarith
  rcases le_or_gt h (1 / 2 + η) with h5 | h5
  · rw [o η (by linarith), o (3 * η) (by linarith), o (1 / 4) (by linarith),
      o (1 / 4 + η) (by linarith), z (1 / 2 + η) (by linarith), z (1 - 4 * η) (by linarith),
      z (1 - 2 * η) (by linarith)]
    linarith
  rcases le_or_gt h (1 - 4 * η) with h6 | h6
  · rw [o η (by linarith), o (3 * η) (by linarith), o (1 / 4) (by linarith),
      o (1 / 4 + η) (by linarith), o (1 / 2) (by linarith), z (1 - 4 * η) (by linarith),
      z (1 - 2 * η) (by linarith)]
    linarith
  rcases le_or_gt h (1 - 2 * η) with h7 | h7
  · rw [o η (by linarith), o (3 * η) (by linarith), o (1 / 4) (by linarith),
      o (1 / 4 + η) (by linarith), o (1 / 2) (by linarith), o (1 / 2 + η) (by linarith),
      z (1 - 2 * η) (by linarith)]
    linarith
  · rw [o η (by linarith), o (3 * η) (by linarith), o (1 / 4) (by linarith),
      o (1 / 4 + η) (by linarith), o (1 / 2) (by linarith), o (1 / 2 + η) (by linarith),
      o (1 - 4 * η) (by linarith)]
    linarith

/-- The associativity reparametrisation is strictly increasing. -/
theorem strictMono_assocSqueeze {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 64) :
    StrictMono (assocSqueeze η) :=
  strictMono_of_deriv_pos (deriv_assocSqueeze_pos hη hη')

section Values

variable {η h : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 64)
include hη hη'

/-- The associativity reparametrisation is the identity on `h ≤ η`. -/
theorem assocSqueeze_of_le (hh : h ≤ η) : assocSqueeze η h = h := by
  unfold assocSqueeze
  rw [corner_of_nonpos hη (by linarith : h - η ≤ 0), corner_of_nonpos hη (by linarith),
    corner_of_nonpos hη (by linarith), corner_of_nonpos hη (by linarith),
    corner_of_nonpos hη (by linarith), corner_of_nonpos hη (by linarith),
    corner_of_nonpos hη (by linarith), corner_of_nonpos hη (by linarith)]
  ring

/-- The associativity reparametrisation is `2h` on `[4η, ¼]`. -/
theorem assocSqueeze_of_mem_first (hh : 4 * η ≤ h) (hh' : h ≤ 1 / 4) :
    assocSqueeze η h = 2 * h := by
  unfold assocSqueeze
  rw [corner_of_ge hη (by linarith : η ≤ h - η), corner_of_ge hη (by linarith : η ≤ h - 3 * η),
    corner_of_nonpos hη (by linarith : h - 1 / 4 ≤ 0), corner_of_nonpos hη (by linarith),
    corner_of_nonpos hη (by linarith), corner_of_nonpos hη (by linarith),
    corner_of_nonpos hη (by linarith), corner_of_nonpos hη (by linarith)]
  ring

/-- The associativity reparametrisation is `h + ¼` on `[¼ + 2η, ½]`. -/
theorem assocSqueeze_of_mem_second (hh : 1 / 4 + 2 * η ≤ h) (hh' : h ≤ 1 / 2) :
    assocSqueeze η h = h + 1 / 4 := by
  unfold assocSqueeze
  rw [corner_of_ge hη (by linarith : η ≤ h - η), corner_of_ge hη (by linarith : η ≤ h - 3 * η),
    corner_of_ge hη (by linarith : η ≤ h - 1 / 4),
    corner_of_ge hη (by linarith : η ≤ h - (1 / 4 + η)),
    corner_of_nonpos hη (by linarith : h - 1 / 2 ≤ 0), corner_of_nonpos hη (by linarith),
    corner_of_nonpos hη (by linarith), corner_of_nonpos hη (by linarith)]
  ring

/-- The associativity reparametrisation is `(1 + h)/2` on `[½ + 2η, 1 - 4η]`. -/
theorem assocSqueeze_of_mem_third (hh : 1 / 2 + 2 * η ≤ h) (hh' : h ≤ 1 - 4 * η) :
    assocSqueeze η h = (1 + h) / 2 := by
  unfold assocSqueeze
  rw [corner_of_ge hη (by linarith : η ≤ h - η), corner_of_ge hη (by linarith : η ≤ h - 3 * η),
    corner_of_ge hη (by linarith : η ≤ h - 1 / 4),
    corner_of_ge hη (by linarith : η ≤ h - (1 / 4 + η)),
    corner_of_ge hη (by linarith : η ≤ h - 1 / 2),
    corner_of_ge hη (by linarith : η ≤ h - (1 / 2 + η)),
    corner_of_nonpos hη (by linarith : h - (1 - 4 * η) ≤ 0), corner_of_nonpos hη (by linarith)]
  ring

/-- The associativity reparametrisation is the identity on `h ≥ 1 - η`. -/
theorem assocSqueeze_of_ge (hh : 1 - η ≤ h) : assocSqueeze η h = h := by
  unfold assocSqueeze
  rw [corner_of_ge hη (by linarith : η ≤ h - η), corner_of_ge hη (by linarith : η ≤ h - 3 * η),
    corner_of_ge hη (by linarith : η ≤ h - 1 / 4),
    corner_of_ge hη (by linarith : η ≤ h - (1 / 4 + η)),
    corner_of_ge hη (by linarith : η ≤ h - 1 / 2),
    corner_of_ge hη (by linarith : η ≤ h - (1 / 2 + η)),
    corner_of_ge hη (by linarith : η ≤ h - (1 - 4 * η)),
    corner_of_ge hη (by linarith : η ≤ h - (1 - 2 * η))]
  ring

/-- The associativity reparametrisation is the identity outside `[η, 1 - η]`. -/
theorem assocSqueeze_eq_self (h' : ℝ) (hh : h' ≤ η ∨ 1 - η ≤ h') : assocSqueeze η h' = h' := by
  rcases hh with hh | hh
  · exact assocSqueeze_of_le hη hη' hh
  · exact assocSqueeze_of_ge hη hη' hh

end Values

variable {Lab : Type w}

/-- `T` moved by the associativity reparametrisation. -/
def assocMove (T : RibbonTangle Lab) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 64) :
    RibbonTangle Lab :=
  vertMove T (contDiff_assocSqueeze η) (deriv_assocSqueeze_pos hη hη') hη (by linarith)
    (by linarith) (fun h hh => assocSqueeze_eq_self hη hη' h hh)

/-- The points of the moved tangle are those of `T` with heights moved. -/
theorem assocMove_toFun (T : RibbonTangle Lab) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 64) (x) :
    (assocMove T hη hη').toFun x = vertMap (assocSqueeze η) (T.toFun x) := rfl

/-- The moved tangle is isotopic to `T`. -/
theorem isotopic_assocMove (T : RibbonTangle Lab) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 64) :
    T.Isotopic (assocMove T hη hη') :=
  isotopic_vertMove T _ _ _ _ _ _

end TangleStacking
