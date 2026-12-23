/-
The column of a picture chart in a box: elementary facts.
-/
import Canon.Lemmas.Skein.BigonPicture

/-!
# The column of a picture chart

Elementary facts about the chart of a picture in a box (`Skein.Bigon.pictureChart`) and the
column over a square of the chart (`Skein.Bigon.pictureColumn`): the first coordinate of the
chart is strictly increasing, the column is the product of an interval of abscissas, the line of
the depth and an interval of heights, and it is closed.  Also: the points of a framed tangle are
the points which carry a framing vector, so framed tangles which are the same framed set off a
set have the same points off it (`Skein.Bigon.EqOff.mem_carrier_iff`).
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein.Bigon

variable {f g : ℝ → ℝ} {Z κ w h : ℝ}

/-- The first coordinate of a picture chart is strictly increasing. -/
theorem IsPictureChart.strictMono (hc : IsPictureChart w h f g Z κ) : StrictMono f :=
  strictMono_of_deriv_pos hc.2.2.1

/-- The first coordinate of a picture chart is continuous. -/
theorem IsPictureChart.continuous (hc : IsPictureChart w h f g Z κ) : Continuous f :=
  hc.1.continuous

/-- A point lies in the column over the square of half side `ρ` exactly when its abscissa is
the image of a number of absolute value at most `ρ` and its height is within `κ ρ` of the height
of the centre. -/
theorem mem_pictureColumn_iff (hκ : 0 < κ) {ρ : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ pictureColumn f Z κ ρ ↔ (∃ ξ, |ξ| ≤ ρ ∧ p.1 = f ξ) ∧ |p.2.2 - Z| ≤ κ * ρ := by
  constructor
  · rintro ⟨ξ, ζ, hξ, hζ, h1, h2⟩
    refine ⟨⟨ξ, hξ, h1⟩, ?_⟩
    rw [h2, add_sub_cancel_left, abs_mul, abs_of_pos hκ]
    exact mul_le_mul_of_nonneg_left hζ hκ.le
  · rintro ⟨⟨ξ, hξ, h1⟩, h2⟩
    refine ⟨ξ, (p.2.2 - Z) / κ, hξ, ?_, h1, ?_⟩
    · rw [abs_div, abs_of_pos hκ, div_le_iff₀ hκ, mul_comm]
      exact h2
    · field_simp
      ring

/-- The image of a point of the square of half side `ρ` lies in the column. -/
theorem pictureChart_mem_pictureColumn {ρ : ℝ} {q : ℝ × ℝ × ℝ} (h1 : |q.1| ≤ ρ)
    (h2 : |q.2.2| ≤ ρ) : pictureChart f g Z κ q ∈ pictureColumn f Z κ ρ :=
  ⟨q.1, q.2.2, h1, h2, rfl, rfl⟩

/-- The column over a smaller square is smaller. -/
theorem pictureColumn_subset {ρ ρ' : ℝ} (hρ : ρ ≤ ρ') :
    pictureColumn f Z κ ρ ⊆ pictureColumn f Z κ ρ' := by
  rintro p ⟨ξ, ζ, hξ, hζ, h1, h2⟩
  exact ⟨ξ, ζ, hξ.trans hρ, hζ.trans hρ, h1, h2⟩

/-- A point whose abscissa lies between the images of `-ρ` and `ρ` and whose height is within
`κ ρ` of the height of the centre lies in the column. -/
theorem IsPictureChart.mem_pictureColumn_of_mem_Icc (hc : IsPictureChart w h f g Z κ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {p : ℝ × ℝ × ℝ} (h1 : p.1 ∈ Icc (f (-ρ)) (f ρ)) (h2 : |p.2.2 - Z| ≤ κ * ρ) :
    p ∈ pictureColumn f Z κ ρ := by
  obtain ⟨ξ, hξ, e⟩ := intermediate_value_Icc (by linarith : -ρ ≤ ρ) hc.continuous.continuousOn h1
  exact (mem_pictureColumn_iff hc.2.2.2.2.1).2 ⟨⟨ξ, abs_le.2 hξ, e.symm⟩, h2⟩

/-- The abscissa of a point of the column lies between the images of `-ρ` and `ρ`. -/
theorem IsPictureChart.fst_mem_Icc_of_mem_pictureColumn (hc : IsPictureChart w h f g Z κ) {ρ : ℝ}
    {p : ℝ × ℝ × ℝ} (hp : p ∈ pictureColumn f Z κ ρ) : p.1 ∈ Icc (f (-ρ)) (f ρ) := by
  obtain ⟨ξ, ζ, hξ, -, h1, -⟩ := hp
  rw [h1]
  exact ⟨hc.strictMono.monotone (abs_le.1 hξ).1, hc.strictMono.monotone (abs_le.1 hξ).2⟩

/-- The column over a square of a picture chart is closed. -/
theorem IsPictureChart.isClosed_pictureColumn (hc : IsPictureChart w h f g Z κ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : IsClosed (pictureColumn f Z κ ρ) := by
  have e : pictureColumn f Z κ ρ =
      {p : ℝ × ℝ × ℝ | p.1 ∈ Icc (f (-ρ)) (f ρ) ∧ |p.2.2 - Z| ≤ κ * ρ} := by
    ext p
    exact ⟨fun hp => ⟨hc.fst_mem_Icc_of_mem_pictureColumn hp,
      ((mem_pictureColumn_iff hc.2.2.2.2.1).1 hp).2⟩,
      fun hp => hc.mem_pictureColumn_of_mem_Icc hρ hp.1 hp.2⟩
  rw [e]
  exact (isClosed_Icc.preimage continuous_fst).inter
    (isClosed_le ((continuous_snd.comp continuous_snd).sub continuous_const).abs continuous_const)

/-- The images of the points of the square of half side `3` of a picture chart lie in the open
box: their abscissas lie strictly between `0` and the width. -/
theorem IsPictureChart.apply_mem_Ioo (hc : IsPictureChart w h f g Z κ) {ξ : ℝ} (hξ : |ξ| ≤ 3) :
    f ξ ∈ Ioo 0 w := by
  have := hc.2.2.2.2.2 (ξ, 0, 0) hξ (by simp)
  exact ⟨this.1, this.2.1⟩

/-- The images of the points of the square of half side `3` of a picture chart lie in the open
box: their heights lie strictly between `0` and the height. -/
theorem IsPictureChart.height_mem_Ioo (hc : IsPictureChart w h f g Z κ) {ζ : ℝ} (hζ : |ζ| ≤ 3) :
    Z + κ * ζ ∈ Ioo 0 h := by
  have := hc.2.2.2.2.2 (0, 0, ζ) (by simp) hζ
  exact ⟨this.2.2.2.2.1, this.2.2.2.2.2⟩

end Skein.Bigon

namespace FramedTangleB

variable {a c : ℕ}

/-- At every point of a framed tangle there is a framing vector. -/
theorem exists_mem_framing_of_mem_jets (T : FramedTangleB a c)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) : ∃ q ∈ T.framing, q.1 = j.1 := by
  rcases hj with ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩
  · exact ⟨(T.arc i t, T.arcFrame i t), Or.inl ⟨i, t, ht, rfl⟩, rfl⟩
  · exact ⟨(T.circle k t, T.circleFrame k t), Or.inr ⟨k, t, rfl⟩, rfl⟩

/-- The points of a framed tangle are the points which carry a framing vector. -/
theorem mem_carrier_iff_exists_mem_framing (T : FramedTangleB a c) {P : ℝ × ℝ × ℝ} :
    P ∈ T.carrier ↔ ∃ ν, (P, ν) ∈ T.framing := by
  constructor
  · intro hP
    rw [TangleB.carrier_eq_image_jets] at hP
    obtain ⟨j, hj, rfl⟩ := hP
    obtain ⟨q, hq, e⟩ := T.exists_mem_framing_of_mem_jets hj
    exact ⟨q.2, by rw [← e]; exact hq⟩
  · rintro ⟨ν, hν⟩
    obtain ⟨j, hj, e, -, -⟩ := T.exists_mem_jets_of_mem_framing hν
    rw [TangleB.carrier_eq_image_jets]
    exact ⟨j, hj, e⟩

end FramedTangleB

namespace Skein.Bigon

variable {a c a' c' : ℕ}

/-- Two framed tangles which are the same framed set off `K` have the same points off `K`. -/
theorem EqOff.mem_carrier_iff {B : FramedTangleB a c} {B' : FramedTangleB a' c'}
    {K : Set (ℝ × ℝ × ℝ)} (e : EqOff B B' K) {P : ℝ × ℝ × ℝ} (hP : P ∉ K) :
    P ∈ B.carrier ↔ P ∈ B'.carrier := by
  rw [B.mem_carrier_iff_exists_mem_framing, B'.mem_carrier_iff_exists_mem_framing]
  exact ⟨fun ⟨ν, hν⟩ => ⟨ν, (e.2.2 (P, ν) hP).1 hν⟩, fun ⟨ν, hν⟩ => ⟨ν, (e.2.2 (P, ν) hP).2 hν⟩⟩

end Skein.Bigon
