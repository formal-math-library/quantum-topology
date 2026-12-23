/-
Pictures in the box under a rule which translates the small column of the chart.
-/
import Canon.Lemmas.Skein.BigonPictureColumn
import Canon.Lemmas.Tangle.EndInvariants

/-!
# Pictures under a rule which translates the small column

The rule of `Skein.Bigon.exists_clean_position` translates the column over the square of half
side `1/8` of a chart along the box, to the level `Z₁`, and carries nothing else into the
translated column.  Under such a rule a framed tangle which is a picture over a square of the
chart is moved to a picture over the small square of the chart at the level `Z₁`
(`Skein.Bigon.IsPictureOn.of_isMoveOf`), and two framed tangles which are the same framed set
off a smaller column are moved to tangles which are the same framed set off the translated
column (`Skein.Bigon.EqOff.of_isMoveOf`): the members of a skein triple are moved together.
-/

open Set

noncomputable section

namespace Skein.Bigon

/-! ### The chart at another level -/

section Column

variable {f : ℝ → ℝ} {Z κ ρ : ℝ}

/-- The translation along the box carries the column of a chart to the column of the chart at
the translated level. -/
theorem add_mem_pictureColumn {Z' : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ pictureColumn f Z κ ρ) :
    p + (0, 0, Z' - Z) ∈ pictureColumn f Z' κ ρ := by
  obtain ⟨ξ, ζ, hξ, hζ, e1, e2⟩ := hp
  refine ⟨ξ, ζ, hξ, hζ, ?_, ?_⟩
  · show p.1 + 0 = f ξ
    rw [add_zero, e1]
  · show p.2.2 + (Z' - Z) = Z' + κ * ζ
    rw [e2]
    ring

/-- The chart at another level is the chart, translated along the box. -/
theorem pictureChart_add (f g : ℝ → ℝ) (Z Z' κ : ℝ) (q : ℝ × ℝ × ℝ) :
    pictureChart f g Z κ q + (0, 0, Z' - Z) = pictureChart f g Z' κ q := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show f q.1 + 0 = f q.1
    rw [add_zero]
  · show g q.2.1 + 0 = g q.2.1
    rw [add_zero]
  · show Z + κ * q.2.2 + (Z' - Z) = Z' + κ * q.2.2
    ring

end Column

/-! ### Pictures under a rule which translates the small column -/

section Move

variable {a c a' c' : ℕ} {f g : ℝ → ℝ} {Z₀ Z₁ κ ρ : ℝ}
  {J : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}

/-- **A picture moves with its column.**  Let the rule `J` translate the column over the square
of half side `1/8` of a chart to the level `Z₁` and carry nothing else into the translated
column.  A framed tangle which is a picture over a square of the chart is moved by `J` to a
picture over the square of half side `1/8` of the chart at the level `Z₁`. -/
theorem IsPictureOn.of_isMoveOf {B B' : FramedTangleB a c} {P : Set (ℝ × ℝ × ℝ)}
    (hP : IsPictureOn f g Z₀ κ ρ P B) (hρ : 1 / 8 ≤ ρ)
    (hin : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1 ∈ pictureColumn f Z₀ κ (1 / 8) →
      J x = (x.1 + (0, 0, Z₁ - Z₀), x.2))
    (hout : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1 ∉ pictureColumn f Z₀ κ (1 / 8) →
      (J x).1 ∉ pictureColumn f Z₁ κ (1 / 8))
    (hB : IsMoveOf J B B') : IsPictureOn f g Z₁ κ (1 / 8) P B' := by
  refine ⟨fun q hq h1 h2 => ?_, fun x hx hxc => ?_⟩
  · obtain ⟨l, hl, hmem⟩ := hP.1 q hq (h1.trans hρ) (h2.trans hρ)
    refine ⟨l, hl, ?_⟩
    rw [hB.2, ← pictureChart_add f g Z₀ Z₁ κ q]
    exact ⟨_, hmem, hin _ (pictureChart_mem_pictureColumn h1 h2)⟩
  · rw [hB.2] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy8 : y.1 ∈ pictureColumn f Z₀ κ (1 / 8) := by
      by_contra h
      exact hout y h hxc
    obtain ⟨q, hq, e, l, hl, e'⟩ := hP.2 y hy (pictureColumn_subset hρ hy8)
    rw [hin y hy8]
    exact ⟨q, hq, by rw [← pictureChart_add f g Z₀ Z₁ κ q, ← e], l, hl, e'⟩

/-- **Equality off a small column moves with the column.**  Let the rule `J` translate the
column over the square of half side `1/8` of a chart to the level `Z₁`.  Two framed tangles
which are the same framed set off the column over a smaller square are moved by `J` to tangles
which are the same framed set off the translated column. -/
theorem EqOff.of_isMoveOf {B B' : FramedTangleB a c} {T T' : FramedTangleB a' c'}
    (h : EqOff B T (pictureColumn f Z₀ κ ρ)) (hρ : ρ ≤ 1 / 8)
    (hin : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1 ∈ pictureColumn f Z₀ κ (1 / 8) →
      J x = (x.1 + (0, 0, Z₁ - Z₀), x.2))
    (hB : IsMoveOf J B B') (hT : IsMoveOf J T T') : EqOff B' T' (pictureColumn f Z₁ κ ρ) := by
  obtain ⟨hw, hh, hoff⟩ := h
  have key : ∀ (S S' : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))),
      (∀ y, y.1 ∉ pictureColumn f Z₀ κ ρ → y ∈ S → y ∈ S') →
      ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1 ∉ pictureColumn f Z₁ κ ρ → x ∈ J '' S →
        x ∈ J '' S' := by
    rintro S S' hSS' x hx ⟨y, hy, rfl⟩
    refine ⟨y, hSS' y (fun hyc => hx ?_) hy, rfl⟩
    rw [hin y (pictureColumn_subset hρ hyc)]
    exact add_mem_pictureColumn hyc
  refine ⟨hB.1.toTangleB.width_eq.symm.trans (hw.trans hT.1.toTangleB.width_eq),
    hB.1.toTangleB.height_eq.symm.trans (hh.trans hT.1.toTangleB.height_eq), fun x hx => ?_⟩
  rw [hB.2, hT.2]
  exact ⟨key _ _ (fun y hy hyB => (hoff y hy).1 hyB) x hx,
    key _ _ (fun y hy hyT => (hoff y hy).2 hyT) x hx⟩

end Move

end Skein.Bigon
