import Canon.Models.TangleStacking.HorizontalMove

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The flags of `T₁` placed by `f₁` and then moved by `φ` are those placed by `f₁'`, when `φ`
carries `f₁` to `f₁'` on the points of `T₁`. -/
theorem image_flagMap_comp {T₁ : RibbonTangle Lab} {f₁ f₁' φ : ℝ × ℝ → ℝ}
    (e : ∀ x, φ (f₁ ((T₁.toFun x).1, (T₁.toFun x).2.2), (T₁.toFun x).2.2) =
      f₁' ((T₁.toFun x).1, (T₁.toFun x).2.2)) :
    flagMap (levelMap φ) '' (flagMap (fun p => (f₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, T₁.flagsOf c) = flagMap (fun p => (f₁' (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, T₁.flagsOf c := by
  rw [Set.image_image]
  refine Set.image_congr fun q hq => ?_
  obtain ⟨c, γ, -, rfl⟩ := mem_iUnion.1 hq
  refine Prod.ext (funext fun v => ?_) rfl
  show (φ (f₁ ((T₁.toFun (γ v)).1, (T₁.toFun (γ v)).2.2), (T₁.toFun (γ v)).2.2),
    (T₁.toFun (γ v)).2.1, (T₁.toFun (γ v)).2.2) = (f₁' ((T₁.toFun (γ v)).1,
      (T₁.toFun (γ v)).2.2), (T₁.toFun (γ v)).2.1, (T₁.toFun (γ v)).2.2)
  rw [e]

end TangleStacking
