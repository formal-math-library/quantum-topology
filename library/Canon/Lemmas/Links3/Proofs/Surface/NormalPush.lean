import Canon.Lemmas.Knot.SeifertCollar
import Canon.Lemmas.Knot.SurfaceTangentCone
import Canon.Published3.Surface.NormalPush

/-!
# Pushes of a surface along a normal field

`Knot.normalPush` and `Knot.normalCollar` push a surface in three-space off its boundary curve along
a vector field of the space, by a given distance and by multiples of a width that varies over the
surface.  When the field is smooth and normal to the surface, both are values of
`Published3.normalPush` for its restriction to the surface without the curve.
-/

open Set
open scoped ContDiff

namespace Published3.Links.NormalPush

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A smooth field of unit vectors that is orthogonal to the curves of a surface restricts to a unit
normal field of the surface without its boundary curve. -/
def unitNormalField (hF : ∀ p ∈ F \ C, Knot.IsSurfaceAt F p) (hν : ContDiff ℝ ∞ ν)
    (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0) :
    UnitNormalField (F \ C) where
  toFun b := ν b
  continuous_toFun := hν.continuous.comp continuous_subtype_val
  norm_eq_one b := hunit b b.2.1
  inner_eq_zero b _ hv := Knot.inner_eq_zero_of_mem_tangentConeAt (C := C) b.2.1
    (Or.inl (hF b b.2)) (fun γ w hγ h0 hw => h0 ▸ ho γ w hγ hw)
    (tangentConeAt_mono sdiff_subset hv)

/-- The push of a surface off its boundary curve along a smooth unit normal field is the normal
push. -/
theorem normalPush_eq (hF : ∀ p ∈ F \ C, Knot.IsSurfaceAt F p) (hν : ContDiff ℝ ∞ ν)
    (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0) :
    Knot.normalPush F C ν = normalPush (unitNormalField hF hν hunit ho) :=
  rfl

/-- The collar of a surface off its boundary curve along a smooth unit normal field is the normal
push by multiples of the width of the collar. -/
theorem normalCollar_eq (hF : ∀ p ∈ F \ C, Knot.IsSurfaceAt F p) (hν : ContDiff ℝ ∞ ν)
    (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    (δ : ↥(F \ C) → ℝ) (b : ↥(F \ C)) (s : Ioo (-1 : ℝ) 1) :
    Knot.normalCollar F C ν δ (b, s) = normalPush (unitNormalField hF hν hunit ho)
      (b, s * Knot.normalCollarWidth F C ν δ b) :=
  rfl

end Published3.Links.NormalPush
