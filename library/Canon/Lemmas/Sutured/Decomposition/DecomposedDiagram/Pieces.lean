/-
The pieces of trajectories in the complement of an adapted surface and the data of a cut model.
-/
import Canon.Lemmas.Manifold.CurveReach
import Canon.Lemmas.Sutured.Decomposition.Adapted
import Canon.Lemmas.Sutured.Decomposition.OuterGenerators

/-!
# Pieces, end functions and cut models

The trajectory pieces in the interior of `M` off an adapted surface that meet the level zero are
indexed by the decomposed surface: over the region, the first copy stands for the piece before
the crossing and the second for the piece after it.  An end function on the decomposed surface
is regular near the ends, with lines running into them.  A cut model is a pair of functions on
the complement of the surface, constant and increasing along the pieces, that bound a compact
model of the cut manifold.

## Main definitions

* `Sutured.BalancedDiagram.IsOnPiece`
* `Sutured.BalancedDiagram.IsEndFunction`
* `Sutured.BalancedDiagram.IsCutModel`
-/

noncomputable section

open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ) (C : SurfaceCut D.Surface)

/-- The point `x` is at time `t` on the piece of the point `z` of the decomposed surface: it is
reached from the point under `z` off the surface in the interior, before the crossing on the
first copy and after it on the second. -/
def IsOnPiece (S : DecomposingSurface γ) (z : C.Decomposed) (t : ℝ) (x : M) : Prop :=
  CurveReaches D.field (D.inclusion (C.proj z)) t x ∧ x ∈ (𝓡∂ 3).interior M \ S.carrier ∧
    ∀ T, ∀ y ∈ S.carrier, CurveReaches D.field (D.inclusion (C.proj z)) T y →
      (z ∈ range C.liftA → t < T) ∧ (z ∈ range C.liftB → T < t)

/-- The first copy of the interior of the region. -/
def firstSheet : Set C.Decomposed :=
  C.liftA '' (Subtype.val ⁻¹' interior C.region)

/-- The second copy of the interior of the region. -/
def secondSheet : Set C.Decomposed :=
  C.liftB '' (Subtype.val ⁻¹' interior C.region)

/-- The function `ρ` measures the distance to the ends of the decomposed surface, with lines `L`,
parametrised by it, that run into the ends at the points `E`: on the first copy over the second
edges and the sutures, on the second over the first edges and the sutures. -/
structure IsEndFunction (ρ : C.Decomposed → ℝ) (L : C.Decomposed → ℝ → C.Decomposed)
    (E : C.Decomposed → M) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ
  /-- It is positive. -/
  pos : ∀ z, 0 < ρ z
  /-- It tends to zero at the ends only. -/
  isCompact_ge : ∀ c, 0 < c → IsCompact {z | c ≤ ρ z}
  /-- The lower circles are away from the ends. -/
  two_lt_lower : ∀ k, ∀ z ∈ C.lowerLift (range ∘ D.lower) k, 2 < ρ z
  /-- The upper circles are away from the ends. -/
  two_lt_upper : ∀ k, ∀ z ∈ C.upperLift (range ∘ D.upper) k, 2 < ρ z
  /-- The lines are smooth. -/
  contMDiffOn_line : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
    (fun a : C.Decomposed × ℝ => L a.1 a.2) ({z | ρ z < 2} ×ˢ Ioo 0 2)
  /-- They are parametrised by the function. -/
  apply_line : ∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, ρ (L z r) = r
  /-- A point is on its line. -/
  line_self : ∀ z, ρ z < 2 → L z (ρ z) = z
  /-- The lines do not branch. -/
  line_line : ∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, ∀ s ∈ Ioo (0 : ℝ) 2, L (L z r) s = L z s
  /-- They run continuously into their ends. -/
  continuousOn_end : ContinuousOn
    (fun a : C.Decomposed × ℝ => if 0 < a.2 then D.inclusion (C.proj (L a.1 a.2)) else E a.1)
    ({z | ρ z < 2} ×ˢ Ico 0 2)
  /-- The end of a line depends on the line only. -/
  end_line : ∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, E (L z r) = E z
  /-- A line ends over the region from one of the copies, or from outside off its closure. -/
  end_cases : ∀ z, ρ z < 2 →
    (E z ∈ closure (D.inclusion '' C.region) ∧
      ((∀ᶠ r in 𝓝[>] 0, L z r ∈ D.firstSheet C) ∧
          E z ∈ (𝓡∂ 3).boundary M ∪ D.inclusion '' C.edgeB ∨
        (∀ᶠ r in 𝓝[>] 0, L z r ∈ D.secondSheet C) ∧
          E z ∈ (𝓡∂ 3).boundary M ∪ D.inclusion '' C.edgeA)) ∨
    E z ∈ (𝓡∂ 3).boundary M \ closure (D.inclusion '' C.region) ∧
      ∀ᶠ r in 𝓝[>] 0, C.proj (L z r) ∉ C.region
  /-- Two lines from one side have different ends. -/
  eq_of_end_eq : ∀ z z', ρ z = 1 → ρ z' = 1 → E z = E z' →
    ((∀ᶠ r in 𝓝[>] 0, L z r ∈ D.firstSheet C) ↔ ∀ᶠ r in 𝓝[>] 0, L z' r ∈ D.firstSheet C) → z = z'
  /-- Every suture off the closure of the region has a line. -/
  exists_end_outside : ∀ i s, γ.suture i s ∉ closure (D.inclusion '' C.region) →
    ∃ z, ρ z = 1 ∧ E z = γ.suture i s
  /-- Every end over the region has a line from the first copy. -/
  exists_end_first : ∀ q ∈ closure (D.inclusion '' C.region),
    q ∈ (𝓡∂ 3).boundary M ∪ D.inclusion '' C.edgeB →
      ∃ z, ρ z = 1 ∧ E z = q ∧ ∀ᶠ r in 𝓝[>] 0, L z r ∈ D.firstSheet C
  /-- Every end over the region has a line from the second copy. -/
  exists_end_second : ∀ q ∈ closure (D.inclusion '' C.region),
    q ∈ (𝓡∂ 3).boundary M ∪ D.inclusion '' C.edgeA →
      ∃ z, ρ z = 1 ∧ E z = q ∧ ∀ᶠ r in 𝓝[>] 0, L z r ∈ D.secondSheet C

/-- The functions `R`, constant on the pieces and equal to the end function near the ends, and
`H`, increasing along them, bound the compact model `{b ∘ H ≤ R}` of the manifold cut along the
surface, whose part at the least value `δ` of `b` is the band. -/
structure IsCutModel (S : DecomposingSurface γ) (ρ : C.Decomposed → ℝ) (R H : M → ℝ) (δ : ℝ)
    (b : ℝ → ℝ) : Prop where
  /-- The width is positive and small. -/
  delta_mem : δ ∈ Ioo (0 : ℝ) (1 / 8)
  /-- The profile is continuous. -/
  continuous_profile : Continuous b
  /-- It is least on the band. -/
  profile_of_abs_le : ∀ h, |h| ≤ 1 / 2 → b h = δ
  /-- It rises above the band. -/
  strictMonoOn_profile : StrictMonoOn b (Ici (1 / 2))
  /-- It rises below the band. -/
  strictAntiOn_profile : StrictAntiOn b (Iic (-(1 / 2)))
  /-- It exceeds the function on the pieces before the height `3/4`. -/
  one_lt_profile : 1 < b (3 / 4) ∧ 1 < b (-(3 / 4))
  /-- The function on the pieces is continuous. -/
  continuousOn_piece : ContinuousOn R ((𝓡∂ 3).interior M \ S.carrier)
  /-- It takes values in `(0, 1]`. -/
  mem_Ioc : ∀ x ∈ (𝓡∂ 3).interior M \ S.carrier, R x ∈ Ioc (0 : ℝ) 1
  /-- Near the ends it is the end function. -/
  eq_end : ∀ z t x, D.IsOnPiece C S z t x → ρ z ≤ 1 / 2 → R x = ρ z
  /-- It is large away from the ends. -/
  half_lt : ∀ z t x, D.IsOnPiece C S z t x → 1 / 2 < ρ z → 1 / 2 < R x
  /-- It is one off the pieces. -/
  eq_one : ∀ x ∈ (𝓡∂ 3).interior M \ S.carrier, (∀ z t, ¬ D.IsOnPiece C S z t x) → R x = 1
  /-- It is constant along the field. -/
  apply_eq : ∀ (c : ℝ → M) (r r' : ℝ), r ≤ r' → IsMIntegralCurveOn c D.field (Icc r r') →
    (∀ s ∈ Icc r r', c s ∈ (𝓡∂ 3).interior M \ S.carrier) → R (c r) = R (c r')
  /-- The height is continuous. -/
  continuousOn_height :
    ContinuousOn H {x | x ∈ (𝓡∂ 3).interior M \ S.carrier ∧ δ / 2 < R x}
  /-- It increases along the field. -/
  height_lt : ∀ (c : ℝ → M) (r r' : ℝ), r < r' → IsMIntegralCurveOn c D.field (Icc r r') →
    (∀ s ∈ Icc r r', c s ∈ (𝓡∂ 3).interior M \ S.carrier ∧ δ / 2 < R (c s)) →
    D.field (c r) ≠ 0 → H (c r) < H (c r')
  /-- The zeros are in the middle. -/
  apply_zero : ∀ x, D.field x = 0 → |H x| < 1 / 4 ∧ R x = 1
  /-- Every piece that is not too short has a point in the middle. -/
  exists_apply_eq_zero : ∀ z, δ ≤ ρ z → ∃ t x, D.IsOnPiece C S z t x ∧ H x = 0
  /-- A point above the middle is reached from height `1/4` without leaving the complement. -/
  exists_quarter : ∀ x ∈ (𝓡∂ 3).interior M \ S.carrier, δ ≤ R x → 1 / 4 ≤ H x →
    ∃ (c : ℝ → M) (r : ℝ), r ≤ 0 ∧ IsMIntegralCurveOn c D.field (Icc r 0) ∧ c 0 = x ∧
      (∀ s ∈ Icc r 0, c s ∈ (𝓡∂ 3).interior M \ S.carrier) ∧ H (c r) = 1 / 4
  /-- A point below the middle reaches height `-1/4` without leaving the complement. -/
  exists_neg_quarter : ∀ x ∈ (𝓡∂ 3).interior M \ S.carrier, δ ≤ R x → H x ≤ -(1 / 4) →
    ∃ (c : ℝ → M) (r : ℝ), 0 ≤ r ∧ IsMIntegralCurveOn c D.field (Icc 0 r) ∧ c 0 = x ∧
      (∀ s ∈ Icc 0 r, c s ∈ (𝓡∂ 3).interior M \ S.carrier) ∧ H (c r) = -(1 / 4)
  /-- The model is compact. -/
  isCompact_model : IsCompact {x | x ∈ (𝓡∂ 3).interior M \ S.carrier ∧ b (H x) ≤ R x}

end Sutured.BalancedDiagram
