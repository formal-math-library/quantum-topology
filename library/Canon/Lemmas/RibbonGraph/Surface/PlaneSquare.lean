/-
The skein categories of the plane and of the open unit square.
-/
import Canon.Lemmas.RibbonGraph.Surface.EmbeddingEquivalence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The plane and the open square

The plane is mapped onto the open unit square, keeping the orientation, by an increasing map in
each coordinate. So the skein category of the plane is that of the open square, and an embedded
plane of a surface carries the latter to the skein category of its image.

## Main definitions

* `RibbonGraphB.toOpenSquare`: the map of the plane onto the open square.

## Main statements

* `RibbonGraphB.range_toOpenSquare`, `RibbonGraphB.det_mfderiv_toOpenSquare_pos`: its properties.
* `RibbonGraphB.SkeinCat.isEquivalence_induced_toOpenSquare`: the equivalence of skein categories.
-/

open CategoryTheory MonoidalCategory Set Function TopologicalSpace
open scoped ContDiff Topology Manifold Real

universe w v u

noncomputable section

namespace RibbonGraphB

/-- An increasing map of the line onto `(0, 1)`. -/
def toUnitInterval (x : ℝ) : ℝ :=
  Real.arctan x / π + 1 / 2

/-- The map of the plane onto the open unit square. -/
def toOpenSquare (p : ℝ × ℝ) : ℝ × ℝ :=
  (toUnitInterval p.1, toUnitInterval p.2)

/-- The map of the line is smooth. -/
theorem contDiff_toUnitInterval : ContDiff ℝ ∞ toUnitInterval :=
  (Real.contDiff_arctan.div_const π).add contDiff_const

/-- Its derivative. -/
theorem hasDerivAt_toUnitInterval (x : ℝ) :
    HasDerivAt toUnitInterval (1 / (1 + x ^ 2) / π) x :=
  ((Real.hasDerivAt_arctan x).div_const π).add_const (1 / 2)

/-- The map of the line is injective. -/
theorem toUnitInterval_injective : Function.Injective toUnitInterval := fun x y h => by
  simpa [toUnitInterval, Real.pi_ne_zero] using h

/-- Its range is the open unit interval. -/
theorem range_toUnitInterval : range toUnitInterval = Ioo (0 : ℝ) 1 := by
  have hπ := Real.pi_pos
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have h1 := Real.neg_pi_div_two_lt_arctan x
    have h2 := Real.arctan_lt_pi_div_two x
    constructor <;>
      · simp only [toUnitInterval]
        field_simp
        linarith
  · intro hy
    refine ⟨Real.tan ((y - 1 / 2) * π), ?_⟩
    rw [toUnitInterval, Real.arctan_tan (by nlinarith [hy.1]) (by nlinarith [hy.2])]
    field_simp
    ring

/-- The map onto the open square is smooth. -/
theorem contMDiff_toOpenSquare : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ toOpenSquare :=
  ((contDiff_toUnitInterval.comp contDiff_fst).prodMk
    (contDiff_toUnitInterval.comp contDiff_snd)).contMDiff

/-- The map onto the open square is injective. -/
theorem toOpenSquare_injective : Function.Injective toOpenSquare := fun _ _ h =>
  Prod.ext (toUnitInterval_injective (congrArg Prod.fst h :))
    (toUnitInterval_injective (congrArg Prod.snd h :))

/-- The range of the map is the open square. -/
theorem range_toOpenSquare : range toOpenSquare = openSquare := by
  rw [openSquare, ← range_toUnitInterval, ← range_prodMap]
  rfl

/-- The map onto the open square keeps the orientation. -/
theorem det_mfderiv_toOpenSquare_pos (p : ℝ × ℝ) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) toOpenSquare p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  have h := ((hasDerivAt_toUnitInterval p.1).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
    ((hasDerivAt_toUnitInterval p.2).hasFDerivAt.comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
  rw [mfderiv_eq_fderiv]
  refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det h.fderiv).symm
  rw [det_plane]
  simp
  positivity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The skein category of the plane is that of the open unit square. -/
theorem SkeinCat.isEquivalence_induced_toOpenSquare (hθ : TensorCat.IsRibbon θ) :
    (induced k θ toOpenSquare (U := (⊤ : Opens (ℝ × ℝ))) (V := openSquareOpens)
      (fun p _ => range_toOpenSquare.le (mem_range_self p)) toOpenSquare_injective.injOn
      (fun p _ => det_mfderiv_toOpenSquare_pos p) :
      SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C) ⥤ SkeinCat k θ openSquareOpens).IsEquivalence :=
  isEquivalence_induced contMDiff_toOpenSquare toOpenSquare_injective
    det_mfderiv_toOpenSquare_pos k θ hθ _ fun q hq => by
      obtain ⟨p, hp⟩ := range_toOpenSquare.ge hq
      exact ⟨p, trivial, hp⟩

end RibbonGraphB

end
