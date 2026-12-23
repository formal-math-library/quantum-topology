import Canon.AlgebraicTopology.StableHomotopy.Equivariant
import Mathlib.Topology.Algebra.MulAction

/-!
# The naive equivariant spectrum of a pointed space placed in level zero

For a pointed space `(Z, z₀)` with a continuous action of `G` fixing `z₀`, the naive `G`-spectrum
with `Z` as its space of level `0` and a one-point space in every higher level. It is the
simplest supply of naive `G`-spectra with a prescribed action on one level, and serves as a test
object.
-/

universe u

namespace GSpectrum

/-- The spaces of the spectrum with `Z` in level `0`: `Z` itself, then one-point spaces. -/
def LevelZeroSpace (Z : Type u) : ℕ → Type u
  | 0 => Z
  | _ + 1 => PUnit

/-- The topology of the spaces of the spectrum with `Z` in level `0`: that of `Z` in level `0`, and
that of a one-point space in the higher levels. -/
instance (Z : Type u) [TopologicalSpace Z] : ∀ n, TopologicalSpace (LevelZeroSpace Z n)
  | 0 => inferInstanceAs (TopologicalSpace Z)
  | _ + 1 => inferInstanceAs (TopologicalSpace PUnit)

variable (G : Type u) [Group G] [TopologicalSpace G] (Z : Type u) [TopologicalSpace Z]
  [MulAction G Z] [ContinuousSMul G Z] (z₀ : Z) (hz : ∀ g : G, g • z₀ = z₀)

/-- The naive `G`-spectrum with the pointed `G`-space `(Z, z₀)` in level `0` and one-point spaces
in all higher levels; its structure maps are constant. -/
def levelZero : GSpectrum.{u} G where
  space := LevelZeroSpace Z
  base
    | 0 => z₀
    | _ + 1 => PUnit.unit
  structMap _ := ContinuousMap.const _ PUnit.unit
  structMap_zero _ _ := rfl
  structMap_one _ _ := rfl
  structMap_base _ _ := rfl
  act
    | 0 => fun g (z : Z) => g • z
    | _ + 1 => fun _ x => x
  act_one
    | 0 => fun z : Z => one_smul G z
    | _ + 1 => fun _ => rfl
  act_mul
    | 0 => fun g h (z : Z) => mul_smul g h z
    | _ + 1 => fun _ _ _ => rfl
  continuous_act
    | 0 => continuous_smul (M := G) (X := Z)
    | _ + 1 => continuous_snd
  act_base
    | 0 => hz
    | _ + 1 => fun _ => rfl
  act_structMap _ _ _ _ := rfl

/-- A point of `Z` as a point of the space of level `0`. -/
def levelZeroMk (z : Z) : (levelZero G Z z₀ hz).space 0 := z

/-- Distinct points of `Z` give distinct points of the space of level `0`. -/
theorem levelZeroMk_injective : Function.Injective (levelZeroMk G Z z₀ hz) := fun _ _ h => h

/-- Every point of the space of level `0` comes from a point of `Z`. -/
theorem levelZeroMk_surjective : Function.Surjective (levelZeroMk G Z z₀ hz) := fun z => ⟨z, rfl⟩

/-- The base point of level `0` of the spectrum `levelZero` is the point `z₀` of `Z`. -/
@[simp]
theorem levelZero_base_zero : (levelZero G Z z₀ hz).base 0 = levelZeroMk G Z z₀ hz z₀ := rfl

/-- On level `0` of the spectrum `levelZero` the group acts as it does on `Z`. -/
@[simp]
theorem levelZero_act_zero (g : G) (z : Z) :
    (levelZero G Z z₀ hz).act 0 g (levelZeroMk G Z z₀ hz z) = levelZeroMk G Z z₀ hz (g • z) := rfl

/-- The space of level `0` of the spectrum `levelZero` is discrete when `Z` is. -/
instance [DiscreteTopology Z] : DiscreteTopology ((levelZero G Z z₀ hz).space 0) :=
  inferInstanceAs (DiscreteTopology Z)

/-- The integers, based at `0`, with the group `ℤˣ = {±1}` acting by multiplication, placed in
level `0`: a naive `ℤˣ`-spectrum whose space of level `0` is discrete, and in which the base
point is the only point fixed by `-1`. -/
def signIntegers : GSpectrum.{0} ℤˣ :=
  levelZero ℤˣ ℤ 0 fun g => smul_zero g

/-- The integer `z` as a point of level `0` of `signIntegers`. -/
def signIntegersMk (z : ℤ) : signIntegers.space 0 := z

/-- Distinct integers give distinct points of level `0` of `signIntegers`. -/
theorem signIntegersMk_injective : Function.Injective signIntegersMk := fun _ _ h => h

/-- Every point of level `0` of `signIntegers` comes from an integer. -/
theorem signIntegersMk_surjective : Function.Surjective signIntegersMk := fun z => ⟨z, rfl⟩

/-- The base point of level `0` of `signIntegers` is the integer `0`. -/
@[simp]
theorem signIntegers_base_zero : signIntegers.base 0 = signIntegersMk 0 := rfl

/-- On level `0` of `signIntegers` a unit `g` of the integers takes the integer `z` to `g * z`. -/
@[simp]
theorem signIntegers_act_zero (g : ℤˣ) (z : ℤ) :
    signIntegers.act 0 g (signIntegersMk z) = signIntegersMk (g * z) := rfl

/-- The space of level `0` of `signIntegers` is discrete. -/
instance : DiscreteTopology (signIntegers.space 0) :=
  inferInstanceAs (DiscreteTopology ℤ)

end GSpectrum
