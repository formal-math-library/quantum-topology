import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.KummerSequence

/-!
# Powers of characters

Let a map of quotient stacks take a character of the target to the `m`-th power of a character of
the source. Then the line bundles without their zero sections have a map that is the `m`-th power on
the fibres.

## Main definitions

* `WebsterWilliamson.QuotientStack.Character.powerHom`: the map of functions.
-/

open CategoryTheory StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack.Character

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth) (χ : Character S) (χ' : Character T)
  (m : ℤ)

/-- The functions on a chart of the source, on the line bundle. -/
def sourceConstants (p : Chart S F) : ((chartMap hφ).obj p).ring →ₐ[k] (χ.chart p).ring :=
  χ.constants p

/-- The homomorphism that takes the coordinate to a power of the coordinate. -/
def powerAlgHom (p : Chart S F) : (χ'.chart ((chartMap hφ).obj p)).ring →ₐ[k] (χ.chart p).ring :=
  χ'.lift (χ.sourceConstants hφ p) (χ.coordinate p ^ m)

theorem powerAlgHom_constants (p : Chart S F) :
    (powerAlgHom hφ χ χ' m p).comp (χ'.constants _) = χ.sourceConstants hφ p :=
  χ'.lift_constants _ _

theorem map_powerAlgHom_coordinate (p : Chart S F) :
    Units.map (powerAlgHom hφ χ χ' m p : (χ'.chart ((chartMap hφ).obj p)).ring →* (χ.chart p).ring)
      (χ'.coordinate _) = χ.coordinate p ^ m :=
  χ'.map_lift_coordinate _ _

variable {χ χ' m} (hχ : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
    χ'.value A (φ.onGroup A g) = χ.value A g ^ m)

include hχ in
theorem powerAlgHom_laurentMap {p q : Chart S F} (f : p ⟶ q) :
    (powerAlgHom hφ χ χ' m p).comp (χ'.laurentMap ((chartMap hφ).map f)) =
      (χ.laurentMap f).comp (powerAlgHom hφ χ χ' m q) := by
  refine χ'.chart_hom_ext ?_ ?_
  · rw [AlgHom.comp_assoc, AlgHom.comp_assoc, laurentMap_constants, powerAlgHom_constants,
      ← AlgHom.comp_assoc, powerAlgHom_constants]
    exact (χ.laurentMap_constants f).symm
  · have h₁ := congrArg (Units.map (powerAlgHom hφ χ χ' m p :
      (χ'.chart ((chartMap hφ).obj p)).ring →* (χ.chart p).ring))
        (χ'.map_laurentMap_coordinate ((chartMap hφ).map f))
    have h₂ := congrArg (Units.map (χ.laurentMap f : (χ.chart q).ring →* (χ.chart p).ring))
        (map_powerAlgHom_coordinate hφ χ χ' m q)
    have h₃ : Units.map (powerAlgHom hφ χ χ' m p :
        (χ'.chart ((chartMap hφ).obj p)).ring →* (χ.chart p).ring)
          (χ'.value _ (mapGroup (χ'.constants _) ((chartMap hφ).map f).translation)) =
        χ.value _ (mapGroup (χ.constants p) f.translation) ^ m := by
      rw [χ'.map_value, ← mapGroup_comp, powerAlgHom_constants, ← hχ]
      exact congrArg (χ'.value _) (φ.onGroup_mapGroup (χ.constants p) f.translation).symm
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [map_mul, map_powerAlgHom_coordinate, map_zpow, map_laurentMap_coordinate, mul_zpow, h₃]

omit [Fintype k] [Algebra.IsAlgebraic k F] in
theorem level_chart (χ : Character S) (p : Chart S F) : (χ.chart p).level = p.level := rfl

theorem level_chartMap (p : Chart S F) : ((chartMap hφ).obj p).level = p.level := rfl

/-- The map of line bundles without their zero sections that raises to a power. -/
def powerHom : ChartAlgHom (chartMap (F := F) hφ ⋙ χ'.charts) χ.charts where
  algHom p := powerAlgHom hφ χ χ' m p
  level_eq p := (χ.level_chart p).trans
    ((level_chartMap hφ p).symm.trans (χ'.level_chart ((chartMap hφ).obj p)).symm)
  power_eq f := (χ.power_chartHom f).trans (χ'.power_chartHom ((chartMap hφ).map f)).symm
  algHom_comp f := powerAlgHom_laurentMap hφ hχ f

end WebsterWilliamson.QuotientStack.Character
