/-
The factor of finite-dimensional vector spaces: Gauss sums and anomaly.
-/
import Canon.Lemmas.TensorCat.UnitFactor.Pair
import Canon.Lemmas.TensorCat.UnitFactor.SimpleUnit
import Canon.Lemmas.TensorCat.VecTwistSum

/-!
# The factor of finite-dimensional vector spaces

The category of finite-dimensional vector spaces over a field, with the trivial twist, is
modular with a simple unit object.  Both Gauss sums of its factor are `1`
(`TensorCat.UnitFactor.gaussSum_fgModuleCat_refl`), the anomaly is `1`
(`TensorCat.UnitFactor.anomaly_fgModuleCat_refl`), and the category is anomaly-free
(`TensorCat.fgModuleCat_isAnomalyFree_refl`).

The same values hold for each of the two factors of the category of pairs of
finite-dimensional vector spaces with the trivial twist
(`TensorCat.UnitFactor.gaussSum_pairFGModuleCat_refl`,
`TensorCat.UnitFactor.anomaly_pairFGModuleCat_refl`).
-/

universe u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (k : Type u) [Field k]

/-- Both Gauss sums of the factor of finite-dimensional vector spaces with the trivial twist
are `1`. -/
theorem UnitFactor.gaussSum_fgModuleCat_refl (s : UnitFactor (FGModuleCat.{u} k)) (ε : ℤˣ) :
    s.gaussSum k (Iso.refl (𝟭 (FGModuleCat.{u} k))) ε = 1 := by
  have : Simple (𝟙_ (FGModuleCat.{u} k)) := fgModuleCat_simple_field
  rw [s.gaussSum_eq_gaussSumAux k, gaussSumAux,
    fgModuleCat_finsum_simpleClass_refl k fun t d => t ^ (ε : ℤ) * d ^ 2]
  simp

/-- The anomaly of the factor of finite-dimensional vector spaces with the trivial twist is
`1`. -/
theorem UnitFactor.anomaly_fgModuleCat_refl (s : UnitFactor (FGModuleCat.{u} k)) :
    s.anomaly k (Iso.refl (𝟭 (FGModuleCat.{u} k))) = 1 := by
  rw [UnitFactor.anomaly, s.gaussSum_fgModuleCat_refl, s.gaussSum_fgModuleCat_refl, div_one]

/-- Finite-dimensional vector spaces with the trivial twist are anomaly-free. -/
theorem fgModuleCat_isAnomalyFree_refl :
    IsAnomalyFree k (Iso.refl (𝟭 (FGModuleCat.{u} k))) :=
  ⟨(fgModuleCat_isModular_refl k).isMultimodular k, fun s => by
    rw [s.gaussSum_fgModuleCat_refl, s.gaussSum_fgModuleCat_refl]⟩

/-- Both Gauss sums of each factor of the category of pairs of finite-dimensional vector spaces
with the trivial twist are `1`. -/
theorem UnitFactor.gaussSum_pairFGModuleCat_refl
    (s : UnitFactor (Discrete WalkingPair ⥤ FGModuleCat.{u} k)) (ε : ℤˣ) :
    s.gaussSum k (Iso.refl (𝟭 (Discrete WalkingPair ⥤ FGModuleCat.{u} k))) ε = 1 := by
  have := (fgModuleCat_isModular_refl k).1.1
  have hu : Simple (𝟙_ (FGModuleCat.{u} k)) := fgModuleCat_simple_field
  rw [← familyTwist_refl, s.gaussSum_pair k _ ((s.pairIndex_eq_iff k s.pairIndex).1 rfl),
    ← (UnitFactor.unit _).gaussSum_eq_gaussSumAux k]
  exact UnitFactor.gaussSum_fgModuleCat_refl k _ ε

/-- The anomaly of each factor of the category of pairs of finite-dimensional vector spaces
with the trivial twist is `1`. -/
theorem UnitFactor.anomaly_pairFGModuleCat_refl
    (s : UnitFactor (Discrete WalkingPair ⥤ FGModuleCat.{u} k)) :
    s.anomaly k (Iso.refl (𝟭 (Discrete WalkingPair ⥤ FGModuleCat.{u} k))) = 1 := by
  rw [UnitFactor.anomaly, s.gaussSum_pairFGModuleCat_refl, s.gaussSum_pairFGModuleCat_refl,
    div_one]

end TensorCat
