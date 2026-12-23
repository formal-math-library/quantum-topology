import Canon.Lemmas.OblomkovRozansky.CechResolution
import Canon.Lemmas.OblomkovRozansky.HyperMap

/-!
# Functoriality of the Čech resolution

A map of periodic complexes acts on the sections over every intersection of charts, and so on the
Čech resolutions; the maps to the resolutions are natural.

## Main definitions

* `OblomkovRozansky.PeriodicComplex.cechFunctor n`: the Čech resolution as a functor.
* `OblomkovRozansky.PeriodicComplex.cechUnit n`: the natural map to the resolution.
-/

noncomputable section

open MatrixFactorization CategoryTheory

namespace OblomkovRozansky.PeriodicComplex

open FreeTriple

variable {n : ℕ} {P Q R : PeriodicComplex n}

/-- The map on augmented cochains of a map of complexes. -/
def augmentedMap (f : P ⟶ Q) : P.Augmented →ₗ[functions n] Q.Augmented :=
  LinearMap.pi fun J => localHom J f.linear ∘ₗ LinearMap.proj J

theorem augmentedMap_apply (f : P ⟶ Q) (x : P.Augmented) (J : Finset (ChartIndex n)) :
    augmentedMap f x J = localHom J f.linear (x J) :=
  rfl

theorem augmentedMap_augmentedSign (f : P ⟶ Q) (x : P.Augmented) :
    augmentedMap f (P.augmentedSign x) = Q.augmentedSign (augmentedMap f x) := by
  funext J
  rw [augmentedMap_apply, augmentedSign_apply, augmentedSign_apply, augmentedMap_apply,
    LinearMap.map_smul_of_tower]
  refine congrArg _ ((localHom_comp J _ _ _).symm.trans ?_)
  rw [show f.linear ∘ₗ P.sign = Q.sign ∘ₗ f.linear from LinearMap.ext f.map_sign]
  exact localHom_comp J _ _ _

theorem augmentedMap_augmentedRep (f : P ⟶ Q) (h : EquivGroup Unit n 1) (x : P.Augmented) :
    augmentedMap f (P.augmentedRep h x) = Q.augmentedRep h (augmentedMap f x) := by
  funext J
  rw [augmentedMap_apply, augmentedRep_apply, augmentedRep_apply, augmentedMap_apply,
    LinearMap.map_smul_of_tower, localHom_linear_localRep]

theorem augmentedMap_augmentedDifferential (f : P ⟶ Q) (x : P.Augmented) :
    augmentedMap f (P.augmentedDifferential x) = Q.augmentedDifferential (augmentedMap f x) := by
  funext J
  rw [augmentedMap_apply, augmentedDifferential_apply, augmentedDifferential_apply, map_add,
    LinearMap.map_smul_of_tower, map_sum, augmentedMap_apply, localHom_linear_differential]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [LinearMap.map_smul_of_tower, augmentedMap_apply]
  exact congrArg _ (localHom_restriction (J.erase_subset i) f.linear _)

/-- The map on Čech resolutions of a map of complexes. -/
def cechMap (f : P ⟶ Q) : P.cechResolution ⟶ Q.cechResolution where
  linear := (augmentedMap f).restrict fun x hx => by
    have hx : x ∅ = 0 := hx
    show augmentedMap f x ∅ = 0
    rw [augmentedMap_apply, hx, map_zero]
  map_rep h x := Subtype.ext (augmentedMap_augmentedRep f h x.1)
  map_sign x := Subtype.ext (augmentedMap_augmentedSign f x.1)
  map_differential x := Subtype.ext (augmentedMap_augmentedDifferential f x.1)

variable (n) in
/-- The Čech resolution as a functor. -/
def cechFunctor : PeriodicComplex n ⥤ PeriodicComplex n where
  obj := cechResolution
  map := cechMap
  map_id P := Hom.ext <| LinearMap.ext fun x => Subtype.ext <| funext fun J =>
    LinearMap.congr_fun
      (IsLocalizedModule.map_id (Submonoid.powers (coverFunction J)) (P.toLocal J)) (x.1 J)
  map_comp f g := Hom.ext <| LinearMap.ext fun x => Subtype.ext <| funext fun J =>
    localHom_comp J f.linear g.linear (x.1 J)

theorem augmentedMap_augmentation (f : P ⟶ Q) (m : P.carrier) :
    augmentedMap f (P.augmentation m) = Q.augmentation (f.linear m) := by
  funext J
  rw [augmentedMap_apply]
  by_cases hJ : J = ∅
  · subst hJ
    rw [augmentation_empty, augmentation_empty, IsLocalizedModule.map_apply]
  · rw [augmentation_of_ne P hJ, augmentation_of_ne Q hJ, map_zero]

/-- The maps to the Čech resolutions are natural. -/
theorem toCech_naturality (f : P ⟶ Q) : f ≫ Q.toCech = P.toCech ≫ cechMap f :=
  Hom.ext <| LinearMap.ext fun m => Subtype.ext <| by
    show Q.restrictToCharts (Q.sign (f.linear m)) =
      augmentedMap f (P.restrictToCharts (P.sign m))
    rw [restrictToCharts_apply, restrictToCharts_apply, map_sub,
      augmentedMap_augmentedDifferential, augmentedMap_augmentation, augmentedMap_augmentation,
      f.map_differential, f.map_sign]

variable (n) in
/-- The natural map to the Čech resolution. -/
def cechUnit : 𝟭 (PeriodicComplex n) ⟶ cechFunctor n where
  app := toCech
  naturality _ _ f := toCech_naturality f

end OblomkovRozansky.PeriodicComplex
