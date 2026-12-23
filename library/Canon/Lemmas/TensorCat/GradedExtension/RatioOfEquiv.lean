/-
A twisted equivalence carries comparisons to comparisons whose ratio is the twist.
-/
import Canon.Lemmas.TensorCat.GradedExtension.CocycleTwist
import Canon.Lemmas.TensorCat.GradedExtension.TensoratorPush
import Canon.Lemmas.TensorCat.GradedExtension.TwistEquiv
import Canon.Lemmas.TensorCat.GradedExtension.TwistRatio

/-!
# The ratio of a twisted equivalence

* `TensorCat.RealisedExtension.TwistEquiv.hasRatio`: for a unital cocycle `ω`, a twisted
  equivalence with twist `ω` from `R` to `R'` shows that `R'` is in the ratio `ω` to `R`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open GradedExtension GradedExtension.Realisation

universe w v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
variable {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}

/-- A twisted equivalence shows the twist to be a ratio. -/
theorem RealisedExtension.TwistEquiv.hasRatio {R R' : RealisedExtension S T}
    {ω : G → G → G → kˣ} (t : RealisedExtension.TwistEquiv ω R R') (hω : IsUnitalCocycle ω) :
    R.HasRatio R' ω := by
  choose η hl hr using t.exists_compIso
  intro κ
  exact ⟨t.toTensorator.pushComparisons η (fun c => t.inclIso.app c) hl hr R.comp_obj_mem
    hω.map_one_left hω.map_one_mid hω.map_one_right @κ, fun p q p' q' u v x =>
      t.toTensorator.assocMap_pushComparisons η (fun c => t.inclIso.app c) hl hr R.comp_obj_mem
        hω.map_one_left hω.map_one_mid hω.map_one_right @κ p q p' q' u v x⟩

end TensorCat

end
