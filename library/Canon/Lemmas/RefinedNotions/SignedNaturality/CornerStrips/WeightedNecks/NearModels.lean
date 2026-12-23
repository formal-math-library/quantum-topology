/-
Solutions near finitely many models correspond to the models.
-/
import Mathlib.Data.Finite.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A solution for each model

For large `T` let every solution at `T` be near one of finitely many models, and near each model let
there be exactly one.  When no solution is near two models, the solutions correspond to the models.
What holds near a model then holds for its solution: the solution has the weight of the model, say.

## Main results

* `RefinedNotions.eventually_exists_equiv_of_near`: the correspondence.
-/

open Filter Set Topology

namespace RefinedNotions

/-- **Solutions near finitely many models** correspond to the models, with what holds near them. -/
theorem eventually_exists_equiv_of_near {ι : Type*} [Finite ι] {X : ℝ → Type*}
    {near : ι → ℝ → ∀ T, X T → Prop} {P : ι → ∀ T, X T → Prop}
    (mono : ∀ q T a ε ε', 0 < ε → ε ≤ ε' → near q ε T a → near q ε' T a)
    (exist : ∀ q, ∃ δ > 0, ∀ ε > 0, ∀ᶠ T in atTop,
      ∃ a, near q ε T a ∧ ∀ b, near q δ T b → b = a)
    (cover : ∀ ε > 0, ∀ᶠ T in atTop, ∀ a, ∃ q, near q ε T a)
    (sep : ∀ q q', q ≠ q' → ∃ ε > 0, ∀ᶠ T in atTop, ∀ a, near q ε T a → ¬ near q' ε T a)
    (law : ∀ q, ∃ ε > 0, ∀ᶠ T in atTop, ∀ a, near q ε T a → P q T a) :
    ∀ᶠ T in atTop, ∃ e : ι ≃ X T, ∀ q, P q T (e q) := by
  choose δ hδ hex using exist
  choose s hs hsep using sep
  choose r hr hlaw using law
  obtain ⟨ε, ⟨⟨hεδ, hεr⟩, hεs⟩, hε⟩ := ((((eventually_all.2 fun q => Ioc_mem_nhdsGT (hδ q)).and
    (eventually_all.2 fun q => Ioc_mem_nhdsGT (hr q))).and
    (eventually_all.2 fun q => eventually_all.2 fun q' => eventually_all.2 fun h : q ≠ q' =>
      Ioc_mem_nhdsGT (hs q q' h))).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  filter_upwards [cover ε hε, eventually_all.2 fun q => hex q ε hε, eventually_all.2 hlaw,
    eventually_all.2 fun q => eventually_all.2 fun q' => eventually_all.2 fun h : q ≠ q' =>
      hsep q q' h] with T hcover hT hlaw hsep
  choose a hnear huniq using hT
  refine ⟨.ofBijective a ⟨fun q q' h => ?_, fun b => ?_⟩, fun q =>
    hlaw q _ (mono q T _ ε _ hε (hεr q).2 (hnear q))⟩
  · by_contra hne
    exact hsep q q' hne (a q) (mono q T _ ε _ hε (hεs q q' hne).2 (hnear q))
      (mono q' T _ ε _ hε (hεs q q' hne).2 (h ▸ hnear q'))
  · obtain ⟨q, hq⟩ := hcover b
    exact ⟨q, (huniq q b (mono q T b ε _ hε (hεδ q).2 hq)).symm⟩

end RefinedNotions
