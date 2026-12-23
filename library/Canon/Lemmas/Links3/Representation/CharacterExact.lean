/-
Characters and dimensions in short exact sequences of representations.
-/
import Canon.Lemmas.Tilting.General.FiltrationTrace
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.RepresentationTheory.Character

/-!
# Characters in short exact sequences

In a short exact sequence of finite-dimensional representations the character of the middle term is
the sum of the characters of the outer terms, and so is the dimension.

## Main results

* `FDRep.character_of_shortExact`, `FDRep.finrank_of_shortExact`: the two sums.
-/

open CategoryTheory

universe u v

namespace FDRep

variable {k : Type u} [Field k] {G : Type v} [Monoid G] {S : ShortComplex (FDRep k G)}

/-- The underlying linear maps of a short exact sequence of representations are exact. -/
theorem exact_of_shortExact (hS : S.ShortExact) :
    Function.Injective S.f.hom.hom.hom ∧ Function.Surjective S.g.hom.hom.hom ∧
      Function.Exact S.f.hom.hom.hom S.g.hom.hom.hom := by
  have h := (hS.map_of_exact (Action.forget (FGModuleCat k) G)).map_of_exact
    (forget₂ (FGModuleCat k) (ModuleCat k))
  exact ⟨h.moduleCat_injective_f, h.moduleCat_surjective_g,
    LinearMap.exact_iff.2 h.exact.moduleCat_range_eq_ker.symm⟩

/-- The character of the middle term of a short exact sequence is the sum of the other two. -/
theorem character_of_shortExact (hS : S.ShortExact) :
    S.X₂.character = S.X₁.character + S.X₃.character := by
  obtain ⟨h1, h2, h3⟩ := exact_of_shortExact hS
  refine funext fun g => LinearMap.trace_eq_add_of_exact h1 h2 h3 ?_ ?_
  · exact congrArg (fun φ => φ.hom.hom) (S.f.comm g).symm
  · exact congrArg (fun φ => φ.hom.hom) (S.g.comm g)

/-- The dimension of the middle term of a short exact sequence is the sum of the other two. -/
theorem finrank_of_shortExact (hS : S.ShortExact) :
    Module.finrank k S.X₂ = Module.finrank k S.X₁ + Module.finrank k S.X₃ := by
  obtain ⟨h1, h2, h3⟩ := exact_of_shortExact hS
  rw [← LinearMap.finrank_range_of_inj h1, ← h3.linearMap_ker_eq, add_comm,
    ← LinearMap.finrank_range_add_finrank_ker S.g.hom.hom.hom, LinearMap.range_eq_top.2 h2,
    finrank_top]

end FDRep
