import Canon.Lemmas.Semisimple.GenusCount
import Canon.TensorCat.FusionMultiplicities

/-!
# The structure constants of a family of simple objects are the fusion rules

The dimension of the state space of a surface of genus `g` is computed with the structure constants
`fusionRank k V a b c` of a family `V` of objects.  When the objects are simple these are the fusion
rules of the category at the classes of the three objects, whichever representatives the family
consists of.

## Main results

* `SharedLemmasB.fusionRank_eq_fusionRules`: the structure constants are the fusion rules.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace SharedLemmasB

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

omit [MonoidalCategory C] in
/-- The chosen representative of the class of a simple object is isomorphic to it. -/
theorem nonempty_out_mk_iso (X : C) [Simple X] : Nonempty ((SimpleClass.mk X).out ≅ X) :=
  Quotient.mk_out (s := simpleSetoid C) ⟨X, inferInstance⟩

/-- **The structure constants of a family of simple objects are the fusion rules** at the classes of
its members. -/
theorem fusionRank_eq_fusionRules {I : Type*} (V : I → C) [∀ i, Simple (V i)] (a b c : I) :
    Semisimple.fusionRank k V a b c =
      fusionRules k C (SimpleClass.mk (V a)) (SimpleClass.mk (V b)) (SimpleClass.mk (V c)) := by
  obtain ⟨ea⟩ := nonempty_out_mk_iso (V a)
  obtain ⟨eb⟩ := nonempty_out_mk_iso (V b)
  obtain ⟨ec⟩ := nonempty_out_mk_iso (V c)
  exact (Linear.homCongr k ec (ea ⊗ᵢ eb)).finrank_eq.symm

end SharedLemmasB
