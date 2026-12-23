/-
Chains of adjunctions of finite semisimple bimodule categories: their units and counits have
adjoints of all orders.
-/
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Canon.TensorCat.TC.Adjunction

/-!
# Units and counits between finite semisimple bimodule categories

In the 3-category of finite tensor categories, the unit of an adjunction `F ⊣ G` of
1-morphisms is a 2-morphism from an identity bimodule category to the composite `GF`, and
the counit is a 2-morphism from the composite `FG` to an identity bimodule category. By
Proposition 3.4.1 of Douglas, Schommer-Pries and Snyder a 2-morphism between finite
semisimple bimodule categories is part of an infinite chain of adjunctions. Hence:

* `FinBimodCat.Adjunction.hasAdjointChain_unit`,
  `FinBimodCat.Adjunction.hasAdjointChain_counit`: the unit and the counit of an adjunction
  are part of infinite chains of adjunctions, when the tensor categories and the composites
  they go between are semisimple;
* `FinBimodCat.AdjunctionChain.hasAdjointChains_of_isSemisimple`: in an infinite chain of
  adjunctions of 1-morphisms between semisimple finite tensor categories, all of whose
  composites are semisimple, every unit and every counit is part of an infinite chain of
  adjunctions. This is the step from 2-dualizability to full dualizability in the proof
  that separable tensor categories are fully dualizable (Theorem 3.4.3 of the same paper).
-/

namespace TensorCat

open CategoryTheory

universe v u

namespace FinBimodCat

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k}

/-- The unit of an adjunction of 1-morphisms is part of an infinite chain of adjunctions of
2-morphisms, when the source tensor category and the composite `GF` are semisimple. -/
theorem Adjunction.hasAdjointChain_unit {F : FinBimodCat k A B} {G : FinBimodCat k B A}
    (adj : Adjunction F G) [IsSemisimple A.carrier] [IsSemisimple adj.GF.carrier] :
    HasAdjointChain adj.unit :=
  have : IsSemisimple (regular A).carrier := ‹IsSemisimple A.carrier›
  hasAdjointChain_of_isSemisimple adj.unit

/-- The counit of an adjunction of 1-morphisms is part of an infinite chain of adjunctions
of 2-morphisms, when the target tensor category and the composite `FG` are semisimple. -/
theorem Adjunction.hasAdjointChain_counit {F : FinBimodCat k A B} {G : FinBimodCat k B A}
    (adj : Adjunction F G) [IsSemisimple B.carrier] [IsSemisimple adj.FG.carrier] :
    HasAdjointChain adj.counit :=
  have : IsSemisimple (regular B).carrier := ‹IsSemisimple B.carrier›
  hasAdjointChain_of_isSemisimple adj.counit

/-- In an infinite chain of adjunctions of 1-morphisms between semisimple finite tensor
categories, all of whose composites are semisimple, the unit and the counit of every
adjunction are part of infinite chains of adjunctions of 2-morphisms. -/
theorem AdjunctionChain.hasAdjointChains_of_isSemisimple {F : FinBimodCat k A B}
    (c : AdjunctionChain F) [IsSemisimple A.carrier] [IsSemisimple B.carrier]
    (hGF : ∀ n, IsSemisimple (c.adjunction n).GF.carrier)
    (hFG : ∀ n, IsSemisimple (c.adjunction n).FG.carrier)
    (hGF' : ∀ n, IsSemisimple (c.adjunction' n).GF.carrier)
    (hFG' : ∀ n, IsSemisimple (c.adjunction' n).FG.carrier) : c.HasAdjointChains := fun n =>
  have := hGF n
  have := hFG n
  have := hGF' n
  have := hFG' n
  ⟨(c.adjunction n).hasAdjointChain_unit, (c.adjunction n).hasAdjointChain_counit,
    (c.adjunction' n).hasAdjointChain_unit, (c.adjunction' n).hasAdjointChain_counit⟩

end FinBimodCat

end TensorCat
