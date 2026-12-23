import Canon.Models.Disc3UnitTensor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring


open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DefsSanity

open Disc3Unit hiding v isoOf

theorem disc3_associahedron_iff (f : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3) :
    (pentOf f).Associahedron ↔
      ∀ a b c d e : ZMod 3, f a b c d + f a b (c + d) e + f (a + b) c d e =
        f b c d e + f a (b + c) d e + f a b c (d + e) := by
  constructor
  · intro h a b c d e
    have h' := congrArg Disc3Unit.v (h ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨e⟩)
    simp [bicategoricalComp, v_inv] at h'
    linear_combination h'
  · intro h A B C D E
    apply hom₂_ext
    simp [bicategoricalComp, v_inv]
    linear_combination h A.pt B.pt C.pt D.pt E.pt

theorem prism_associahedron : prismPent.Associahedron :=
  (disc3_associahedron_iff _).mpr fun a b c d e => by
    simp only [prismF]
    ring

end CategoryTheory.Bicategory.DefsSanity
