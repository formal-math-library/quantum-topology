import Canon.Lemmas.TensorCat.HasFusionRules
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.VecG.FusionRules
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Fusion multiplicities of the classes of simple objects of a category with given fusion rules

Let the objects `L i` realise the fusion rules `N` in a `k`-linear monoidal category `C`
(`TensorCat.RealisesFusionRules k N L`).  The fusion multiplicities of the chosen representatives
of the classes of the `L i` are the numbers `N i j l`, the class of `L 0` is the class of the
unit object, and a sum over the classes of simple objects is a sum over the labels.  For the
category `Vec_G^ω` this gives the multiplicities `δ_{gh, l}` on the classes of the
one-dimensional objects.
-/

universe w v u t

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace RealisesFusionRules

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {ι : Type t} [Zero ι] {N : ι → ι → ι → ℕ} {L : ι → C}

/-- The chosen representative of the class of `L i` is isomorphic to `L i`. -/
theorem nonempty_out_toSimpleClass_iso (h : RealisesFusionRules k N L) (i : ι) :
    Nonempty ((h.toSimpleClass i).out ≅ L i) :=
  @SimpleClass.nonempty_out_mk_iso C _ _ (L i) (h.simple i)

/-- The fusion multiplicities of the chosen representatives of the classes of the labelled
objects are the given numbers. -/
theorem fusionCoeff_out_toSimpleClass (h : RealisesFusionRules k N L) (i j l : ι) :
    fusionCoeff k (h.toSimpleClass i).out (h.toSimpleClass j).out (h.toSimpleClass l).out =
      N i j l := by
  obtain ⟨ei⟩ := h.nonempty_out_toSimpleClass_iso i
  obtain ⟨ej⟩ := h.nonempty_out_toSimpleClass_iso j
  obtain ⟨el⟩ := h.nonempty_out_toSimpleClass_iso l
  rw [fusionCoeff_congr k ei ej el, h.fusionCoeff_eq]

/-- The class of the object labelled `0` is the class of the unit object. -/
theorem toSimpleClass_zero [IsFusion k C] (h : RealisesFusionRules k N L) :
    h.toSimpleClass 0 = SimpleClass.unit k C := by
  have := h.simple 0
  have := IsFusion.simple_unit k C
  exact (SimpleClass.mk_eq_mk_iff (L 0) (𝟙_ C)).2 h.unit_iso

/-- A sum over the classes of simple objects is a sum over the labels. -/
theorem sum_toSimpleClass [Fintype ι] [Fintype (SimpleClass C)] {M : Type*} [AddCommMonoid M]
    (h : RealisesFusionRules k N L) (f : SimpleClass C → M) :
    ∑ l : ι, f (h.toSimpleClass l) = ∑ c : SimpleClass C, f c :=
  Fintype.sum_equiv h.simpleClassEquiv _ _ fun _ => rfl

end RealisesFusionRules

namespace VecG

variable {k : Type w} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The multiplicities of `Vec_G^ω` on the chosen representatives of the classes of simple
objects: the class of `l` occurs in the product of the classes of `g` and `h` once if
`g h = l`, and not at all otherwise. -/
theorem fusionCoeff_out_simpleClassEquiv [DecidableEq G] (g h l : G) :
    fusionCoeff k (simpleClassEquiv k ω g).out (simpleClassEquiv k ω h).out
      (simpleClassEquiv k ω l).out = if g * h = l then 1 else 0 := by
  obtain ⟨eg⟩ := nonempty_out_simpleClassEquiv_iso k ω g
  obtain ⟨eh⟩ := nonempty_out_simpleClassEquiv_iso k ω h
  obtain ⟨el⟩ := nonempty_out_simpleClassEquiv_iso k ω l
  rw [fusionCoeff_congr k eg eh el, fusionCoeff_single]

/-- The class of the unit object of `Vec_G^ω` is the class of the unit element of `G`. -/
theorem unit_eq_simpleClassEquiv_one [Finite G] :
    SimpleClass.unit k (VecG k ω) = simpleClassEquiv k ω 1 := by
  have := IsFusion.simple_unit k (VecG k ω)
  exact (SimpleClass.mk_eq_mk_iff (𝟙_ (VecG k ω)) (single k ω 1)).2 nonempty_unit_iso_single

/-- A sum over the classes of simple objects of `Vec_G^ω` is a sum over the group. -/
theorem sum_simpleClassEquiv [Fintype G] [Fintype (SimpleClass (VecG k ω))] {M : Type*}
    [AddCommMonoid M] (f : SimpleClass (VecG k ω) → M) :
    ∑ g : G, f (simpleClassEquiv k ω g) = ∑ c : SimpleClass (VecG k ω), f c :=
  Fintype.sum_equiv (simpleClassEquiv k ω) _ _ fun _ => rfl

end VecG

end TensorCat
