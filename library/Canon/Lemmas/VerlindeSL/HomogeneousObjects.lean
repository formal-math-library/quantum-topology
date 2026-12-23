import Canon.VerlindeSL.Category
import Canon.Lemmas.Comodule.Abelian
import Canon.Lemmas.TensorCat.GradingEpi
import Canon.Lemmas.VerlindeSL.Trace

/-!
# The homogeneous objects of the Verlinde category

* `VerlindeSL.grading_component_iff_exists_iso`: an object of the Verlinde category is homogeneous
  of degree `a` exactly when it is the class of a tilting comodule on which the centre acts by `a`.
-/

open CategoryTheory

namespace TensorCat.Grading

universe w w' v u

variable {k : Type w'} [Field k] {G : Type w} [Group G] [DecidableEq G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Where idempotents split, an object of the quotient of a graded category by a tensor ideal is
homogeneous exactly when it is isomorphic to the class of a homogeneous object. -/
theorem quotient_component_iff_exists_iso [IsIdempotentComplete C] (γ : Grading G C)
    (I : TensorIdeal k C) {g : G} {X : I.Quotient} :
    (γ.quotient I).component g X ↔
      ∃ Y, γ.component g Y ∧ Nonempty (X ≅ I.quotientFunctor.obj Y) := by
  refine ⟨fun h => ?_, fun ⟨Y, hY, ⟨e⟩⟩ => ?_⟩
  · obtain ⟨X⟩ := X
    change I.quotientFunctor.map (γ.proj g X) = 𝟙 (I.quotientFunctor.obj X) at h
    obtain ⟨Y, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split X (γ.proj g X)
      ((γ.proj_comp_proj g g X).trans (if_pos rfl))
    exact ⟨Y, γ.of_splitting_proj i e hie hei, ⟨I.quotientFunctor.map e, I.quotientFunctor.map i,
      by rw [← Functor.map_comp, hei, h]; rfl,
      by rw [← Functor.map_comp, hie, CategoryTheory.Functor.map_id]⟩⟩
  · have := (γ.quotient I).isClosedUnderIsomorphisms g
    exact ObjectProperty.prop_of_iso _ e.symm (γ.quotient_component_obj I hY)

end TensorCat.Grading

namespace VerlindeSL

open QuantumGroup

variable {q : ℂˣ} {n : ℕ} [NeZero n]

/-- **The homogeneous objects of the Verlinde category.** An object has degree `a` exactly when it
is isomorphic to the class of a tilting comodule on which the centre of `SL_n` acts through the
character `ζ ↦ ζ ^ a`. -/
theorem grading_component_iff_exists_iso {a : Multiplicative (ZMod n)} {X : (Ver q n).1} :
    (grading q n).component a X ↔ ∃ Y : (tilting q n).FullSubcategory,
      (OqSL.centerGrading q n).component a Y.obj ∧
        Nonempty (X ≅ (negligibleIdeal q n).quotientFunctor.obj Y) := by
  have : IsIdempotentComplete (tilting q n).FullSubcategory := ⟨fun X p hp => by
    obtain ⟨Y, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split X.obj p.hom
      (congrArg (·.hom) hp)
    exact ⟨⟨Y, (tilting q n).prop_of_retract ⟨i, e, hie⟩ X.property⟩, ObjectProperty.homMk i,
      ObjectProperty.homMk e, ObjectProperty.hom_ext _ hie, ObjectProperty.hom_ext _ hei⟩⟩
  exact (tiltingGrading q n).quotient_component_iff_exists_iso (negligibleIdeal q n)

end VerlindeSL
