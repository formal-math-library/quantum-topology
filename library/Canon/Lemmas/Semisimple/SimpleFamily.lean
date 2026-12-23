import Canon.Lemmas.Bicategory.Presemisimple.SimpleFactor
import Canon.Lemmas.Semisimple.Completeness
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Representatives of the simple objects of a semisimple category

Over an algebraically closed field a semisimple category with finite dimensional endomorphisms has a
family of objects with scalar endomorphisms and no morphisms between each other, of which every
object is a finite direct sum.  The simple objects may be infinitely many.

## Main results

* `CategoryTheory.IsPresemisimple.exists_homOrthogonal_family`
-/

namespace CategoryTheory.IsPresemisimple

open Limits Semisimple

universe w v u

/-- A semisimple category has a family of simple objects, with scalar endomorphisms and no morphisms
between each other, of which every object is a finite direct sum. -/
theorem exists_homOrthogonal_family (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [IsPresemisimple C]
    [∀ X : C, Module.Finite k (X ⟶ X)] :
    ∃ (I : Type u) (S : I → C), HomOrthogonal S ∧
      (∀ i, Function.Bijective (algebraMap k (End (S i)))) ∧
      ∀ A, Nonempty (Decomposition S A) := by
  refine ⟨{x : Quotient (isIsomorphicSetoid C) // Simple x.out}, fun x => x.1.out,
    fun x y hxy => ?_, fun x => ?_, fun A => ?_⟩
  · have := x.2
    have := y.2
    have h (f : x.1.out ⟶ y.1.out) : f = 0 := by
      by_contra hf
      have := isIso_of_simple hf
      exact hxy (Subtype.ext (Quotient.out_equiv_out.1 ⟨asIso f⟩))
    exact ⟨fun f g => (h f).trans (h g).symm⟩
  · have := x.2
    have : Nontrivial (End x.1.out) := ⟨⟨𝟙 _, 0, id_nonzero _⟩⟩
    refine ⟨(algebraMap k (End x.1.out)).injective, fun f => ?_⟩
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 x.1.out) (id_nonzero _)).1
      (finrank_endomorphism_eq_one k fun f =>
        ⟨fun _ h => id_nonzero x.1.out ((IsIso.hom_inv_id f).symm.trans
          ((congrArg (· ≫ inv f) h).trans zero_comp)), isIso_of_simple⟩) f
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc⟩
  · obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := isSemisimpleObject A
    let σ j : (⟦T j⟧ : Quotient (isIsomorphicSetoid C)).out ≅ T j :=
      (Quotient.mk_out (s := isIsomorphicSetoid C) (T j)).some
    refine ⟨{ n := n
              idx := fun j => ⟨⟦T j⟧, have := hT j; Simple.of_iso (σ j)⟩
              ι := fun j => (σ j).hom ≫ b.ι j ≫ e.hom
              π := fun j => e.inv ≫ b.π j ≫ (σ j).inv
              ι_π := fun j => by simp
              ι_π_ne := fun j j' h => by simp [reassoc_of% b.ι_π, dif_neg h]
              total := ?_ }⟩
    have key := congrArg (fun t => e.inv ≫ t ≫ e.hom) (IsBilimit.total hb)
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using key

end CategoryTheory.IsPresemisimple
