/-
Representatives of the simple objects of a finite semisimple category over an algebraically
closed field.
-/
import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension
import Canon.Lemmas.Bicategory.Presemisimple.EndSimple
import Canon.Lemmas.Bicategory.Presemisimple.SimpleFactor
import Canon.Lemmas.Semisimple.Completeness

/-!
# Representatives of the simple objects

A finite semisimple category over an algebraically closed field has a finite Hom-orthogonal
family of non-zero objects with scalar endomorphisms of which every object is a finite direct
sum (`IsFiniteSemisimpleCategory.exists_homOrthogonal_family`).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A finite semisimple category over an algebraically closed field has a finite Hom-orthogonal
family of non-zero objects with scalar endomorphisms, of which every object is a finite direct
sum. -/
theorem IsFiniteSemisimpleCategory.exists_homOrthogonal_family (k : Type w) [Field k]
    [IsAlgClosed k] [Linear k C] [IsFiniteSemisimpleCategory C k] :
    ∃ (I : Type u) (_ : Finite I) (X : I → C), HomOrthogonal X ∧ (∀ i, 𝟙 (X i) ≠ 0) ∧
      (∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) ∧
      ∀ A : C, Nonempty (Decomposition X A) := by
  refine ⟨{x : Quotient (isIsomorphicSetoid C) // Simple x.out},
    IsFiniteSemisimpleCategory.finite_simpleClasses k, fun x => x.1.out, fun x y hxy => ?_,
    fun x => ?_, fun x f => ?_, fun A => ?_⟩
  · have := x.2
    have := y.2
    refine ⟨fun f g => ?_⟩
    have h : ∀ f : x.1.out ⟶ y.1.out, f = 0 := fun f => by
      by_contra hf
      have := IsPresemisimple.isIso_of_simple hf
      exact hxy (Subtype.ext ((Quotient.out_eq x.1).symm.trans
        ((Quotient.sound (show (isIsomorphicSetoid C).r _ _ from ⟨asIso f⟩)).trans (Quotient.out_eq y.1))))
    rw [h f, h g]
  · have := x.2
    exact id_nonzero x.1.out
  · have := x.2
    have : Module.Finite k (End x.1.out) :=
      IsFiniteSemisimpleCategory.finiteDimensional_hom (k := k) x.1.out x.1.out
    obtain ⟨c, hc⟩ := (bijective_algebraMap_end_of_simple k x.1.out).surjective f
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  · obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject A
    have hrep : ∀ i, Nonempty ((⟦S i⟧ : Quotient (isIsomorphicSetoid C)).out ≅ S i) := fun i =>
      Quotient.mk_out (s := isIsomorphicSetoid C) (S i)
    let σ : ∀ i, (⟦S i⟧ : Quotient (isIsomorphicSetoid C)).out ≅ S i := fun i => (hrep i).some
    refine ⟨{ n := n
              idx := fun i => ⟨⟦S i⟧, have := hS i; Simple.of_iso (σ i)⟩
              ι := fun i => (σ i).hom ≫ b.ι i ≫ e.hom
              π := fun i => e.inv ≫ b.π i ≫ (σ i).inv
              ι_π := fun i => by simp
              ι_π_ne := fun i j h => by simp [reassoc_of% b.ι_π, dif_neg h]
              total := ?_ }⟩
    have key := congrArg (fun t => e.inv ≫ t ≫ e.hom) (IsBilimit.total hb)
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using key

end CategoryTheory
