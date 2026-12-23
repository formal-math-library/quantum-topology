/-
The opposite of a semisimple locally finite category is semisimple.
-/
import Canon.Lemmas.TensorCat.Finite.Opposite
import Canon.Lemmas.TensorCat.VecGModule.Transitive

/-!
# The opposite of a semisimple category

Let `M` be a locally finite linear category that is semisimple. Every short exact sequence
of `M` splits (`CategoryTheory.Semisimple.nonempty_splitting_of_shortExact`), so every object
of `M` is injective, that is, projective in the opposite category; as the objects of the
opposite category have finite length (`TensorCat.HasFiniteLength.op`), the opposite category
is semisimple (`TensorCat.isSemisimple_op`).
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]

/-- The opposite of a semisimple locally finite category is semisimple: in a semisimple
abelian category every short exact sequence splits, so every object is injective, hence
projective in the opposite category, where every object has finite length as well. -/
theorem isSemisimple_op [IsLocallyFinite k M] [hM : IsSemisimple M] : IsSemisimple Mᵒᵖ := by
  have hL : ∀ X : M, HasFiniteLength X := IsLocallyFinite.hasFiniteLength (k := k)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst ha
  have hinj : ∀ X : M, Injective X := fun X =>
    { factors := fun {A B} g i _ => by
        obtain ⟨σ⟩ := CategoryTheory.Semisimple.nonempty_splitting_of_shortExact
          (fun X => hM.isSemisimpleObject X) (ShortComplex.mk i (cokernel.π i) (by simp))
          { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }
        exact ⟨σ.r ≫ g, by simpa using σ.f_r =≫ g⟩ }
  exact VecGModule.isSemisimple_of_forall_projective
    (fun X => (Injective.injective_iff_projective_op (J := X.unop)).1 (hinj X.unop))
    (fun X => (hL X.unop).op)

end TensorCat
