import Canon.Lemmas.Subfactor.FiniteDepthOfCover
import Canon.Lemmas.TensorCat.FusionMultiplicity

/-!
# Finite depth when the even bimodules come from a finite semisimple category

Let `N` be a subalgebra of a complex algebra `M` with the algebraic data of a subfactor of finite
index, and let `Φ` be a `ℂ`-linear full and faithful functor from a semisimple category `D` with
finitely many simple objects to the bimodules over `N`, such that every even bimodule is
isomorphic to a value of `Φ`. Then `N` has finite depth in `M`: a simple sub-bimodule over `N`
of a tensor power `M ⊗_N ⋯ ⊗_N M` is even, hence isomorphic to `Φ d` for an object `d` with
one-dimensional endomorphisms, which is simple; so the values of `Φ` on the finitely many simple
objects of `D` contain every simple sub-bimodule up to isomorphism, and
`Subfactor.isFiniteDepth_of_finite_cover` applies.

## Main statements

* `Subfactor.exists_simple_iso_obj_of_finrank_end_eq_one`: an object with one-dimensional
  endomorphisms in the essential image of `Φ` is the image of a simple object.
* `Subfactor.isFiniteDepth_of_forall_exists_iso_obj`: finite depth.
-/

open CategoryTheory TensorCat TensorProduct MulOpposite Module

universe v₁ v₂ u₁ u

namespace Subfactor

section Functor

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [IsSemisimple D] {B : Type u} [Category.{v₂} B] [Preadditive B] [Linear ℂ B]
  (Φ : D ⥤ B) [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful]

/-- An object with one-dimensional endomorphisms that is isomorphic to a value of a linear, full
and faithful functor from a locally finite semisimple category is isomorphic to the image of a
simple object. -/
theorem exists_simple_iso_obj_of_finrank_end_eq_one {Y : B} (h : finrank ℂ (Y ⟶ Y) = 1) {d : D}
    (e : Φ.obj d ≅ Y) : ∃ s : D, Simple s ∧ Nonempty (Φ.obj s ≅ Y) := by
  refine ⟨d, simple_of_finrank_end_eq_one ℂ d ?_, ⟨e⟩⟩
  have g : (d ⟶ d) ≃ₗ[ℂ] (Φ.obj d ⟶ Φ.obj d) :=
    LinearEquiv.ofBijective (Φ.mapLinearMap ℂ) ⟨Φ.map_injective, Φ.map_surjective⟩
  rw [g.finrank_eq, (Linear.homCongr ℂ e e).finrank_eq]
  exact h

end Functor

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [IsFiniteAbelian ℂ D]
  [IsSemisimple D]

section Algebraic

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
  (hNT : TensorPowerSucc.IsSchurSemisimple N N ⊤)

include hEN hEl hEr hb hbs hNN hNT in
/-- **Finite depth from a finite semisimple category of even bimodules**, for a subalgebra `N`
of a non-zero complex algebra `M` with a map `E : M → N` of bimodules over `N` and a finite dual
basis, semisimple tensor powers with scalar endomorphisms on their simple sub-bimodules and
trivial centre of `N`: if every even bimodule is isomorphic to a value of a `ℂ`-linear, full and
faithful functor `Φ` from a semisimple category with finitely many simple objects up to
isomorphism, then `N` has finite depth in `M`. -/
theorem isFiniteDepth_of_forall_exists_iso_obj [Nontrivial M]
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
    (Φ : D ⥤ BimodCatB ℂ ↥N) [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful]
    (hess : ∀ Y : BimodCatB ℂ ↥N, IsEvenBimodule N Y → ∃ d : D, Nonempty (Φ.obj d ≅ Y)) :
    IsFiniteDepth N := by
  obtain ⟨m, S, hS, hScov⟩ := IsFiniteAbelian.finite_simples (k := ℂ) (C := D)
  refine isFiniteDepth_of_finite_cover hEN hEl hEr b bs hb hbs hNN hNT hc (fun i => Φ.obj (S i))
    fun T hT => ?_
  obtain ⟨d, ⟨e⟩⟩ := hess _ (isEvenBimodule_subBimoduleObj (fun j => (hNN j).1) T)
  obtain ⟨s, hs, ⟨e'⟩⟩ := exists_simple_iso_obj_of_finrank_end_eq_one Φ
    (finrank_end_subBimodule_obj hNN T hT) e
  obtain ⟨i, ⟨g⟩⟩ := hScov s hs
  exact ⟨i, ⟨e'.symm ≪≫ Φ.mapIso g⟩⟩

end Algebraic

end Subfactor
