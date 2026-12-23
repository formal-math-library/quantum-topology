/-
Simple vector spaces are lines.
-/
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Simple vector spaces are lines

In the category of vector spaces over a field `K`, every simple object is isomorphic to the
line `K`, so it has a monomorphism to `K`; the plane `K × K` has none.  These facts tell the
simple objects from the other objects that are subobjects of a given object.

* `TensorCat.VectorSimple.exists_mono_of_simple`: a simple vector space embeds into the line.
* `TensorCat.VectorSimple.not_mono_prod`: the plane does not embed into the line.
-/

universe u

namespace TensorCat.VectorSimple

open CategoryTheory

variable (K : Type u) [Field K]

/-- Every simple vector space over `K` has a monomorphism to the line `K`: it is spanned by
any of its non-zero vectors. -/
theorem exists_mono_of_simple (S : ModuleCat.{u} K) [Simple S] :
    ∃ i : S ⟶ ModuleCat.of K K, Mono i := by
  have : Nontrivial S := IsSimpleModule.nontrivial K S
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  let q : ModuleCat.of K K ⟶ S := ModuleCat.ofHom (LinearMap.toSpanSingleton K S x)
  have hq : q ≠ 0 := by
    intro h
    apply hx
    have := congrArg (fun f => f.hom (1 : K)) h
    simpa [q] using this
  have : IsIso q := isIso_of_hom_simple hq
  exact ⟨inv q, inferInstance⟩

/-- No linear map from the plane `K × K` to the line `K` is a monomorphism. -/
theorem not_mono_prod (f : ModuleCat.of K (K × K) ⟶ ModuleCat.of K K) : ¬ Mono f := by
  intro h
  have hinj := (ModuleCat.mono_iff_injective f).1 h
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_self] at hle
  exact absurd hle (by decide)

end TensorCat.VectorSimple
