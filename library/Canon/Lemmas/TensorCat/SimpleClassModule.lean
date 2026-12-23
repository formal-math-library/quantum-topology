import Canon.Lemmas.TensorCat.SimpleClassSum
import Mathlib.Algebra.Category.ModuleCat.Simple

/-!
# Isomorphism classes of simple modules

The simple objects of the category of modules over a ring are the simple modules.  A family of
modules that is a complete list without repetition of the simple modules up to isomorphism is
therefore a system of representatives of `TensorCat.SimpleClass (ModuleCat R)`, in the universe
of the family and in every larger one.
-/

open CategoryTheory

/-- A family of modules over a ring that is a complete list without repetition of its simple
modules up to isomorphism gives a bijection from its index set onto the isomorphism classes of
simple objects of the category of modules, in every universe above that of the family. -/
theorem TensorCat.nonempty_equiv_simpleClass_moduleCat.{v, w, u, t} {R : Type u} [Ring R]
    {ι : Type t} (V : ι → ModuleCat.{w} R) (h1 : ∀ i, IsSimpleModule R (V i))
    (h2 : ∀ i j, Nonempty (V i ≃ₗ[R] V j) → i = j)
    (h3 : ∀ (M : Type (max w v)) [AddCommGroup M] [Module R M], IsSimpleModule R M →
      ∃ i, Nonempty (M ≃ₗ[R] V i)) :
    Nonempty (ι ≃ TensorCat.SimpleClass (ModuleCat.{max w v} R)) := by
  have hs : ∀ i, Simple (ModuleCat.of R (ULift.{v} (V i))) := fun i =>
    haveI := h1 i
    (simple_iff_isSimpleModule' _).2 (IsSimpleModule.congr ULift.moduleEquiv)
  refine ⟨TensorCat.SimpleClass.equivOfComplete (fun i => ModuleCat.of R (ULift.{v} (V i)))
    (fun i j ⟨e⟩ => h2 i j
      ⟨ULift.moduleEquiv.symm.trans (e.toLinearEquiv.trans ULift.moduleEquiv)⟩)
    fun X hX => ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := h3 X ((simple_iff_isSimpleModule' X).1 hX)
  exact ⟨i, ⟨(e.trans ULift.moduleEquiv.symm).toModuleIso⟩⟩
