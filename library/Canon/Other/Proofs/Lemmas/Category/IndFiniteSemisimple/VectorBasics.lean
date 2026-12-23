import Canon.Other.Proofs.Category.Semisimple.Defs
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Simple and compact vector spaces

A vector space is simple when it is a line, lines are compact, and every vector space is the
coproduct of the lines spanned by the vectors of a basis.
-/

universe w

namespace Canon

open CategoryTheory Limits

variable {k : Type w} [Field k]

namespace VectorSpaces

/-- The one-dimensional space is simple. -/
theorem simple_self : Simple (ModuleCat.of k k) :=
  inferInstance

/-- Every simple vector space is one-dimensional. -/
theorem nonempty_iso_self (S : ModuleCat.{w} k) [Simple S] :
    Nonempty (ModuleCat.of k k ≅ S) := by
  obtain ⟨x, hx⟩ : ∃ x : S, x ≠ 0 := by
    by_contra! h
    exact id_nonzero S (ModuleCat.hom_ext (LinearMap.ext fun x ↦ by simp [h x]))
  let f : ModuleCat.of k k ⟶ S := ModuleCat.ofHom (LinearMap.toSpanSingleton k S x)
  have hf : f ≠ 0 := fun h ↦ hx (by simpa [f] using congr($h (1 : k)))
  have := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

/-- The one-dimensional space is compact: the morphisms out of it are the vectors. -/
theorem isFinitelyPresentable_self : IsFinitelyPresentable.{w} (ModuleCat.of k k) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  let e : forget (ModuleCat.{w} k) ≅ coyoneda.obj (Opposite.op (ModuleCat.of k k)) :=
    NatIso.ofComponents (fun V ↦ Equiv.toIso
      { toFun := fun x ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton k V x)
        invFun := fun f ↦ (f : ModuleCat.of k k ⟶ V).hom (1 : k)
        left_inv := fun x ↦ by simp
        right_inv := fun f ↦ ModuleCat.hom_ext (LinearMap.ext_ring (by simp)) })
      fun {V W} g ↦ by
        ext x
        refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
        simp
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso e⟩

/-- The cofan of the lines spanned by the vectors of a basis. -/
noncomputable abbrev basisCofan {X : ModuleCat.{w} k} {ι : Type w} (b : Module.Basis ι k X) :
    Cofan fun _ : ι ↦ ModuleCat.of k k :=
  Cofan.mk X fun i ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton k X (b i))

/-- A vector space is the coproduct of the lines spanned by the vectors of a basis. -/
noncomputable def isColimitBasisCofan {X : ModuleCat.{w} k} {ι : Type w}
    (b : Module.Basis ι k X) : IsColimit (basisCofan b) :=
  Cofan.IsColimit.mk _ (fun s ↦ ModuleCat.ofHom (b.constr k fun i ↦ (s.inj i).hom 1))
    (fun s i ↦ ModuleCat.hom_ext (LinearMap.ext_ring (by simp [Cofan.inj])))
    fun s m h ↦ ModuleCat.hom_ext (b.ext fun i ↦ by
      simpa [Cofan.inj] using congr($(h i) (1 : k)))

end VectorSpaces

end Canon
