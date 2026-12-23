/-
The opposite of an exact right module category, twisted by right duals, is an exact left
module category.
-/
import Canon.Lemmas.TensorCat.ActionAdjunctionRight
import Canon.Lemmas.TensorCat.Dual.DualOpRight
import Canon.Lemmas.TensorCat.Dual.ProjectiveActionExact

/-!
# The right dual of an exact right module category is an exact left module category

Let `M` be a finite bimodule category from `A` to `B` that is exact as a right module
category: `m ⊙ᵣ p` is projective for every object `m` of `M` and every projective object `p`
of `B`. Then its opposite twisted by right duals, `M.dualOp'`, is exact as a left module
category over `B`.

* `TensorCat.FinBimodCat.exists_retraction_actionHomLeft`: acting on the right by a projective
  object `p` turns a monomorphism into a split monomorphism.
* `TensorCat.FinBimodCat.injective_actionObj_of_exactPairing`: a right dual `p'` of a
  projective object `p` acts by injective objects `m ⊙ᵣ p'`. Indeed acting by `p` is left
  adjoint to acting by `p'`, so a morphism to `m ⊙ᵣ p'` is a morphism from the action of `p`,
  which extends along a split monomorphism.
* `TensorCat.FinBimodCat.projective_dualOp'_actionObj`: a projective object `p` of `B` acts
  on every object of `M.dualOp'` by a projective object. Indeed `p ⊙ₗ op m = op (m ⊙ᵣ pᘁ)`,
  and the opposite of an injective object is projective.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

namespace FinBimodCat

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k}

/-- If `m ⊙ᵣ p` is projective for every object `m` of a finite bimodule category, then acting
on the right by `p` turns a monomorphism into a split monomorphism: the action is exact, and
the cokernel is projective. -/
theorem exists_retraction_actionHomLeft (M : FinBimodCat k A B) (p : B.carrier)
    (hp : ∀ m : M.carrier, Projective (m ⊙ᵣ p)) {m m' : M.carrier} (i : m ⟶ m') [Mono i] :
    ∃ r : m' ⊙ᵣ p ⟶ m ⊙ᵣ p, i ⊵ᵣ p ≫ r = 𝟙 (m ⊙ᵣ p) := by
  let _ := IsLocallyFinite.toAbelian k M.carrier
  let F : M.carrier ⥤ M.carrier := MonoidalRightAction.actionRight M.carrier p
  have h : IsRightExactLinear k F := M.rightAction_bilinear.1 p
  have := h.1
  have := h.2.2
  have : PreservesFiniteLimits F := M.preservesFiniteLimits_actionRight p
  let S : ShortComplex M.carrier := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel i)
      mono_f := inferInstanceAs (Mono i)
      epi_g := inferInstanceAs (Epi (cokernel.π i)) }
  have hS' : (S.map F).ShortExact := hS.map_of_exact F
  have hproj : Projective (S.map F).X₃ := hp (cokernel i)
  exact ⟨(hS'.splittingOfProjective).r, (hS'.splittingOfProjective).f_r⟩

/-- In a finite bimodule category that is exact as a right module category, a right dual `p'`
of a projective object `p` acts by injective objects: a morphism to `m ⊙ᵣ p'` is a morphism
from the action of `p`, which turns monomorphisms into split monomorphisms. -/
theorem injective_actionObj_of_exactPairing (M : FinBimodCat k A B)
    (hM : ∀ (m : M.carrier) (p : B.carrier), Projective p → Projective (m ⊙ᵣ p))
    (p p' : B.carrier) [ExactPairing p p'] (hp : Projective p) (m : M.carrier) :
    Injective (m ⊙ᵣ p') := by
  refine ⟨fun {a b} g i _ => ?_⟩
  obtain ⟨r, hr⟩ := M.exists_retraction_actionHomLeft p (fun x => hM x p hp) i
  let adj := actionRightAdjunction M.carrier p p'
  let g' : a ⟶ (MonoidalRightAction.actionRight M.carrier p').obj m := g
  let r' : (MonoidalRightAction.actionRight M.carrier p).obj b ⟶
    (MonoidalRightAction.actionRight M.carrier p).obj a := r
  have hr' : (MonoidalRightAction.actionRight M.carrier p).map i ≫ r' =
    𝟙 ((MonoidalRightAction.actionRight M.carrier p).obj a) := hr
  refine ⟨adj.homEquiv b m (r' ≫ (adj.homEquiv a m).symm g'), ?_⟩
  have h := adj.homEquiv_naturality_left i (r' ≫ (adj.homEquiv a m).symm g')
  rw [reassoc_of% hr', Equiv.apply_symm_apply] at h
  exact h.symm

attribute [local instance] FinTensorCat.rigidCategory

/-- The opposite of an exact right module category, twisted by right duals, is an exact left
module category: if `m ⊙ᵣ p` is projective for every object `m` of `M` and every projective
object `p` of `B`, then `p ⊙ₗ n` is projective for every object `n` of `M.dualOp'` and every
projective object `p` of `B`. Indeed `p ⊙ₗ op m = op (m ⊙ᵣ pᘁ)` is the opposite of an
injective object. -/
theorem projective_dualOp'_actionObj (M : FinBimodCat k A B)
    (hM : ∀ (m : M.carrier) (p : B.carrier), Projective p → Projective (m ⊙ᵣ p))
    (p : B.carrier) (n : M.dualOp'.carrier) (hp : Projective p) : Projective (p ⊙ₗ n) :=
  Injective.injective_iff_projective_op.1
    (M.injective_actionObj_of_exactPairing hM p (pᘁ) hp n.unop)

end FinBimodCat

end TensorCat
