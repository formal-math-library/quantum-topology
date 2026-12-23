import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.ClassicalLanglands.DModule.SupportRigidity
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtension
import Canon.Lemmas.SatakeCategory.DisjointSupports
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Limits.Shapes.Countable

/-!
# Modules determined on an open and extensions of modules vanishing there

An extension of a module vanishing on an open `W` by a module whose sections are determined on `W`
splits, and the unit of the extension from `W` is an isomorphism over `W`.

## Main results

* `LanglandsSatake.exists_retraction_of_bijective_restriction`: the splitting.
* `LanglandsSatake.isIso_over_extendFromOpenUnit`: the unit over `W`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ClassicalLanglands Opposite
  TopologicalSpace

namespace SatakePackage.LanglandsSatake

/-- A monomorphism with a cokernel that a functor sends to zero splits if morphisms to its source
are told, and found, after the functor. -/
theorem exists_retraction_of_isZero_obj {C D : Type*} [Category* C] [Abelian C] [Category* D]
    [Abelian D] (F : C ⥤ D) [F.Additive] [PreservesColimitsOfSize.{0, 0} F]
    [F.PreservesMonomorphisms] {S : ShortComplex C} (hS : S.ShortExact) (hF : IsZero (F.obj S.X₃))
    (hfull : ∀ g : F.obj S.X₂ ⟶ F.obj S.X₁, ∃ f, F.map f = g)
    (hfaithful : ∀ f : S.X₁ ⟶ S.X₁, F.map f = 0 → f = 0) : ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 S.X₁ := by
  have := hS.mono_f
  have := hS.epi_g
  have : Epi (F.map S.f) := by
    have hc := isColimitCoforkMapOfIsColimit' F S.zero hS.gIsCokernel
    refine Preadditive.epi_of_cancel_zero _ fun {Z} m hm => ?_
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hc m hm
    rw [← hl, hF.eq_of_src l 0, comp_zero]
  have : IsIso (F.map S.f) := isIso_of_mono_of_epi _
  obtain ⟨r, hr⟩ := hfull (inv (F.map S.f))
  refine ⟨r, sub_eq_zero.1 (hfaithful _ ?_)⟩
  rw [Functor.map_sub, Functor.map_comp, hr, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
    sub_self]

section Sheaf

variable {X : AlgebraicGeometry.Scheme.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {W : X.Opens}

/-- An extension of a module vanishing on `W` by a module whose sections are determined on `W`
splits. -/
theorem exists_retraction_of_bijective_restriction {M E Q : SheafOfModules.{u} R}
    (hM : ∀ V : X.Opens, Function.Bijective
      (M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    {i : M ⟶ E} {q : E ⟶ Q} {w : i ≫ q = 0} (hS : (ShortComplex.mk i q w).ShortExact)
    (hQ : IsZero (Q.over W)) : ∃ r : E ⟶ M, i ≫ r = 𝟙 M :=
  have : PreservesColimitsOfSize.{0, 0} (SheafOfModules.overFunctor R W) :=
    (SheafOfModules.overPushforwardOverAdj.{u} (R := R) W).leftAdjoint_preservesColimits
  exists_retraction_of_isZero_obj (SheafOfModules.overFunctor R W) hS hQ
    (fun g => SheafOfModules.exists_over_map_eq hM g)
    fun f hf => SheafOfModules.eq_zero_of_over_eq_zero (fun V => (hM V).1) f hf

variable {M : SheafOfModules.{u} R}

/-- The unit of the extension from `W` is an isomorphism over `W`. -/
theorem isIso_over_extendFromOpenUnit :
    IsIso ((SheafOfModules.overFunctor R W).map ((extendFromOpenUnit W R).app M)) := by
  refine SheafOfModules.isIso_over_of_bijective _ fun T hT => ?_
  have h : T ≤ W ⊓ T := le_inf hT le_rfl
  refine Function.bijective_iff_has_inverse.2 ⟨fun x : M.val.obj (op (W ⊓ T)) => resHom M h x,
    fun x => ?_, fun x => ?_⟩
  · refine (resHom_resHom M h (inf_le_right : W ⊓ T ≤ T) x).trans ?_
    exact ConcreteCategory.congr_hom (M.val.presheaf.map_id (op T)) x
  · refine (resHom_resHom M (inf_le_right : W ⊓ T ≤ T) h x).trans ?_
    exact ConcreteCategory.congr_hom (M.val.presheaf.map_id (op (W ⊓ T))) x

end Sheaf

end SatakePackage.LanglandsSatake

end
