import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Extensions by acyclic objects

Extensions of an object `P` by the values of an exact right adjoint vanish if the left adjoint is
exact and takes `P` to a projective object. If extensions of `P` by the kernel, the target and the
cokernel of a map vanish, then so do its higher extensions by the source.

## Main results

* `SatakeTheory.CoarseFunctor.ext_eq_zero_of_adjunction`
* `SatakeTheory.CoarseFunctor.ext_eq_zero_of_kernel_cokernel`
* `SatakeTheory.CoarseFunctor.subsingleton_hom_shift_of_ext`: maps in the derived category.
-/

universe w w' v v' u u'

open CategoryTheory Limits Abelian

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {P : A}

/-- **Extensions by the values of an exact right adjoint** of an exact functor vanish if this
functor makes the source projective. -/
theorem ext_eq_zero_of_adjunction {B : Type u'} [Category.{v'} B] [Abelian B] [EnoughInjectives B]
    {F : A ⥤ B} {R : B ⥤ A} (adj : F ⊣ R) [R.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R] [Projective (F.obj P)] {N : B} {n : ℕ}
    (e : Ext P (R.obj N) (n + 1)) : e = 0 := by
  induction n generalizing N with
  | zero =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι N))
    have hR : (S.map R).ShortExact :=
      ShortComplex.ShortExact.map_of_exact { exact := ShortComplex.exact_cokernel _ } R
    have : Injective (S.map R).X₂ := adj.map_injective _ (inferInstanceAs (Injective S.X₂))
    obtain ⟨f, rfl⟩ := Ext.covariant_sequence_exact₁ P hR e (Ext.eq_zero_of_injective _)
      (zero_add 1)
    obtain ⟨f, rfl⟩ := Ext.homEquiv₀.symm.surjective f
    obtain ⟨g, rfl⟩ : ∃ g : P ⟶ (S.map R).X₂, g ≫ (S.map R).g = f :=
      ⟨adj.homEquiv _ _ (Projective.factorThru ((adj.homEquiv _ _).symm f) S.g),
        (adj.homEquiv_naturality_right _ _).symm.trans ((congrArg _ (Projective.factorThru_comp
          ((adj.homEquiv _ _).symm f) S.g)).trans ((adj.homEquiv _ _).apply_symm_apply f))⟩
    rw [Ext.homEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      hR.comp_extClass]
    exact Ext.comp_zero ..
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι N))
    have hR : (S.map R).ShortExact :=
      ShortComplex.ShortExact.map_of_exact { exact := ShortComplex.exact_cokernel _ } R
    have : Injective (S.map R).X₂ := adj.map_injective _ (inferInstanceAs (Injective S.X₂))
    obtain ⟨f, rfl⟩ := Ext.covariant_sequence_exact₁ P hR e (Ext.eq_zero_of_injective _) rfl
    exact (congrArg (fun a => Ext.comp a _ _) (ih f)).trans (Ext.zero_comp ..)

/-- **Extensions by the source of a map** with acyclic kernel, target and cokernel vanish in degrees
above one, and in degree one if maps to the cokernel can be lifted. -/
theorem ext_eq_zero_of_kernel_cokernel {M E : A} {f : M ⟶ E}
    (hK : ∀ n (e : Ext P (kernel f) (n + 1)), e = 0) (hE : ∀ n (e : Ext P E (n + 1)), e = 0)
    (hC : ∀ n (e : Ext P (cokernel f) (n + 1)), e = 0) {n : ℕ}
    (h : n = 0 → ∀ c : P ⟶ cokernel f, ∃ g, g ≫ cokernel.π f = c) (e : Ext P M (n + 1)) :
    e = 0 := by
  let S := ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
    ((cancel_mono (Abelian.image.ι f)).1 (by simp))
  let T := ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (by simp)
  have hS : S.ShortExact := ⟨(ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (ShortComplex.Hom.mk (S₁ := S) (S₂ := .mk _ _ (kernel.condition f)) (𝟙 _) (𝟙 _)
      (Abelian.image.ι f) (by simp [S]) (by simp [S]))).2 (ShortComplex.exact_kernel f)⟩
  have hT : T.ShortExact := ⟨(ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (ShortComplex.Hom.mk (S₁ := .mk _ _ (cokernel.condition f)) (S₂ := T)
      (Abelian.factorThruImage f) (𝟙 _) (𝟙 _) (by simp [T]) (by simp [T]))).1
        (ShortComplex.exact_cokernel f)⟩
  have key (a : Ext P T.X₁ (n + 1)) : a = 0 := by
    obtain ⟨c, rfl⟩ := Ext.covariant_sequence_exact₁ P hT a (hE n _) rfl
    cases n with
    | zero =>
      obtain ⟨c, rfl⟩ := Ext.homEquiv₀.symm.surjective c
      obtain ⟨g, rfl⟩ := h rfl c
      refine (congrArg (fun a => Ext.comp a _ _) (Ext.mk₀_comp_mk₀ g T.g).symm).trans ?_
      rw [Ext.comp_assoc_of_second_deg_zero, hT.comp_extClass]
      exact Ext.comp_zero ..
    | succ n => exact (congrArg (fun a => Ext.comp a _ _) (hC n c)).trans (Ext.zero_comp ..)
  obtain ⟨a, rfl⟩ := Ext.covariant_sequence_exact₂ P hS e (key _)
  exact (congrArg (fun a => Ext.comp a _ _) (hK n a)).trans (Ext.zero_comp ..)

open DerivedCategory in
/-- Without extensions there are no maps to the other shifts in the derived category. -/
theorem subsingleton_hom_shift_of_ext [HasDerivedCategory.{w'} A] {M : A}
    (h : ∀ n (e : Ext P M (n + 1)), e = 0) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton ((singleFunctor A 0).obj P ⟶ ((singleFunctor A 0).obj M)⟦i⟧) := by
  obtain hi | hi := hi.lt_or_gt
  · have : TStructure.t.IsGE (((singleFunctor A 0).obj M)⟦i⟧) (-i) :=
      TStructure.t.isGE_shift _ 0 i (-i)
    exact subsingleton_of_forall_eq 0 fun f => TStructure.t.zero f 0 (-i)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n + 1 : ℕ) := ⟨(i - 1).toNat, by lia⟩
    have : Subsingleton (Ext P M (n + 1)) := subsingleton_of_forall_eq 0 (h n)
    exact Ext.homEquiv.symm.subsingleton

end SatakeTheory.CoarseFunctor

end
