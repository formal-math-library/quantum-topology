/-
A self-extension of the trivial representation of the infinite cyclic group that does not split.
-/
import Canon.Lemmas.TensorCat.TrivialRep
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Action.Limits

/-!
# The shear extension of the trivial representation of `ℤ`

Over every field `k` the representation `n ↦ [[1, n], [0, 1]]` of `ℤ` on `k²` is an extension of
the trivial representation by itself whose class in `Ext¹(1, 1)` is not zero.

* `TensorCat.shearPlane k`: the representation.
* `TensorCat.exists_shear_extension`: the extension and the nonvanishing of its class.
-/

noncomputable section

open CategoryTheory MonoidalCategory Abelian

namespace TensorCat

variable (k : Type) [Field k]

/-- The representation `n ↦ [[1, n], [0, 1]]` of `ℤ` on `k²`. -/
def shearPlane : FDRep k (Multiplicative ℤ) :=
  FDRep.of
    ({ toFun := fun n =>
        { toFun := fun p => (p.1 + (n.toAdd : k) * p.2, p.2)
          map_add' := fun p q => Prod.ext (by simp; ring) (by simp)
          map_smul' := fun c p => Prod.ext (by simp; ring) (by simp) }
       map_one' := LinearMap.ext fun p => by simp
       map_mul' := fun m n => LinearMap.ext fun p => Prod.ext (by simp; ring) (by simp) } :
      Representation k (Multiplicative ℤ) (k × k))

/-- The value of the action on a vector. -/
theorem shearPlane_ρ_apply (n : Multiplicative ℤ) (p : k × k) :
    (shearPlane k).ρ n p = ((p.1 + (n.toAdd : k) * p.2, p.2) : k × k) :=
  rfl

/-- The trivial representation has an extension by itself whose class is not zero. -/
theorem exists_shear_extension [HasExt.{1} (FDRep k (Multiplicative ℤ))] :
    ∃ (i : 𝟙_ (FDRep k (Multiplicative ℤ)) ⟶ shearPlane k)
      (p : shearPlane k ⟶ 𝟙_ (FDRep k (Multiplicative ℤ))) (w : i ≫ p = 0)
      (hS : (ShortComplex.mk i p w).ShortExact), hS.extClass ≠ 0 := by
  let T := 𝟙_ (FDRep k (Multiplicative ℤ))
  let P := shearPlane k
  have hfix : ∀ n : Multiplicative ℤ, P.ρ n ((1, 0) : k × k) = ((1, 0) : k × k) := fun n =>
    (shearPlane_ρ_apply k n (1, 0)).trans (by simp; rfl)
  let i : T ⟶ P := fdRepUnitHom P ((1, 0) : k × k) hfix
  let p : P ⟶ T :=
    { hom := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.snd k k k))
      comm := fun n => by
        apply FGModuleCat.hom_ext
        exact LinearMap.ext fun (a : k × k) => rfl }
  have hp : ∀ a : k × k, p.hom.hom.hom a = (a.2 : k) := fun a => rfl
  have hi : ∀ c : k, i.hom.hom.hom c = ((c, 0) : k × k) := fun c => by
    show c • ((1, 0) : k × k) = _
    simp
  have w : i ≫ p = 0 := Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun (c : k) =>
    ((congrArg _ (hi c)).trans (hp _))))
  let F := Action.forget (FGModuleCat.{0} k) (Multiplicative ℤ) ⋙
    forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k)
  have : Limits.PreservesFiniteLimits F := Limits.comp_preservesFiniteLimits _ _
  have : Limits.PreservesFiniteColimits F := Limits.comp_preservesFiniteColimits _ _
  have hS : (ShortComplex.mk i p w).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · refine ((ShortComplex.mk i p w).exact_map_iff_of_faithful F).1
        ((ShortComplex.moduleCat_exact_iff _).2 fun (a : k × k) ha => ?_)
      exact ⟨(a.1 : k), (hi a.1).trans (Prod.ext rfl (((hp a).symm.trans ha).symm))⟩
    · refine F.mono_of_mono_map ((ModuleCat.mono_iff_injective _).2 fun (a b : k) h => ?_)
      exact congrArg Prod.fst ((hi a).symm.trans (h.trans (hi b)))
    · refine F.epi_of_epi_map ((ModuleCat.epi_iff_surjective _).2 fun (c : k) => ?_)
      exact ⟨((0, c) : k × k), hp _⟩
  refine ⟨i, p, w, hS, fun h => ?_⟩
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (X := T) hS
    (Ext.mk₀ (𝟙 T) : Ext.{1} T T 0) (zero_add 1) (by rw [h]; simp)
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  rw [Ext.mk₀_comp_mk₀] at hy
  let z : k × k := s.hom.hom.hom (1 : k)
  have hz : P.ρ (Multiplicative.ofAdd 1) z = z :=
    (fdRep_hom_comm_apply s (Multiplicative.ofAdd 1) (1 : k)).symm
  have h1 : z.2 = 1 := (hp z).symm.trans
    (LinearMap.congr_fun (congrArg (fun f : T ⟶ T => f.hom.hom.hom)
      ((Ext.mk₀_bijective _ _).1 hy)) (1 : k))
  have h2 := congrArg Prod.fst ((shearPlane_ρ_apply k _ z).symm.trans hz)
  simp [h1] at h2

end TensorCat

end
