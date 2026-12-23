import Canon.Lemmas.ClassicalLanglands.Representation.PeterWeyl
import Canon.Lemmas.Comodule.Cofree

/-!
# The regular comodule as a sum of simple ones

If all finite-dimensional comodules of a coalgebra are semisimple, the cofree comodule on the ground
field is the coproduct of the simple ones, one summand for each member of a basis of the dual space
(Peter and Weyl).

## Main definitions and results

* `SatakeTheory.coefficientHom`: the map to the regular comodule that a functional gives.
* `SatakeTheory.nonempty_isColimit_regular`: the regular comodule is a sum of the simple ones.
-/

universe u

open CategoryTheory Limits
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {A : Type u} [AddCommGroup A] [Module k A] [Coalgebra k A]

/-- A functional on a comodule as a map of the underlying spaces. -/
abbrev functionalHom (V : FDComod.{u, u} k A) (ξ : Module.Dual k V) :
    (Comod.forget k A).obj V.toComod ⟶ ModuleCat.of k k :=
  ModuleCat.ofHom ξ

/-- The map to the regular comodule that a functional on a comodule gives. -/
def coefficientHom (V : FDComod.{u, u} k A) (ξ : Module.Dual k V) :
    V.toComod ⟶ (Comod.cofree k A).obj (ModuleCat.of k k) :=
  (Comod.forgetCofreeAdj k A).homEquiv _ _ (functionalHom V ξ)

theorem toLinearMap_coefficientHom (V : FDComod.{u, u} k A) (ξ : Module.Dual k V) :
    Comod.Hom.toLinearMap (coefficientHom V ξ) = ξ.rTensor A ∘ₗ V.coact := by
  rw [coefficientHom, Adjunction.homEquiv_unit]
  exact congrArg (ξ.rTensor A ∘ₗ ·) (Comod.toLinearMap_coactHom V.toComod)

/-- Linear maps that add up to a bijection out of the sum are a coproduct. -/
theorem nonempty_isColimit_of_bijective {J : Type u} {M : J → Type u} [∀ j, AddCommGroup (M j)]
    [∀ j, Module k (M j)] {N : Type u} [AddCommGroup N] [Module k N] (f : ∀ j, M j →ₗ[k] N)
    [DecidableEq J] (h : Function.Bijective (DFinsupp.lsum ℕ f)) :
    Nonempty (IsColimit (Cofan.mk (ModuleCat.of k N) fun j => ModuleCat.ofHom (f j))) := by
  let e := LinearEquiv.ofBijective _ h
  have he : ∀ j x, e.symm (f j x) = DFinsupp.single j x := fun j x => by
    rw [LinearEquiv.symm_apply_eq]
    simp [e]
  refine ⟨Cofan.IsColimit.mk _ (fun s => ModuleCat.ofHom
    (DFinsupp.lsum ℕ (fun j => (s.inj j).hom) ∘ₗ e.symm.toLinearMap)) (fun s j => ?_)
      fun s m hm => ?_⟩
  · exact ModuleCat.hom_ext (LinearMap.ext fun x => by simp [he])
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := e.surjective x
    simp only [ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    refine LinearMap.congr_fun (f := m.hom ∘ₗ e.toLinearMap)
      (DFinsupp.lhom_ext fun j x => ?_) x
    have := congrArg (fun g => g.hom x) (hm j)
    simpa [e] using this

variable [IsAlgClosed k] {Λ : Type u} (V : Λ → FDComod.{u, u} k A) [∀ l, Simple (V l)]

open FDComod in
/-- **The regular comodule is a sum of the simple ones**, one for each member of a basis of the
dual, if all comodules are semisimple. -/
theorem nonempty_isColimit_regular (hV : ∀ i j, Nonempty (V i ≅ V j) → i = j)
    (hall : ∀ S : FDComod.{u, u} k A, Simple S → ∃ l, Nonempty (S ≅ V l))
    (hss : ∀ N : FDComod.{u, u} k A, IsActSemisimple N)
    (hcoeff : ∀ a : A, ∃ N : FDComod.{u, u} k A, a ∈ coeffSpan N) :
    Nonempty (IsColimit (Cofan.mk ((Comod.cofree k A).obj (ModuleCat.of k k))
      fun b : Σ l, Fin (Module.finrank k (V l)) =>
        coefficientHom (V b.1) ((Module.finBasis k (V b.1)).coord b.2))) := by
  classical
  have hb : Function.Surjective (basisCoeff V) := fun a => by
    have hadd : ∀ x y, x ∈ Set.range (basisCoeff V) → y ∈ Set.range (basisCoeff V) →
        x + y ∈ Set.range (basisCoeff V) := fun _ _ ⟨x, hx⟩ ⟨y, hy⟩ =>
      ⟨x + y, (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)⟩
    obtain ⟨N, ha⟩ := hcoeff a
    refine Submodule.iSup_induction _ (motive := fun a => a ∈ Set.range (basisCoeff V))
      (coeffSpan_le_iSup V hall N (hss N) ha) (fun l a ha => ?_) ⟨0, map_zero _⟩ hadd
    refine Submodule.iSup_induction _ (motive := fun a => a ∈ Set.range (basisCoeff V)) ha ?_
      ⟨0, map_zero _⟩ hadd
    rintro ξ _ ⟨v, rfl⟩
    let b := Module.finBasis k (V l)
    refine ⟨∑ i, DFinsupp.single (⟨l, i⟩ : Σ l, Fin (Module.finrank k (V l))) (ξ (b i) • v), ?_⟩
    have hξ : coeffMap (V l) ξ v = ∑ i, ξ (b i) • coeffMap (V l) (b.coord i) v := by
      conv_lhs => rw [← coeffTensor_tmul, ← b.sum_dual_apply_smul_coord ξ, TensorProduct.sum_tmul,
        map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← TensorProduct.smul_tmul', map_smul, coeffTensor_tmul]
    rw [map_sum, hξ]
    exact Finset.sum_congr rfl fun i _ => by
      rw [basisCoeff, DFinsupp.lsum_single, coeffLinearMap_apply, map_smul]
  have := reflectsColimit_of_reflectsIsomorphisms
    (Discrete.functor fun b : Σ l, Fin (Module.finrank k (V l)) => (V b.1).toComod)
      (Comod.forget k A)
  let f (b : Σ l, Fin (Module.finrank k (V l))) : (V b.1).carrier →ₗ[k] k ⊗[k] A :=
    ((Module.finBasis k (V b.1)).coord b.2).rTensor A ∘ₗ (V b.1).coact
  have hf : Function.Bijective (DFinsupp.lsum ℕ f) := by
    refine (congrArg Function.Bijective (funext fun x => ?_)).mp
      ((TensorProduct.lid k A).symm.bijective.comp ⟨injective_basisCoeff V hV, hb⟩)
    induction x using DFinsupp.induction with
    | h0 => exact (congrArg (TensorProduct.lid k A).symm (map_zero _)).trans (by simp)
    | ha b v x _ _ h =>
      rw [Function.comp_apply] at h
      rw [Function.comp_apply, map_add, map_add, map_add, h, basisCoeff, DFinsupp.lsum_single,
        coeffLinearMap_apply, coeffMap_apply, LinearEquiv.symm_apply_apply, DFinsupp.lsum_single]
      rfl
  obtain ⟨h⟩ := nonempty_isColimit_of_bijective f hf
  refine ⟨isColimitOfReflects (Comod.forget k A) ((isColimitMapCoconeCofanMkEquiv _ _ _).symm ?_)⟩
  have e : (fun b : Σ l, Fin (Module.finrank k (V l)) => (Comod.forget k A).map
      (coefficientHom (V b.1) ((Module.finBasis k (V b.1)).coord b.2))) =
      fun b => ModuleCat.ofHom (f b) :=
    funext fun b => congrArg ModuleCat.ofHom (toLinearMap_coefficientHom _ _)
  exact e ▸ h

end SatakeTheory
