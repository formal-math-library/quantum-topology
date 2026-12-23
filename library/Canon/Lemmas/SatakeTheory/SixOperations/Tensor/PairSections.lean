/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.ExternalTensor
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.DiagonalPairs
import Canon.Lemmas.SatakeTheory.SixOperations.Tensor.Pairing
import Canon.Lemmas.SatakeTheory.SixOperations.Tensor.Sheafification

/-!
# Sections of a tensor product over the base
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite TensorProduct HomologicalComplex
open ClassicalLanglands.DerivedTensor (moduleGerm)

namespace SatakeTheory.SixOperations

section Complexes

variable {k : Type u} [CommRing k] {C C' E E' : CochainComplex (ModuleCat.{u} k) ℤ}

/-- The tensor product of the terms of degree zero. -/
def tensorZero (C C' : CochainComplex (ModuleCat.{u} k) ℤ) :
    C.X 0 ⊗[k] C'.X 0 →ₗ[k] (tensorObj C C').X 0 :=
  (ιTensorObj C C' 0 0 0 (add_zero 0)).hom

theorem tensorHom_tensorZero (φ : C ⟶ E) (ψ : C' ⟶ E') (z : C.X 0 ⊗[k] C'.X 0) :
    (tensorHom φ ψ).f 0 (tensorZero C C' z) =
      tensorZero E E' (TensorProduct.map (φ.f 0).hom (ψ.f 0).hom z) := by
  have e := ι_mapBifunctorMap φ ψ (MonoidalCategory.curriedTensor (ModuleCat.{u} k))
    (ComplexShape.up ℤ) 0 0 0 (add_zero 0)
  refine (ConcreteCategory.congr_hom e z).trans (congrArg (tensorZero E E') ?_)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => rfl

/-- If the first complex lives in degree zero, there is nothing else in degree zero. -/
theorem bijective_tensorZero (hC : ∀ p : ℤ, p ≠ 0 → IsZero (C.X p)) :
    Function.Bijective (tensorZero C C') := by
  have hmono : Mono (ιTensorObj C C' 0 0 0 (add_zero 0)) :=
    (isSplitMono_sigma_ι (GradedObject.mapObjFun _ _ _) ⟨(0, 0), _⟩).mono
  refine ⟨(ModuleCat.mono_iff_injective _).1 hmono, LinearMap.range_eq_top.1 ?_⟩
  have h : ModuleCat.ofHom (tensorZero C C').range.mkQ = 0 := mapBifunctor.hom_ext fun p q hpq => by
    by_cases hp : p = 0
    · subst hp
      obtain rfl : q = 0 := (zero_add q).symm.trans hpq
      exact ModuleCat.hom_ext (LinearMap.ext fun z => (Submodule.Quotient.mk_eq_zero _).2 ⟨z, rfl⟩)
    · have := ModuleCat.subsingleton_of_isZero (hC p hp)
      exact ModuleCat.hom_ext (TensorProduct.ext' fun a b => by
        rw [Subsingleton.elim a 0, TensorProduct.zero_tmul, map_zero, map_zero])
  rw [← (tensorZero C C').range.ker_mkQ]
  exact LinearMap.ker_eq_top.2 (congrArg ModuleCat.Hom.hom h)

end Complexes

section LinearAlgebra

variable {S : Type*} [CommMonoid S] {k M M' N N' : Type u} [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup M'] [Module k M'] [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N']
  {a : S →* Module.End k M} {a' : S →* Module.End k M'} {b : S →* Module.End k N}
  {b' : S →* Module.End k N'} {r : M →ₗ[k] M'} {q : N →ₗ[k] N'}

/-- Scalars act on both factors of a tensor product. -/
theorem tensorMap_mul (s s' : S) (t : M ⊗[k] N) :
    TensorProduct.map (a (s * s')) (b (s * s')) t =
      TensorProduct.map (a s) (b s) (TensorProduct.map (a s') (b s') t) := by
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, map_mul, map_mul]
  rfl

/-- The tensor product of two maps is surjective up to scalars acting on both factors, if both maps
are. -/
theorem exists_tensorMap_eq (har : ∀ s, r ∘ₗ a s = a' s ∘ₗ r) (hbq : ∀ s, q ∘ₗ b s = b' s ∘ₗ q)
    (hr : ∀ y, ∃ s m, r m = a' s y) (hq : ∀ y, ∃ s n, q n = b' s y) (t : M' ⊗[k] N') :
    ∃ s z, TensorProduct.map r q z = TensorProduct.map (a' s) (b' s) t := by
  have h : ∀ s z, TensorProduct.map r q (TensorProduct.map (a s) (b s) z) =
      TensorProduct.map (a' s) (b' s) (TensorProduct.map r q z) := fun s z => by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, har, hbq, TensorProduct.map_comp,
      LinearMap.comp_apply]
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨1, 0, by simp only [map_zero]⟩
  | add t t' ht ht' =>
    obtain ⟨s, z, hz⟩ := ht
    obtain ⟨s', z', hz'⟩ := ht'
    refine ⟨s * s', TensorProduct.map (a s') (b s') z + TensorProduct.map (a s) (b s) z', ?_⟩
    rw [map_add, h, h, hz, hz', map_add, tensorMap_mul s s' t', mul_comm s s', tensorMap_mul]
  | tmul y w =>
    obtain ⟨s, m, hm⟩ := hr y
    obtain ⟨s', n, hn⟩ := hq w
    refine ⟨s * s', a s' m ⊗ₜ b s n, ?_⟩
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply q, har, hbq, LinearMap.comp_apply, LinearMap.comp_apply, hm, hn,
      mul_comm s s', map_mul, mul_comm s' s, map_mul]
    rfl

/-- The kernel of the tensor product of two maps is killed by scalars acting on both factors, if the
kernels of the maps are. -/
theorem exists_tensorMap_eq_zero (hr : ∀ m, r m = 0 → ∃ s, a s m = 0)
    (hq : ∀ n, q n = 0 → ∃ s, b s n = 0) {z : M ⊗[k] N} (hz : TensorProduct.map r q z = 0) :
    ∃ s, TensorProduct.map (a s) (b s) z = 0 := by
  refine ClassicalLanglands.map_eq_zero_induction r q
    (P := fun z => ∃ s, TensorProduct.map (a s) (b s) z = 0) ⟨1, map_zero _⟩ ?_
    (fun m n hm => ?_) (fun m n hn => ?_) hz
  · rintro z w ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s * t, ?_⟩
    rw [map_add, tensorMap_mul s t w, ht, mul_comm, tensorMap_mul t s z, hs, map_zero, map_zero,
      add_zero]
  · exact (hr m hm).imp fun s hs => by rw [TensorProduct.map_tmul, hs, TensorProduct.zero_tmul]
  · exact (hq n hn).imp fun s hs => by rw [TensorProduct.map_tmul, hs, TensorProduct.tmul_zero]

end LinearAlgebra

section Presheaves

variable {X : TopCat.{u}} {R₀ : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) α]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) α] {U : Opens X} {x : X}
  {Z : Type u} [Ring Z] (ρ : Z →+* R₀.obj (op U)) (P : PresheafOfModules.{u} R₀)
  {L : ModuleCat.{u} Z} (ι : L →+ P.obj (op U)) (hι : ∀ z v, ι (z • v) = ρ z • ι v)

/-- A semilinear map to sections of a presheaf, as a map to those of the associated sheaf. -/
def sectionsMap : L ⟶ (sectionsOver ((α.app (op U)).hom.comp ρ)).obj
    ((PresheafOfModules.sheafification α).obj P).val :=
  ModuleCat.ofHom (X := L) (Y := (sectionsOver ((α.app (op U)).hom.comp ρ)).obj
    ((PresheafOfModules.sheafification α).obj P).val)
    { toFun := fun v => toSheafified α P U (ι v)
      map_add' := fun v w => (congrArg _ (map_add ι v w)).trans (map_add _ _ _)
      map_smul' := fun z v => (congrArg _ (hι z v)).trans (toSheafified_smul α P (ρ z) (ι v)) }

/-- If sections near a point come from the module up to scalars, so do the germs of the associated
sheaf. -/
theorem bijectiveUpTo_sectionsMap (hx : x ∈ U) (G : Submonoid Z)
    (h : ∀ V ≤ U, x ∈ V → ∃ (W : Opens X) (hW : W ≤ U), W ≤ V ∧ x ∈ W ∧
      (∀ p : P.obj (op W), ∃ s ∈ G, ∃ v,
        P.map (homOfLE hW).op (ι v) = R₀.map (homOfLE hW).op (ρ s) • p) ∧
      ∀ v, P.map (homOfLE hW).op (ι v) = 0 → ∃ s ∈ G, s • v = 0) :
    CochainComplex.BijectiveUpTo G (sectionsMap α ρ P ι hι ≫ (germOver _ hx).app _) := by
  refine ⟨fun y => ?_, fun v hv => ?_⟩
  · obtain ⟨V, hV, hxV, p, rfl⟩ := exists_moduleGerm_toSheafified α P hx y
    obtain ⟨W, hW, hWV, hxW, hs, -⟩ := h V hV hxV
    obtain ⟨q, hq⟩ : ∃ q : P.obj (op W), q = P.map (homOfLE hWV).op p := ⟨_, rfl⟩
    obtain ⟨s, hsG, v, hv⟩ := hs q
    have e : ∀ {A B : Opens X} (h : B ≤ A) (hxB : x ∈ B) (p : P.obj (op A)),
        moduleGerm _ A x (h hxB) (toSheafified α P A p) =
          moduleGerm _ B x hxB (toSheafified α P B (P.map (homOfLE h).op p)) := fun h hxB p => by
      rw [toSheafified_map, ClassicalLanglands.DerivedTensor.moduleGerm_res]
    refine ⟨s, hsG, v, ?_⟩
    calc moduleGerm _ U x hx (toSheafified α P U (ι v))
      _ = sheafGerm α hxW (R₀.map (homOfLE hW).op (ρ s)) •
            moduleGerm _ W x hxW (toSheafified α P W q) := by
          rw [e hW hxW, hv]
          exact (congrArg _ (toSheafified_smul α P _ q)).trans
            (ClassicalLanglands.DerivedTensor.moduleGerm_smul hxW _ _)
      _ = sheafGerm α hx (ρ s) • moduleGerm _ V x hxV (toSheafified α P V p) := by
          rw [sheafGerm_map, e hWV hxW, hq]
  · obtain ⟨V, hV, hxV, h0⟩ := exists_map_eq_zero_of_moduleGerm α P hx hv
    obtain ⟨W, hW, hWV, -, -, hs⟩ := h V hV hxV
    exact hs v ((P.map_comp_apply (homOfLE hV).op (homOfLE hWV).op (ι v)).trans
      ((congrArg _ h0).trans (map_zero _)))

end Presheaves

end SatakeTheory.SixOperations
