/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Connected.Genus
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Galois
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Coordinates

/-!
# Degrees of subbundles and the field of functions

The fields of functions of a curve that is glued from two charts are isomorphic.  So it does not
depend on the field of functions whether a bundle has a subbundle of positive degree.

## Main results

* `StatementNotions.exists_algEquiv`: fields of functions are isomorphic.
* `StatementNotions.chi_restrict_le_of_isFunctionField`: the degrees of subbundles.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped Matrix

namespace StatementNotions

/-- Two fields of fractions of a domain are isomorphic. -/
private theorem exists_algEquiv_of_div {k A F F' : Type*} [Field k] [CommRing A]
    [Algebra k A] [Field F] [Algebra k F] [Field F'] [Algebra k F'] {f : A →ₐ[k] F}
    {f' : A →ₐ[k] F'} (hf : Function.Injective f) (hf' : Function.Injective f')
    (h : ∀ z, ∃ a b, z = f a / f b) (h' : ∀ z, ∃ a b, z = f' a / f' b) :
    ∃ σ : F ≃ₐ[k] F', ∀ a, σ (f a) = f' a := by
  have := hf.isDomain f.toRingHom
  let _ : Algebra A F := f.toRingHom.toAlgebra
  let _ : Algebra A F' := f'.toRingHom.toAlgebra
  have : IsScalarTower k A F := .of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have : IsScalarTower k A F' := .of_algebraMap_eq fun r ↦ (f'.commutes r).symm
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).2 hf
  have : FaithfulSMul A F' := (faithfulSMul_iff_algebraMap_injective A F').2 hf'
  have : IsFractionRing A F := .of_field A F h
  have : IsFractionRing A F' := .of_field A F' h'
  exact ⟨(IsLocalization.algEquiv (nonZeroDivisors A) F F').restrictScalars k,
    (IsLocalization.algEquiv (nonZeroDivisors A) F F').commutes⟩

variable {k F F' : Type u} [Field k] [Field F] [Algebra k F] [Field F'] [Algebra k F']
  {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F} {ψ' : k ⊗[k] C.A →ₐ[k] F'}

/-- **Fields of functions are isomorphic.** -/
theorem exists_algEquiv (hψ : TwoChartCurve.IsFunctionField ψ)
    (hψ' : TwoChartCurve.IsFunctionField ψ') : ∃ σ : F ≃ₐ[k] F', ∀ a, σ (ψ a) = ψ' a :=
  exists_algEquiv_of_div hψ.injective hψ'.injective hψ.exists_eq_div hψ'.exists_eq_div

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] {T : TwoChartTorsor H C k}
  {n : ℕ} {c : Fin n → Fin n → H} {g : Points k H (k ⊗[k] C.A)}

/-- **The degrees of subbundles** do not depend on the field of functions. -/
theorem chi_restrict_le_of_isFunctionField (hψ : TwoChartCurve.IsFunctionField ψ)
    (hψ' : TwoChartCurve.IsFunctionField ψ') (hc : FDComod.IsComatrix (k := k) c)
    (hT : T.IsGluedBy g) (h : ∀ W : Submodule F (T.Fibre ψ c),
      chi (restrict (T.lattice ψ c) W) ≤ finrank F W * (1 - genus k F : ℤ))
    (W : Submodule F' (T.Fibre ψ' c)) :
    chi (restrict (T.lattice ψ' c) W) ≤ finrank F' W * (1 - genus k F' : ℤ) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have := hψ.isCurveField
  have := hψ'.isCurveField
  have := T.finiteDimensional_fibre ψ hc
  have hg : genus k F = genus k F' :=
    (hψ.genus_eq (FractionRing C.A)).trans (hψ'.genus_eq (FractionRing C.A)).symm
  obtain ⟨σ, hσ⟩ := exists_algEquiv hψ hψ'
  obtain ⟨e, he⟩ := exists_fibre_equiv hψ hc hT
  obtain ⟨e', he'⟩ := exists_fibre_equiv hψ' hc hT
  -- the fields of functions have the same places, and the bundle has the same lattices
  let τ : Place k F ≃ Place k F' :=
    { toFun := Place.comap σ.symm
      invFun := Place.comap σ
      left_inv x := Place.ext_ring (SetLike.ext fun f ↦ by simp [Place.mem_comap_ring_iff])
      right_inv x := Place.ext_ring (SetLike.ext fun f ↦ by simp [Place.mem_comap_ring_iff]) }
  have hτ (x : Place k F) (f : F) : σ f ∈ (τ x).ring ↔ f ∈ x.ring := by
    simp [τ, Place.mem_comap_ring_iff]
  let S : T.Fibre ψ c ≃ₗ[k] T.Fibre ψ' c := e.restrictScalars k ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ ↦ σ.toLinearEquiv) ≪≫ₗ (e'.restrictScalars k).symm
  have hS (v : T.Fibre ψ c) : e' (S v) = σ ∘ e v := e'.apply_symm_apply _
  have hL (x v) : S v ∈ T.lattice ψ' c (τ x) ↔ v ∈ T.lattice ψ c x := by
    have h1 (j) : (σ ∘ e v ᵥ* (CellDatum.pointMatrix c g).map ψ') j =
        σ ((e v ᵥ* (CellDatum.pointMatrix c g).map ψ) j) := by
      refine Eq.trans ?_ (σ.toRingEquiv.toRingHom.map_vecMul _ _ j).symm
      exact congrFun (congrArg (σ ∘ e v ᵥ* ·) (Matrix.ext fun a b ↦ (hσ _).symm)) j
    simp only [he', he, hS, h1, ← hσ, hτ, Function.comp_apply]
  -- the subbundles
  have hsmul (a : F) (v : T.Fibre ψ c) : S (a • v) = σ a • S v := e'.injective <| by
    rw [hS, map_smul, map_smul, hS]
    exact funext fun j ↦ map_mul σ a _
  let S' : T.Fibre ψ c →ₛₗ[σ.toRingEquiv.toRingHom] T.Fibre ψ' c :=
    { toFun := S
      map_add' := map_add S
      map_smul' := hsmul }
  let E : W.comap S' ≃ₗ[k] W := S.ofSubmodule' (W.restrictScalars k)
  have hfin : finrank F (W.comap S') = finrank F' W := by
    rw [finrank, finrank, rank_eq_of_equiv_equiv σ E.toAddEquiv σ.bijective fun a v ↦
      Subtype.ext (hsmul a v)]
  have h1 := h (W.comap S')
  have h2 (x : Place k F) (v : W.comap S') :
      E v ∈ restrict (T.lattice ψ' c) W (τ x) ↔ v ∈ restrict (T.lattice ψ c) (W.comap S') x :=
    hL x v
  rwa [← chi_congr (L' := fun x ↦ restrict (T.lattice ψ' c) W (τ x))
    ((T.isLatticeFamily_lattice hψ hc).restrict _).isFiniteFamily E h2, chi_comp_equiv, hfin,
    hg] at h1

end StatementNotions
