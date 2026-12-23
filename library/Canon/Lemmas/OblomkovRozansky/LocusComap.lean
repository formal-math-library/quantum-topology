/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.InvariantComap

/-!
# Pull back of forms on invariant subsets

A map of spaces that carries an invariant subset `Z'` into one `Z` pulls forms on `Z` back to forms
on `Z'`, semilinearly along the pull back of forms and compatibly with the operators and the
torus. It is injective when `Z'` maps onto `Z`, and surjective when all copies are kept and the
invariant functions on `Z'` extend.

## Main definitions

* `MatrixFactorization.BorelSpace.Morphism.preimageLocus`,
  `MatrixFactorization.BorelSpace.Morphism.locusComap`.

## Main results

* `MatrixFactorization.BorelSpace.Morphism.locusComap_operator`,
  `MatrixFactorization.BorelSpace.Morphism.locusAction_locusComap`.
* `MatrixFactorization.BorelSpace.Morphism.locusComap_injective`,
  `MatrixFactorization.BorelSpace.Morphism.locusComap_surjective`.
-/

noncomputable section

open OblomkovRozansky TensorProduct

namespace MatrixFactorization.BorelSpace

/-- The intersection of closed subsets is closed. -/
instance {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
    {Z Z' : SubMulAction (EquivGroup G n ℓ) S.Point} [hZ : Fact (S.IsClosedLocus Z)]
    [hZ' : Fact (S.IsClosedLocus Z')] : Fact (S.IsClosedLocus (Z ⊓ Z')) :=
  ⟨fun z h => ⟨hZ.out z fun a ha h0 => h a ha fun y hy => h0 y hy.1,
    hZ'.out z fun a ha h0 => h a ha fun y hy => h0 y hy.2⟩⟩

namespace Morphism

variable {n ℓ ℓ' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S : BorelSpace G R₀ n ℓ} {S' : BorelSpace G R₀ n ℓ'} (φ : Morphism S' S)
  {Z : SubMulAction (EquivGroup G n ℓ) S.Point} {Z' : SubMulAction (EquivGroup G n ℓ') S'.Point}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Pulling back is semilinear along the pull back of forms. -/
theorem rTensor_invariantComap_smul (ω : S.InvariantForms) (x : S.InvariantForms ⊗[ℂ] V) :
    φ.invariantComap.toLinearMap.rTensor V (ω • x) =
      φ.invariantComap ω • φ.invariantComap.toLinearMap.rTensor V x := by
  induction x with
  | zero => simp
  | tmul α v => simp [smul_tmul', smul_eq_mul]
  | add a b ha hb => simp [ha, hb]

variable (hZ : ∀ z ∈ Z', φ.toFun z ∈ Z)

/-- The points mapped into `Z`. -/
def preimageLocus (Z : SubMulAction (EquivGroup G n ℓ) S.Point) :
    SubMulAction (EquivGroup G n ℓ') S'.Point where
  carrier := {z | φ.toFun z ∈ Z}
  smul_mem' s z hz := show φ.toFun (s • z) ∈ Z by
    rw [φ.map_smul]
    exact Z.smul_mem _ hz

@[simp]
theorem mem_preimageLocus {z : S'.Point} : z ∈ φ.preimageLocus Z ↔ φ.toFun z ∈ Z :=
  Iff.rfl

instance [hZ : Fact (S.IsClosedLocus Z)] : Fact (S'.IsClosedLocus (φ.preimageLocus Z)) :=
  ⟨fun _ h => hZ.out _ fun a ha h0 => h _ (φ.regular a ha) fun _ hy => h0 _ hy⟩

include hZ in
/-- Forms vanishing on `Z` pull back to forms vanishing on `Z'`. -/
theorem rTensor_invariantComap_mem_vanishingForms {x : S.InvariantForms ⊗[ℂ] V}
    (hx : x ∈ S.vanishingForms Z V) :
    φ.invariantComap.toLinearMap.rTensor V x ∈ S'.vanishingForms Z' V := fun T z hz => by
  rw [tensorToForms_rTensor_invariantComap]
  by_cases hT : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy φ.copies)
  · obtain ⟨U, rfl⟩ := hT
    simp [comap, Forms.comap_apply_map, hx U _ (hZ z hz)]
  · push Not at hT
    simp [comap, Forms.comap_apply_of_forall_ne _ _ hT]

variable (V) in
/-- The pull back of forms on `Z` to forms on `Z'`. -/
def locusComap : S.LocusForms Z V →ₗ[ℂ] S'.LocusForms Z' V :=
  ((S.vanishingForms Z V).restrictScalars ℂ).liftQ
    ((S'.toLocus Z' V).restrictScalars ℂ ∘ₗ φ.invariantComap.toLinearMap.rTensor V)
    (fun _ hx => toLocus_eq_zero_iff.2 (φ.rTensor_invariantComap_mem_vanishingForms hZ hx)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℂ (S.vanishingForms Z V)).symm.toLinearMap

theorem locusComap_toLocus (x : S.InvariantForms ⊗[ℂ] V) :
    φ.locusComap V hZ (S.toLocus Z V x) =
      S'.toLocus Z' V (φ.invariantComap.toLinearMap.rTensor V x) :=
  rfl

/-- The pull back is semilinear along the pull back of forms. -/
theorem locusComap_smul (ω : S.InvariantForms) (y : S.LocusForms Z V) :
    φ.locusComap V hZ (ω • y) = φ.invariantComap ω • φ.locusComap V hZ y := by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  rw [← _root_.map_smul, locusComap_toLocus, locusComap_toLocus, rTensor_invariantComap_smul,
    _root_.map_smul]

/-- The pull back commutes with semilinear operators that agree on the constant forms. -/
theorem locusComap_operator {D : Module.End ℂ (S.LocusForms Z V)}
    {D' : Module.End ℂ (S'.LocusForms Z' V)}
    (hD : ∀ (ω : S.InvariantForms) y,
      D (ω • y) = S.invariantCe ω • y + ScalarForms.parity ω • D y)
    (hD' : ∀ (ω : S'.InvariantForms) y,
      D' (ω • y) = S'.invariantCe ω • y + ScalarForms.parity ω • D' y)
    (h : ∀ v, φ.locusComap V hZ (D (S.toLocus Z V ((1 : S.InvariantForms) ⊗ₜ v))) =
      D' (S'.toLocus Z' V ((1 : S'.InvariantForms) ⊗ₜ v)))
    (y : S.LocusForms Z V) : φ.locusComap V hZ (D y) = D' (φ.locusComap V hZ y) := by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  induction x with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul ω v =>
    have e : ω ⊗ₜ[ℂ] v = ω • ((1 : S.InvariantForms) ⊗ₜ[ℂ] v) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    have e₁ : φ.locusComap V hZ (S.toLocus Z V ((1 : S.InvariantForms) ⊗ₜ[ℂ] v)) =
        S'.toLocus Z' V ((1 : S'.InvariantForms) ⊗ₜ[ℂ] v) := by
      rw [locusComap_toLocus]
      simp
    rw [e, _root_.map_smul, hD, map_add, locusComap_smul, locusComap_smul, locusComap_smul, hD',
      h, e₁, φ.invariantComap_invariantCe, φ.invariantComap_parity]

/-- The pull back intertwines the torus and the parity. -/
theorem locusAction_locusComap {ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ V}
    {ρ' : ScaledTorus n ℓ' × ℤˣ →* Module.End ℂ V}
    (hρ : ∀ p v, ρ' p v = ρ (restrictTorus n φ.copies p.1, p.2) v)
    (p : ScaledTorus n ℓ' × ℤˣ) (y : S.LocusForms Z V) :
    S'.locusAction Z' ρ' p (φ.locusComap V hZ y) =
      φ.locusComap V hZ (S.locusAction Z ρ (restrictTorus n φ.copies p.1, p.2) y) := by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  rw [locusComap_toLocus, locusAction_toLocus, locusAction_toLocus, locusComap_toLocus]
  refine congrArg _ ?_
  induction x with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul ω v => simp [tensorAction_tmul, invariantAction_invariantComap, hρ]

/-- The pull back is injective when `Z'` maps onto `Z`. -/
theorem locusComap_injective (honto : ∀ w ∈ Z, ∃ z ∈ Z', φ.toFun z = w) :
    Function.Injective (φ.locusComap V hZ) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  refine toLocus_eq_zero_iff.2 fun U w hw => ?_
  obtain ⟨z, hz, rfl⟩ := honto w hw
  have h := toLocus_eq_zero_iff.1 hy (U.map (Root.mapCopy φ.copies)) z hz
  rw [tensorToForms_rTensor_invariantComap] at h
  simpa [comap, Forms.comap_apply_map] using h

/-- The pull back is surjective when it keeps all copies and the invariant functions on `Z'`
extend. -/
theorem locusComap_surjective (hc : Function.Surjective φ.copies)
    (hext : ∀ a ∈ S'.leftInvariants, ∃ b ∈ S.leftInvariants, ∀ z ∈ Z', b (φ.toFun z) = a z) :
    Function.Surjective (φ.locusComap V hZ) := by
  intro y
  obtain ⟨x, rfl⟩ := (S'.vanishingForms Z' V).mkQ_surjective y
  induction x with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u + v, by rw [map_add, map_add, hu, hv]⟩
  | tmul ω v =>
    choose b hb hbω using fun U : Finset (Root n ℓ) =>
      hext _ (regularMaps_complex.1 (ω.coeff_mem (U.map (Root.mapCopy φ.copies))))
    refine ⟨S.toLocus Z V (ScalarForms.mk b (fun U => regularMaps_complex.2 (hb U)) ⊗ₜ v), ?_⟩
    rw [locusComap_toLocus, LinearMap.rTensor_tmul, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq, ← sub_tmul]
    refine tmul_mem_vanishingForms (fun T z hz => ?_) v
    have hs : Function.Surjective (Root.mapCopy (n := n) φ.copies) := fun r => by
      obtain ⟨k, hk⟩ := hc r.copy
      exact ⟨⟨k, r.row, r.col, r.row_lt_col⟩, Root.ext hk rfl rfl⟩
    obtain ⟨U, rfl⟩ : ∃ U : Finset (Root n ℓ), U.map (Root.mapCopy φ.copies) = T := by
      classical
      refine ⟨Finset.univ.filter fun a => Root.mapCopy φ.copies a ∈ T, Finset.ext fun r => ?_⟩
      obtain ⟨a, rfl⟩ := hs r
      simp
    simp [map_sub, comap, Forms.comap_apply_map]
    exact sub_eq_zero.2 (hbω U z hz)

end Morphism

end MatrixFactorization.BorelSpace
