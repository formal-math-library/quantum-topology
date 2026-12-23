/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorChain
import Canon.Lemmas.OblomkovRozansky.GeneratorStagesCrossing
import Canon.Lemmas.OblomkovRozansky.LocusPresentations
import Canon.Lemmas.OblomkovRozansky.UnitorMaps

/-!
# The augmentation of the unit

The form on a split factorisation that reads the coefficient of the product of the generators in
`P`, the graphs of the unit in `𝒳_3` as diagonals of the middle copy, and the end of the unitor for
values that an equivariant isomorphism carries to `Y`.

## Main definitions

* `OblomkovRozansky.splitBottom`, `OblomkovRozansky.valueUnitor`.

## Main results

* `OblomkovRozansky.IsSplitBasis.splitBottom_generatorAction_unit`: the form of the unit is
  invariant.
* `OblomkovRozansky.isAcyclicMap_valueUnitor`.
-/

noncomputable section

open MatrixFactorization TensorProduct EquivariantFactorization
open MatrixFactorization.BorelSpace (locusColumn)

namespace OblomkovRozansky

attribute [local instance 1100] LinearOrder.toDecidableEq

section SplitBottom

variable {n ℓ : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
  {F : (configurationSpace n ℓ).Point → ℂ}
  {X : MixedFactorization (configurationSpace n ℓ) F}

/-- The bottom of the two splittings: the coefficient of the product of the generators in `P`. -/
def splitBottom (e : Module.Basis (Finset ι) ℂ X.carrier) (P : Finset ι) : X.carrier →ₗ[ℂ] ℂ :=
  componentAt (complementEquiv {a // a ∈ P}) ∅ ∘ₗ componentAt (splitEquiv e P) ∅

variable {e : Module.Basis (Finset ι) ℂ X.carrier} {P : Finset ι}

theorem splitBottom_apply (w : X.carrier) :
    splitBottom e P w = complementSign (∅ : Finset {a // a ∈ P})ᶜ *
      (Forms.shuffle (widen (∅ : Finset {a // a ∉ P})) (widen (∅ : Finset {a // a ∈ P})ᶜ) *
        e.repr w P) := by
  have hj : joined (∅ : Finset {a // a ∉ P}) (∅ : Finset {a // a ∈ P})ᶜ = P := by
    ext a; simp
  rw [splitBottom, LinearMap.comp_apply, componentAt_complementEquiv, componentAt_splitEquiv, hj]

/-- It is equivariant for an operator diagonal in the basis. -/
theorem splitBottom_of_diagonal {L : Module.End ℂ X.carrier} {c : Finset ι → ℂ}
    (hL : ∀ A, L (e A) = c A • e A) (w : X.carrier) :
    splitBottom e P (L w) = c P * splitBottom e P w := by
  have h : e.coord P ∘ₗ L = c P • e.coord P := e.ext fun A => by
    rcases eq_or_ne A P with rfl | hA
    · simp [hL]
    · simp [hL, Finsupp.single_eq_of_ne hA.symm]
  have h' := LinearMap.congr_fun h w
  simp only [LinearMap.comp_apply, Module.Basis.coord_apply, LinearMap.smul_apply,
    smul_eq_mul] at h'
  rw [splitBottom_apply, splitBottom_apply, h']
  ring

theorem splitBottom_monomialAt (v : ℂ) :
    splitBottom e P (monomialAt (splitEquiv e P) ∅
      (monomialAt (complementEquiv {a // a ∈ P}) ∅ v)) = v := by
  rw [splitBottom, LinearMap.comp_apply, componentAt_monomialAt_self, componentAt_monomialAt_self]

end SplitBottom

variable {n : ℕ}

/-- The product of the generators of all the equations of `X̃` has trivial weight. -/
theorem unitBottom_mul_prod (s : StrongGroup (GL (Fin n) ℂ) n 2) :
    unitBottom s * ∏ a ∈ framedRoots n, unitRowWeight a s = 1 := by
  have h₁ : ∏ a ∈ framedRoots n, unitRowWeight a s =
      ∏ a : Root n 1, s.2.2.2 * s.2.2.1 ^ 2 * s.2.1 0 a.row * (s.2.1 0 a.col)⁻¹ := by
    refine Finset.prod_bij' (fun a _ => (⟨0, a.row, a.col, a.row_lt_col⟩ : Root n 1))
      (fun a _ => (⟨0, a.row, a.col, a.row_lt_col⟩ : Root n 2)) (fun a _ => Finset.mem_univ _)
      (fun a _ => mem_framedRoots.2 rfl) (fun a ha => ?_) (fun a _ => ?_) fun a ha => ?_
    · exact Root.ext (mem_framedRoots.1 ha).symm rfl rfl
    · exact Root.ext (Subsingleton.elim _ _) rfl rfl
    · rw [unitRowWeight, if_pos (mem_framedRoots.1 ha)]
  have hcard : (Finset.univ : Finset (Root n 1)).card = lowerCount n := by
    rw [← card_framedRoots]
    refine Finset.card_bij' (fun a _ => (⟨0, a.row, a.col, a.row_lt_col⟩ : Root n 2))
      (fun a _ => (⟨0, a.row, a.col, a.row_lt_col⟩ : Root n 1))
      (fun a _ => mem_framedRoots.2 rfl) (fun a _ => Finset.mem_univ _) (fun a _ => ?_) fun a ha =>
          ?_
    · exact Root.ext (Subsingleton.elim _ _) rfl rfl
    · exact Root.ext (mem_framedRoots.1 ha).symm rfl rfl
  rw [h₁, unitBottom]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, hcard, Finset.prod_inv_distrib,
    inv_pow, ← pow_mul]
  group

namespace IsSplitBasis

variable {U : MixedFactorization (configurationSpace n 2) (potential n)}
  {eb : Module.Basis (Finset (Root n 2)) ℂ U.carrier}
  (hS : IsSplitBasis unitRow unitRowWeight unitBottom (lowerCount n) (framedRoots n) eb)
include hS

/-- The torus and the parity preserve the monomials of the first splitting. -/
theorem componentAt_splitEquiv_generatorAction (p : ScaledTorus n 2 × ℤˣ)
    (B B' : Finset {a // a ∉ framedRoots n}) (hB : B ≠ B')
    (v : Finset {a // a ∈ framedRoots n} → ℂ) :
    componentAt (splitEquiv eb (framedRoots n)) B'
      (U.generatorAction p (monomialAt (splitEquiv eb (framedRoots n)) B v)) = 0 :=
  funext fun C' => by
    rw [componentAt_splitEquiv_of_diagonal (hS.generatorAction_basis p), if_neg hB]
    rfl

/-- Their bottoms preserve the complementary monomials. -/
theorem componentAt_complementEquiv_generatorAction (p : ScaledTorus n 2 × ℤˣ)
    (B B' : Finset {a // a ∈ framedRoots n}) (hB : B ≠ B') (v : ℂ) :
    componentAt (complementEquiv {a // a ∈ framedRoots n}) B'
      (bottomPart (splitEquiv eb (framedRoots n)) (U.generatorAction p)
        (monomialAt (complementEquiv {a // a ∈ framedRoots n}) B v)) = 0 := by
  rw [componentAt_complementEquiv, monomialAt_complementEquiv]
  show _ * componentAt (splitEquiv eb (framedRoots n)) ∅ (U.generatorAction p
    (monomialAt (splitEquiv eb (framedRoots n)) ∅ _)) B'ᶜ = 0
  rw [componentAt_splitEquiv_of_diagonal (hS.generatorAction_basis p), if_pos rfl,
    Pi.single_eq_of_ne fun h => hB (compl_injective h).symm, mul_zero, mul_zero]

/-- The form of the unit is invariant under the torus and the parity. -/
theorem splitBottom_generatorAction_unit (p : ScaledTorus n 2 × ℤˣ) (w : U.carrier) :
    splitBottom eb (framedRoots n) (U.generatorAction p w) = splitBottom eb (framedRoots n) w := by
  rw [splitBottom_of_diagonal (hS.generatorAction_basis p) w, unitBottom_mul_prod, Units.val_one,
    one_mul]
  rcases Int.units_eq_one_or p.2 with h | h <;> simp [h, even_unit.neg_one_pow]

/-- The form of the unit is even. -/
theorem splitBottom_comp_sign_unit :
    splitBottom eb (framedRoots n) ∘ₗ U.sign = splitBottom eb (framedRoots n) :=
  LinearMap.ext fun w => by
    rw [LinearMap.comp_apply, splitBottom_of_diagonal hS.sign w, even_unit.neg_one_pow, one_mul]

end IsSplitBasis

/-- The graph of the unit in the first two copies is the diagonal of the middle copy. -/
theorem preimageLocus_proj12_triangularGraph (n : ℕ) :
    (proj12 n).preimageLocus (triangularGraph n) = diagonalLocus n 0 :=
  SetLike.ext fun _ => Iff.rfl

/-- The graph of the unit in the last two copies is the diagonal of the middle copy. -/
theorem preimageLocus_proj23_triangularGraph (n : ℕ) :
    (proj23 n).preimageLocus (triangularGraph n) = diagonalLocus n 1 :=
  SetLike.ext fun z => by
    refine Iff.intro (fun h => ⟨?_, h.2.symm⟩) fun h => ⟨?_, h.2.symm⟩
    · have hb : (z.g 1)⁻¹ * z.g 2 ∈ borelSubgroup n := h.1
      simpa using inv_mem hb
    · have hb : (z.g 1)⁻¹ * z.g 2 ∈ borelSubgroup n := by simpa using inv_mem h.1
      exact hb

section Values

variable {o : Fin 2} {Y : MixedFactorization (configurationSpace n 2) (potential n)}
  {V : Type*} [AddCommGroup V] [Module ℂ V] (ν : V ≃ₗ[ℂ] Y.carrier)

/-- The end of the unitor, for values carried to `Y` by `ν`. -/
def valueUnitor (o : Fin 2) (ρV : ScaledTorus n 3 × ℤˣ →* Module.End ℂ V) :
    (proj13 n).locusInvariants (diagonalLocus n o) ρV →ₗ[ℂ]
      (configurationSpace n 2).InvariantForms ⊗[ℂ] Y.carrier :=
  unitRestriction Y o ∘ₗ (configurationSpace n 3).locusPullback (diagonalLocus n o) Y.carrier ∘ₗ
    ((configurationSpace n 3).locusBaseChange (diagonalLocus n o) ν.toLinearMap).restrictScalars ℂ
        ∘ₗ
      ((proj13 n).locusInvariants (diagonalLocus n o) ρV).subtype

variable {ν} {ρV : ScaledTorus n 3 × ℤˣ →* Module.End ℂ V}
  {D : Module.End ℂ ((configurationSpace n 3).LocusForms (diagonalLocus n o) V)}
  (hν : ∀ p v, ν (ρV p v) =
    Y.generatorAction (restrictTorus n (diagonalInner n o).copies p.1, p.2) (ν v))
  (hY : Y.LeftTrivial)
  (hw : IntertwinesUpTo ((configurationSpace n 3).locusAction (diagonalLocus n o) ρV)
    ((configurationSpace n 3).locusAction (diagonalLocus n o) ρV) (degreeCharacter n 3 1) D)
  (hD : ∀ (ω : (configurationSpace n 3).InvariantForms) y,
    D (ω • y) = (configurationSpace n 3).invariantCe ω • y + ScalarForms.parity ω • D y)
  (hcol : ∀ v T z, ν (locusColumn D v T z) =
    pullColumn (Root.mapCopy (n := n) (forgetCopy n 2 (gluedCopy o)).toMorphism.copies)
      (fun z : diagonalLocus n o => (forgetCopy n 2 (gluedCopy o)).toMorphism.toFun z.1)
      (totalColumn Y hY) (ν v) T z)

include hν hY hw hD hcol

/-- It is an acyclic map. -/
theorem isAcyclicMap_valueUnitor :
    IsAcyclicMap (potential n) ((proj13 n).locusInvariantsAction (diagonalLocus n o) ρV)
      Y.freeAction ((proj13 n).fixedEnd hw) (freeTotal hY) (valueUnitor ν o ρV) := by
  let S' := configurationSpace n 3
  let Z := diagonalLocus n o
  let ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ Y.carrier :=
    Y.generatorAction.comp ((restrictTorus n (diagonalInner n o).copies).prodMap
      (MonoidHom.id ℤˣ))
  let f := S'.locusBaseChange Z ν.toLinearMap
  let g := S'.locusBaseChange Z ν.symm.toLinearMap
  have hgf : ∀ y, g (f y) = y := fun y =>
    BorelSpace.ext_locusEval fun T z => by simp [f, g, BorelSpace.locusEval_locusBaseChange]
  have hfg : ∀ y, f (g y) = y := fun y =>
    BorelSpace.ext_locusEval fun T z => by simp [f, g, BorelSpace.locusEval_locusBaseChange]
  have hfa : ∀ s y, f (S'.locusAction Z ρV s y) = S'.locusAction Z ρ s (f y) := fun s y =>
    BorelSpace.locusBaseChange_locusAction (ρ' := ρ) (fun w => hν s w) y
  have hga : ∀ s y, g (S'.locusAction Z ρ s y) = S'.locusAction Z ρV s (g y) := fun s y => by
    conv_lhs => rw [← hfg y, ← hfa, hgf]
  let D' : Module.End ℂ (S'.LocusForms Z Y.carrier) :=
    f.restrictScalars ℂ ∘ₗ D ∘ₗ g.restrictScalars ℂ
  have hD' : ∀ (ω : S'.InvariantForms) y,
      D' (ω • y) = S'.invariantCe ω • y + ScalarForms.parity ω • D' y := fun ω y => by
    show f (D (g (ω • y))) = _
    rw [map_smul, hD, map_add, map_smul, map_smul, hfg]
    rfl
  have hw' : IntertwinesUpTo (S'.locusAction Z ρ) (S'.locusAction Z ρ)
      (degreeCharacter n 3 1) D' := fun s y => by
    show S'.locusAction Z ρ s (f (D (g y))) = _ • f (D (g (S'.locusAction Z ρ s y)))
    rw [← hfa, hw s (g y), LinearMap.map_smul_of_tower, hga]
  have hD₁ : ∀ w, D' (S'.toLocus Z Y.carrier (1 ⊗ₜ w)) = S'.toLocus Z Y.carrier
      ((forgetCopy n 2 (gluedCopy o)).toMorphism.invariantComap.toLinearMap.rTensor Y.carrier
        (freeTotal hY (1 ⊗ₜ w))) := fun w => BorelSpace.ext_locusEval fun T z => by
    show S'.locusEval Z Y.carrier (f (D (g (S'.toLocus Z Y.carrier (1 ⊗ₜ w))))) T z = _
    rw [BorelSpace.locusEval_locusBaseChange, BorelSpace.locusBaseChange_toLocus,
      LinearMap.baseChange_tmul, LinearEquiv.coe_coe, ← BorelSpace.locusColumn_apply, hcol,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, BorelSpace.locusEval_toLocus,
      BorelSpace.Morphism.tensorToForms_rTensor_invariantComap]
    exact pullColumn_restrict _ _ Subtype.val (totalColumn Y hY) w T z
  have hfi : IntertwinesUpTo (S'.locusAction Z ρV) (S'.locusAction Z ρ) 1
      (f.restrictScalars ℂ) := fun s y => by
    rw [MonoidHom.one_apply, Units.val_one, one_smul]
    exact (hfa s y).symm
  let gm := ((proj13 n).isFixedPart_locusInvariants Z ρ).restrictModuleHom
    ((proj13 n).isFixedPart_locusInvariants Z ρV) hfi
  have hf : IsModuleHom (Ω := S'.InvariantForms) (S'.locusAction Z ρV) (S'.locusAction Z ρ)
      D D' (f.restrictScalars ℂ) :=
    ⟨fun ω y => f.map_smul ω y, fun y => by
      show f (D (g (f y))) = f (D y)
      rw [hgf], hfi⟩
  have hgm : ∀ x, (gm x : S'.LocusForms Z Y.carrier) = f x :=
    ((proj13 n).isFixedPart_locusInvariants Z ρ).map_restrictModuleHom
      ((proj13 n).isFixedPart_locusInvariants Z ρV) hfi
  have hbij : Function.Bijective gm := by
    refine ⟨fun x x' hx => Subtype.ext ?_, fun y => ?_⟩
    · have h := congrArg (fun w : (proj13 n).locusInvariants Z ρ => g w.1) hx
      simpa only [hgm, hgf] using h
    · refine ⟨⟨g y.1, fun c => ?_⟩, Subtype.ext ((hgm _).trans (hfg _))⟩
      have hy := y.2 c
      simp only [MonoidHom.one_apply, one_smul, MonoidHom.comp_apply] at hy ⊢
      rw [← hga, hy]
  have h := (isAcyclicMap_diagonalUnitor (ρ := ρ) (fun p w => rfl) hY hw' hD' hD₁).comp
    (IsAcyclicMap.of_bijective (((proj13 n).isFixedPart_locusInvariants Z
        ρ).isModuleHom_restrictModuleHom
      ((proj13 n).isFixedPart_locusInvariants Z ρV) ((proj13 n).coe_fixedEnd hw)
      ((proj13 n).coe_fixedEnd hw') hf) hbij)
  refine (?_ : valueUnitor ν o ρV = diagonalUnitor ρ o ∘ₗ gm) ▸ h
  exact LinearMap.ext fun x => congrArg
    (fun y => unitRestriction Y o (S'.locusPullback Z Y.carrier y)) (hgm x).symm

end Values

end OblomkovRozansky
