/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ChainTools
import Canon.Lemmas.OblomkovRozansky.GeneratorRegularity
import Canon.Lemmas.OblomkovRozansky.GeneratorStages
import Canon.Lemmas.OblomkovRozansky.PulledColumns
import Canon.Lemmas.OblomkovRozansky.StageSteps

/-!
# A stabilisation times a generator

The convolution of a Koszul stabilisation with a generator reaches, by the two stages of the
generator pulled back along `π₂₃` and the one of the stabilisation pulled back along `π₁₂`, the
forms on the common zeros of all their equations fixed by the torus of the middle copy. The
operator there is `d` and the torus acts by the product of the characters of the bottoms.

## Main results

* `OblomkovRozansky.IsSplitBasis.generatorAction_basis`.
* `OblomkovRozansky.exists_isResolvedBy_product`.
-/

noncomputable section

open MatrixFactorization TensorProduct EquivariantFactorization
open MatrixFactorization.BorelSpace (locusColumn)

namespace OblomkovRozansky

attribute [local instance 1100] LinearOrder.toDecidableEq

section Action

variable {n ℓ : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
  {F : (configurationSpace n ℓ).Point → ℂ}
  {X : MixedFactorization (configurationSpace n ℓ) F}
  {row : ι → (configurationSpace n ℓ).Point → ℂ}
  {χ : ι → StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ} {χ₀ : StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ}
  {p₀ : ℕ} {P : Finset ι} {e : Module.Basis (Finset ι) ℂ X.carrier}

omit [Fintype ι] in
/-- The torus and the parity are diagonal in a split basis. -/
theorem IsSplitBasis.generatorAction_basis (hS : IsSplitBasis row χ χ₀ p₀ P e)
    (p : ScaledTorus n ℓ × ℤˣ) (A : Finset ι) :
    X.generatorAction p (e A) =
      (((χ₀ ((1 : GL (Fin n) ℂ), p.1) * ∏ a ∈ A, χ a (1, p.1) : ℂˣ) : ℂ) *
        ((p.2 : ℤ) : ℂ) ^ (p₀ + A.card)) • e A := by
  obtain ⟨s, u⟩ := p
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [generatorAction, signedAction_one_right, Units.val_one, Int.cast_one, one_pow,
      mul_one]
    exact hS.rep (1, s) A
  · simp only [generatorAction, signedAction_neg_one, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one]
    rw [Module.End.mul_apply, hS.sign, map_smul, mul_comm, mul_smul]
    exact congrArg _ (hS.rep (1, s) A)

end Action

variable {n : ℕ} {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
  {ι ι' : Type} [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι']
  {row : ι → (configurationSpace n 2).Point → ℂ}
  {χ : ι → StrongGroup (GL (Fin n) ℂ) n 2 → ℂˣ} {χ₀ : StrongGroup (GL (Fin n) ℂ) n 2 → ℂˣ}
  {p₀ : ℕ} {P : Finset ι} {e : Module.Basis (Finset ι) ℂ Y.carrier}

/-- The torus and the parity on the kernel, through the two projections. -/
theorem generatorAction_kernel (x : ScaledTorus n 3 × ℤˣ) :
    (convolutionKernel X Y).generatorAction x =
      TensorProduct.map (X.generatorAction (restrictTorus n (proj12 n).copies x.1, x.2))
        (Y.generatorAction (restrictTorus n (proj23 n).copies x.1, x.2)) :=
  (generatorAction_convolutionKernel x).trans (congrArg₂ TensorProduct.map
    (generatorAction_pullbackObj (proj12 n) X x) (generatorAction_pullbackObj (proj23 n) Y x))

/-- The columns of the kernel on an invariant subset. -/
theorem locusColumn_locusTotal_kernel (hX : X.LeftTrivial) (hY : Y.LeftTrivial)
    (hF : (fun z => potential n ((proj13 n).toMorphism.toFun z)) ∈
      (configurationSpace n 3).leftInvariants)
    (Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point) :
    locusColumn (locusTotal (leftTrivial_convolutionKernel hX hY) hF Z) =
      tensorColumn (W := X.carrier) (U := Y.carrier) X.sign
        (pullColumn (Root.mapCopy (n := n) (proj12 n).copies)
          (fun z : Z => (proj12 n).toFun z.1) (totalColumn X hX))
        (pullColumn (Root.mapCopy (n := n) (proj23 n).copies)
          (fun z : Z => (proj23 n).toFun z.1) (totalColumn Y hY)) := by
  refine TensorProduct.ext' fun w v => funext fun T => funext fun z => ?_
  refine (locusColumn_locusTotal (leftTrivial_convolutionKernel hX hY) hF Z (w ⊗ₜ v) T z).trans
    ((congrFun (congrFun (LinearMap.congr_fun (totalColumn_convolutionKernel hX hY) (w ⊗ₜ v)) T)
      z.1).trans ?_)
  refine (tensorColumn_tmul X.sign _ _ w v T z.1).trans ?_
  refine Eq.trans ?_ (tensorColumn_tmul X.sign _ _ w v T z).symm
  refine congrArg₂ (fun a b => a ⊗ₜ v + (X.sign ^ (T.card + 1)) w ⊗ₜ b) ?_ ?_
  · exact (congrFun (congrFun (totalColumn_pullbackObj hX (proj12 n) w) T) z.1).trans
      (pullColumn_restrict _ (proj12 n).toFun Subtype.val _ w T z).symm
  · exact (congrFun (congrFun (totalColumn_pullbackObj hY (proj23 n) v) T) z.1).trans
      (pullColumn_restrict _ (proj23 n).toFun Subtype.val _ v T z).symm

/-- The torus and the parity on a left factor of a kernel. -/
abbrev leftFactorAction (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    ScaledTorus n 3 × ℤˣ →* Module.End ℂ X.carrier :=
  X.generatorAction.comp ((restrictTorus n (proj12 n).copies).prodMap (MonoidHom.id ℤˣ))

/-- The torus and the parity on a right factor of a kernel. -/
abbrev rightFactorAction (Y : MixedFactorization (configurationSpace n 2) (potential n)) :
    ScaledTorus n 3 × ℤˣ →* Module.End ℂ Y.carrier :=
  Y.generatorAction.comp ((restrictTorus n (proj23 n).copies).prodMap (MonoidHom.id ℤˣ))

/-- A convolution starts a chain of stages on the whole space. -/
theorem exists_isStage_kernel (hX : X.LeftTrivial) (hY : Y.LeftTrivial) :
    ∃ C : MixedFactorization (configurationSpace n 2) (potential n),
      Nonempty (C ≅ convolutionObj X Y) ∧
      C.IsStage (potential_mem_leftInvariants n) (proj13 n) ⊤
        (factorwiseAction (leftFactorAction X) (rightFactorAction Y))
        (tensorColumn (W := X.carrier) (U := Y.carrier) X.sign
          (pullColumn (Root.mapCopy (n := n) (proj12 n).copies)
            (fun z : (⊤ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3)
              (configurationSpace n 3).Point) => (proj12 n).toFun z.1) (totalColumn X hX))
          (pullColumn (Root.mapCopy (n := n) (proj23 n).copies)
            (fun z : (⊤ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3)
              (configurationSpace n 3).Point) => (proj23 n).toFun z.1) (totalColumn Y hY))) := by
  have hF3 := (proj13 n).toMorphism.comp_mem_leftInvariants (potential_mem_leftInvariants n)
  obtain ⟨C, hC, hres⟩ := exists_convolutionObj_isResolvedBy hX hY hF3
  refine ⟨C, hC, ?_⟩
  suffices ∀ ρ, (convolutionKernel X Y).generatorAction = ρ →
      C.IsStage (potential_mem_leftInvariants n) (proj13 n) ⊤ ρ _ from
    this _ (MonoidHom.ext fun x => generatorAction_kernel x)
  rintro _ rfl
  refine ⟨_, intertwinesUpTo_locusTotal (leftTrivial_convolutionKernel hX hY) hF3 ⊤, ?_,
    locusColumn_locusTotal_kernel hX hY hF3 ⊤,
    (convolutionKernel X Y).iSup_weightVectors_generatorAction, hres⟩
  rw [(proj13 n).toMorphism.invariantComap_invariantPotential (potential_mem_leftInvariants n)]
  exact isSemilinearFactor_locusTotal (leftTrivial_convolutionKernel hX hY) hF3 ⊤

/-- **Three stages.** A stabilisation times a generator resolves the fixed forms on the common
zeros of their equations. -/
theorem exists_isResolvedBy_product {hX : X.LeftTrivial} (hY : Y.LeftTrivial)
    {Φ : X.carrier ≃ₗ[ℂ] (Finset ι' → ℂ)} {rowX : ι' → (configurationSpace n 2).leftInvariants}
    (hMX : X.IsKoszulModel hX Φ rowX)
    (hDX : ∀ v, KoszulAugmentation.block hX Φ ∅ ∅
      ((1 : (configurationSpace n 2).InvariantForms) ⊗ₜ v) = 0)
    (hS : IsSplitBasis row χ χ₀ p₀ P e) (heven : Even (p₀ + P.card))
    (hlie : ∀ r a, a ∈ P → ∃ c : ι → (configurationSpace n 2).Point → ℂ,
      c a = 0 ∧ (configurationSpace n 2).lie
        (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ) r (row a) = ∑ b, c b * row b)
    (hrow : ∀ a, row a ∈ (configurationSpace n 2).ring)
    {q : {a // a ∈ P} → (configurationSpace n 2).Point → ℂ}
    {L : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    (hq : ∀ z : L, HasDualAt (potential n) row P q z.1)
    {Z₁ Z₂ Z₃ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point}
    {row₁ : {a // a ∉ P} → (configurationSpace n 3).leftInvariants}
    (hrow₁ : ∀ a z, (row₁ a : (configurationSpace n 3).Point → ℂ) z =
      row a.1 ((proj23 n).toFun z))
    {row₂ : {a // a ∈ P} → (configurationSpace n 3).leftInvariants}
    (hrow₂ : ∀ a z, (row₂ a : (configurationSpace n 3).Point → ℂ) z =
      q a ((proj23 n).toFun z))
    {row₃ : ι' → (configurationSpace n 3).leftInvariants}
    (hrow₃ : ∀ a z, (row₃ a : (configurationSpace n 3).Point → ℂ) z =
      (rowX a : (configurationSpace n 2).Point → ℂ) ((proj12 n).toFun z))
    (hP₁ : IsRelativePresentation (configurationSpace n 3) ⊤ Z₁ row₁)
    (hP₂ : IsRelativePresentation (configurationSpace n 3) Z₁ Z₂ row₂)
    (hP₃ : IsRelativePresentation (configurationSpace n 3) Z₂ Z₃ row₃)
    (hL : ∀ z ∈ Z₁, (proj23 n).toFun z ∈ L)
    (ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ ℂ)
    (hρ : ∀ x v, ρ x v =
      KoszulAugmentation.bottomAction hMX (restrictTorus n (proj12 n).copies x.1, x.2) 1 *
        ((χ₀ ((1 : GL (Fin n) ℂ), restrictTorus n (proj23 n).copies x.1) *
          ∏ a ∈ P, χ a (1, restrictTorus n (proj23 n).copies x.1) : ℂˣ) : ℂ) * v) :
    ∃ C : MixedFactorization (configurationSpace n 2) (potential n),
      Nonempty (C ≅ convolutionObj X Y) ∧
      C.IsResolvedBy ((proj13 n).locusInvariantsAction Z₃ ρ)
        ((proj13 n).fixedEnd (BorelSpace.intertwinesUpTo_locusOperator_zero ρ)) := by
  classical
  obtain ⟨C, hC, hst⟩ := exists_isStage_kernel hX hY
  have hgY : ∀ (x : ScaledTorus n 3 × ℤˣ) A, rightFactorAction Y x (e A) =
      (((χ₀ ((1 : GL (Fin n) ℂ), restrictTorus n (proj23 n).copies x.1) *
          ∏ a ∈ A, χ a (1, restrictTorus n (proj23 n).copies x.1) : ℂˣ) : ℂ) *
        ((x.2 : ℤ) : ℂ) ^ (p₀ + A.card)) • e A := fun x A => hS.generatorAction_basis _ A
  -- first stage
  have hgr₁ : ∀ x (B B' : Finset {a // a ∉ P}), B ≠ B' → ∀ v,
      componentAt (splitEquiv e P) B'
        (rightFactorAction Y x (monomialAt (splitEquiv e P) B v)) = 0 := fun x B B' hB v =>
    funext fun C' => by
      rw [componentAt_splitEquiv_of_diagonal (hgY x), if_neg hB]
      rfl
  have hst₁ := hst.stepRight X.sign_sign hgr₁
    (row := row₁) (by
      simp only [hrow₁]
      exact (hS.isKoszulColumns_splitEquiv hY).pull _ _) hP₁
    (fun u T z => pullColumn_restrict _ _
      (fun z : Z₁ => (⟨z.1, hP₁.le z.2⟩ :
        (⊤ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point))) _ u T z)
  rw [bottomColumn_pullColumn _
    (fun z : (⊤ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point) =>
      (proj23 n).toFun z.1) (Subtype.val : L → _) (totalColumn Y hY)
    (fun z : Z₁ => ⟨z.1, hP₁.le z.2⟩)
    (fun z : Z₁ => (⟨(proj23 n).toFun z.1, hL z.1 z.2⟩ : L)) fun z => rfl] at hst₁
  -- second stage
  have hgr₂ : ∀ x (B B' : Finset {a // a ∈ P}), B ≠ B' → ∀ v,
      componentAt (complementEquiv {a // a ∈ P}) B'
        (gradedPart hgr₁ x (monomialAt (complementEquiv {a // a ∈ P}) B v)) = 0 :=
    fun x B B' hB v => by
      rw [componentAt_complementEquiv, monomialAt_complementEquiv, gradedPart_apply]
      show _ * componentAt (splitEquiv e P) ∅ (rightFactorAction Y x
        (monomialAt (splitEquiv e P) ∅ _)) B'ᶜ = 0
      rw [componentAt_splitEquiv_of_diagonal (hgY x), if_pos rfl,
        Pi.single_eq_of_ne fun h => hB (compl_injective h).symm, mul_zero, mul_zero]
  have hst₂ := hst₁.stepRight X.sign_sign hgr₂ (row := row₂) (by
      simp only [hrow₂]
      exact (hS.isKoszulColumns_complementEquiv hY (f := (Subtype.val : L → _)) (q := q)
        fun z => hq z).pull _ _) hP₂
    (fun u T z => pullColumn_restrict _ _ (fun z : Z₂ => (⟨z.1, hP₂.le z.2⟩ : Z₁)) _ u T z)
  rw [bottomColumn_pullColumn _
      (fun z : Z₁ => (⟨(proj23 n).toFun z.1, hL z.1 z.2⟩ : L)) id _
      (fun z : Z₂ => ⟨z.1, hP₂.le z.2⟩)
      (fun z : Z₂ => (⟨(proj23 n).toFun z.1, hL z.1 (hP₂.le z.2)⟩ : L)) fun z => rfl,
    hS.bottomColumn_eq_zero hY _ hlie hrow (fun z => hq z) id, pullColumn_zero] at hst₂
  -- third stage
  have hst₃ := hst₂.stepLeft (σ := X.sign) (generatorAction_neg_one X)
    (fun x B B' hB v => hMX.graded _ B B' hB v) (row := row₃) (by
      simp only [hrow₃]
      exact hMX.isKoszulColumns.pull _ _) hP₃ (colU' := 0) fun _ _ _ => rfl
  have h₃ := hst₃.isResolvedBy_of_column_eq_zero (by
    have h0 : bottomColumn Φ id (totalColumn X hX) = 0 :=
      LinearMap.ext fun v => funext fun T => funext fun z => by
        rw [bottomColumn_apply]
        refine (tensorToForms_baseChange (componentAt Φ ∅) _ T z).symm.trans ?_
        have h := congrArg (fun x => tensorToForms (Root n 2)
          (configurationSpace n 2).leftInvariants ℂ x T z) (hDX v)
        rw [KoszulAugmentation.block_apply, LinearMap.baseChange_tmul] at h
        simpa using h
    rw [bottomColumn_pullColumn _ (fun z : Z₂ => (proj12 n).toFun z.1) id (totalColumn X hX)
      (fun z : Z₃ => ⟨z.1, hP₃.le z.2⟩)
      (fun z : Z₃ => (proj12 n).toFun z.1) fun z => rfl, h0, pullColumn_zero]
    exact TensorProduct.ext' fun w v => funext fun T => funext fun z => by simp)
  refine ⟨C, hC, (proj13 n).isResolvedBy_congrValues (TensorProduct.lid ℂ ℂ) (fun x v => ?_) h₃⟩
  induction v with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    have hu : ((x.2 : ℤ) : ℂ) ^ (p₀ + P.card) = 1 := by
      rcases Int.units_eq_one_or x.2 with hx | hx <;> simp [hx, heven.neg_one_pow]
    have hY' : gradedPart hgr₂ x b =
        ((χ₀ ((1 : GL (Fin n) ℂ), restrictTorus n (proj23 n).copies x.1) *
          ∏ a ∈ P, χ a (1, restrictTorus n (proj23 n).copies x.1) : ℂˣ) : ℂ) * b := by
      rw [gradedPart_apply]
      show componentAt (complementEquiv _) ∅ (componentAt (splitEquiv e P) ∅
        (rightFactorAction Y x (monomialAt (splitEquiv e P) ∅
          (monomialAt (complementEquiv _) ∅ b)))) = _
      rw [componentAt_complementEquiv, componentAt_splitEquiv_of_diagonal (hgY x), if_pos rfl,
        monomialAt_complementEquiv, Finset.compl_empty, Pi.single_eq_same]
      have hj : joined (∅ : Finset {a // a ∉ P}) (Finset.univ : Finset {a // a ∈ P}) = P := by
        ext a; simp
      rw [hj, hu, mul_one]
      linear_combination ((χ₀ ((1 : GL (Fin n) ℂ), restrictTorus n (proj23 n).copies x.1) *
          ∏ a ∈ P, χ a (1, restrictTorus n (proj23 n).copies x.1) : ℂˣ) : ℂ) * b *
        complementSign_mul_self (Finset.univ : Finset {a // a ∈ P})
    rw [factorwiseAction_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, hY', hρ, smul_eq_mul, smul_eq_mul, gradedPart_apply]
    have ha : bottomPart Φ (leftFactorAction X x) a = a * KoszulAugmentation.bottomAction hMX
        (restrictTorus n (proj12 n).copies x.1, x.2) 1 := by
      conv_lhs => rw [← mul_one a, ← smul_eq_mul a (1 : ℂ), map_smul, smul_eq_mul]
      rfl
    rw [ha]
    ring

end OblomkovRozansky
