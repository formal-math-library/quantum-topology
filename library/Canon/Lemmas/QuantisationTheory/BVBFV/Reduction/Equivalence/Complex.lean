/-
The complexes of states with residual fields.
-/
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.States
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Equivalence.States
import Canon.Lemmas.FieldTheoryResults.BVBFV.BFVOperator

/-!
# The complexes of states

On the states with residual fields in `W` the Laplacian `ħ² Δ` of these fields and the boundary
operator `Ω` are anticommuting coboundary operators.  So for each series `t` in the vertex variable
`ħ² Δ + t Ω` is the differential of a complex: for `t = 0` it is the Laplacian, for `t = 1` the
operator of the master equation.

## Main definitions

* `QuantisationTheory.BVBFV.gaussianPart W ι d`: the states of degree `d`.
* `QuantisationTheory.BVBFV.stateComplex`: the complex with differential `ħ² Δ + t Ω`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open CategoryTheory BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {W W₀ : ResidualSpace P} {t : StateRing}
  {F : List (W.gaugeData.variables ι).Point → StateRing}

omit [Fintype ι] in
/-- The functionals of Gaussian type that are homogeneous of degree `d`. -/
def gaussianPart (W : ResidualSpace P) (ι : Type) [DecidableEq ι] (d : ℤ) :
    Submodule StateRing (List (W.gaugeData.variables ι).Point → StateRing) where
  carrier := {F | F ∈ gaussianFunctionals W ι ∧ HasDegree d F}
  add_mem' h h' := ⟨add_mem h.1 h'.1, h.2.add h'.2⟩
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  smul_mem' a _ h := ⟨Submodule.smul_mem _ a h.1, h.2.smul a⟩

omit [Fintype ι] in
/-- Functionals of Gaussian type are formal and symmetric in the letters. -/
theorem gaussianFunctionals_le :
    gaussianFunctionals W ι ≤ boundaryFunctionals n P.N ι W.Res P.aPart W.deg StateRing := by
  rintro _ ⟨X, hX, rfl⟩
  exact ⟨mul_mem (exp_mem (residualAction_mem W)) hX.1.1,
    isWordSymmetric_mul_exp W (isSymmetricFunctional_of_mem hX).2⟩

/-- The operator `ħ² Δ + t Ω`, with the boundary operator of the gauge fixing of `W₀`. -/
def stateOperator (V : BFLikeTheory n P.M (1 : ι → ℤ)) (W₀ : ResidualSpace P) (t : StateRing)
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    List (W.gaugeData.variables ι).Point → StateRing :=
  hbarPower 1 2 • coordinateLaplacian (P := P) (deg := W.deg) F +
    t • W₀.boundaryOperator V (deg := W.deg) F

/-- The boundary operator on functionals of Gaussian type in terms of the faces. -/
theorem boundaryOperator_eq_of_mem_gaussianFunctionals (V : BFLikeTheory n P.M (1 : ι → ℤ))
    (W₀ : ResidualSpace P) (hF : F ∈ gaussianFunctionals W ι) :
    W₀.boundaryOperator V (deg := W.deg) F = BVBFV.boundaryOperator V.toInteraction
      { W.gaugeData with eta := W₀.propagator } P.boundaryOrientation F :=
  W₀.boundaryOperator_eq_of_mem V (gaussianFunctionals_le hF).1 _ _

omit [DecidableEq ι] in
/-- The Laplacian of the residual fields has degree one. -/
theorem hasDegree_residualLaplacian {d : ℤ} (hd : HasDegree d F) :
    HasDegree (d + 1) (residualLaplacian W.gaugeData F) := fun l hl =>
  Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ =>
    mul_eq_zero_of_right _ <| hd _ fun h => hl <| by
      have h₁ := degree_residualPoint_add (G := W.gaugeData) i r
      rw [listDegree_cons, listDegree_cons] at h
      omega

omit [DecidableEq ι] in
/-- The operator `ħ² Δ + t Ω` past the exponential of the action, for the Laplacian of the pairing
`c`. -/
def twistedOperator (V : BFLikeTheory n P.M (1 : ι → ℤ)) (W₀ : ResidualSpace P) (t : StateRing)
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    (X : List (W.gaugeData.variables ι).Point → StateRing) :
    List (W.gaugeData.variables ι).Point → StateRing :=
  twistedLaplacian W c X + t • BVBFV.boundaryOperator V.toInteraction
    { W.gaugeData with eta := W₀.propagator } P.boundaryOrientation X

/-- The operator on a product with the exponential of the action. -/
theorem stateOperator_mul_exp_residualAction (hn : n ≠ 0)
    {X : List (W.gaugeData.variables ι).Point → StateRing} (hX : X ∈ boundedFunctionals W ι) :
    stateOperator V W₀ t (mul (exp W.residualAction) X) =
      mul (exp W.residualAction) (twistedOperator V W₀ t (pairingMatrix n W.deg) X) := by
  rw [stateOperator, boundaryOperator_eq_of_mem_gaussianFunctionals V W₀
    (mul_exp_mem_gaussianFunctionals hX), boundaryOperator_mul_exp_residualAction hn,
    twistedOperator, mul_add', BVBFV.mul_smul', ← residualLaplacian_mul_exp_residualAction hX.1.1]
  rfl

section Operator

variable (hn : n ≠ 0) (hV : V.toInteraction.IsUnimodular)
  (hhidden : HiddenFacesVanish V.toInteraction W₀.gaugeData)

include hn hV hhidden in
/-- The operator on factors keeps the functionals with boundedly many residual fields. -/
theorem twistedOperator_mem {X : List (W.gaugeData.variables ι).Point → StateRing}
    (hX : X ∈ boundedFunctionals W ι) (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) :
    twistedOperator V W₀ t c X ∈ boundedFunctionals W ι :=
  add_mem (twistedLaplacian_mem_boundedFunctionals hX c) <| Submodule.smul_mem _ t <|
    boundaryOperator_mem_boundedFunctionals hn V.satisfiesCME_toInteraction hV hhidden hX

include hn hV hhidden in
/-- The operator keeps the functionals of Gaussian type and raises the degree by one. -/
theorem stateOperator_mem {d : ℤ} (hF : F ∈ gaussianPart W ι d) :
    stateOperator V W₀ t F ∈ gaussianPart W ι (d + 1) := by
  have h := boundaryOperator_eq_of_mem_gaussianFunctionals V W₀ hF.1
  refine ⟨add_mem (residualLaplacian_mem_gaussianFunctionals hF.1) (Submodule.smul_mem _ _ ?_),
    HasDegree.add ?_ (HasDegree.smul ?_ _)⟩
  · rw [h]
    exact boundaryOperator_mem_gaussianFunctionals hn V.satisfiesCME_toInteraction hV hhidden hF.1
  · exact (hasDegree_residualLaplacian hF.2).smul _
  · exact W₀.hasDegree_boundaryOperator hn (gaussianFunctionals_le hF.1).1 hF.2

include hn hV hhidden in
/-- **The operator squares to zero.** -/
theorem stateOperator_stateOperator (hF : F ∈ gaussianFunctionals W ι) :
    stateOperator V W₀ t (stateOperator V W₀ t F) = 0 := by
  set G : GaugeData n P.M P.N := { W.gaugeData with eta := W₀.propagator }
  set B := BVBFV.boundaryOperator V.toInteraction G P.boundaryOrientation
  have e := fun {F} (hF : F ∈ gaussianFunctionals W ι) =>
    boundaryOperator_eq_of_mem_gaussianFunctionals V W₀ hF
  have hB : B F ∈ gaussianFunctionals W ι :=
    boundaryOperator_mem_gaussianFunctionals hn V.satisfiesCME_toInteraction hV hhidden hF
  have hΔ := residualLaplacian_mem_gaussianFunctionals hF
  have hf := (gaussianFunctionals_le hF).1
  have hsq : B (B F) = 0 := by
    have h := ((W₀.isBFVOperator_boundaryOperator hn hV hhidden).boundaryOperator_boundaryOperator
      hn (gaussianFunctionals_le hF)).2
    rwa [e hF, e hB] at h
  have h₁ := residualLaplacian_residualLaplacian (G := G) hf
  have h₂ : B (residualLaplacian G F) + residualLaplacian G (B F) = 0 :=
    ResidualSpace.boundaryOperator_residualLaplacian hn V.toInteraction P.isClopen_aPart hf
  have hadd : ∀ f g, B (f + g) = B f + B g :=
    StatementNotions.BVBFV.boundaryOperator_add hn P.isClopen_aPart
  have hsmul : ∀ (a : StateRing) f, B (a • f) = a • B f := StateScaling.boundaryOperator_smul
  have hs : stateOperator V W₀ t F ∈ gaussianFunctionals W ι :=
    add_mem hΔ (Submodule.smul_mem _ t (by rw [e hF]; exact hB))
  rw [stateOperator, e hs, stateOperator, e hF]
  show hbarPower 1 2 • residualLaplacian G (hbarPower 1 2 • residualLaplacian G F + t • B F) +
    t • B (hbarPower 1 2 • residualLaplacian G F + t • B F) = 0
  rw [residualLaplacian_add, residualLaplacian_smul, residualLaplacian_smul, h₁, hadd, hsmul, hsmul,
    hsq, smul_zero, smul_zero, zero_add, add_zero, smul_comm t, ← smul_add, ← smul_add, add_comm,
    h₂, smul_zero, smul_zero]

include hn in
/-- The operator is additive. -/
theorem stateOperator_add {F F' : List (W.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ gaussianFunctionals W ι) (hF' : F' ∈ gaussianFunctionals W ι) :
    stateOperator V W₀ t (F + F') = stateOperator V W₀ t F + stateOperator V W₀ t F' := by
  have h : coordinateLaplacian (P := P) (deg := W.deg) (F + F') =
      coordinateLaplacian (P := P) (deg := W.deg) F +
        coordinateLaplacian (P := P) (deg := W.deg) F' :=
    residualLaplacian_add (G := W.gaugeData) F F'
  rw [stateOperator, stateOperator, stateOperator, h,
    boundaryOperator_eq_of_mem_gaussianFunctionals V W₀ (add_mem hF hF'),
    boundaryOperator_eq_of_mem_gaussianFunctionals V W₀ hF,
    boundaryOperator_eq_of_mem_gaussianFunctionals V W₀ hF',
    StatementNotions.BVBFV.boundaryOperator_add hn P.isClopen_aPart, smul_add, smul_add,
    add_add_add_comm]

omit hn in
/-- The operator commutes with scalars. -/
theorem stateOperator_smul (a : StateRing) (hF : F ∈ gaussianFunctionals W ι) :
    stateOperator V W₀ t (a • F) = a • stateOperator V W₀ t F := by
  rw [stateOperator, stateOperator,
    boundaryOperator_eq_of_mem_gaussianFunctionals V W₀ (Submodule.smul_mem _ a hF),
    boundaryOperator_eq_of_mem_gaussianFunctionals V W₀ hF, StateScaling.boundaryOperator_smul,
    smul_add, smul_comm a t, smul_comm a (hbarPower 1 2)]
  exact congrArg (fun X => hbarPower 1 2 • X + _) (residualLaplacian_smul (G := W.gaugeData) a F)

/-- The operator `ħ² Δ + t Ω` from the states of degree `d` to those of degree `d + 1`. -/
def stateDifferential (W : ResidualSpace P) (t : StateRing) (d : ℤ) :
    gaussianPart W ι d →ₗ[StateRing] gaussianPart W ι (d + 1) where
  toFun F := ⟨stateOperator V W₀ t F.1, stateOperator_mem hn hV hhidden F.2⟩
  map_add' F F' := Subtype.ext (stateOperator_add hn F.2.1 F'.2.1)
  map_smul' a F := Subtype.ext (stateOperator_smul a F.2.1)

/-- **The complex of states** with residual fields in `W`: the functionals of Gaussian type, graded
by the degree, with the differential `ħ² Δ + t Ω`, where `Δ` is the Laplacian of these fields and
`Ω` the boundary operator of the gauge fixing of `W₀`. -/
def stateComplex (W : ResidualSpace P) (t : StateRing) : CochainComplex (ModuleCat StateRing) ℤ :=
  CochainComplex.of (fun d => ModuleCat.of StateRing (gaussianPart W ι d))
    (fun d => ModuleCat.ofHom (stateDifferential hn hV hhidden W t d)) fun _ =>
      ModuleCat.hom_ext <| LinearMap.ext fun F =>
        Subtype.ext (stateOperator_stateOperator hn hV hhidden F.2.1)

/-- The differential of the complex of states. -/
theorem stateComplex_d (d : ℤ) : (stateComplex hn hV hhidden W t).d d (d + 1) =
    ModuleCat.ofHom (stateDifferential hn hV hhidden W t d) :=
  CochainComplex.of_d (fun d => ModuleCat.of StateRing (gaussianPart W ι d))
    (fun d => ModuleCat.ofHom (stateDifferential hn hV hhidden W t d)) d

variable {W' : ResidualSpace P} (I : gaussianFunctionals W ι →ₗ[StateRing] gaussianFunctionals W' ι)

/-- A linear map of states that keeps degrees and commutes with the operators is a map of the
complexes. -/
def stateMap (hd : ∀ (d : ℤ) F, HasDegree d F.1 → HasDegree d (I F).1)
    (hI : ∀ F F', F'.1 = stateOperator V W₀ t F.1 → (I F').1 = stateOperator V W₀ t (I F).1) :
    stateComplex hn hV hhidden W t ⟶ stateComplex hn hV hhidden W' t :=
  CochainComplex.ofHom (fun d => ModuleCat.ofHom <| LinearMap.codRestrict (gaussianPart W' ι d)
    ((gaussianFunctionals W' ι).subtype ∘ₗ I ∘ₗ Submodule.inclusion fun _ h => h.1)
      fun F => ⟨(I _).2, hd d _ F.2.2⟩) fun d => by
    rw [stateComplex_d, stateComplex_d]
    exact ModuleCat.hom_ext <| LinearMap.ext fun F => Subtype.ext (hI ⟨F.1, F.2.1⟩ _ rfl).symm

/-- It is the linear map in each degree. -/
theorem stateMap_apply (hd : ∀ (d : ℤ) F, HasDegree d F.1 → HasDegree d (I F).1)
    (hI : ∀ F F', F'.1 = stateOperator V W₀ t F.1 → (I F').1 = stateOperator V W₀ t (I F).1) (d : ℤ)
    (F : gaussianPart W ι d) :
    ((stateMap hn hV hhidden I hd hI).f d F).1 = (I ⟨F.1, F.2.1⟩).1 :=
  rfl

variable {hn hV hhidden} in
/-- A map of complexes of states is a quasi-isomorphism if each closed state comes from a closed one
and a closed state is exact if its image is. -/
theorem quasiIso_of_forall
    {φ : stateComplex hn hV hhidden W t ⟶ stateComplex hn hV hhidden W' t}
    (h₁ : ∀ (d : ℤ) (G : gaussianPart W' ι (d + 1)), stateOperator V W₀ t G.1 = 0 →
      ∃ F : gaussianPart W ι (d + 1), stateOperator V W₀ t F.1 = 0 ∧ φ.f (d + 1) F = G)
    (h₂ : ∀ (d : ℤ) (F : gaussianPart W ι (d + 1)) (H : gaussianPart W' ι d),
      stateOperator V W₀ t F.1 = 0 → (φ.f (d + 1) F).1 = stateOperator V W₀ t H.1 →
        ∃ E : gaussianPart W ι d, F.1 = stateOperator V W₀ t E.1) : QuasiIso φ := by
  refine (quasiIso_iff φ).2 fun j => ?_
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, (sub_add_cancel j 1).symm⟩
  refine (HomologicalComplex.moduleCat_quasiIsoAt_iff φ d (d + 1) (d + 1 + 1)
    ((ComplexShape.up ℤ).prev_eq' rfl) ((ComplexShape.up ℤ).next_eq' rfl)).2
      ⟨fun G hG => ?_, fun F H hF hH => ?_⟩
  · rw [stateComplex_d] at hG
    obtain ⟨F, hF, hφ⟩ := h₁ d G (congrArg Subtype.val hG)
    refine ⟨F, 0, ?_, ?_⟩
    · rw [stateComplex_d]
      exact Subtype.ext hF
    · rw [map_zero, add_zero]
      exact hφ.symm
  · rw [stateComplex_d] at hF hH
    obtain ⟨E, hE⟩ := h₂ d F H (congrArg Subtype.val hF) (congrArg Subtype.val hH)
    refine ⟨E, ?_⟩
    rw [stateComplex_d]
    exact Subtype.ext hE

end Operator

end QuantisationTheory.BVBFV

end
