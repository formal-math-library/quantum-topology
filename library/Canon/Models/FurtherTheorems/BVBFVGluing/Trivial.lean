/-
Gluing with an empty piece, and pullbacks of interactions.
-/
import Canon.FurtherTheorems.BVBFVGluing
import Canon.FieldTheory.BVBFV.InteractingTheory
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Identification
import Canon.Lemmas.FieldTheory.BVBFV.IntervalHalves
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.EmptyPiece
import Canon.Lemmas.QuantisationTheory.BVBFV.SecondGauge
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Transported

/-!
# Gluing with an empty piece, and pullbacks of interactions

A manifold is glued from the empty one and itself along nothing.  Then there are no redshirts, and
the consequent gauge fixing has the forms of that of the second piece.  So its states are those of
the given manifold.

An interaction pulled back along a smooth map satisfies the classical master equation, or is
unimodular, if the given one does.

## Main results

* `FurtherTheorems.BVBFVGluing.isGluedFieldA_emptyGluing_iff`
* `FurtherTheorems.BVBFVGluing.isGluedFieldB_emptyGluing_iff`
* `FurtherTheorems.BVBFVGluing.isGluedPropagator_emptyGluing_iff`
* `FurtherTheorems.BVBFVGluing.nonempty_emptyGluing`
* `FurtherTheorems.BVBFVGluing.isState_emptyGluing`
* `FurtherTheorems.BVBFVGluing.satisfiesCME_pullbackInteraction`
* `FurtherTheorems.BVBFVGluing.isUnimodular_pullbackInteraction`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV BVBFV.EmptyModel FieldTheoryResults.BVBFV.EmptyPieceModel

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ}

section EmptyPiece

variable {P : PolarisedManifold n}

/-- A fibre integral over nothing is zero. -/
theorem fibreIntegral_emptyGluing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] {q : ℕ}
    (Θ : (p : X × (emptyGluing P).S) → TangentSpace (I.prod (𝓡 n)) p [⋀^Fin (n + q)]→L[ℝ] ℝ)
    (x : X) (u : Fin q → TangentSpace I x) :
    fibreIntegral I (emptyGluing P).seamOrientation Θ x u = 0 :=
  mul_eq_zero_of_right _ (integral_emptyGluing _)

variable {g₁ : GaugeFixing (emptyPiece n)} {g : GaugeFixing P}

/-- **An `A`-field glued from nothing and a field of the piece is that field.** -/
theorem isGluedFieldA_emptyGluing_iff {p : ℕ} {a₁ : (emptyPiece n).cohomologyA p}
    {a₂ : P.cohomologyA p} {χ : Form P p} :
    IsGluedFieldA (emptyGluing P) g₁ g a₁ a₂ χ ↔ χ = (g.repA p a₂).1.1 := by
  have h : (∀ m u, Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) id χ m u = (g.repA p a₂).1.1 m u) ↔
      χ = (g.repA p a₂).1.1 := by
    rw [Manifold.pullback_id]
    exact ⟨fun h => funext fun m => ContinuousAlternatingMap.ext (h m), fun h _ _ => h ▸ rfl⟩
  refine Iff.trans ⟨fun H m u => ?_, fun H => ⟨fun x => (x : Empty).elim, fun m _ u => ?_⟩⟩ h
  · have := H.2 m (fun h => (h.choose : Empty).elim) u
    rwa [fibreIntegral_emptyGluing, mul_zero, add_zero] at this
  · rw [fibreIntegral_emptyGluing, mul_zero, add_zero]
    exact H m u

/-- **So is a `B`-field.** -/
theorem isGluedFieldB_emptyGluing_iff {q : ℕ} {b₁ : (emptyPiece n).cohomologyB q}
    {b₂ : P.cohomologyB q} {χ : Form P q} :
    IsGluedFieldB (emptyGluing P) g₁ g b₁ b₂ χ ↔ χ = (g.repB q b₂).1.1 := by
  have h : (∀ m, Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) id χ m = (g.repB q b₂).1.1 m) ↔
      χ = (g.repB q b₂).1.1 := by
    rw [Manifold.pullback_id, funext_iff]
  exact Iff.trans ⟨fun H m => H.1 m fun h => (h.choose : Empty).elim,
    fun H => ⟨fun m _ => H m, fun x => (x : Empty).elim⟩⟩ h

/-- **The glued propagator is that of the piece.** -/
theorem isGluedPropagator_emptyGluing_iff {η : P.PairForm n} :
    IsGluedPropagator (emptyGluing P) g₁ g η ↔ η = g.propagator := by
  have h : (∀ x y, Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) id η (x, y) = g.propagator (x, y)) ↔ η = g.propagator := by
    rw [Manifold.pullback_id, funext_iff, Prod.forall]
  exact Iff.trans ⟨fun H x y => H.2.1 x y (fun h => (h.choose : Empty).elim)
    fun h => (h.choose : Empty).elim, fun H => ⟨fun x => (x : Empty).elim, fun x y _ _ => H x y,
      fun x => (x : Empty).elim, fun _ y => (y : Empty).elim⟩⟩ h

/-- There is nothing to contract. -/
theorem isEmpty_redshirt (k : ConsequentGaugeFixing (emptyGluing P) g₁ g) : IsEmpty k.Redshirt :=
  ⟨fun j => zero_ne_one ((integral_emptyGluing _).symm.trans ((k.dual j j).1 rfl))⟩

/-- **The consequent representatives are the given ones.** -/
theorem repA_emptyGluing (k : ConsequentGaugeFixing (emptyGluing P) g₁ g) (p : ℕ)
    (x : P.cohomologyA p) : k.repA p x = (g.repA p x).1.1 := by
  obtain ⟨_, _, _, _, _, _, hΦ⟩ := k.isCompatible
  exact (isGluedFieldA_emptyGluing_iff.1 (k.isGluedFieldA_repA p x)).trans
    (by rw [componentA_emptyGluing hΦ])

/-- **The consequent representatives are the given ones.** -/
theorem repB_emptyGluing (k : ConsequentGaugeFixing (emptyGluing P) g₁ g) (q : ℕ)
    (y : P.cohomologyB q) : k.repB q y = (g.repB q y).1.1 := by
  obtain ⟨_, _, _, _, _, _, hΦ⟩ := k.isCompatible
  exact (isGluedFieldB_emptyGluing_iff.1 (k.isGluedFieldB_repB q y)).trans
    (by rw [componentB_emptyGluing hΦ])

/-- **The consequent propagator is the given one.** -/
theorem propagator_emptyGluing (k : ConsequentGaugeFixing (emptyGluing P) g₁ g) :
    k.propagator = g.propagator := by
  obtain ⟨η, χ, χ', h, -, -, hk⟩ := k.isGlued_propagator
  have := isEmpty_redshirt k
  refine Eq.trans (funext fun m => ?_) (isGluedPropagator_emptyGluing_iff.1 h)
  ext u
  exact (hk m u).trans (sub_eq_self.2 (Finset.sum_eq_zero fun j => isEmptyElim j))

/-- **Nothing and a piece have a consequent gauge fixing.** -/
theorem nonempty_emptyGluing : Nonempty (ConsequentGaugeFixing (emptyGluing P) g₁ g) := by
  have h₁ := isResidualPairing_residualPairing (emptyPiece n)
  have h := isResidualPairing_residualPairing P
  obtain ⟨Φ, hΦ⟩ := (emptyGluing P).exists_compatibleIdentification h₁ h h
  exact ⟨{
    toPieces := Φ
    isCompatible := ⟨_, _, _, h₁, h, h, hΦ⟩
    Redshirt := Empty
    deg := Empty.elim
    redshirtA := fun j => j.elim
    redshirtB := fun j => j.elim
    dual := fun j => j.elim
    complete := fun a b => (integral_emptyGluing _).trans (Fintype.sum_empty _).symm
    orthogonalA := fun j => j.elim
    orthogonalB := fun j => j.elim
    repA := fun p x => (g.repA p x).1.1
    isGluedFieldA_repA := fun p x =>
      isGluedFieldA_emptyGluing_iff.2 (by rw [componentA_emptyGluing hΦ])
    repB := fun q y => (g.repB q y).1.1
    isGluedFieldB_repB := fun q y =>
      isGluedFieldB_emptyGluing_iff.2 (by rw [componentB_emptyGluing hΦ])
    propagator := g.propagator
    isGlued_propagator := ⟨g.propagator, fun j => j.elim, fun j => j.elim,
      isGluedPropagator_emptyGluing_iff.2 rfl, fun j => j.elim, fun j => j.elim,
      fun x u => by rw [Fintype.sum_empty, sub_zero]⟩ }⟩

/-- **The state of a manifold glued from nothing and itself is its own**, in whatever coordinates
on the residual fields it is read, and whatever bases it is computed in. -/
theorem isState_emptyGluing {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ConsequentGaugeFixing (emptyGluing P) g₁ g) {g' : GaugeFixing P} (c : ResidualBases g')
    (c' : ResidualBases g) (V : Interaction n P.M ι)
    (Ψ : List (c.gaugeData.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)) :
    k.IsState c V Ψ ↔ QuantisationTheory.BVBFV.IsNormalisedFeynmanState V c c' Ψ := by
  have hA : k.repA = fun p x => (g.repA p x).1.1 :=
    funext fun p => funext fun x => repA_emptyGluing k p x
  have hB : k.repB = fun p x => (g.repB p x).1.1 :=
    funext fun p => funext fun x => repB_emptyGluing k p x
  have h : feynmanState V
      { c.gaugeData with
        chi := fun r => k.repA r.1 (c.basisA r.1 r.2)
        chiDual := fun r => k.repB _ (c.basisB r.1 r.2)
        eta := k.propagator } P.orientation P.boundaryOrientation =
      comap (c.transition ι c') (feynmanState V c'.gaugeData P.orientation P.boundaryOrientation) := by
    rw [QuantisationTheory.BVBFV.comap_transition_feynmanState_transported c c' V, hA, hB,
      propagator_emptyGluing]
    rfl
  exact exists_congr fun e => exists_congr fun z => and_congr_right fun _ => by rw [h]

end EmptyPiece

section Pullback

variable {M M' M'' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] [IsManifold (𝓡∂ (n + 1)) ∞ M']
  [TopologicalSpace M''] [ChartedSpace (EuclideanHalfSpace (n + 1)) M'']
  [IsManifold (𝓡∂ (n + 1)) ∞ M''] {ι : Type}

/-- **Non-abelian BF theory restricts to itself.** -/
theorem pullbackInteraction_bf {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
    (b : Module.Basis ι ℝ 𝔤) (f : C^∞⟮𝓡∂ (n + 1), M'; 𝓡∂ (n + 1), M⟯) :
    pullbackInteraction (Interaction.bf n M b) f = Interaction.bf n M' b :=
  rfl

/-- The pullback along the identity. -/
theorem pullbackInteraction_id (V : Interaction n M ι) :
    pullbackInteraction V ContMDiffMap.id = V := by
  obtain ⟨Monomial, arity, field, coeffDegree, coeff, _, _, _⟩ := V
  unfold pullbackInteraction
  congr
  exact funext fun t => Manifold.pullback_id (coeff t)

/-- The pullback along a composite. -/
theorem pullbackInteraction_comp (V : Interaction n M ι)
    (f : C^∞⟮𝓡∂ (n + 1), M'; 𝓡∂ (n + 1), M⟯) (f' : C^∞⟮𝓡∂ (n + 1), M''; 𝓡∂ (n + 1), M'⟯) :
    pullbackInteraction V (f.comp f') = pullbackInteraction (pullbackInteraction V f) f' := by
  unfold pullbackInteraction
  congr
  exact funext fun t => Manifold.pullback_comp (f.contMDiff.mdifferentiable (by simp))
    (f'.contMDiff.mdifferentiable (by simp)) (V.coeff t)

variable [Fintype ι] [DecidableEq ι] {V : Interaction n M ι}

/-- **A pullback satisfies the master equation with the given interaction.** -/
theorem satisfiesCME_pullbackInteraction (h : V.SatisfiesCME)
    (f : C^∞⟮𝓡∂ (n + 1), M'; 𝓡∂ (n + 1), M⟯) : (pullbackInteraction V f).SatisfiesCME := by
  intro w x q v
  refine Eq.trans ?_ (h w (f x) q (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x ∘ v))
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl
    fun t _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun σ _ => @if_congr _ _ _ (_) (_) _ _ _ _ Iff.rfl (congrArg _
      (wedgeValue_map_comp [V.coeffAt s (f x), V.coeffAt t (f x)] _ v)) rfl

/-- **A pullback is unimodular with the given interaction.** -/
theorem isUnimodular_pullbackInteraction (h : V.IsUnimodular)
    (f : C^∞⟮𝓡∂ (n + 1), M'; 𝓡∂ (n + 1), M⟯) : (pullbackInteraction V f).IsUnimodular := by
  intro w x q v
  refine Eq.trans ?_ (h w (f x) q (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x ∘ v))
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl
    fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ _ =>
    @if_congr _ _ _ (_) (_) _ _ _ _ Iff.rfl (congrArg _
      (wedgeValue_map_comp [V.coeffAt t (f x)] _ v)) rfl

end Pullback

section Length

open QuantisationTheory.BVBFV.SecondGauge (lengthVertex)
open BVBFV.IntervalModel
open Manifold Manifold.IntervalForms

/-- **The interaction `∫ dt B A` pulled back along a map `f` of the interval is `∫ df B A`.** -/
theorem coeff_pullbackInteraction_lengthVertex {f : unitInterval → unitInterval}
    (hf : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ f) :
    (pullbackInteraction lengthVertex (intervalMap hf)).coeff () =
      extDeriv (𝓡∂ 1) (ofFun fun z => (f z : ℝ)) :=
  (extDeriv_pullback isSmoothForm_ofFun_coe hf).symm

/-- **On a half of the interval it has half the coefficient.** -/
theorem coeff_pullbackInteraction_halfMap (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (pullbackInteraction lengthVertex (intervalMap (contMDiff_halfMap a ha))).coeff () =
      (1 / 2 : ℝ) • dt :=
  pullback_halfMap_dt a ha

end Length

end FurtherTheorems.BVBFVGluing

end
