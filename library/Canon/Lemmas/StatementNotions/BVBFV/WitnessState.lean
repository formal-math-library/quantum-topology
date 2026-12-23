/-
A witness of gluing is the state of forms in the coordinates of both pieces, up to an exact term.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.WitnessState

/-!
# A witness of gluing as a state

Let a space of residual fields of the glued manifold have the coordinates of both pieces, and let
its `A`-fields restrict to the representatives of the pieces.  For any forms on the glued manifold
in these coordinates whose integrals converge, every fibre integral of the exponential of the seam
times the state of the forms is, up to an exact term, the state of combinations of the forms.

## Main results

* `StatementNotions.BVBFV.exists_primitive_feynmanState_of_witness`
-/

open scoped Manifold ContDiff Classical
open _root_.BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {ι : Type} {U : ResidualSpace P} {σ : U.Res ≃ c₁.gaugeData.Res ⊕ c₂.gaugeData.Res}
  {hσ : ∀ r, U.deg r = joinedDegree c₁ c₂ (σ r)}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {chi0 : (r : U.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (U.deg r)]→L[ℝ] ℝ}
  {chiDual0 : (r : U.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - U.deg r)]→L[ℝ] ℝ}

variable {gf : GaugeFixing P} {c : ResidualBases gf} [Fintype ι] [Nonempty ι]
  {V : Interaction n P.M ι}

/-- **A witness is a state up to an exact term**: every fibre integral of the exponential of the
seam times the state of the joined forms differs by a value of the operator of the master equation
from the state of the combinations of these forms along a reduction, with the propagator shifted by
the pairs of a kernel. -/
theorem exists_primitive_feynmanState_of_witness (hn : n ≠ 0) (hV : V.IsUnimodular)
    (hconv : FeynmanStateConverges V (joinedData c₁ c₂ G chi chiDual eta) P.orientation
      P.boundaryOrientation)
    (hD : ∀ r s, U.differential r s = chiDifferential G c₁ c₂ (σ r) (σ s))
    (hA₁ : ∀ k x (v : Fin (U.deg (σ.symm (Sum.inl k))) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
          (U.chi (σ.symm (Sum.inl k))).1 x v =
        c₁.gaugeData.chi k x (v ∘ Fin.cast (by simp [hσ, joinedDegree])))
    (hA₀ : ∀ k, Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
          (U.chi (σ.symm (Sum.inr k))).1 = 0)
    (hA₂ : ∀ k x (v : Fin (U.deg (σ.symm (Sum.inr k))) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr)
          (U.chi (σ.symm (Sum.inr k))).1 x v =
        c₂.gaugeData.chi k x (v ∘ Fin.cast (by simp [hσ, joinedDegree])))
    (hchi : ∀ r x (v : Fin (U.deg r) → EuclideanSpace ℝ (Fin (n + 1))),
      chi0 r x v = chi (σ r) x (v ∘ Fin.cast (hσ r).symm))
    (hchiDual : ∀ r x (v : Fin (n + 1 - U.deg r) → EuclideanSpace ℝ (Fin (n + 1))),
      chiDual0 r x v = chiDual (σ r) x (v ∘ Fin.cast (by rw [hσ r])))
    (hmaster : feynmanMaster V U (comap (pairCoordinates G c₁ c₂ U σ hσ)
      (feynmanState V (joinedData c₁ c₂ G chi chiDual eta) P.orientation
        P.boundaryOrientation)) = 0)
    {Ψ₀ : List ((ResidualSpace.ofBases c).gaugeData.variables ι).Point → StateRing}
    (hΨ : IsResidualPushforward G c₁ c₂ c (mul (exp (seamQuadratic G c₁ c₂))
      (feynmanState V (joinedData c₁ c₂ G chi chiDual eta) P.orientation P.boundaryOrientation))
        Ψ₀) :
    ∃ (M : Bool → (ResidualSpace.ofBases c).Res → U.Res → ℝ) (K : U.Res → U.Res → ℝ)
      (χ : (t : (ResidualSpace.ofBases c).Res) → (x : P.M) →
        TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin ((ResidualSpace.ofBases c).deg t)]→L[ℝ] ℝ)
      (χ' : (t : (ResidualSpace.ofBases c).Res) → (x : P.M) →
        TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - (ResidualSpace.ofBases c).deg t)]→L[ℝ] ℝ)
      (μ : (p : P.M × P.M) →
        TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ),
      IsResidualReduction U (ResidualSpace.ofBases c) M ∧
      IsReducedKernel U (ResidualSpace.ofBases c) M K ∧
      (∀ t x (v : Fin ((ResidualSpace.ofBases c).deg t) → EuclideanSpace ℝ (Fin (n + 1))),
        χ t x v = ∑ r, if h : U.deg r = (ResidualSpace.ofBases c).deg t then
          M true t r * chi0 r x (v ∘ Fin.cast h) else 0) ∧
      (∀ t x (v : Fin (n + 1 - (ResidualSpace.ofBases c).deg t) →
          EuclideanSpace ℝ (Fin (n + 1))),
        χ' t x v = ∑ r, if h : U.deg r = (ResidualSpace.ofBases c).deg t then
          M false t r * chiDual0 r x (v ∘ Fin.cast (by rw [h])) else 0) ∧
      (∀ (p : P.M × P.M)
          (u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
        μ p u = ∑ s : NeighbourPair U, K s.1.1 s.1.2 * (-1) ^ (U.deg s.1.1 + 1) *
          _root_.BVBFV.crossValue (chi0 s.1.1 p.1) (chiDual0 s.1.2 p.2) u) ∧
      FeynmanStateConverges V ((ResidualSpace.ofBases c).gaugeData.withForms (eta + μ) χ χ')
        P.orientation P.boundaryOrientation ∧
      ∃ ξ : List ((ResidualSpace.ofBases c).gaugeData.variables ι).Point → StateRing,
        ξ ∈ formalFunctionals ((ResidualSpace.ofBases c).gaugeData.variables ι) StateRing ∧
        HasDegree (-1) ξ ∧ IsWordSymmetric (ResidualSpace.ofBases c).gaugeData ξ ∧
        masterOperator V { (ResidualSpace.ofBases c).gaugeData with eta := U.propagator }
            P.boundaryOrientation ξ =
          Ψ₀ - feynmanState V ((ResidualSpace.ofBases c).gaugeData.withForms (eta + μ) χ χ')
            P.orientation P.boundaryOrientation := by
  set R := feynmanState V (joinedData c₁ c₂ G chi chiDual eta) P.orientation P.boundaryOrientation
  obtain ⟨hR, hU⟩ := comap_pairCoordinates_feynmanState (G := G) (hσ := hσ)
    (eta := eta) (V := V) hchi hchiDual
  have hdeg : ∀ r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res, joinedDegree c₁ c₂ r ≤ n + 1 :=
    fun r => by
      have h := U.deg_le (σ.symm r)
      rwa [hσ, Equiv.apply_symm_apply] at h
  obtain ⟨hone, hpair⟩ := coeff_zero_joinedState (G := G) (c₁ := c₁) (c₂ := c₂) (chi := chi)
    (chiDual := chiDual) (eta := eta) (V := V)
  obtain ⟨M, hM, hprim⟩ := exists_primitive_of_witness G c₁ c₂ c hσ hn hD hA₁ hA₀ hA₂
    (feynmanState_mem_formalFunctionals (G := joinedData c₁ c₂ G chi chiDual eta) hdeg hconv) hpair
    (fun h => one_ne_zero (hone.symm.trans h)) hasDegree_comap_pairCoordinates
    exists_vanishesBeyond_comap_pairCoordinates hmaster hΨ
  obtain ⟨K, hK⟩ := exists_isReducedKernel hM
  let W' := ResidualSpace.ofBases c
  let χ : (t : W'.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W'.deg t)]→L[ℝ] ℝ := fun t x =>
    ∑ r, M true t r • wedgeForm (W'.deg t) [⟨U.deg r,
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (U.deg r)]→L[ℝ] ℝ from chi0 r x)⟩]
  let χ' : (t : W'.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W'.deg t)]→L[ℝ] ℝ := fun t x =>
    ∑ r, M false t r • wedgeForm (n + 1 - W'.deg t) [⟨n + 1 - U.deg r,
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - U.deg r)]→L[ℝ] ℝ from chiDual0 r x)⟩]
  let μ : (p : P.M × P.M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ := fun p =>
    ∑ s : NeighbourPair U, (K s.1.1 s.1.2 * (-1) ^ (U.deg s.1.1 + 1)) •
      wedgeForm n [⟨U.deg s.1.1, (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (U.deg s.1.1)]→L[ℝ] ℝ
          from chi0 s.1.1 p.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ
            (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))⟩,
        ⟨n + 1 - U.deg s.1.2,
          (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - U.deg s.1.2)]→L[ℝ] ℝ
            from chiDual0 s.1.2 p.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ
              (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))⟩]
  have hval : ∀ {p q : ℕ} (α : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ) (h : p = q)
      (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      wedgeValue [⟨p, α⟩] v = α (v ∘ Fin.cast h) := by
    rintro p q α rfl v
    exact wedgeValue_singleton_apply α v
  have hχ : ∀ (t : W'.Res) (x : P.M) (v : Fin (W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ t x v = ∑ r, if h : U.deg r = W'.deg t then
        M true t r * chi0 r x (v ∘ Fin.cast h) else 0 := fun t x v => by
    refine (ContinuousAlternatingMap.sum_apply _ _).trans (Finset.sum_congr rfl fun r _ => ?_)
    split_ifs with h
    · exact congrArg (M true t r * ·) ((wedgeForm_apply _ _).trans (hval _ h v))
    · exact (congrArg (M true t r * ·) ((wedgeForm_apply _ _).trans
        (wedgeValue_singleton_of_ne h _ v))).trans (mul_zero _)
  have hχ' : ∀ (t : W'.Res) (x : P.M)
      (v : Fin (n + 1 - W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ' t x v = ∑ r, if h : U.deg r = W'.deg t then
        M false t r * chiDual0 r x (v ∘ Fin.cast (by rw [h])) else 0 := fun t x v => by
    refine (ContinuousAlternatingMap.sum_apply _ _).trans (Finset.sum_congr rfl fun r _ => ?_)
    split_ifs with h
    · exact congrArg (M false t r * ·) ((wedgeForm_apply _ _).trans
        (hval _ (congrArg (n + 1 - ·) h) v))
    · exact (congrArg (M false t r * ·) ((wedgeForm_apply _ _).trans
        (wedgeValue_singleton_of_ne
          (fun e => h (by have := U.deg_le r; have := W'.deg_le t; omega)) _ v))).trans (mul_zero _)
  have hμ : ∀ (p : P.M × P.M)
      (u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
      μ p u = ∑ s : NeighbourPair U, K s.1.1 s.1.2 * (-1) ^ (U.deg s.1.1 + 1) *
        _root_.BVBFV.crossValue (chi0 s.1.1 p.1) (chiDual0 s.1.2 p.2) u := fun p u =>
    (ContinuousAlternatingMap.sum_apply _ _).trans (Finset.sum_congr rfl fun s _ =>
      congrArg (K s.1.1 s.1.2 * (-1) ^ (U.deg s.1.1 + 1) * ·) (wedgeForm_apply _ _))
  have hseg : ∀ t : ℝ, FeynmanStateConverges V
      (U.gaugeData.withForms (eta + t • μ) chi0 chiDual0) P.orientation P.boundaryOrientation :=
    feynmanStateConverges_withForms_add (G := U.gaugeData.withForms eta chi0 chiDual0)
      (r := fun s : NeighbourPair U => s.1.1) (r' := fun s => s.1.2) U.deg_le (fun s => s.2) hμ
      (hU hconv)
  have hsum : FeynmanStateConverges V (U.gaugeData.withForms (eta + μ) chi0 chiDual0) P.orientation
      P.boundaryOrientation := by
    have h := hseg 1
    rw [one_smul] at h
    exact h
  refine ⟨M, K, χ, χ', μ, hM, hK, hχ, hχ', hμ, (comap_feynmanState_of_formSums
    (preservesForms_reducedPoint (eta + μ) chi0 chiDual0 χ χ')
    (preservesForms_largerPoint (eta + μ) chi0 chiDual0 χ χ') (componentSubstitution U W' ι M)
    (componentSubstitution_formSums hχ hχ') hsum).1, ?_⟩
  obtain ⟨ξ, hξm, hξd, hξs, hξ⟩ := hprim (kernelTensor ι U K) (hK.isHomotopyTensor hM)
    (feynmanState V (W'.gaugeData.withForms (eta + μ) χ χ') P.orientation P.boundaryOrientation)
    fun l j => by
      refine (eventually_coeff_feynmanState_combined hV hM hK chi0 chiDual0 eta hμ hχ hχ' hseg j
        l).mono fun N hN => hN.trans ?_
      rw [hR, show (W'.residualAction : List (W'.gaugeData.variables ι).Point → StateRing) = 0 from
        funext fun l => residualAction_ofBases_eq_zero c l, exp_zero', one_mul']
  refine ⟨ξ, hξm, hξd, hξs ?_, hξ⟩
  rw [hR]
  exact isWordSymmetric_feynmanState V (U.gaugeData.withForms eta chi0 chiDual0) U.deg_le _ _

end StatementNotions.BVBFV
