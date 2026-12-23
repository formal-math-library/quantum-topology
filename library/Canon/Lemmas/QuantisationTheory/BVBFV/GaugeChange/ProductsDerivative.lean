/-
The derivative of the state along the differential of a sum of products of forms.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Contraction
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.EdgeDerivative
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.PrimitiveForms
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.StateTransport
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SmoothPairForm

/-!
# An exact velocity

Adding `s · d Σ a × b` to the propagator changes the state at `s = 0` with velocity
`(ħ² Δ + Ω) ξ + (-1)^d i ħ D ξ`, with `ξ` the contraction of the coordinates of `a` and `b` and
`D` the derivation of the residual differential.

## Main results

* `QuantisationTheory.BVBFV.haveSameForms_includeResidual`
* `QuantisationTheory.BVBFV.hasDerivAt_state_pairDifferential`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  {ι : Type}

/-- A list has the forms of the one with test coordinates, whatever the propagators. -/
theorem haveSameForms_includeResidual (η η' : P.PairForm n)
    (l : List (W.gaugeData.variables ι).Point) :
    HaveSameForms
      (G := W.gaugeData.withForms η W.gaugeData.chi W.gaugeData.chiDual)
      (G' := (withTests W inA hp β).withForms η' (withTests W inA hp β).chi
        (withTests W inA hp β).chiDual)
      l (l.map (includeResidual W inA hp β)) := by
  have hlen : l.length = (l.map (includeResidual W inA hp β)).length := (List.length_map _).symm
  have hget : ∀ a : Fin l.length, (l.map (includeResidual W inA hp β)).get (Fin.cast hlen a) =
      includeResidual W inA hp β (l.get a) := fun a => by simp
  refine ⟨hlen, fun a => ?_, fun a => ?_, fun a d i => ?_, fun a x => ?_, fun a y => ?_⟩
  · exact (congrArg (fun z => CompositeIndex.block? z.1) (hget a)).trans
      (block_includeResidual W (l.get a))
  · exact (congrArg (fun z => ((withTests W inA hp β).variables ι).degree z.1) (hget a)).trans
      (degree_includeResidual W (l.get a))
  · refine Iff.trans (iff_of_eq (congrArg (fun z : ((withTests W inA hp β).variables ι).Point =>
      ∃ r, z.1 = Sum.inl (d, i, r)) (hget a))) ?_
    rcases l.get a with ⟨⟨d', j, r⟩ | c, v⟩
    · exact ⟨fun ⟨_, e⟩ => by cases e; exact ⟨_, rfl⟩, fun ⟨_, e⟩ => by cases e; exact ⟨_, rfl⟩⟩
    · exact ⟨fun ⟨_, e⟩ => (nomatch e), fun ⟨_, e⟩ => (nomatch e)⟩
  · simp only [residualForm]
    rw [hget a]
    rcases l.get a with ⟨⟨_ | _, j, r⟩ | c, v⟩ <;> rfl
  · simp only [boundaryForm]
    rw [hget a]
    rcases l.get a with ⟨⟨_ | _, j, r⟩ | c, v⟩ <;> rfl

variable {S : Type} [Fintype S] {pa pb : S → ℕ} (hpq : ∀ s, pa s + pb s + 1 = n)
  {a : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pa s)]→L[ℝ] ℝ}
  {b : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pb s)]→L[ℝ] ℝ}
  [Fintype ι] [DecidableEq ι] {V : Interaction n P.M ι} (hn : n ≠ 0)
  (hcme : V.SatisfiesCME) (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)
  (ha : ∀ s, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (a s))
  (hb : ∀ s, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (b s))
  (ha0 : ∀ s, ∀ y ∈ P.aPart, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (a s) y = 0)
  (hb0 : ∀ s, ∀ y ∈ P.bPart, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (b s) y = 0)

omit [Fintype ι] [DecidableEq ι] in
include ha hb in
/-- The differential of the sum of products as a combination of products of representatives. -/
theorem pairDifferential_eq_sum_crossValue (x : P.M × P.M)
    (u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    pairDifferential hpq a b x u = ∑ s : S ⊕ S,
      Sum.elim (fun s => (-1 : ℝ) ^ pa s) (fun _ => -1) s *
        (-1) ^ ((pairTests W hpq a b).deg
          (Sum.elim (leftTest W hpq a b · true) (leftTest W hpq a b · false) s) + 1) *
        crossValue
          ((pairTests W hpq a b).chi
            (Sum.elim (leftTest W hpq a b · true) (leftTest W hpq a b · false) s) x.1)
          ((pairTests W hpq a b).chiDual
            (Sum.elim (rightTest W hpq a b · false) (rightTest W hpq a b · true) s) x.2) u := by
  rw [pairDifferential_apply hpq ha hb, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => congrArg₂ (· + ·) ?_ ?_
  · refine Eq.trans ?_ (congrArg₂ (fun A B : HomForm (EuclideanSpace ℝ (Fin (n + 1))) =>
      (-1 : ℝ) ^ pa s * (-1) ^ (pa s + 1 + 1) * crossValue A.2 B.2 u)
      (probeChi_apply (inA := Sum.isRight) (β := pairTestForms a b) (te := (Sum.inl s, true)) rfl
          x.1)
      (probeChiDual_apply (inA := Sum.isRight) (hp := pairBound hpq) (β := pairTestForms a b)
        (te := (Sum.inr s, false)) rfl x.2)).symm
    rw [← pow_add, show pa s + (pa s + 1 + 1) = 2 * (pa s + 1) by ring, pow_mul, neg_one_sq,
      one_pow, one_mul]
    rfl
  · refine Eq.trans ?_ (congrArg₂ (fun A B : HomForm (EuclideanSpace ℝ (Fin (n + 1))) =>
      (-1 : ℝ) * (-1) ^ (pa s + 0 + 1) * crossValue A.2 B.2 u)
      (probeChi_apply (inA := Sum.isRight) (β := pairTestForms a b) (te := (Sum.inl s, false)) rfl
          x.1)
      (probeChiDual_apply (inA := Sum.isRight) (hp := pairBound hpq) (β := pairTestForms a b)
        (te := (Sum.inr s, true)) rfl x.2)).symm
    rw [add_zero, pow_succ', ← mul_assoc (-1 : ℝ) (-1), neg_one_mul (-1 : ℝ), neg_neg, one_mul]
    rfl

include hn hcme hV hhidden ha hb ha0 hb0

/-- **The velocity of the state is exact.** -/
theorem hasDerivAt_state_pairDifferential (K : ℕ) (e : ℤ)
    (l : List (W.gaugeData.variables ι).Point) :
    HasDerivAt (fun s : ℝ => seriesCoefficient K e
        (feynmanState V (W.gaugeData.withForms (W.propagator + s • pairDifferential hpq a b)
          W.gaugeData.chi W.gaugeData.chiDual) P.orientation P.boundaryOrientation l))
      (seriesCoefficient K e (masterOperator V W.gaugeData P.boundaryOrientation
          (contraction W hpq a b V) l +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
          derivation (residualDifferential W ι) (contraction W hpq a b V) l)) 0 := by
  set μ := pairDifferential hpq a b
  set G := pairTests W hpq a b
  have hG : IsStokesGaugeData P G :=
    isStokesGaugeData_withTests W (isSmoothForm_pairTestForms a b ha hb)
  have hμ := (pairDifferential_smooth_closed hpq ha hb).1
  have hd := hasDerivAt_seriesCoefficient_feynmanState (V := V) (G := G) (μ := μ) rfl
    hG.smooth_eta hG.smooth_chi hG.smooth_chiDual (isSmoothOnTwoPoints_of_isSmoothForm hμ) K e
    (liftList W hpq a b l)
  refine (hd.congr_of_eventuallyEq (.of_forall fun s => congrArg (seriesCoefficient K e)
    (feynmanState_eq_of_haveSameForms
      (haveSameForms_includeResidual W (W.propagator + s • μ) (G.eta + s • μ) l) rfl rfl
      P.orientation P.boundaryOrientation).symm)).congr_deriv ?_
  have hr : ∀ s : S ⊕ S,
      G.deg (Sum.elim (rightTest W hpq a b · false) (rightTest W hpq a b · true) s) =
        G.deg (Sum.elim (leftTest W hpq a b · true) (leftTest W hpq a b · false) s) + 1 := by
    rintro (s | s) <;> have := hpq s
    · show n + 1 - (pb s + 0) = pa s + 1 + 1
      omega
    · show n + 1 - (pb s + 1) = pa s + 0 + 1
      omega
  have hsum := coeff_sum_feynmanState_pairList (oM := P.orientation)
    (oN := P.boundaryOrientation) hV hG.deg_le (hG.feynmanStateConverges V) hr
    (fun x u => pairDifferential_eq_sum_crossValue W hpq ha hb x u) K (liftList W hpq a b l)
  refine (congrArg (fun f : LaurentPolynomial ℂ => f.coeff e)
    (hsum.symm.trans (Eq.trans ?_ (coeff_sum_pairList_eq_master_contraction W hpq a b hn hcme hV
      hhidden ha hb ha0 hb0 K l)))).trans rfl
  refine congrArg (PowerSeries.coeff K) (congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_))
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc : ∀ z : ℤ, constantCoefficient ((z : ℝ) : ℂ) 0 = (z : StateRing) := fun z => by
    rw [constantCoefficient, hbarMonomial, LaurentPolynomial.T_zero, mul_one,
        Complex.ofReal_intCast,
      map_intCast, map_intCast]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [show ((-1 : ℝ) ^ pa s) = (((pa s : ℤ).negOnePow : ℤ) : ℝ) by
      rw [Int.cast_negOnePow_natCast], hc, show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by simp, hc, Int.cast_neg,
    Int.cast_one, neg_one_mul, ← sub_eq_add_neg]

end QuantisationTheory.BVBFV
