/-
The connection is flat on the vacua of a smooth family.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Bracket
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Regular
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.RegularTuple
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Variation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Family
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Horizontal

/-!
# Flatness on the vacua

In the chart of a smooth family the curvature of the twisted connection in two directions is the
operator of the bracket of the two motions, the central terms cancelling.  The bracket keeps the
functions, so it is a regular field of the curve, and these act by zero on the vacua.

## Main results

* `FarTopology.ConformalBlocks.hasWeakLineDerivAt_connectionOperator`: the derivative.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothFamily.isFlatOnVacua`: flatness.
-/

open Set Filter BordismB HahnSeries
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {m : ℕ} {l : S.points → Weight N K}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : WithTop ℕ∞} {J : Set P}

/-- **The derivative of the operator of the connection** on a fixed tensor. -/
theorem hasWeakLineDerivAt_connectionOperator [DecidableEq (PointIndex S m)]
    {ℓ ℓ' σ σ' : P → PointIndex S m → LaurentSeries ℂ}
    (hℓ : ∀ i, IsSeriesFamily n J fun t => ℓ t i) (hℓ' : ∀ i, IsSeriesFamily n J fun t => ℓ' t i)
    (hσ : ∀ i, IsSeriesFamily n J fun t => σ t i) {t e : P}
    (hd : ∀ i k, HasLineDerivAt ℝ (fun s => (ℓ s i).coeff k) ((ℓ' t i).coeff k) t e)
    (hdσ : ∀ i k, HasLineDerivAt ℝ (fun s => (σ s i).coeff k) ((σ' t i).coeff k) t e)
    (u : StateSpace hN l m) :
    HasWeakLineDerivAt (fun s => connectionOperator hN l (ℓ s) (σ s) u)
      ((connectionOperator hN l (ℓ' t) (σ t) +
        (centralCharge N K / 12 * Connection.residueSum (σ' t) (ℓ t)) • 1) u) t e := by
  intro φ
  have h1 := hasWeakLineDerivAt_motionOperator (hN := hN) (l := l) hℓ hℓ' hd u φ
  have h2 : HasLineDerivAt ℝ (fun s => ∑ i, (σ s i * ℓ s i).coeff (-1))
      (∑ i, ((σ' t i * ℓ t i).coeff (-1) + (σ t i * ℓ' t i).coeff (-1))) t e := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    obtain ⟨a, ha⟩ := (hσ i).2
    obtain ⟨b, hb⟩ := (hℓ i).2
    simpa only [HahnSeries.coeff_add] using!
      hasLineDerivAt_coeff_mul ha hb (hdσ i) (hd i) (-1)
  have h := HasDerivAt.fun_add h1
    ((h2.const_mul (centralCharge N K / 12)).mul_const (φ u))
  simp only [HasLineDerivAt, connectionOperator, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_coe, id_eq, map_add, map_smul, smul_eq_mul, Module.End.one_apply]
  refine h.congr_deriv ?_
  rw [Finset.sum_add_distrib, Connection.residueSum_apply]
  ring

namespace PointedCurve

variable {H : P → PointedCurve S m}

variable [DecidableEq (PointIndex S m)]

/-- **The curvature vanishes on the vacua.** -/
theorem IsSmoothFamily.apply_curvature_eq_zero (hH : IsSmoothFamily H)
    {ℓ : P → P → PointIndex S m → LaurentSeries ℂ} {σ : P → PointIndex S m → LaurentSeries ℂ}
    (hJ : IsTransportChart H J ℓ σ) {q : P} (hq : q ∈ J) (e e' : P)
    {φ : Module.Dual ℂ (StateSpace hN l m)} (hφ : φ ∈ vacua hN (H q) l)
    {u a b : StateSpace hN l m}
    (ha : HasWeakLineDerivAt (fun p => connectionOperator hN l (ℓ p e') (σ p) u) a q e)
    (hb : HasWeakLineDerivAt (fun p => connectionOperator hN l (ℓ p e) (σ p) u) b q e') :
    φ (connectionOperator hN l (ℓ q e) (σ q) (connectionOperator hN l (ℓ q e') (σ q) u) -
      connectionOperator hN l (ℓ q e') (σ q) (connectionOperator hN l (ℓ q e) (σ q) u) +
        a - b) = 0 := by
  have hsf := fun v => (hJ.isMotionSeries v).isSeriesFamily
  have hσ := hJ.isSeriesFamily_connection
  choose db hdb' hdb using fun i => (hsf e' i).exists_lineDeriv hJ.isOpen (le_of_eq rfl) e
  choose da hda' hda using fun i => (hsf e i).exists_lineDeriv hJ.isOpen (le_of_eq rfl) e'
  choose σa hσa' hσa using fun i => (hσ i).exists_lineDeriv hJ.isOpen (le_of_eq rfl) e
  choose σb hσb' hσb using fun i => (hσ i).exists_lineDeriv hJ.isOpen (le_of_eq rfl) e'
  have ha' := ha.unique (hasWeakLineDerivAt_connectionOperator (hN := hN) (l := l)
    (ℓ' := fun p i => db i p) (σ' := fun p i => σa i p) (hsf e') hdb' hσ
    (fun i k => hdb i k q hq) (fun i k => hσa i k q hq) u)
  have hb' := hb.unique (hasWeakLineDerivAt_connectionOperator (hN := hN) (l := l)
    (ℓ' := fun p i => da i p) (σ' := fun p i => σb i p) (hsf e) hda' hσ
    (fun i k => hda i k q hq) (fun i k => hσb i k q hq) u)
  -- the forms behind the connection
  choose σ₀ hσ₀ using fun p => exists_isNormalisedConnectionAt (H p)
  choose η C hsk hη hexp hpol hdiag using fun p => exists_secondKindData (hσ₀ p)
  have hσeq : ∀ p ∈ J, σ p = σ₀ p := fun p hp => (hJ.isNormalised p hp).unique (hσ₀ p)
  obtain ⟨Mbd, hMbd⟩ : ∃ M : ℕ, ∀ v ∈ ({e, e'} : Set P), ∀ j, ∀ k : ℤ, k < -(M : ℤ) →
      (ℓ q v j).coeff k = 0 := by
    classical
    refine ⟨(Finset.univ.sup fun j => max (-(ℓ q e j).order).toNat (-(ℓ q e' j).order).toNat),
      fun v hv j k hk => coeff_eq_zero_of_lt_order ?_⟩
    have h := Finset.le_sup (f := fun j => max (-(ℓ q e j).order).toNat (-(ℓ q e' j).order).toNat)
      (Finset.mem_univ j)
    rcases hv with rfl | rfl <;> omega
  have hvar : ∀ v ∈ ({e, e'} : Set P), ∀ s : PointIndex S m → LaurentSeries ℂ,
      (∀ i k, HasLineDerivAt ℝ (fun p => (σ p i).coeff k) ((s i).coeff k) q v) →
      s ∈ CFT.InsertionData.powerTuples (PointIndex S m) ∧ ∀ i, ∀ k : ℕ, (s i).coeff (k : ℤ) =
        6 * ∑ n ∈ Finset.range (k + 1), (n + 1 : ℂ) *
          (Connection.secondKindVariation (ℓ q v) Mbd (C q) i n i).coeff ((k : ℤ) - n) := by
    intro v hv s hs
    have hγ : ContDiff ℝ ∞ fun τ : ℝ => q + τ • v :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hγ0 : q + (0 : ℝ) • v = q := by simp
    have hJγ : ∀ᶠ τ : ℝ in 𝓝 0, q + τ • v ∈ J :=
      hγ.continuous.continuousAt.preimage_mem_nhds (hJ.isOpen.mem_nhds (by simpa using hq))
    constructor
    · intro i k hk
      refine (hs i k).unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
      filter_upwards [hJγ] with τ hτ
      obtain ⟨-, -, -, -, hneg, -⟩ := hJ.isNormalised _ hτ i
      exact hneg k hk
    · intro i k
      obtain ⟨V, hV⟩ := hJ.isMotion q hq v
      have h := hasDerivAt_connection_coeff (c := fun τ : ℝ => H (q + τ • v))
        (hH.isSmoothPath_comp hγ) hV (hMbd v hv)
        (η := fun i n τ => η (q + τ • v) i n) (C := fun i n τ j => C (q + τ • v) i n j)
        (fun i n τ => hη _ i n) (fun i n τ j => hexp _ i n j) (fun i n τ j => hpol _ i n j)
        (fun i n y hy => hH.isSmoothFormFamilyNear_secondKind i n (fun p => hsk p i n) hγ
          fun h => hy ⟨i, h.symm⟩)
        (σ := fun τ => σ (q + τ • v))
        (hJγ.mono fun τ hτ i k => by rw [hσeq _ hτ]; exact hdiag _ i k) i k
      simp only [hγ0] at h
      exact HasDerivAt.unique (hs i (k : ℤ)) h
  obtain ⟨hσa0, hσad⟩ := hvar e (mem_insert _ _) (fun i => σa i q) fun i k => hσa i k q hq
  obtain ⟨hσb0, hσbd⟩ :=
    hvar e' (mem_insert_of_mem _ rfl) (fun i => σb i q) fun i k => hσb i k q hq
  have hscalar := Connection.scalarCurvature_eq_zero (hpol q)
    (σ := σ q) (σa := fun i => σa i q) (σb := fun i => σb i q)
    (fun i k hk => by obtain ⟨-, -, -, -, hneg, -⟩ := hJ.isNormalised q hq i; exact hneg k hk)
    hσa0 hσb0 (fun j k => by rw [hσeq q hq]; exact hdiag q j k)
    (hMbd e (mem_insert _ _)) (hMbd e' (mem_insert_of_mem _ rfl)) hσad hσbd
  have hcurv := connectionOperator_curvature (hN := hN) (l := l) (da := fun i => da i q)
    (db := fun i => db i q) hscalar
  obtain ⟨V, hV⟩ := exists_isMotion_const_of_forall_mem (H q) fun f hf =>
    (hJ.isMotionSeries e).bracket_mem hJ.isOpen (le_of_eq rfl) hJ.hasFunctionFamilies
      (hJ.isMotionSeries e') hq (fun i k => hda i k q hq) (fun i k => hdb i k q hq) hf
  have h0 := connectionOperator_eq_zero_of_isMotion_const hV (hJ.isNormalised q hq) hφ u
  rw [← hcurv] at h0
  rw [ha', hb']
  exact h0

variable (hN l) in
/-- **The connection is flat on the vacua** of every smooth family over the plane. -/
theorem IsSmoothFamily.isFlatOnVacua {H : ℝ × ℝ → PointedCurve S m} (hH : IsSmoothFamily H) :
    IsFlatOnVacua hN l H :=
  fun _ _ _ hJ _ hq _ hφ _ _ _ ha hb => hH.apply_curvature_eq_zero hJ hq (1, 0) (0, 1) hφ ha hb

end PointedCurve

end FarTopology.ConformalBlocks

end
