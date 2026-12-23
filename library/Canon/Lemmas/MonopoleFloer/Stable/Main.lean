/-
Rigid systems persist for admissible perturbations.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Admissible
import Canon.Lemmas.MonopoleFloer.Stable.LineDerivatives
import Canon.Lemmas.MonopoleFloer.Stable.NearPaths
import Canon.Lemmas.MonopoleFloer.Stable.RigidSystems
import Canon.Lemmas.MonopoleFloer.Stable.SmallChanges
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Rigid systems for admissible perturbations

Let a datum have a rigid system of monopoles and flow lines.  There are admissible perturbations as
near that of the datum as one likes which have a rigid system near the given one, with the same
degrees and flow lines, and whose other monopoles are not near.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidSystem.exists_isAdmissiblePerturbation`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten (contMDiff_direction)
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {G ι : Type*} {A : ℝ} {x : G → MonopoleFloer.Field D.Slice}
  {lower upper : ι → G} {z : ι → ℝ → MonopoleFloer.Field D.Slice} {δ r ρ : ℝ}

variable (D A x lower upper z δ r ρ) in
/-- The perturbation `q` is near that of the datum, up to `δ`, and it has a rigid system near the
given one, up to `r`.  Its other monopoles have a distance greater than `ρ` from the given ones. -/
private def HasNearSystem (q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice) : Prop :=
  ∃ hq : IsTame D.isLocalFrameOn D.field q, D.IsSmallChange δ q ∧ ∃ r' < r, ∃ ρ' > ρ,
    ∃ (x' : G → MonopoleFloer.Field D.Slice) (z' : ι → ℝ → MonopoleFloer.Field D.Slice),
      (D.perturb hq).IsRigidSystem A x' lower upper z' ∧
      (∀ m, (∀ p, ‖(x' m - x m).1 p‖ < r' ∧ ‖(x' m - x m).2 p‖ < r') ∧
        (∀ k, D.HasDegree (x m) k → (D.perturb hq).HasDegree (x' m) k) ∧
        ∀ y, IsStationary D.isLocalFrameOn D.field q y →
          IsNearPair D.isLocalFrameOn D.field 0 ρ' y (x m) →
            ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x' m) ∧
      ∀ i, IsNearPath D.isLocalFrameOn D.field r' (z i) (z' i) ∧ ∀ t h, IsSmoothField h →
        fieldNorm D.frame 0 (fieldDerivative (q - D.perturbation) ![h] (z' i t)) ≤
          r' * fieldNorm D.frame 0 h

/-- **Near systems survive** small changes after which all critical points are nondegenerate. -/
private theorem HasNearSystem.exists_add [Finite G] [Finite ι] (hx : ∀ m, IsSmoothField (x m))
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (h : D.HasNearSystem A x lower upper z δ r ρ q) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Q : TameFamily D.isLocalFrameOn D.field E} {ε : ℕ → E}
    (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ n c, IsCriticalPoint D.isLocalFrameOn D.field (q + Q.map (ε n)) c →
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field (q + Q.map (ε n)) c) :
    ∃ n, D.HasNearSystem A x lower upper z δ r ρ (q + Q.map (ε n)) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  obtain ⟨hq, hδ, r', hr, ρ', hρ, x', z', h, hx', hz'⟩ := h
  have hM := h.isIsolatedSystem
  choose y hy hyx hyN _ using fun m =>
    IsNondegenerate.exists_tendsto (D := D.perturb hq) (Q := Q) hε (hM.isNondegenerate m)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 hyN)
  have hNt := tendsto_add_atTop_nat N
  have hε' : Tendsto (fun n => ε (n + N)) atTop (𝓝 0) := hε.comp hNt
  have hyx' (m : G) (k : ℕ) := (hyx m k).comp hNt
  have hym (n : ℕ) (m : G) := (hN (n + N) (Nat.le_add_left _ _) m).1
  obtain ⟨w, hw, hsys⟩ := IsRigidSystem.exists_eventually_isRigidSystem (D := D.perturb hq)
    (Q := Q) h hε' (fun n => hc (n + N)) (x' := fun n m => y m (n + N)) hym hyx'
  have hη : 0 < (r - r') / 2 := half_pos (sub_pos.2 hr)
  have hp : IsTame D.isLocalFrameOn D.field (q - D.perturbation) := by
    have h1 := isTame_add hu hu0 hq (D.isTame.smul (-1))
    rwa [neg_one_smul, ← sub_eq_add_neg] at h1
  choose g hg hz _ using h.isFlowLine
  have hgx (i : ι) := (h.isMonopole (upper i)).gaugeField hq hu0 hn (hg i)
  have hwl (i : ι) : ∀ᶠ n in atTop, ∃ a b, a.2 ≠ 0 ∧ IsFlowLine D.isLocalFrameOn D.field
      (q + Q.map (ε (n + N))) a b (w n i) := hsys.mono fun n h =>
    let ⟨_, _, h1, _⟩ := h.isFlowLine i
    ⟨_, _, (hym n (lower i)).spinor_ne_zero, h1⟩
  have h1 := eventually_all.2 fun i => eventually_isNearPath (D := D.perturb hq) (Q := Q) hε'
    (h.isMonopole (lower i)) (hgx i) (hz i) (hwl i) (hw i) hη
  have h2 := eventually_all.2 fun i => eventually_fieldDerivative_le (D := D.perturb hq)
    (Q := Q) hε' (h.isMonopole (lower i)) (hgx i) (hz i) (hwl i) (hw i) hp
      (show r' < r' + (r - r') / 2 from lt_add_of_pos_right _ (div_pos (sub_pos.2 hr) zero_lt_two))
          (hz' i).2
  have h3 := eventually_all.2 fun m => IsNondegenerate.eventually_hasDegree (D := D.perturb hq)
    (Q := Q) hε' (hM.isNondegenerate m) (fun n => hy m (n + N)) (hyx' m)
  have h4 := eventually_all.2 fun m => IsNondegenerate.eventually_forall_isNearPair
    (D := D.perturb hq) (Q := Q) hε' (hM.isNondegenerate m) (fun n => (hym n m).toIsStationary)
      (hyx' m) (hx m) (show (ρ + ρ') / 2 < ρ' from add_div_two_lt_right.2 hρ) (hx' m).2.2
  obtain ⟨K, hK, h5⟩ := exists_norm_le_fieldNorm D.isLocalFrameOn
  have h6 : ∀ᶠ n in atTop, ∀ m, K * fieldNorm D.frame 2 (y m (n + N) - x' m) < (r - r') / 2 :=
    eventually_all.2 fun m => by
      have h6 := (hyx' m 2).const_mul K
      rw [mul_zero] at h6
      exact h6.eventually_lt_const hη
  obtain ⟨n, h1, h2, h3, h4, h6, h7, h8⟩ := (h1.and (h2.and (h3.and (h4.and (h6.and (hsys.and
    (hδ.eventually (Q := Q) hε' hq))))))).exists
  refine ⟨n + N, isTame_add hu hu0 hq (Q.isTame _), h8, r' + (r - r') / 2, lt_sub_iff_add_lt'.1
      (half_lt_self (sub_pos.2 hr)),
    (ρ + ρ') / 2, left_lt_add_div_two.2 hρ, fun m => y m (n + N), w n, h7, fun m => ⟨fun p => ?_,
      fun k hk => h3 m k ((hx' m).2.1 k hk), h4 m⟩, fun i => ⟨(hz' i).1.trans hu0 (h1 i), ?_⟩⟩
  · obtain ⟨h9, h10⟩ := (hx' m).1 p
    obtain ⟨h11, h12⟩ := h5 (y m (n + N) - x' m) ⟨(hy m _).1.sub (h.isMonopole m).smooth.1,
      (hy m _).2.sub (h.isMonopole m).smooth.2⟩ p
    have h13 := (norm_add_le _ _).trans_lt (add_lt_add h9 (h11.trans_lt (h6 m)))
    have h14 := (norm_add_le _ _).trans_lt (add_lt_add h10 (h12.trans_lt (h6 m)))
    constructor
    · simpa using h13
    · simpa using h14
  · rw [add_sub_right_comm]
    exact h2 i

/-- **Rigid systems persist** for small admissible changes of a perturbation which is exact at the
reducible pairs. -/
theorem IsRigidSystem.exists_isAdmissiblePerturbation [Finite G] [Finite ι]
    (h : D.IsRigidSystem A x lower upper z)
    {ξ : D.Slice → Fin 3 → ℝ} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)
    (hqξ : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
      D.perturbation (a, 0) = exactPerturbation D.isLocalFrameOn ξ (a, 0)) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∀ δ > 0, ∃ (q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice)
      (hq : IsTame D.isLocalFrameOn D.field q), D.IsSmallChange δ q ∧
      IsAdmissiblePerturbation D.isLocalFrameOn D.field q ∧
      ∃ (x' : G → MonopoleFloer.Field D.Slice) (z' : ι → ℝ → MonopoleFloer.Field D.Slice),
        (D.perturb hq).IsRigidSystem A x' lower upper z' ∧
        (∀ m, (∀ p, ‖(x' m - x m).1 p‖ < r ∧ ‖(x' m - x m).2 p‖ < r) ∧
          (∀ k, D.HasDegree (x m) k → (D.perturb hq).HasDegree (x' m) k) ∧
          ∀ y, IsMonopole D.isLocalFrameOn D.field q y →
            (∀ p, ‖(y - x m).1 p‖ < ρ ∧ ‖(y - x m).2 p‖ < ρ) →
              ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x' m) ∧
        ∀ i, IsNearPath D.isLocalFrameOn D.field r (z i) (z' i) ∧ ∀ t h, IsSmoothField h →
          fieldNorm D.frame 0 (fieldDerivative (q - D.perturbation) ![h] (z' i t)) ≤
            r * fieldNorm D.frame 0 h := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hxs (m : G) := (h.isMonopole m).smooth
  obtain ⟨ρ₀, hρ₀, hiso, -⟩ := exists_isMorse_nearPairs hu hu0 D.isTame
    fun m => (h.isIsolatedSystem.isNondegenerate m).isMorseAt
  let V := 2 * √((frameVolume D.frame).real univ)
  have hV : 0 ≤ V := by positivity
  refine ⟨ρ₀ / (2 * (V + 1)), by positivity, fun δ hδ => ?_⟩
  obtain ⟨q, -, ⟨hq, h1, r', hr', ρ', hρ', x', z', h2, h3, h4⟩, h5⟩ :=
    exists_isAdmissiblePerturbation_of_tendsto hu hu0 D.isTame hξ hqξ
      (P := D.HasNearSystem A x lower upper z δ r (ρ₀ / 2))
      (fun q _ h _ _ _ _ Q ε hε hc => h.exists_add hxs hε hc)
      ⟨D.isTame, isSmallChange_perturbation hδ, r / 2, half_lt_self hr, ρ₀, half_lt_self hρ₀, x, z,
        h, fun m => ⟨fun p => by simp [hr], fun k hk => hk, fun y hy => hiso y hy m⟩,
          fun i => ⟨⟨fun _ _ => 1, contMDiff_const, fun t => ⟨const_mem_gaugeGroup norm_one,
            fun p => by simp [gaugeField_one, hr]⟩⟩, fun t v hv => by
              have h1 : 0 ≤ fieldNorm D.frame 0 v := Real.sqrt_nonneg _
              refine le_of_eq_of_le ?_ (by positivity : 0 ≤ r / 2 * fieldNorm D.frame 0 v)
              simp [fieldNorm, derivNormSq, fieldDerivative]⟩⟩
  refine ⟨q, hq, h1, h5, x', z', h2, fun m => ⟨fun p => ⟨((h3 m).1 p).1.trans hr',
    ((h3 m).1 p).2.trans hr'⟩, (h3 m).2.1, fun y hy hyx => (h3 m).2.2 y hy.toIsStationary ?_⟩,
      fun i => ⟨?_, fun t v hv => ?_⟩⟩
  · refine ⟨_, const_mem_gaugeGroup norm_one, ?_⟩
    rw [gaugeField_one]
    refine (fieldNorm_zero_le_of_forall_norm_le ⟨hy.smooth.1.sub (hxs m).1,
      hy.smooth.2.sub (hxs m).2⟩ (by positivity) fun p => ⟨(hyx p).1.le, (hyx p).2.le⟩).trans ?_
    refine le_trans ?_ hρ'.le
    change V * (ρ₀ / (2 * (V + 1))) ≤ ρ₀ / 2
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  · exact (h4 i).1.mono hr'.le
  · exact ((h4 i).2 t v hv).trans (mul_le_mul_of_nonneg_right hr'.le (Real.sqrt_nonneg _))

end FurtherProofs.MonopoleKnot.SliceDatum
