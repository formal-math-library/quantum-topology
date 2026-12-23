import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Slice
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.Flow
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.SurfaceMap

/-!
# Charts of tuples in `SU(2)` and the slice for conjugation

Right multiplication of the members of a tuple by the points above small coordinates is a chart,
with the coordinates of the translated entries as inverse. In these coordinates the conjugation
orbit is transverse to the linear slice at an irreducible tuple.

## Main definitions

* `Canon.CassonHeegaard.Transverse.chart`, `Canon.CassonHeegaard.Transverse.leftCoords`
* `Canon.CassonHeegaard.Transverse.sliceCoords`

## Main results

* `Canon.CassonHeegaard.Transverse.chart_leftCoords`
* `Canon.CassonHeegaard.Transverse.exists_conjugate_mem_chart`
-/

noncomputable section

open Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace Canon.CassonHeegaard.Transverse

open CharacterVariety (ofCoords toCoords toCoords_ofCoords ofCoords_smul ofCoordsCLM nearOne
  nearOne_zero coe_nearOne nearOne_toCoords toCoords_nearOneMatrix self_mul_star_suTwo
  star_mul_self_suTwo sliceMap orbitSlice tupleCoe conjTuple)

variable {κ : Type*}

/-- The chart at `z`, moving each member on the right by the point above its coordinates. -/
def chart (z : SUTwoTuple κ) (a : κ × Fin 3 → ℝ) : SUTwoTuple κ :=
  fun i => z i * nearOne fun l => a (i, l)

/-- The coordinates in which the chart is smooth. -/
def chartBall (κ : Type*) : Set (κ × Fin 3 → ℝ) :=
  {a | ∀ i, ∑ l, a (i, l) ^ 2 < 1}

/-- The coordinates at `z` of tuples of matrices. -/
def leftCoords [Fintype κ] (z : SUTwoTuple κ) :
    (κ → Fin 2 → Fin 2 → ℂ) →L[ℝ] (κ × Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e c => toCoords (star (z c.1 : Matrix (Fin 2) (Fin 2) ℂ) * of (e c.1)) c.2
      map_add' := fun a b => by
        funext c
        simp only [Pi.add_apply, ← Matrix.of_add_of, Matrix.mul_add, map_add]
      map_smul' := fun t a => by
        funext c
        simp only [Pi.smul_apply, ← Matrix.smul_of, Matrix.mul_smul, map_smul, RingHom.id_apply] }

/-- The linear equations of the slice at `z`, on entries. -/
def sliceCoords [Fintype κ] (z : SUTwoTuple κ) :
    (κ → Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => sliceMap z fun i => of (e i)
      map_add' := fun a b => by rw [← map_add]; rfl
      map_smul' := fun t a => by rw [RingHom.id_apply, ← map_smul]; rfl }

theorem leftCoords_apply [Fintype κ] (z : SUTwoTuple κ) (e : κ → Fin 2 → Fin 2 → ℂ)
    (c : κ × Fin 3) :
    leftCoords z e c = toCoords (star (z c.1 : Matrix (Fin 2) (Fin 2) ℂ) * of (e c.1)) c.2 := rfl

theorem sliceCoords_apply [Fintype κ] (z : SUTwoTuple κ) (e : κ → Fin 2 → Fin 2 → ℂ) :
    sliceCoords z e = sliceMap z fun i => of (e i) := rfl

theorem chart_zero (z : SUTwoTuple κ) : chart z 0 = z :=
  funext fun i => by simp [chart, Pi.zero_def, ← nearOne_zero]

theorem zero_mem_chartBall : (0 : κ × Fin 3 → ℝ) ∈ chartBall κ := fun i => by simp

theorem isOpen_chartBall [Fintype κ] : IsOpen (chartBall κ) := by
  simp only [chartBall, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt
    (continuous_finsetSum _ fun l _ => (continuous_apply (i, l)).pow 2) continuous_const

theorem contDiffAt_entries_chart [Fintype κ] (z : SUTwoTuple κ) {a : κ × Fin 3 → ℝ}
    (ha : a ∈ chartBall κ) : ContDiffAt ℝ ∞ (fun b => entries (chart z b)) a := by
  refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun r => contDiffAt_pi.2 fun s => ?_
  have hl : ContDiffAt ℝ ∞ (fun (b : κ × Fin 3 → ℝ) (l : Fin 3) => b (i, l)) a :=
    (contDiff_pi.2 fun l => contDiff_apply ℝ ℝ (i, l)).contDiffAt
  have hn : ContDiffAt ℝ ∞ (fun b : κ × Fin 3 → ℝ =>
      ((nearOne fun l => b (i, l) : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ)) a :=
    ContDiffAt.comp (f := fun (b : κ × Fin 3 → ℝ) (l : Fin 3) => b (i, l)) a
      (CharacterVariety.contDiffAt_nearOne (ha i)) hl
  exact (CharacterVariety.entryCLM r s).contDiff.contDiffAt.comp a
    (contDiffAt_const.mul hn :
      ContDiffAt ℝ ∞ (fun b => (z i : Matrix (Fin 2) (Fin 2) ℂ) * _) a)

theorem leftCoords_chart [Fintype κ] (z : SUTwoTuple κ) {a : κ × Fin 3 → ℝ}
    (ha : a ∈ chartBall κ) : leftCoords z (entries (chart z a)) = a := by
  funext c
  rw [leftCoords_apply]
  change toCoords (star (z c.1 : Matrix (Fin 2) (Fin 2) ℂ) *
    ((z c.1 * nearOne fun l => a (c.1, l) : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ)) c.2 = a c
  rw [coe_mul, ← mul_assoc, star_mul_self_suTwo, one_mul, coe_nearOne (ha c.1).le,
    toCoords_nearOneMatrix]

/-- Tuples near `z` are in its chart. -/
theorem chart_leftCoords [Fintype κ] {z x : SUTwoTuple κ}
    (h : ∀ i, 0 < ((star (z i : Matrix (Fin 2) (Fin 2) ℂ) *
      (x i : Matrix (Fin 2) (Fin 2) ℂ)) 0 0).re) :
    chart z (leftCoords z (entries x)) = x :=
  funext fun i => by
    have e := nearOne_toCoords (A := (z i)⁻¹ * x i) (h i)
    change z i * nearOne (toCoords (((z i)⁻¹ * x i : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ)) = _
    rw [e, mul_inv_cancel_left]

theorem re_star_mul_chart_pos (z : SUTwoTuple κ) {a : κ × Fin 3 → ℝ} (ha : a ∈ chartBall κ)
    (i : κ) : 0 < ((star (z i : Matrix (Fin 2) (Fin 2) ℂ) *
      (chart z a i : Matrix (Fin 2) (Fin 2) ℂ)) 0 0).re := by
  rw [chart, coe_mul, ← mul_assoc, star_mul_self_suTwo, one_mul, coe_nearOne (ha i).le]
  simp [CharacterVariety.nearOneMatrix, CharacterVariety.nearOneRe, ofCoords, ha i]

/-- Differentiable curves of tuples have differentiable entries. -/
theorem hasDerivAt_entries [Fintype κ] {c : ℝ → SUTwoTuple κ} (hc : HasTangents c) :
    HasDerivAt (fun t => entries (c t)) (tangentEntries (entries (c 0)) (velocity c)) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun r => hasDerivAt_pi.2 fun s => hc.hasVelocity i r s

theorem leftCoords_tangentEntries [Fintype κ] (z : SUTwoTuple κ) (w : κ × Fin 3 → ℝ) :
    leftCoords z (tangentEntries (entries z) w) = w := by
  funext c
  rw [leftCoords_apply]
  change toCoords (star (z c.1 : Matrix (Fin 2) (Fin 2) ℂ) *
    ((z c.1 : Matrix (Fin 2) (Fin 2) ℂ) * ofCoords fun l => w (c.1, l))) c.2 = w c
  rw [← mul_assoc, star_mul_self_suTwo, one_mul, toCoords_ofCoords]

/-- Every velocity is that of a curve in the chart. -/
theorem hasTangents_chart [Fintype κ] (z : SUTwoTuple κ) (w : κ × Fin 3 → ℝ) :
    HasTangents (fun t : ℝ => chart z (t • w)) ∧ velocity (fun t : ℝ => chart z (t • w)) = w := by
  have h : ∀ i, HasVelocity (fun t : ℝ => chart z (t • w) i) fun l => w (i, l) := fun i r s => by
    have hn : HasDerivAt (fun t : ℝ => (nearOne (t • fun l => w (i, l)) : Matrix (Fin 2) (Fin 2) ℂ))
        (ofCoords fun l => w (i, l)) 0 := by
      have hd := ((CharacterVariety.contDiffAt_nearOne (s := 0) (by simp)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
          ((hasDerivAt_id (0 : ℝ)).smul_const fun l => w (i, l)) (by simp)
      rw [one_smul] at hd
      exact hd.congr_deriv (CharacterVariety.fderiv_nearOne_zero _)
    have := (CharacterVariety.entryCLM r s).hasFDerivAt.comp_hasDerivAt 0
      (hn.const_mul (z i : Matrix (Fin 2) (Fin 2) ℂ))
    change HasDerivAt _ ((((chart z ((0 : ℝ) • w) i : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) *
      ofCoords fun l => w (i, l)) r s) 0
    rw [zero_smul, chart_zero]
    exact this
  exact ⟨fun i => ⟨_, h i⟩, funext fun c => (h c.1).velocity_single (c := fun t => chart z (t • w))
    c.2⟩

/-- The linearised conjugation of a tuple, in its left-translated coordinates. -/
theorem of_tangentEntries_orbitMatrix (x : SUTwoTuple κ) (m : Fin 3 → ℝ) (i : κ) :
    of (tangentEntries (entries x) (orbitMatrix x *ᵥ m) i) =
      ofCoords m * (x i : Matrix (Fin 2) (Fin 2) ℂ) -
        (x i : Matrix (Fin 2) (Fin 2) ℂ) * ofCoords m := by
  have e : (fun l => (orbitMatrix x *ᵥ m) (i, l)) = adCoords (x i)⁻¹ m - m := by
    have hm : adMatrix (x i)⁻¹ *ᵥ m = adCoords (x i)⁻¹ m := LinearMap.toMatrix'_mulVec _ m
    rw [← hm]
    funext l
    simp [Matrix.mulVec, dotProduct, orbitMatrix_eq, sub_mul, Finset.sum_sub_distrib,
      Matrix.one_apply]
  change (x i : Matrix (Fin 2) (Fin 2) ℂ) * ofCoords (fun l => (orbitMatrix x *ᵥ m) (i, l)) = _
  rw [e, sub_eq_add_neg, CharacterVariety.ofCoords_add, ← neg_one_smul ℝ m, ofCoords_smul,
    ofCoords_adCoords, mul_add, ← mul_assoc, ← mul_assoc, coe_inv, self_mul_star_suTwo, star_star,
    one_mul]
  simp [sub_eq_add_neg]

/-- On orbit directions the slice equations are the linearised conjugation. -/
theorem sliceCoords_tangentEntries_orbit [Fintype κ] (z x : SUTwoTuple κ) (m : Fin 3 → ℝ) :
    sliceCoords z (tangentEntries (entries x) (orbitMatrix x *ᵥ m)) =
      orbitSlice z (tupleCoe x) 1 m := by
  simp [sliceCoords_apply, CharacterVariety.orbitSlice_apply, of_tangentEntries_orbitMatrix,
    tupleCoe]

/-- A tuple with an irreducible part has no common centraliser but the scalars. -/
theorem isIrreducibleTuple_of_comp {ι : Type*} {z : SUTwoTuple κ} {e : ι → κ}
    (h : IsIrreducibleTuple fun i => z (e i)) : CharacterVariety.IsIrreducibleTuple z := by
  intro X hX hcomm
  refine hX.eq_zero (eq_zero_of_forall_fixed h fun i => ?_)
  have e' : adCoords (z (e i)) (toCoords X) = toCoords X := by
    rw [← toCoords_ofCoords (adCoords _ _), ofCoords_adCoords, hX.ofCoords_toCoords,
      ← hcomm, mul_assoc, self_mul_star_suTwo, mul_one]
  rw [← LinearMap.toMatrix'_mulVec] at e'
  exact e'

/-- Near `z` every tuple is conjugate to a point of the chart on the slice with small
coordinates. -/
theorem exists_conjugate_mem_chart [Fintype κ] (z : SUTwoTuple κ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝 z, ∃ k a, ‖a‖ < r ∧ conjugate k x = chart z a ∧
      sliceCoords z (entries (chart z a)) = 0 := by
  let O : Set (κ → Matrix (Fin 2) (Fin 2) ℂ) :=
    (⋂ i, {τ | 0 < ((star (z i : Matrix (Fin 2) (Fin 2) ℂ) * τ i) 0 0).re}) ∩
      (fun τ => leftCoords z fun i r s => τ i r s) ⁻¹' Metric.ball 0 r
  have hO : IsOpen O := by
    refine (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (Complex.continuous_re.comp ((CharacterVariety.entryCLM 0 0).continuous.comp
        (continuous_const.mul (continuous_apply i))))).inter (Metric.isOpen_ball.preimage ?_)
    exact (leftCoords z).continuous.comp (continuous_pi fun i => continuous_pi fun r =>
      continuous_pi fun s => (CharacterVariety.entryCLM r s).continuous.comp (continuous_apply i))
  have hzO : tupleCoe z ∈ O := by
    refine ⟨mem_iInter.2 fun i => ?_, ?_⟩
    · simp [tupleCoe, star_mul_self_suTwo]
    · have e := leftCoords_chart z zero_mem_chartBall
      rw [chart_zero] at e
      show leftCoords z (entries z) ∈ Metric.ball 0 r
      rw [e]
      exact Metric.mem_ball_self hr
  filter_upwards [CharacterVariety.exists_conj_mem_slice (A := z) hO hzO] with x
    ⟨k, ⟨hpos, hball⟩, hs⟩
  have e : chart z (leftCoords z (entries (conjugate k x))) = conjugate k x :=
    chart_leftCoords fun i => mem_iInter.1 hpos i
  refine ⟨k, leftCoords z (entries (conjugate k x)), mem_ball_zero_iff.1 hball, e.symm, ?_⟩
  rw [e]
  exact hs

end Canon.CassonHeegaard.Transverse

end
