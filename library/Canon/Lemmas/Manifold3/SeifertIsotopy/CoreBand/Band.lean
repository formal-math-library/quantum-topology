/-
The vertical band of a core of Seifert blocks.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.CoreBand.Chart
import Canon.Lemmas.Manifold3.SeifertIsotopy.CoreBand.Profile
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Blocks
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Move

/-!
# The band of a core

Seen from the cusp of the core of index `i` the other two cusps lie at `∞` and at `±4`. The circle
of radius `4` round the latter goes through the cusp and parts the two. Over it the fibres form an
annulus which, closed up by the core, is a band of index `β i`: each of its edges runs `β i` times
round the core, and the sheets of the right edge halve the angles between those of the left one.

## Main definitions

* `Manifold3.SeifertBlocks.coreBand`: the band.

## Main results

* `Manifold3.SeifertBlocks.coreBand_eq_chart`: the band inside.
* `Manifold3.SeifertBlocks.coreBand_edge`: the edges.
* `Manifold3.SeifertBlocks.inwardDirection_coreBand`: the directions of the sheets at the core.
* `Manifold3.SeifertBlocks.isBandMap_coreBand`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy SeifertIsotopy.Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) (i : Fin 3)

/-- The direction of the finite one of the other cusps, seen from the `i`-th. -/
def otherSign : Fin 3 → ℂ :=
  ![1, 1, -1]

/-- The angle of that direction. -/
def otherTurn : Fin 3 → ℝ :=
  ![0, 0, π]

theorem exp_otherTurn : (Circle.exp (otherTurn i) : ℂ) = otherSign i := by
  fin_cases i <;> simp [otherTurn, otherSign]

theorem norm_otherSign : ‖otherSign i‖ = 1 := by
  rw [← exp_otherTurn, Circle.norm_coe]

/-- The multiplicity as a natural number. -/
def coreIndex (β : Fin 3 → ℤ) (i : Fin 3) : ℕ :=
  (β i).natAbs

/-- The cusp coordinate along the base loop. -/
def loopCoord (β : Fin 3 → ℤ) (i : Fin 3) (s : ℝ) : ℂ :=
  8 * otherSign i * ((profileCos (coreIndex β i) s : ℂ) * profilePoint (coreIndex β i) s)

/-- The angle of the cusp coordinate near the ends of the loop. -/
def loopAngle (β : Fin 3 → ℤ) (i : Fin 3) (s : ℝ) : ℝ :=
  profileAngle (coreIndex β i) s + otherTurn i

/-- The fibre coordinate on the band: a turn in time one, from the core at the left. -/
def bandFibre (α β : Fin 3 → ℤ) (i : Fin 3) (θ : ℝ) : ℝ :=
  -(2 * π) * θ - α i / β i * (otherTurn i - π / 2)

/-- The time in the solid torus at a point of the band near an edge. -/
def bandTime (α β : Fin 3 → ℤ) (i : Fin 3) (p : ℝ × ℝ) : ℝ :=
  -(β i : ℝ) * bandFibre α β i p.2 - α i * loopAngle β i p.1

/-- The point of the disc at a point of the band near an edge. -/
def bandDisc (α β a b : Fin 3 → ℤ) (i : Fin 3) (p : ℝ × ℝ) : ℂ :=
  (((8 : ℝ) ^ (β i : ℝ)⁻¹ * (1 - p.1 ^ 2) : ℝ) : ℂ) *
    Complex.exp (((b i * bandFibre α β i p.2 + a i * loopAngle β i p.1 : ℝ) : ℂ) * Complex.I)

/-- The band in the parameter of the loop. -/
def bandPoint (p : ℝ × ℝ) : M :=
  if |1 - p.1 ^ 2| < 1 / 8 then B.torus i (bandTime α β i p, bandDisc α β a b i p)
  else B.chart (bandFibre α β i p.2, cusp i (loopCoord β i p.1))

/-- **The band of a core.** -/
def coreBand (p : ℝ × ℝ) : M :=
  B.bandPoint i (stripReparam p.1, p.2)

variable {B i} (hβ : ∀ i, 0 < β i)

include hβ in
theorem cast_coreIndex : ((coreIndex β i : ℕ) : ℝ) = β i := by
  rw [coreIndex, Nat.cast_natAbs, abs_of_pos (hβ i)]

include hβ in
theorem coreIndex_ne_zero : coreIndex β i ≠ 0 :=
  Int.natAbs_ne_zero.2 (hβ i).ne'

include hβ in
/-- The loop is off its cusp inside and its points are at distance four from the finite other
cusp. -/
theorem norm_loopCoord_sub {s : ℝ} (hs : |s| ≤ 1) :
    ‖loopCoord β i s - 4 * otherSign i‖ = 4 := by
  rw [show loopCoord β i s - 4 * otherSign i = 4 * otherSign i *
    (2 * (profileCos (coreIndex β i) s : ℂ) * profilePoint (coreIndex β i) s - 1) by
      rw [loopCoord]; ring, two_mul_cos_mul_point (coreIndex_ne_zero hβ) hs, norm_mul, norm_mul,
    norm_pow, norm_otherSign, norm_profilePoint (coreIndex_ne_zero hβ) hs]
  norm_num

include hβ in
theorem norm_loopCoord {s : ℝ} (hs : |s| ≤ 1) :
    ‖loopCoord β i s‖ = 8 * |profileCos (coreIndex β i) s| := by
  rw [loopCoord, norm_mul, norm_mul, norm_mul, norm_otherSign,
    norm_profilePoint (coreIndex_ne_zero hβ) hs, Complex.norm_real]
  simp

include hβ in
theorem loopCoord_ne_zero {s : ℝ} (hs : |s| < 1) : loopCoord β i s ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_loopCoord hβ hs.le, abs_of_pos (profileCos_pos hs)]
  exact (mul_pos (by norm_num) (profileCos_pos hs)).ne'

omit [IsManifold (𝓡 3) ∞ M] in
/-- The three cusps have the coordinates `0`, four times the sign and `∞`. -/
theorem cusp_mem_of_ne {i : Fin 3} {ξ : ℂ} (h0 : ξ ≠ 0) (h4 : ξ ≠ 4 * otherSign i) :
    cusp i ξ ∈ ({0, 1}ᶜ : Set ℂ) := by
  fin_cases i <;> simp only [cusp, otherSign, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, mul_one, mul_neg, mem_compl_iff, mem_insert_iff, mem_singleton_iff,
    not_or] at h0 h4 ⊢
  · exact ⟨div_ne_zero (by norm_num) h0, fun h => h4 ((div_eq_one_iff_eq h0).1 h).symm⟩
  · exact ⟨div_ne_zero h0 (by norm_num), fun h => h4 ((div_eq_one_iff_eq (by norm_num)).1 h)⟩
  · exact ⟨fun h => h4 (by linear_combination 4 * h), fun h => h0 (by linear_combination 4 * h)⟩

include hβ in
theorem cusp_loopCoord_mem {s : ℝ} (hs : |s| < 1) :
    cusp i (loopCoord β i s) ∈ ({0, 1}ᶜ : Set ℂ) :=
  cusp_mem_of_ne (loopCoord_ne_zero (i := i) hβ hs) fun h => by
    have := norm_loopCoord_sub (i := i) hβ hs.le
    rw [h, sub_self, norm_zero] at this
    norm_num at this

/-- The cusp coordinates are injective. -/
theorem cusp_injective {i : Fin 3} {ξ ξ' : ℂ} (h : cusp i ξ = cusp i ξ') : ξ = ξ' := by
  fin_cases i <;> simp only [cusp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] at h
  · rw [div_eq_mul_inv, div_eq_mul_inv] at h
    exact inv_injective (mul_left_cancel₀ (by norm_num) h)
  · linear_combination 4 * h
  · linear_combination 4 * h

include hβ in
/-- The loop takes each value once. -/
theorem loopCoord_injective {s s' : ℝ} (hs : |s| < 1) (hs' : |s'| < 1)
    (h : loopCoord β i s = loopCoord β i s') : s = s' := by
  have hC : profileCos (coreIndex β i) s = profileCos (coreIndex β i) s' := by
    have := congrArg norm h
    rw [norm_loopCoord hβ hs.le, norm_loopCoord hβ hs'.le, abs_of_pos (profileCos_pos hs),
      abs_of_pos (profileCos_pos hs')] at this
    linarith
  rw [loopCoord, loopCoord, hC] at h
  have hσ : otherSign i ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_otherSign])
  refine profilePoint_injective (coreIndex_ne_zero (i := i) hβ) hs.le hs'.le ?_
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (profileCos_pos hs').ne')
    (mul_left_cancel₀ (mul_ne_zero (by norm_num) hσ) h)

include hβ in
/-- **Inside, the band is given by the coordinates.** -/
theorem bandPoint_eq_chart {p : ℝ × ℝ} (hp : |p.1| < 1) :
    B.bandPoint i p = B.chart (bandFibre α β i p.2, cusp i (loopCoord β i p.1)) := by
  unfold bandPoint
  split_ifs with hnear
  · set φ := bandFibre α β i p.2
    set η := loopAngle β i p.1
    have hk : (0 : ℝ) < β i := by exact_mod_cast hβ i
    have hn := coreIndex_ne_zero (i := i) hβ
    have hq : 0 < 1 - p.1 ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hp)
    have hC : profileCos (coreIndex β i) p.1 ≤ 1 / 8 := by
      refine (pow_le_pow_of_le_one hq.le (by nlinarith) (Nat.one_le_iff_ne_zero.2 hn)).trans ?_
      rw [pow_one]
      exact (lt_of_abs_lt hnear).le
    have hnorm := norm_loopCoord (i := i) hβ hp.le
    rw [abs_of_pos (profileCos_pos hp)] at hnorm
    have hdir : Jordan.dir (loopCoord β i p.1) = Circle.exp η := by
      rw [show loopCoord β i p.1 =
        ((8 * profileCos (coreIndex β i) p.1 : ℝ) : ℂ) * (Circle.exp η : ℂ) by
        simp only [η, loopAngle, Circle.exp_add, Circle.coe_mul, exp_profileAngle hn hp.le,
          exp_otherTurn, loopCoord]
        push_cast
        ring, Jordan.dir_ofReal_mul (mul_pos (by norm_num) (profileCos_pos hp))]
    rw [← B.circleChart_exp hβ φ (cusp_loopCoord_mem hβ hp),
      B.circleChart_cusp hβ i _ (loopCoord_ne_zero hβ hp) (by rw [hnorm]; linarith), hdir,
      hnorm, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul,
      ← Circle.exp_intCast_mul, ← Circle.exp_add, ← Circle.exp_add, B.openTorus_exp]
    congr 2
    · simp only [bandTime, φ, η]
      push_cast
      ring
    · rw [bandDisc, Circle.coe_exp, profileCos,
        Real.mul_rpow (by norm_num) (pow_nonneg hq.le _), ← cast_coreIndex hβ,
        Real.pow_rpow_inv_natCast hq.le hn]
  · rfl

include hβ in
theorem coreBand_eq_chart {p : ℝ × ℝ} (hp : |p.1| < 1) :
    B.coreBand i p =
      B.chart (bandFibre α β i p.2, cusp i (loopCoord β i (stripReparam p.1))) :=
  bandPoint_eq_chart hβ (abs_stripReparam_lt_one hp)

include hβ in
theorem profileCos_lt_of_near {s : ℝ} (hs : |1 - s ^ 2| < 1 / 8) :
    |profileCos (coreIndex β i) s| < 1 := by
  rw [profileCos, abs_pow]
  exact pow_lt_one₀ (abs_nonneg _) (by linarith) (coreIndex_ne_zero hβ)

include hβ in
/-- Near an edge the band is smooth in the coordinates of the solid torus. -/
theorem contDiffAt_bandTime_bandDisc {p : ℝ × ℝ} (hp : |1 - p.1 ^ 2| < 1 / 8) :
    ContDiffAt ℝ ∞ (fun q => (bandTime α β i q, bandDisc α β a b i q)) p := by
  have h0 : p.1 ≠ 0 := fun h => by rw [h] at hp; norm_num at hp
  have hη : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => loopAngle β i q.1) p :=
    ((contDiffAt_profileAngle h0 (profileCos_lt_of_near hβ hp)).comp p contDiffAt_fst).add
      contDiffAt_const
  have hφ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => bandFibre α β i q.2) p :=
    (contDiffAt_const.mul contDiffAt_snd).sub contDiffAt_const
  refine ((contDiffAt_const.mul hφ).sub (contDiffAt_const.mul hη)).prodMk ?_
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p
    (contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_fst.pow 2)))).mul
      (((Complex.ofRealCLM.contDiff.contDiffAt.comp p
        ((contDiffAt_const.mul hφ).add (contDiffAt_const.mul hη))).mul contDiffAt_const).cexp)

/-- Off the open strip the band is read in the solid torus. -/
theorem coreBand_eventuallyEq {p : ℝ × ℝ} (hp : 1 ≤ |p.1|) :
    B.coreBand i =ᶠ[𝓝 p] fun q => B.torus i (bandTime α β i (stripReparam q.1, q.2),
      bandDisc α β a b i (stripReparam q.1, q.2)) := by
  have hc : Continuous fun q : ℝ × ℝ => |1 - stripReparam q.1 ^ 2| :=
    (continuous_const.sub ((contDiff_stripReparam.continuous.comp continuous_fst).pow 2)).abs
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds
    (show |1 - stripReparam p.1 ^ 2| < 1 / 8 from abs_one_sub_sq_stripReparam_lt hp)] with q hq
  exact if_pos hq

include hβ in
/-- The band is smooth. -/
theorem contMDiff_coreBand : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (B.coreBand i) := by
  intro p
  by_cases hp : |p.1| < 1
  · have hξ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => loopCoord β i (stripReparam q.1)) p := by
      have hs : ContDiffAt ℝ ∞ (fun s : ℝ => loopCoord β i s) (stripReparam p.1) := by
        have hS : ContDiffAt ℝ ∞ (profileSin (coreIndex β i)) (stripReparam p.1) :=
          contDiffAt_id.mul ((ContDiffAt.sum fun k _ =>
            (contDiffAt_const.sub (contDiffAt_id.pow 2)).pow k).sqrt
            (one_pos.trans_le (one_le_sum (coreIndex_ne_zero hβ)
              (abs_stripReparam_lt_one hp).le)).ne')
        exact contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
          contDiff_profileCos.contDiffAt).mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
            contDiff_profileCos.contDiffAt).add ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
              hS).mul contDiffAt_const)))
      exact ContDiffAt.comp p (g := fun s : ℝ => loopCoord β i s)
        (f := fun q : ℝ × ℝ => stripReparam q.1) hs
        (contDiff_stripReparam.contDiffAt.comp p contDiffAt_fst)
    have hz : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => cusp i (loopCoord β i (stripReparam q.1))) p := by
      have h0 := loopCoord_ne_zero (i := i) hβ (abs_stripReparam_lt_one hp)
      fin_cases i
      · exact contDiffAt_const.mul (hξ.inv h0)
      · exact hξ.div_const 4
      · exact contDiffAt_const.add (hξ.div_const 4)
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
        (bandFibre α β i q.2, cusp i (loopCoord β i (stripReparam q.1)))) p :=
      ((contDiffAt_const.mul contDiffAt_snd).sub contDiffAt_const).prodMk hz
    refine ((B.contMDiffAt_chart hβ (p := (bandFibre α β i p.2, _))
      (cusp_loopCoord_mem hβ (abs_stripReparam_lt_one hp))).comp p h1.contMDiffAt
        ).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds hp] with q hq
    exact coreBand_eq_chart hβ hq
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ (coreBand_eventuallyEq (not_lt.1 hp))
    exact (B.contMDiff_torus i).contMDiffAt.comp p
      ((contDiffAt_bandTime_bandDisc hβ (abs_one_sub_sq_stripReparam_lt (not_lt.1 hp))).comp p
        (((contDiff_stripReparam.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)).contMDiffAt

/-- The position along the core of an edge point. -/
def edgeTime (α β : Fin 3 → ℤ) (i : Fin 3) (z : ℝ × ℝ) : ℝ :=
  β i * z.2 - if z.1 = 1 then (α i : ℝ) / 2 else 0

/-- The angle round the core of the sheet at an edge point. -/
def sheetAngle (β b : Fin 3 → ℤ) (i : Fin 3) (s : ℝ) : ℝ :=
  -(2 * π * b i * s + (otherTurn i - π / 2)) / β i

include B hβ in
/-- The coordinates of an edge point in the solid torus. -/
theorem bandTime_edge {z : ℝ × ℝ} (hz : z.1 = 1 ∨ z.1 = -1) :
    bandTime α β i (stripReparam z.1, z.2) = edgeTime α β i z * (2 * π) ∧
      bandDisc α β a b i (stripReparam z.1, z.2) = 0 ∧
      b i * bandFibre α β i z.2 + a i * loopAngle β i (stripReparam z.1) =
        sheetAngle β b i (edgeTime α β i z) - if z.1 = 1 then π / β i else 0 := by
  obtain ⟨x, θ⟩ := z
  have hk : (β i : ℝ) ≠ 0 := by exact_mod_cast (hβ i).ne'
  have hn := coreIndex_ne_zero (i := i) hβ
  have hd : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast B.det i
  rcases hz with h | h <;> simp only at h <;> subst h <;>
    simp only [stripReparam_one, stripReparam_neg_one, bandTime, bandDisc, bandFibre, loopAngle,
      profileAngle_one hn, profileAngle_neg_one hn, edgeTime, sheetAngle,
      show ¬(-1 : ℝ) = 1 by norm_num, if_true, if_false]
  · refine ⟨by field_simp; ring, by simp, ?_⟩
    field_simp
    linear_combination (-π - 2 * otherTurn i) * hd
  · refine ⟨by field_simp; ring, by simp, ?_⟩
    field_simp
    linear_combination (π - 2 * otherTurn i) * hd

include hβ in
theorem coreBand_edge_eq {z : ℝ × ℝ} (hz : z.1 = 1 ∨ z.1 = -1) :
    B.coreBand i z = B.coreCurve i (edgeTime α β i z) := by
  refine ((coreBand_eventuallyEq (by rcases hz with h | h <;> simp [h])).eq_of_nhds).trans ?_
  obtain ⟨h1, h2, -⟩ := B.bandTime_edge hβ hz
  show B.torus i _ = B.torus i _
  rw [h1, h2]

include hβ in
/-- **The edges run along the core.** -/
theorem coreBand_edge (θ : ℝ) :
    B.coreBand i (-1, θ) = B.coreCurve i (coreIndex β i * θ) ∧
      B.coreBand i (1, θ) = B.coreCurve i (coreIndex β i * θ + -(α i : ℝ) / 2) := by
  constructor
  · rw [coreBand_edge_eq hβ (Or.inr rfl), edgeTime, if_neg (show ¬(-1 : ℝ) = 1 by norm_num),
      cast_coreIndex hβ, sub_zero]
  · rw [coreBand_edge_eq hβ (Or.inl rfl), edgeTime, if_pos rfl, cast_coreIndex hβ, sub_eq_add_neg,
      ← neg_div]

include hβ in
theorem coreBand_period : Periodic (B.coreBand i) ((0, 1) : ℝ × ℝ) := by
  rintro ⟨x, θ⟩
  show B.bandPoint i (stripReparam (x + 0), θ + 1) = B.bandPoint i (stripReparam x, θ)
  have hφ : bandFibre α β i (θ + 1) = bandFibre α β i θ - 2 * π := by rw [bandFibre, bandFibre]; ring
  rw [add_zero]
  unfold bandPoint
  dsimp only
  split_ifs with hnear
  · refine (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, ?_, β i, ?_⟩
    · simp only [bandDisc, hφ]
      congr 1
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-b i, by push_cast; ring⟩
    · simp only [bandTime, hφ]
      ring
  · have hs : |stripReparam x| < 1 := abs_stripReparam_lt_one
      (not_le.1 fun h => hnear (abs_one_sub_sq_stripReparam_lt h))
    exact (B.chart_eq_iff hβ _ _ (cusp_loopCoord_mem hβ hs) (cusp_loopCoord_mem hβ hs)).2
      ⟨rfl, -1, by rw [hφ]; push_cast; ring⟩

/-- The differential of a solid torus at a point of its core. -/
def coreDeriv (B : SeifertBlocks o α β a b) (i : Fin 3) (s : ℝ) :
    ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  modelDeriv (B.torus i) (s * (2 * π), 0)

theorem coreDeriv_injective (s : ℝ) : Injective (B.coreDeriv i s) :=
  ((B.isLocalDiffeomorph_torus i (s * (2 * π), 0)).mfderivToContinuousLinearEquiv
    (by simp)).injective

theorem coreDeriv_surjective (s : ℝ) : Surjective (B.coreDeriv i s) :=
  ((B.isLocalDiffeomorph_torus i (s * (2 * π), 0)).mfderivToContinuousLinearEquiv
    (by simp)).surjective

/-- The differential has period one along the core. -/
theorem coreDeriv_add_int (s : ℝ) (k : ℤ) : B.coreDeriv i (s + k) = B.coreDeriv i s := by
  have he : B.torus i ∘ (fun p : ℝ × ℂ => p + (k * (2 * π), 0)) = B.torus i := funext fun p =>
    (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, by simp, k, by simp⟩
  have h := modelDeriv_comp (f := B.torus i) (g := fun p : ℝ × ℂ => p + (k * (2 * π), 0))
    (z := (s * (2 * π), 0)) ((B.contMDiff_torus i).mdifferentiableAt (by simp))
    ((hasFDerivAt_id _).add_const _)
  rw [he, ContinuousLinearMap.comp_id] at h
  rw [coreDeriv, coreDeriv, h]
  congr 1
  simp [add_mul]

/-- The velocity of a core. -/
theorem curveVelocity_coreCurve (s : ℝ) :
    curveVelocity (B.coreCurve i) s = B.coreDeriv i s (2 * π, 0) := by
  refine (curveVelocity_comp (Φ := B.torus i) (k := fun t : ℝ => (t * (2 * π), (0 : ℂ)))
    ((B.contMDiff_torus i).mdifferentiableAt (by simp))
    (((hasDerivAt_id s).mul_const (2 * π)).prodMk (hasDerivAt_const s (0 : ℂ)))).trans ?_
  rw [one_mul]
  rfl

include hβ in
/-- The differential of the band at an edge point. -/
theorem exists_mfderiv_coreBand_edge {z : ℝ × ℝ} (hz : z.1 = 1 ∨ z.1 = -1) :
    ∃ (L : ℝ × ℝ →L[ℝ] ℝ) (d : ℝ), 0 < d ∧ L (0, 1) = 2 * π * β i ∧
      ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (B.coreBand i) z v = B.coreDeriv i (edgeTime α β i z)
        (L v, ((-z.1 * d * v.1 : ℝ) : ℂ) *
          (Circle.exp (b i * bandFibre α β i z.2 + a i * loopAngle β i (stripReparam z.1)) : ℂ)) := by
  set K : ℝ × ℝ → ℝ × ℝ := fun q => (stripReparam q.1, q.2) with hK
  have habs : (1 : ℝ) ≤ |z.1| := by rcases hz with h | h <;> simp [h]
  have hKd : ContDiff ℝ ∞ K :=
    (contDiff_stripReparam.comp contDiff_fst).prodMk contDiff_snd
  have hT : ContDiffAt ℝ ∞ (fun q => bandTime α β i (K q)) z :=
    ((contDiffAt_bandTime_bandDisc (a := a) (b := b) (α := α) hβ
      (abs_one_sub_sq_stripReparam_lt habs)).fst).comp z (f := K) hKd.contDiffAt
  set L := fderiv ℝ (fun q => bandTime α β i (K q)) z
  have hL : L (0, 1) = 2 * π * β i := by
    have h1 := (hT.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
    have h2 : HasDerivAt (fun θ => bandTime α β i (K (z.1, θ)))
        (-(β i : ℝ) * (-(2 * π) * 1)) z.2 := by
      have h3 : HasDerivAt (fun θ => bandFibre α β i θ) (-(2 * π) * 1) z.2 := by
        unfold bandFibre
        exact ((hasDerivAt_id' z.2).const_mul (-(2 * π))).sub_const _
      exact (h3.const_mul (-(β i : ℝ))).sub_const ((α i : ℝ) * loopAngle β i (stripReparam z.1))
    refine (h1.unique h2).trans ?_
    ring
  obtain ⟨k', hk', hk⟩ := exists_hasDerivAt_stripReparam z.1
  have hs2 : stripReparam z.1 = z.1 := by
    rcases hz with h | h <;> rw [h]
    exacts [stripReparam_one, stripReparam_neg_one]
  set c8 : ℝ := (8 : ℝ) ^ (β i : ℝ)⁻¹
  have hc8 : 0 < c8 := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨L, c8 * 2 * k', by positivity, hL, fun v => ?_⟩
  set E : ℝ × ℝ → ℂ := fun q => Complex.exp (((b i * bandFibre α β i q.2 +
    a i * loopAngle β i (stripReparam q.1) : ℝ) : ℂ) * Complex.I) with hE
  have hEd : DifferentiableAt ℝ E z := by
    have hη : DifferentiableAt ℝ (fun q : ℝ × ℝ => loopAngle β i (stripReparam q.1)) z := by
      have hnear := abs_one_sub_sq_stripReparam_lt habs
      have h0 : stripReparam z.1 ≠ 0 := fun h => by rw [h] at hnear; norm_num at hnear
      exact (((contDiffAt_profileAngle h0 (profileCos_lt_of_near hβ hnear)).differentiableAt
        (by simp)).add_const _).comp z (f := fun q : ℝ × ℝ => stripReparam q.1)
        (hk.differentiableAt.comp z differentiableAt_fst)
    unfold bandFibre at hE
    rw [hE]
    fun_prop
  have hρ : HasFDerivAt (fun q : ℝ × ℝ => ((c8 * (1 - stripReparam q.1 ^ 2) : ℝ) : ℂ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((-z.1 * (c8 * 2 * k') : ℝ) : ℂ)) z := by
    have h := ((((hk.pow 2).const_sub 1).const_mul c8).ofReal_comp).hasFDerivAt.comp z
      (f := Prod.fst) hasFDerivAt_fst
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [hs2]
    left
    ring
  have hW : HasFDerivAt (fun q => bandDisc α β a b i (K q))
      (E z • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((-z.1 * (c8 * 2 * k') : ℝ) : ℂ)) z := by
    refine (hρ.mul hEd.hasFDerivAt).congr_fderiv ?_
    have h0 : stripReparam z.1 ^ 2 = 1 := by rw [hs2]; rcases hz with h | h <;> simp [h]
    rw [h0]
    refine ContinuousLinearMap.ext fun q => ?_
    simp
  have hG := (hT.differentiableAt (by simp)).hasFDerivAt.prodMk hW
  have h := (((B.contMDiff_torus i).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
    (f := fun q => (bandTime α β i (K q), bandDisc α β a b i (K q))) hG.hasMFDerivAt).mfderiv
  rw [Filter.EventuallyEq.mfderiv_eq (coreBand_eventuallyEq habs)]
  refine (congrArg (fun A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v) h).trans ?_
  obtain ⟨h1, h2, -⟩ := B.bandTime_edge hβ hz
  have hp : (bandTime α β i (K z), bandDisc α β a b i (K z)) =
      (edgeTime α β i z * (2 * π), (0 : ℂ)) := Prod.ext h1 h2
  show modelDeriv (B.torus i) (bandTime α β i (K z), bandDisc α β a b i (K z)) (L v, _) = _
  rw [hp, coreDeriv]
  congr 1
  refine Prod.ext rfl ?_
  rw [Circle.coe_exp]
  show E z * ((v.1 : ℝ) • ((-z.1 * (c8 * 2 * k') : ℝ) : ℂ)) = _
  rw [Complex.real_smul, hE]
  push_cast
  ring

include hβ in
/-- **The directions of the sheets at the core.** -/
theorem inwardDirection_coreBand {z : ℝ × ℝ} (hz : z.1 = 1 ∨ z.1 = -1) :
    ∃ r d : ℝ, 0 < d ∧ inwardDirection (B.coreBand i) z = B.coreDeriv i (edgeTime α β i z)
      (r, (d : ℂ) * (Circle.exp (sheetAngle β b i (edgeTime α β i z) -
        if z.1 = 1 then π / β i else 0) : ℂ)) := by
  obtain ⟨L, d, hd, -, h⟩ := B.exists_mfderiv_coreBand_edge hβ hz
  refine ⟨L (-z.1, 0), d, hd, ?_⟩
  rw [← (B.bandTime_edge hβ hz).2.2, inwardDirection]
  refine (h _).trans ?_
  have hsq : -z.1 * d * -z.1 = d := by rcases hz with h | h <;> rw [h] <;> ring
  show B.coreDeriv i _ (L (-z.1, 0), ((-z.1 * d * -z.1 : ℝ) : ℂ) * _) = _
  rw [hsq]

include hβ in
/-- The band is immersed. -/
theorem injective_mfderiv_coreBand {z : ℝ × ℝ} (hz : |z.1| ≤ 1) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (B.coreBand i) z) := by
  rcases hz.eq_or_lt with h1 | hlt
  · obtain ⟨L, d, hd, hL, h⟩ := B.exists_mfderiv_coreBand_edge hβ ((abs_eq zero_le_one).1 h1)
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hk : (β i : ℝ) ≠ 0 := by exact_mod_cast (hβ i).ne'
    have h0 := (map_eq_zero_iff _ (B.coreDeriv_injective _)).1 ((h v).symm.trans hv)
    obtain ⟨h2, h3⟩ := Prod.mk_eq_zero.1 h0
    have hz0 : z.1 ≠ 0 := fun h => by rw [h] at h1; norm_num at h1
    have hv1 : v.1 = 0 := by
      have := (mul_eq_zero.1 h3).resolve_right (Circle.coe_ne_zero _)
      exact (mul_eq_zero.1 (Complex.ofReal_eq_zero.1 this)).resolve_left
        (mul_ne_zero (neg_ne_zero.2 hz0) hd.ne')
    rw [show v = v.2 • ((0, 1) : ℝ × ℝ) from Prod.ext (by simp [hv1]) (by simp), map_smul,
      smul_eq_mul, hL] at h2
    exact Prod.ext hv1 ((mul_eq_zero.1 h2).resolve_right (by positivity))
  · have hk := abs_stripReparam_lt_one hlt
    obtain ⟨v, hv0, hv⟩ := exists_hasDerivAt_cos_mul_point (coreIndex_ne_zero (i := i) hβ) hk
    obtain ⟨k', hk'0, hk'⟩ := exists_hasDerivAt_stripReparam z.1
    have hξ : HasDerivAt (loopCoord β i) (8 * otherSign i * v) (stripReparam z.1) := hv.const_mul _
    have hξ0 : 8 * otherSign i * v ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (norm_ne_zero_iff.1 (by simp [norm_otherSign]))) hv0
    obtain ⟨e, he, hcusp⟩ : ∃ e : ℂ, e ≠ 0 ∧
        HasDerivAt (fun s => cusp i (loopCoord β i s)) e (stripReparam z.1) := by
      have h0 := loopCoord_ne_zero (i := i) hβ hk
      fin_cases i
      · exact ⟨_, mul_ne_zero (by norm_num) (div_ne_zero (neg_ne_zero.2 hξ0) (pow_ne_zero 2 h0)),
          (hξ.inv h0).const_mul (4 : ℂ) |>.congr_of_eventuallyEq
            (.of_forall fun s => div_eq_mul_inv _ _)⟩
      · exact ⟨_, div_ne_zero hξ0 (by norm_num), hξ.div_const 4⟩
      · exact ⟨_, div_ne_zero hξ0 (by norm_num), (hξ.div_const 4).const_add 1⟩
    have hG : HasFDerivAt (fun q : ℝ × ℝ =>
        (bandFibre α β i q.2, cusp i (loopCoord β i (stripReparam q.1))))
        (((-(2 * π)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (k' • e))) z := by
      refine ((hasFDerivAt_snd.const_mul _).sub_const _).prodMk ?_
      refine ((hcusp.scomp z.1 hk').hasFDerivAt.comp z (f := Prod.fst) hasFDerivAt_fst
        ).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
      simp
    have hev : B.coreBand i =ᶠ[𝓝 z]
        B.chart ∘ fun q => (bandFibre α β i q.2, cusp i (loopCoord β i (stripReparam q.1))) := by
      filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds hlt] with q hq
      exact coreBand_eq_chart hβ hq
    have h := ((((B.contMDiffAt_chart hβ
      (p := (bandFibre α β i z.2, cusp i (loopCoord β i (stripReparam z.1))))
      (cusp_loopCoord_mem hβ hk)).mdifferentiableAt (by simp)).hasMFDerivAt).comp z
        hG.hasMFDerivAt).mfderiv
    rw [hev.mfderiv_eq, h]
    refine (B.bijective_mfderiv_chart hβ (cusp_loopCoord_mem hβ hk)).1.comp ?_
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    obtain ⟨h2, h1⟩ := Prod.mk_eq_zero.1 hq
    replace h2 : -(2 * π) * q.2 = 0 := h2
    replace h1 : q.1 • (k' • e) = 0 := h1
    exact Prod.ext ((smul_eq_zero.1 h1).resolve_right (smul_ne_zero hk'0.ne' he))
      ((mul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 (by positivity)))

include B hβ in
/-- The sheets at a point of the core have the directions `π m / β i` apart. -/
theorem exists_edge_of_angle (s : ℝ) (m : ℤ) :
    ∃ z : ℝ × ℝ, ∃ k : ℤ, (z.1 = 1 ∨ z.1 = -1) ∧ edgeTime α β i z = s + k ∧
      Circle.exp (sheetAngle β b i (edgeTime α β i z) - if z.1 = 1 then π / β i else 0) =
        Circle.exp (sheetAngle β b i s + π * m / β i) := by
  have hk : (β i : ℝ) ≠ 0 := by exact_mod_cast (hβ i).ne'
  have hd : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast B.det i
  have key : ∀ (n : ℤ) (e : ℝ), edgeTime α β i (e, (s + ((-α i * n : ℤ) : ℝ) +
      if e = 1 then (α i : ℝ) / 2 else 0) / β i) = s + ((-α i * n : ℤ) : ℝ) := fun n e => by
    simp only [edgeTime]
    rw [mul_div_cancel₀ _ hk]
    ring
  rcases Int.even_or_odd' m with ⟨n, rfl | rfl⟩
  · refine ⟨(-1, _), _, Or.inr rfl, key n (-1), ?_⟩
    rw [key, if_neg (show ¬(-1 : ℝ) = 1 by norm_num), sub_zero, Circle.exp_eq_exp]
    refine ⟨a i * n, ?_⟩
    simp only [sheetAngle]
    push_cast
    field_simp
    linear_combination (4 * π * n) * hd
  · refine ⟨(1, _), _, Or.inl rfl, key (n + 1) 1, ?_⟩
    rw [key, if_pos rfl, Circle.exp_eq_exp]
    refine ⟨a i * (n + 1), ?_⟩
    simp only [sheetAngle]
    push_cast
    field_simp
    linear_combination (4 * π * (n + 1)) * hd

include hβ in
/-- The sheets at a point of the core are not all on one side of a plane through it. -/
theorem spread_coreBand (hi : 2 ≤ β i) (s : ℝ) (φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (hφ : φ ≠ 0) (hφv : φ (curveVelocity (B.coreCurve i) s) = 0) :
    ∃ z : ℝ × ℝ, (z.1 = 1 ∨ z.1 = -1) ∧ B.coreBand i z = B.coreCurve i s ∧
      φ (inwardDirection (B.coreBand i) z) < 0 := by
  set F : ℝ × ℂ →L[ℝ] ℝ := φ.comp (B.coreDeriv i s)
  have hF1 : ∀ r : ℝ, F (r, 0) = 0 := fun r => by
    rw [curveVelocity_coreCurve] at hφv
    rw [show ((r, 0) : ℝ × ℂ) = (r / (2 * π)) • ((2 * π, 0) : ℝ × ℂ) by
      refine Prod.ext ?_ (by simp)
      simp [field], map_smul]
    exact smul_eq_zero_of_right _ hφv
  set ℓ : ℂ →L[ℝ] ℝ := F.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
  have hFsplit : ∀ (r : ℝ) (w : ℂ), F (r, w) = ℓ w := fun r w => by
    rw [show ((r, w) : ℝ × ℂ) = (r, 0) + (0, w) by simp, map_add, hF1, zero_add]
    rfl
  by_contra! hno
  -- no sheet on the negative side
  have hge : ∀ m : ℤ, 0 ≤ ℓ (Circle.exp (sheetAngle β b i s + π * m / β i) : ℂ) := fun m => by
    obtain ⟨z, k, hz, hzs, hang⟩ := B.exists_edge_of_angle hβ s m
    obtain ⟨r, d, hd, hin⟩ := B.inwardDirection_coreBand hβ hz
    have hzγ : B.coreBand i z = B.coreCurve i s := by
      rw [coreBand_edge_eq hβ hz, hzs]
      exact (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, rfl, k, by ring⟩
    have := hno z hz hzγ
    rw [hin, hang, hzs, coreDeriv_add_int] at this
    change 0 ≤ F _ at this
    rw [hFsplit, ← Complex.real_smul, map_smul, smul_eq_mul] at this
    exact (mul_nonneg_iff_of_pos_left hd).1 this
  have hk : (β i : ℝ) ≠ 0 := by exact_mod_cast (hβ i).ne'
  have hzero : ∀ m : ℤ, ℓ (Circle.exp (sheetAngle β b i s + π * m / β i) : ℂ) = 0 := fun m => by
    have h2 := hge (m + β i)
    rw [show sheetAngle β b i s + π * ((m + β i : ℤ) : ℝ) / β i =
      sheetAngle β b i s + π * m / β i + π by push_cast; field_simp; ring, Circle.exp_add,
      Circle.coe_mul, Circle.coe_exp π, Complex.exp_pi_mul_I, mul_neg_one, map_neg] at h2
    linarith [hge m]
  have hsplit : ∀ w : ℂ, ℓ w = w.re * ℓ 1 + w.im * ℓ Complex.I := fun w => by
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by
      apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hsin : 0 < Real.sin (π / β i) := by
    have h2 : (2 : ℝ) ≤ β i := by exact_mod_cast hi
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by linarith))
  have h0 := hzero 0
  have h1 := hzero 1
  rw [hsplit] at h0 h1
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Int.cast_zero, Int.cast_one, mul_zero, zero_div, add_zero,
    mul_one, Real.cos_add, Real.sin_add] at h0 h1
  have hsc := Real.sin_sq_add_cos_sq (sheetAngle β b i s)
  have e1 : ℓ 1 = 0 := by
    refine (mul_eq_zero.1 (?_ : Real.sin (π / β i) * ℓ 1 = 0)).resolve_left hsin.ne'
    linear_combination (-Real.sin (π / β i) * ℓ 1) * hsc +
      (Real.cos (π / β i) * Real.sin (sheetAngle β b i s) +
        Real.sin (π / β i) * Real.cos (sheetAngle β b i s)) * h0 -
      Real.sin (sheetAngle β b i s) * h1
  have e2 : ℓ Complex.I = 0 := by
    refine (mul_eq_zero.1 (?_ : Real.sin (π / β i) * ℓ Complex.I = 0)).resolve_left hsin.ne'
    linear_combination (-Real.sin (π / β i) * ℓ Complex.I) * hsc -
      (Real.cos (π / β i) * Real.cos (sheetAngle β b i s) -
        Real.sin (π / β i) * Real.sin (sheetAngle β b i s)) * h0 +
      Real.cos (sheetAngle β b i s) * h1
  refine hφ (ContinuousLinearMap.ext fun u => ?_)
  obtain ⟨⟨r, w⟩, rfl⟩ := B.coreDeriv_surjective (i := i) s u
  exact (hFsplit r w).trans (by rw [hsplit, e1, e2]; simp)

include hβ in
/-- Two sheets at a point of the core with one direction are one. -/
theorem distinct_sheets_coreBand {z w : ℝ × ℝ} (hz : z.1 = 1 ∨ z.1 = -1) (hw : w.1 = 1 ∨ w.1 = -1)
    (hzw : B.coreBand i z = B.coreBand i w) (hne : ∀ k : ℤ, w ≠ z + (0, (k : ℝ))) {s : ℝ}
    (hs : B.coreCurve i s = B.coreBand i z) (c d : ℝ) (hc : 0 < c) :
    inwardDirection (B.coreBand i) w ≠
      c • inwardDirection (B.coreBand i) z + d • curveVelocity (B.coreCurve i) s := by
  intro heq
  have hπ := Real.pi_ne_zero
  have hint : ∀ u v : ℝ, B.coreCurve i u = B.coreCurve i v → ∃ k : ℤ, v = u + k := fun u v h => by
    obtain ⟨-, -, k, hk⟩ := (B.torus_eq_iff _ _ _ _ _ _).1 h
    exact ⟨-k, mul_right_cancel₀ (b := 2 * π) (by positivity) (by push_cast; linarith)⟩
  obtain ⟨j, hj⟩ := hint s (edgeTime α β i z) (hs.trans (coreBand_edge_eq hβ hz))
  obtain ⟨n, hn⟩ := hint (edgeTime α β i z) (edgeTime α β i w)
    ((coreBand_edge_eq hβ hz).symm.trans (hzw.trans (coreBand_edge_eq hβ hw)))
  obtain ⟨r, e, he, hin⟩ := B.inwardDirection_coreBand hβ hz
  obtain ⟨r', e', he', hin'⟩ := B.inwardDirection_coreBand hβ hw
  rw [hin, hin', curveVelocity_coreCurve, hj, hn, hj, coreDeriv_add_int, coreDeriv_add_int,
    ← hj, ← hn, ← map_smul, ← map_smul, ← map_add] at heq
  have h2 := congrArg Prod.snd (B.coreDeriv_injective _ heq)
  simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, Complex.real_smul] at h2
  rw [← mul_assoc, ← Complex.ofReal_mul] at h2
  have hexp := congrArg Jordan.dir h2
  rw [Jordan.dir_ofReal_mul he', Jordan.dir_ofReal_mul (mul_pos hc he), Circle.exp_eq_exp] at hexp
  obtain ⟨m, hm⟩ := hexp
  have hk : (β i : ℝ) ≠ 0 := by exact_mod_cast (hβ i).ne'
  have hd : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast B.det i
  obtain ⟨x, θ⟩ := z
  obtain ⟨x', θ'⟩ := w
  simp only [edgeTime] at hn hm
  rw [hn, sheetAngle, sheetAngle] at hm
  by_cases hxx : x' = x
  · subst hxx
    field_simp at hm
    refine hne (-α i * m - a i * n) (Prod.ext (by simp) ?_)
    have h3 : (b i : ℝ) * n + m * β i = 0 := by
      have h4 : π * 2 * ((b i : ℝ) * n + m * β i) = 0 := by linear_combination (-1 / 2 : ℝ) * hm
      simpa [hπ] using h4
    refine mul_left_cancel₀ hk ?_
    simp only [Prod.snd_add]
    push_cast
    linear_combination hn + (α i : ℝ) * h3 - (n : ℝ) * hd
  · have hodd : ∀ p : ℤ, 2 * p + 1 ≠ 0 := fun p h => by omega
    rcases hw with h' | h' <;> rcases hz with h | h <;> simp only at h h' <;> subst h h'
    · exact hxx rfl
    · simp only [show ¬(-1 : ℝ) = 1 by norm_num, if_true, if_false] at hm
      field_simp at hm
      refine hodd (b i * n + m * β i) (Int.cast_inj (α := ℝ).1 ?_)
      have h4 : π * (2 * ((b i : ℝ) * n + m * β i) + 1) = 0 := by linear_combination (-1 / 2 : ℝ) * hm
      push_cast
      simpa [hπ] using h4
    · simp only [show ¬(-1 : ℝ) = 1 by norm_num, if_true, if_false] at hm
      field_simp at hm
      refine hodd (b i * n + m * β i - 1) (Int.cast_inj (α := ℝ).1 ?_)
      have h4 : π * (2 * ((b i : ℝ) * n + m * β i - 1) + 1) = 0 := by linear_combination (-1 / 2 : ℝ) * hm
      push_cast
      simpa [hπ] using h4
    · exact hxx rfl

include hβ in
/-- **The band of a core.** -/
theorem isBandMap_coreBand (hi : 2 ≤ β i) :
    IsBandMap (B.coreCurve i) (β i).natAbs (B.coreBand i) where
  two_le := by have := hβ i; omega
  knot_smooth := B.contMDiff_coreCurve i
  knot_period t := (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, rfl, 1, by push_cast; ring⟩
  knot_injective s r h := by
    obtain ⟨-, -, k, hk⟩ := (B.torus_eq_iff _ _ _ _ _ _).1 h
    exact ⟨-k, mul_right_cancel₀ (b := 2 * π) (by positivity) (by push_cast; linarith)⟩
  knot_immersed s h := by
    rw [curveVelocity_coreCurve] at h
    have := congrArg Prod.fst ((map_eq_zero_iff _ (B.coreDeriv_injective s)).1 h)
    simp [Real.pi_ne_zero] at this
  smooth := contMDiff_coreBand hβ
  period := coreBand_period hβ
  left_edge θ := (coreBand_edge hβ θ).1
  right_edge := ⟨_, fun θ => (coreBand_edge hβ θ).2⟩
  interior_injective z w hz hw h := by
    have hz' := abs_stripReparam_lt_one hz
    have hw' := abs_stripReparam_lt_one hw
    rw [coreBand_eq_chart hβ hz, coreBand_eq_chart hβ hw,
      B.chart_eq_iff hβ _ _ (cusp_loopCoord_mem hβ hz') (cusp_loopCoord_mem hβ hw')] at h
    obtain ⟨he, k, hk⟩ := h
    refine ⟨k, Prod.ext ?_ ?_⟩
    · simpa using strictMono_stripReparam.injective
        (loopCoord_injective hβ hw' hz' (cusp_injective he).symm)
    · simp only [bandFibre] at hk
      simp only [Prod.snd_add]
      exact mul_left_cancel₀ (b := w.2) (show (2 * π) ≠ 0 by positivity) (by linarith)
  interior_off z hz := by
    rintro ⟨t, ht⟩
    rw [coreBand_eq_chart hβ hz] at ht
    exact B.torus_zero_ne_chart hβ i _ _ (cusp_loopCoord_mem hβ (abs_stripReparam_lt_one hz)) ht
  immersed _ hz := B.injective_mfderiv_coreBand hβ hz
  spread s φ hφ hφv := B.spread_coreBand hβ hi s φ hφ hφv
  distinct_sheets z w hz hw hzw hne s hs c d hc :=
    B.distinct_sheets_coreBand hβ hz hw hzw hne hs c d hc

end Manifold3.SeifertBlocks

end
