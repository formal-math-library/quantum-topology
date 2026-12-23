/-
The lift of one parametrisation of a band through another.
-/
import Canon.Lemmas.Skein.SameBands.Components
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The lift of one parametrisation of a band through another

Let `b i` and `b' i'` be bands of two families of annuli and Möbius bands
(`Skein.IsTwistedBandFamily`), the first band lying in the second.  A *strip lift*
(`Skein.IsStripLift`) is a continuous map `ψ` of the strip `ℝ × [-1, 1]` into itself with
`b' i' (ψ p) = b i p`: it expresses the first parametrisation through the second.

The strip is simply connected, so a strip lift exists, with any prescribed value at one point.
It is built from the angle of a point of the second band, its first parameter modulo `2π`
(`Skein.bandAngle`): the angle of `b i p` is a continuous map of the strip to the circle and
lifts to a real function, the first coordinate of `ψ`; the second coordinate is then determined.
A strip lift is smooth up to the edges of the strip, with invertible derivative, and two strip
lifts which agree at one point agree everywhere.

## Main definitions

* `Skein.bandAngle b i x`: the first parameter, modulo `2π`, of a point `x` of the `i`-th band.
* `Skein.IsStripLift b b' i i' ψ`: the map `ψ` lifts `b i` through `b' i'` on the strip.

## Main results

* `Skein.IsTwistedBandFamily.exists_isStripLift`: strip lifts exist.
* `Skein.IsStripLift.exists_local`: near each point of the strip a strip lift agrees, on the
  strip, with a smooth map with injective derivative.
* `Skein.IsStripLift.contDiffOn`: a strip lift is smooth on the strip.
* `Skein.IsStripLift.eqOn`: two strip lifts which agree at a point of the strip agree on it.
* `Skein.bandDeck b i k`: going `k` times around the `i`-th band, on the parameters.
* `Skein.IsStripLift.exists_deck`, `Skein.IsStripLift.exists_deck_sign`: a strip lift commutes
  with going around the bands; between two parametrisations of the same band, once around is once
  around, in one of the two directions.
* `Skein.IsStripLift.exists_inverse`: between two parametrisations of the same band, a strip
  lift is a bijection of the strip, with the strip lift in the other direction as its inverse.
* `Skein.IsStripLift.abs_snd_eq_one_iff`, `Skein.IsStripLift.exists_edge_sign`: edges go to
  edges, in the same or in the opposite order.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-! ### The strip -/

/-- The projection of the plane onto the strip `ℝ × [-1, 1]` along the second coordinate. -/
def clampStrip (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, max (-1) (min 1 p.2))

/-- The projection onto the strip is continuous. -/
theorem continuous_clampStrip : Continuous clampStrip := by
  unfold clampStrip
  fun_prop

/-- The projection onto the strip takes its values in the strip. -/
theorem abs_clampStrip_snd_le (p : ℝ × ℝ) : |(clampStrip p).2| ≤ 1 := by
  show |max (-1) (min 1 p.2)| ≤ 1
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The projection onto the strip fixes the points of the strip. -/
theorem clampStrip_of_abs_le {p : ℝ × ℝ} (hp : |p.2| ≤ 1) : clampStrip p = p := by
  rw [abs_le] at hp
  show (p.1, max (-1) (min 1 p.2)) = p
  rw [min_eq_right hp.2, max_eq_right hp.1]

/-- The strip `ℝ × [-1, 1]` is connected. -/
theorem isPreconnected_closedStrip : IsPreconnected (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) :=
  isPreconnected_univ.prod isPreconnected_Icc

/-! ### The angle of a point of a band -/

section angle

variable {M : Type*} {n : ℕ}

/-- The angle of a point `x` of the `i`-th band of a family: the first parameter `s`, modulo
`2π`, of a point `(s, u)` of the strip with `b i (s, u) = x`; zero if `x` is not in the band. -/
def bandAngle (b : Fin n → ℝ × ℝ → M) (i : Fin n) (x : M) : Real.Angle :=
  open Classical in
  if h : ∃ p : ℝ × ℝ, |p.2| ≤ 1 ∧ b i p = x then ((h.choose.1 : ℝ) : Real.Angle) else 0

/-- The map `ψ` of the plane is a **strip lift** of the band `b i` through the band `b' i'`: it
is continuous on the strip `ℝ × [-1, 1]`, maps the strip into itself, and the point of the
second band with parameters `ψ p` is the point of the first band with parameters `p`. -/
def IsStripLift {n' : ℕ} (b : Fin n → ℝ × ℝ → M) (b' : Fin n' → ℝ × ℝ → M) (i : Fin n)
    (i' : Fin n') (ψ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContinuousOn ψ (univ ×ˢ Icc (-1 : ℝ) 1) ∧
    ∀ p : ℝ × ℝ, |p.2| ≤ 1 → |(ψ p).2| ≤ 1 ∧ b' i' (ψ p) = b i p

end angle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

variable {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

/-- The angle of the point of parameters `(s, u)` of a band is `s` modulo `2π`. -/
theorem IsTwistedBandFamily.bandAngle_apply (hb : IsTwistedBandFamily I b) (i : Fin n)
    {p : ℝ × ℝ} (hp : |p.2| ≤ 1) : bandAngle b i (b i p) = ((p.1 : ℝ) : Real.Angle) := by
  have hex : ∃ q : ℝ × ℝ, |q.2| ≤ 1 ∧ b i q = b i p := ⟨p, hp, rfl⟩
  unfold bandAngle
  rw [dif_pos hex]
  obtain ⟨hq1, hq2⟩ := hex.choose_spec
  obtain ⟨-, k, hk, -⟩ := hb.eq_and_exists_int_of_apply_eq (i := i) (j := i) (s := hex.choose.1)
    (u := hex.choose.2) (s' := p.1) (u' := p.2) hq1 hp hq2
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact ⟨-k, by rw [hk]; push_cast; ring⟩

/-- The angle is a continuous function on a band. -/
theorem IsTwistedBandFamily.continuousOn_bandAngle (hb : IsTwistedBandFamily I b) (i : Fin n) :
    ContinuousOn (bandAngle b i) (band b i) := by
  rintro x ⟨p₀, ⟨-, hp₀⟩, rfl⟩
  have hp₀' : |p₀.2| ≤ 1 := abs_le.2 hp₀
  intro W hW
  rw [hb.bandAngle_apply i hp₀'] at hW
  have hN : {q : ℝ × ℝ | ((q.1 : ℝ) : Real.Angle) ∈ W} ∈ 𝓝 p₀ :=
    (Real.Angle.continuous_coe.comp continuous_fst).continuousAt.preimage_mem_nhds hW
  obtain ⟨V, hV, hVN⟩ := hb.exists_nhds_forall_exists i hp₀' hN
  rw [Filter.mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨V, hV, ?_⟩
  rintro x ⟨hxV, hxb⟩
  obtain ⟨q, hqN, hq1, rfl⟩ := hVN x hxV hxb
  show bandAngle b i (b i q) ∈ W
  rw [hb.bandAngle_apply i hq1]
  exact hqN

/-- **The angle in the second band lifts to a real function on the plane.**  If the `i`-th band
of `b` lies in the `i'`-th band of `b'`, there is a continuous real function `σ` on the plane
whose value at each point `p` of the strip is, modulo `2π`, the angle in the second band of the
point `b i p`; its value at one point of the strip may be prescribed. -/
theorem IsTwistedBandFamily.exists_angleLift (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i ⊆ band b' i')
    {p₀ p₀' : ℝ × ℝ} (hp₀ : |p₀.2| ≤ 1) (hp₀' : |p₀'.2| ≤ 1) (h0 : b i p₀ = b' i' p₀') :
    ∃ σ : ℝ × ℝ → ℝ, Continuous σ ∧ σ p₀ = p₀'.1 ∧
      ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ((σ p : ℝ) : Real.Angle) = bandAngle b' i' (b i p) := by
  have hmem : ∀ p : ℝ × ℝ, b i (clampStrip p) ∈ band b' i' := fun p =>
    h ⟨clampStrip p, ⟨mem_univ _, abs_le.1 (abs_clampStrip_snd_le p)⟩, rfl⟩
  have hcont : Continuous fun p : ℝ × ℝ => bandAngle b' i' (b i (clampStrip p)) := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have h1 : ContinuousWithinAt (bandAngle b' i') (band b' i') (b i (clampStrip p)) :=
      hb'.continuousOn_bandAngle i' _ (hmem p)
    exact h1.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨((hb.continuous i).comp continuous_clampStrip).continuousAt, Eventually.of_forall hmem⟩)
  set f : C(ℝ × ℝ, Real.Angle) := ⟨_, hcont⟩ with hf
  have he : ((p₀'.1 : ℝ) : Real.Angle) = f p₀ := by
    show _ = bandAngle b' i' (b i (clampStrip p₀))
    rw [clampStrip_of_abs_le hp₀, h0, hb'.bandAngle_apply i' hp₀']
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (2 * Real.pi)).existsUnique_continuousMap_lifts f p₀ p₀'.1 he
  refine ⟨F, F.continuous, hF0, fun p hp => ?_⟩
  have h2 := congrFun hF p
  simp only [Function.comp_apply] at h2
  rw [show ((F p : ℝ) : Real.Angle) = f p from h2]
  show bandAngle b' i' (b i (clampStrip p)) = _
  rw [clampStrip_of_abs_le hp]

/-- **Strip lifts exist.**  If the `i`-th band of `b` lies in the `i'`-th band of `b'` and
`b i p₀ = b' i' p₀'` for two points of the strip, there is a strip lift of `b i` through `b' i'`
which sends `p₀` to `p₀'`. -/
theorem IsTwistedBandFamily.exists_isStripLift (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i ⊆ band b' i')
    {p₀ p₀' : ℝ × ℝ} (hp₀ : |p₀.2| ≤ 1) (hp₀' : |p₀'.2| ≤ 1) (h0 : b i p₀ = b' i' p₀') :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, IsStripLift b b' i i' ψ ∧ ψ p₀ = p₀' := by
  obtain ⟨σ, hσc, hσ0, hσ⟩ := hb.exists_angleLift hb' h hp₀ hp₀' h0
  -- the second coordinate is determined by the first
  have hex : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ∃ u : ℝ, |u| ≤ 1 ∧ b' i' (σ p, u) = b i p := by
    intro p hp
    obtain ⟨q, ⟨-, hq⟩, hqp⟩ := h ⟨p, ⟨mem_univ _, abs_le.1 hp⟩, rfl⟩
    have hq' : |q.2| ≤ 1 := abs_le.2 hq
    have h1 := hσ p hp
    rw [← hqp, hb'.bandAngle_apply i' hq', Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨windSign b' i' k * q.2, by rw [abs_windSign_mul]; exact hq', ?_⟩
    have h2 := hb'.apply_add_int_mul i' k q.1 (windSign b' i' k * q.2)
    rw [← mul_assoc (windSign b' i' k), windSign_mul_self, one_mul] at h2
    rw [← hqp, ← h2]
    congr 2
    linarith
  set υ : ℝ × ℝ → ℝ := fun p => Classical.epsilon fun u : ℝ => |u| ≤ 1 ∧ b' i' (σ p, u) = b i p
    with hυ
  have hυs : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → |υ p| ≤ 1 ∧ b' i' (σ p, υ p) = b i p := fun p hp =>
    Classical.epsilon_spec (hex p hp)
  set ψ : ℝ × ℝ → ℝ × ℝ := fun p => (σ p, υ p) with hψ
  have hlift : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → |(ψ p).2| ≤ 1 ∧ b' i' (ψ p) = b i p := hυs
  -- near each point of the strip, `ψ` is a local transition
  have hloc : ∀ p₁ : ℝ × ℝ, |p₁.2| ≤ 1 → ∃ θ : ℝ × ℝ → ℝ × ℝ, ContinuousAt θ p₁ ∧
      ψ =ᶠ[𝓝[univ ×ˢ Icc (-1 : ℝ) 1] p₁] θ ∧ ψ p₁ = θ p₁ := by
    intro p₁ hp₁
    obtain ⟨h1, h2⟩ := hlift p₁ hp₁
    obtain ⟨θ, hθ, hθ0, hev, -⟩ := hb.exists_transition hb' h hp₁ h1 h2.symm
    have hθc : ContinuousAt θ p₁ := hθ.continuousAt
    refine ⟨θ, hθc, ?_, hθ0.symm⟩
    have hclose : ∀ᶠ p in 𝓝 p₁, |σ p - (θ p).1| < Real.pi := by
      have hc : ContinuousAt (fun p => σ p - (θ p).1) p₁ :=
        hσc.continuousAt.sub (continuous_fst.continuousAt.comp hθc)
      have h3 : σ p₁ - (θ p₁).1 = 0 := by rw [hθ0]; simp [hψ]
      have h4 : Metric.ball (0 : ℝ) Real.pi ∈ 𝓝 (σ p₁ - (θ p₁).1) := by
        rw [h3]
        exact Metric.ball_mem_nhds _ Real.pi_pos
      filter_upwards [hc.preimage_mem_nhds h4] with p hp
      simpa [Real.dist_eq] using hp
    filter_upwards [nhdsWithin_le_nhds hev, nhdsWithin_le_nhds hclose, self_mem_nhdsWithin]
      with p hp hpc hpS
    have hp1 : |p.2| ≤ 1 := abs_le.2 hpS.2
    obtain ⟨h5, h6⟩ := hp hp1
    obtain ⟨h7, h8⟩ := hlift p hp1
    obtain ⟨-, k, hk1, hk2⟩ := hb'.eq_and_exists_int_of_apply_eq (i := i') (j := i') (s := (θ p).1)
      (u := (θ p).2) (s' := σ p) (u' := υ p) h5 h7 (h6.trans h8.symm)
    have hk0 : k = 0 := by
      by_contra hne
      have h9 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h10 : |(k : ℝ)| * (2 * Real.pi) < Real.pi := by
        have : σ p - (θ p).1 = k * (2 * Real.pi) := by rw [hk1]; ring
        rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hpc
        exact hpc
      nlinarith [Real.pi_pos]
    rw [hk0] at hk1 hk2
    rw [windSign_zero, one_mul] at hk2
    ext
    · show σ p = (θ p).1
      rw [hk1]; simp
    · exact hk2
  refine ⟨ψ, ⟨?_, hlift⟩, ?_⟩
  · rintro p₁ ⟨-, hp₁⟩
    obtain ⟨θ, hθc, hev, h0'⟩ := hloc p₁ (abs_le.2 hp₁)
    exact hθc.continuousWithinAt.congr_of_eventuallyEq hev h0'
  · obtain ⟨h1, h2⟩ := hlift p₀ hp₀
    obtain ⟨-, k, hk1, hk2⟩ := hb'.eq_and_exists_int_of_apply_eq (i := i') (j := i') (s := σ p₀)
      (u := υ p₀) (s' := p₀'.1) (u' := p₀'.2) h1 hp₀' (h2.trans h0)
    have hk0 : k = 0 := by
      have h3 : (k : ℝ) * (2 * Real.pi) = 0 := by rw [hσ0] at hk1; linarith
      have h4 : (k : ℝ) = 0 := by
        rcases mul_eq_zero.1 h3 with h | h
        · exact h
        · exact absurd h (by positivity)
      exact_mod_cast h4
    rw [hk0, windSign_zero, one_mul] at hk2
    ext
    · exact hσ0
    · exact hk2.symm

namespace IsStripLift

variable {i : Fin n} {i' : Fin n'} {ψ : ℝ × ℝ → ℝ × ℝ}

omit [TopologicalSpace M] [T2Space M] in
/-- A strip lift maps the strip into itself. -/
theorem abs_snd_le (hψ : IsStripLift b b' i i' ψ) {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    |(ψ p).2| ≤ 1 :=
  (hψ.2 p hp).1

omit [TopologicalSpace M] [T2Space M] in
/-- A strip lift expresses the first parametrisation through the second. -/
theorem apply_eq (hψ : IsStripLift b b' i i' ψ) {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    b' i' (ψ p) = b i p :=
  (hψ.2 p hp).2

/-- **The local form of a strip lift.**  Near each point `p₀` of the strip, a strip lift agrees
on the strip with a map `θ` of the plane which is smooth at `p₀` and has injective derivative
there. -/
theorem exists_local (hψ : IsStripLift b b' i i' ψ) (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') (h : band b i ⊆ band b' i') {p₀ : ℝ × ℝ}
    (hp₀ : |p₀.2| ≤ 1) :
    ∃ θ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ θ p₀ ∧ Function.Injective (fderiv ℝ θ p₀) ∧
      ψ =ᶠ[𝓝[univ ×ˢ Icc (-1 : ℝ) 1] p₀] θ ∧ ψ p₀ = θ p₀ := by
  obtain ⟨θ, hθ, hθ0, hev, hinj⟩ :=
    hb.exists_transition hb' h hp₀ (hψ.abs_snd_le hp₀) (hψ.apply_eq hp₀).symm
  refine ⟨θ, hθ, hinj, ?_, hθ0.symm⟩
  have hθc : ContinuousAt θ p₀ := hθ.continuousAt
  have hS : p₀ ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) := ⟨mem_univ _, abs_le.1 hp₀⟩
  have hclose : ∀ᶠ p in 𝓝[univ ×ˢ Icc (-1 : ℝ) 1] p₀, |(ψ p).1 - (θ p).1| < Real.pi := by
    have hc : ContinuousWithinAt (fun p => (ψ p).1 - (θ p).1) (univ ×ˢ Icc (-1 : ℝ) 1) p₀ :=
      (continuous_fst.continuousAt.comp_continuousWithinAt (hψ.1 p₀ hS)).sub
        (continuous_fst.continuousAt.comp hθc).continuousWithinAt
    have h3 : (ψ p₀).1 - (θ p₀).1 = 0 := by rw [hθ0]; simp
    have h4 : Metric.ball (0 : ℝ) Real.pi ∈ 𝓝 ((ψ p₀).1 - (θ p₀).1) := by
      rw [h3]
      exact Metric.ball_mem_nhds _ Real.pi_pos
    filter_upwards [hc.preimage_mem_nhdsWithin h4] with p hp
    simpa [Real.dist_eq] using hp
  filter_upwards [nhdsWithin_le_nhds hev, hclose, self_mem_nhdsWithin] with p hp hpc hpS
  have hp1 : |p.2| ≤ 1 := abs_le.2 hpS.2
  obtain ⟨h5, h6⟩ := hp hp1
  obtain ⟨-, k, hk1, hk2⟩ := hb'.eq_and_exists_int_of_apply_eq (i := i') (j := i') (s := (θ p).1)
    (u := (θ p).2) (s' := (ψ p).1) (u' := (ψ p).2) h5 (hψ.abs_snd_le hp1)
    (h6.trans (hψ.apply_eq hp1).symm)
  have hk0 : k = 0 := by
    by_contra hne
    have h9 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h10 : |(k : ℝ)| * (2 * Real.pi) < Real.pi := by
      have : (ψ p).1 - (θ p).1 = k * (2 * Real.pi) := by rw [hk1]; ring
      rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hpc
      exact hpc
    nlinarith [Real.pi_pos]
  rw [hk0] at hk1 hk2
  rw [windSign_zero, one_mul] at hk2
  ext
  · rw [hk1]; simp
  · exact hk2

/-- **A strip lift is smooth on the strip**, up to its edges. -/
theorem contDiffOn (hψ : IsStripLift b b' i i' ψ) (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') (h : band b i ⊆ band b' i') :
    ContDiffOn ℝ ∞ ψ (univ ×ˢ Icc (-1 : ℝ) 1) := by
  rintro p₀ ⟨-, hp₀⟩
  obtain ⟨θ, hθ, -, hev, h0⟩ := hψ.exists_local hb hb' h (abs_le.2 hp₀)
  exact hθ.contDiffWithinAt.congr_of_eventuallyEq hev h0

/-- **Uniqueness of strip lifts.**  Two strip lifts of the same band through the same band which
agree at one point of the strip agree on the strip. -/
theorem eqOn {ψ₁ ψ₂ : ℝ × ℝ → ℝ × ℝ} (h₁ : IsStripLift b b' i i' ψ₁)
    (h₂ : IsStripLift b b' i i' ψ₂) (hb' : IsTwistedBandFamily I b') {p₀ : ℝ × ℝ}
    (hp₀ : |p₀.2| ≤ 1) (h0 : ψ₁ p₀ = ψ₂ p₀) : EqOn ψ₁ ψ₂ (univ ×ˢ Icc (-1 : ℝ) 1) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the difference of the first coordinates is an integer multiple of `2π`
  have hk : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ∃ k : ℤ, (ψ₂ p).1 = (ψ₁ p).1 + k * (2 * Real.pi) ∧
      (ψ₂ p).2 = windSign b' i' k * (ψ₁ p).2 := fun p hp =>
    (hb'.eq_and_exists_int_of_apply_eq (i := i') (j := i') (s := (ψ₁ p).1) (u := (ψ₁ p).2) (s' := (ψ₂ p).1)
      (u' := (ψ₂ p).2) (h₁.abs_snd_le hp) (h₂.abs_snd_le hp)
      ((h₁.apply_eq hp).trans (h₂.apply_eq hp).symm)).2
  set d : ℝ × ℝ → ℝ := fun p => ((ψ₂ p).1 - (ψ₁ p).1) / (2 * Real.pi) with hd
  have hdc : ContinuousOn d (univ ×ˢ Icc (-1 : ℝ) 1) :=
    ((continuous_fst.comp_continuousOn h₂.1).sub (continuous_fst.comp_continuousOn h₁.1)).div_const _
  have hdint : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ∃ k : ℤ, d p = k := by
    intro p hp
    obtain ⟨k, hk1, -⟩ := hk p hp
    refine ⟨k, ?_⟩
    simp only [hd]
    rw [hk1]
    field_simp
    ring
  have hd0 : d p₀ = 0 := by simp [hd, h0]
  have hS₀ : p₀ ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) := ⟨mem_univ _, abs_le.1 hp₀⟩
  have hdzero : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → d p = 0 := by
    intro p hp
    have hS : p ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) := ⟨mem_univ _, abs_le.1 hp⟩
    obtain ⟨k, hkp⟩ := hdint p hp
    by_contra hne
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hkp)
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    -- an intermediate value which is not an integer
    rcases lt_or_gt_of_ne hk0 with hneg | hpos
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      have hmem : (-(1 / 2) : ℝ) ∈ Icc (d p) (d p₀) := by
        rw [hkp, hd0]
        constructor <;> linarith
      obtain ⟨q, hq, hqd⟩ := isPreconnected_closedStrip.intermediate_value hS hS₀ hdc hmem
      obtain ⟨m, hm⟩ := hdint q (abs_le.2 hq.2)
      rw [hm] at hqd
      have h2 : (2 * m + 1 : ℤ) = 0 := by
        have : (2 * (m : ℝ) + 1) = 0 := by linarith
        exact_mod_cast this
      omega
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hpos
      have hmem : ((1 / 2) : ℝ) ∈ Icc (d p₀) (d p) := by
        rw [hkp, hd0]
        constructor <;> linarith
      obtain ⟨q, hq, hqd⟩ := isPreconnected_closedStrip.intermediate_value hS₀ hS hdc hmem
      obtain ⟨m, hm⟩ := hdint q (abs_le.2 hq.2)
      rw [hm] at hqd
      have h2 : (2 * m - 1 : ℤ) = 0 := by
        have : (2 * (m : ℝ) - 1) = 0 := by linarith
        exact_mod_cast this
      omega
  rintro p ⟨-, hp⟩
  have hp1 : |p.2| ≤ 1 := abs_le.2 hp
  obtain ⟨k, hk1, hk2⟩ := hk p hp1
  have hk0 : k = 0 := by
    have h1 := hdzero p hp1
    simp only [hd] at h1
    rw [hk1] at h1
    have h2 : (k : ℝ) * (2 * Real.pi) / (2 * Real.pi) = k := by field_simp
    have h3 : (k : ℝ) = 0 := by
      rw [← h2, ← h1]
      ring
    exact_mod_cast h3
  rw [hk0] at hk1 hk2
  rw [windSign_zero, one_mul] at hk2
  ext
  · rw [hk1]; simp
  · exact hk2.symm

end IsStripLift

/-! ### Going around a band, on parameters -/

section deck

variable {M : Type*} {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : Fin n)

/-- Going `k` times around the `i`-th band, on the parameters: the first parameter increases by
`2πk` and the second is multiplied by the sign `Skein.windSign b i k`. -/
def bandDeck (k : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + k * (2 * Real.pi), windSign b i k * p.2)

/-- Going zero times around changes nothing. -/
@[simp]
theorem bandDeck_zero (p : ℝ × ℝ) : bandDeck b i 0 p = p := by
  simp [bandDeck]

/-- Going around `k + l` times is going around `l` times and then `k` times. -/
theorem bandDeck_add (k l : ℤ) (p : ℝ × ℝ) :
    bandDeck b i (k + l) p = bandDeck b i k (bandDeck b i l p) := by
  simp only [bandDeck, windSign_add]
  ext
  · push_cast; ring
  · simp only; ring

/-- Going around a band does not change the absolute value of the second parameter. -/
@[simp]
theorem abs_bandDeck_snd (k : ℤ) (p : ℝ × ℝ) : |(bandDeck b i k p).2| = |p.2| :=
  abs_windSign_mul b i k p.2

/-- Going around a band is a continuous map of the plane. -/
theorem continuous_bandDeck (k : ℤ) : Continuous (bandDeck b i k) := by
  unfold bandDeck
  fun_prop

/-- Going around a band different numbers of times gives different parameters. -/
theorem eq_of_bandDeck_eq {k l : ℤ} {p : ℝ × ℝ} (h : bandDeck b i k p = bandDeck b i l p) :
    k = l := by
  have h1 := congrArg Prod.fst h
  simp only [bandDeck] at h1
  have h2 : ((k : ℝ) - l) * (2 * Real.pi) = 0 := by linarith
  have h3 : (k : ℝ) - l = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd h (by positivity)
  have h4 : (k : ℝ) = l := by linarith
  exact_mod_cast h4

end deck

/-- Going around a band does not change the point of the band. -/
theorem IsTwistedBandFamily.apply_bandDeck (hb : IsTwistedBandFamily I b) (i : Fin n) (k : ℤ)
    (p : ℝ × ℝ) : b i (bandDeck b i k p) = b i p := by
  show b i (p.1 + k * (2 * Real.pi), windSign b i k * p.2) = b i p
  rw [hb.apply_add_int_mul, ← mul_assoc, windSign_mul_self, one_mul]

/-- Two points of the strip with the same image in a band differ by going around the band. -/
theorem IsTwistedBandFamily.exists_bandDeck_eq (hb : IsTwistedBandFamily I b) {i : Fin n}
    {p q : ℝ × ℝ} (hp : |p.2| ≤ 1) (hq : |q.2| ≤ 1) (h : b i p = b i q) :
    ∃ k : ℤ, q = bandDeck b i k p := by
  obtain ⟨-, k, hk1, hk2⟩ := hb.eq_and_exists_int_of_apply_eq (i := i) (j := i) (s := p.1) (u := p.2)
    (s' := q.1) (u' := q.2) hp hq h
  exact ⟨k, Prod.ext hk1 hk2⟩

/-- Going around a band is a strip lift of the band through itself. -/
theorem IsTwistedBandFamily.isStripLift_bandDeck (hb : IsTwistedBandFamily I b) (i : Fin n)
    (k : ℤ) : IsStripLift b b i i (bandDeck b i k) :=
  ⟨(continuous_bandDeck b i k).continuousOn, fun p hp =>
    ⟨by rw [abs_bandDeck_snd]; exact hp, hb.apply_bandDeck i k p⟩⟩

namespace IsStripLift

variable {i : Fin n} {i' : Fin n'} {ψ : ℝ × ℝ → ℝ × ℝ}

omit [TopologicalSpace M] [T2Space M] in
/-- The composite of two strip lifts is a strip lift. -/
theorem comp {n'' : ℕ} {b'' : Fin n'' → ℝ × ℝ → M} {i'' : Fin n''} {φ : ℝ × ℝ → ℝ × ℝ}
    (hψ : IsStripLift b b' i i' ψ) (hφ : IsStripLift b' b'' i' i'' φ) :
    IsStripLift b b'' i i'' (φ ∘ ψ) := by
  refine ⟨hφ.1.comp hψ.1 fun p hp => ⟨mem_univ _, abs_le.1 (hψ.abs_snd_le (abs_le.2 hp.2))⟩,
    fun p hp => ⟨hφ.abs_snd_le (hψ.abs_snd_le hp), ?_⟩⟩
  rw [Function.comp_apply, hφ.apply_eq (hψ.abs_snd_le hp), hψ.apply_eq hp]

/-- Two strip lifts of the same band through the same band differ by going around the second
band a fixed number of times. -/
theorem exists_bandDeck_comp {ψ₁ ψ₂ : ℝ × ℝ → ℝ × ℝ} (h₁ : IsStripLift b b' i i' ψ₁)
    (h₂ : IsStripLift b b' i i' ψ₂) (hb' : IsTwistedBandFamily I b') :
    ∃ k : ℤ, ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ₂ p = bandDeck b' i' k (ψ₁ p) := by
  have h0 : |((0 : ℝ), (0 : ℝ)).2| ≤ 1 := by simp
  obtain ⟨k, hk⟩ := hb'.exists_bandDeck_eq (h₁.abs_snd_le h0) (h₂.abs_snd_le h0)
    ((h₁.apply_eq h0).trans (h₂.apply_eq h0).symm)
  refine ⟨k, fun p hp => ?_⟩
  exact (h₂.eqOn (h₁.comp (hb'.isStripLift_bandDeck i' k)) hb' h0 hk)
    ⟨mem_univ _, abs_le.1 hp⟩

/-- **A strip lift commutes with going around the bands**: going once around the first band
corresponds to going a fixed number `k` of times around the second. -/
theorem exists_deck (hψ : IsStripLift b b' i i' ψ) (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') :
    ∃ k : ℤ, ∀ (j : ℤ) (p : ℝ × ℝ), |p.2| ≤ 1 →
      ψ (bandDeck b i j p) = bandDeck b' i' (k * j) (ψ p) := by
  obtain ⟨k, hk⟩ := hψ.exists_bandDeck_comp ((hb.isStripLift_bandDeck i 1).comp hψ) hb'
  refine ⟨k, fun j => ?_⟩
  induction j using Int.induction_on with
  | zero => intro p _; simp
  | succ j ih =>
    intro p hp
    have h1 : |(bandDeck b i j p).2| ≤ 1 := by rw [abs_bandDeck_snd]; exact hp
    have h2 := hk (bandDeck b i j p) h1
    rw [Function.comp_apply, ← bandDeck_add, ih p hp, ← bandDeck_add] at h2
    rw [add_comm, h2]
    congr 1
    ring
  | pred j ih =>
    intro p hp
    have h1 : |(bandDeck b i (-j - 1) p).2| ≤ 1 := by rw [abs_bandDeck_snd]; exact hp
    have h2 := hk (bandDeck b i (-j - 1) p) h1
    rw [Function.comp_apply, ← bandDeck_add] at h2
    have e1 : (1 : ℤ) + (-j - 1) = -j := by ring
    rw [e1, ih p hp] at h2
    have h3 := congrArg (bandDeck b' i' (-k)) h2
    rw [← bandDeck_add, ← bandDeck_add, neg_add_cancel, bandDeck_zero] at h3
    rw [← h3]
    congr 1
    ring

/-- **A strip lift between two parametrisations of the same band has an inverse**, the strip
lift in the other direction. -/
theorem exists_inverse (hψ : IsStripLift b b' i i' ψ) (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') (h : band b i = band b' i') :
    ∃ φ : ℝ × ℝ → ℝ × ℝ, IsStripLift b' b i' i φ ∧ (∀ p : ℝ × ℝ, |p.2| ≤ 1 → φ (ψ p) = p) ∧
      ∀ q : ℝ × ℝ, |q.2| ≤ 1 → ψ (φ q) = q := by
  have h0 : |((0 : ℝ), (0 : ℝ)).2| ≤ 1 := by simp
  obtain ⟨φ, hφ, hφ0⟩ := hb'.exists_isStripLift hb h.symm.subset (hψ.abs_snd_le h0) h0
    (hψ.apply_eq h0)
  refine ⟨φ, hφ, fun p hp => ?_, fun q hq => ?_⟩
  · have h1 := (hψ.comp hφ).eqOn (hb.isStripLift_bandDeck i 0) hb h0
      (by rw [Function.comp_apply, hφ0, bandDeck_zero]) ⟨mem_univ _, abs_le.1 hp⟩
    rwa [Function.comp_apply, bandDeck_zero] at h1
  · have h1 := (hφ.comp hψ).eqOn (hb'.isStripLift_bandDeck i' 0) hb' (hψ.abs_snd_le h0)
      (by rw [Function.comp_apply, hφ0, bandDeck_zero]) ⟨mem_univ _, abs_le.1 hq⟩
    rwa [Function.comp_apply, bandDeck_zero] at h1

/-- **A strip lift between two parametrisations of the same band goes once around**: going once
around the first band corresponds to going once around the second, in one of the two
directions. -/
theorem exists_deck_sign (hψ : IsStripLift b b' i i' ψ) (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') (h : band b i = band b' i') :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧ ∀ (j : ℤ) (p : ℝ × ℝ), |p.2| ≤ 1 →
      ψ (bandDeck b i j p) = bandDeck b' i' (κ * j) (ψ p) := by
  obtain ⟨k, hk⟩ := hψ.exists_deck hb hb'
  obtain ⟨φ, hφ, -, hφψ⟩ := hψ.exists_inverse hb hb' h
  refine ⟨k, ?_, hk⟩
  have h0 : |((0 : ℝ), (0 : ℝ)).2| ≤ 1 := by simp
  set q₀ := ψ (0, 0) with hq₀
  have hq₀' : |q₀.2| ≤ 1 := hψ.abs_snd_le h0
  have hq₁ : |(bandDeck b' i' 1 q₀).2| ≤ 1 := by rw [abs_bandDeck_snd]; exact hq₀'
  have hp₁ : |(φ (bandDeck b' i' 1 q₀)).2| ≤ 1 := hφ.abs_snd_le hq₁
  have h1 : b i (0, 0) = b i (φ (bandDeck b' i' 1 q₀)) := by
    rw [hφ.apply_eq hq₁, hb'.apply_bandDeck, hq₀, hψ.apply_eq h0]
  obtain ⟨j, hj⟩ := hb.exists_bandDeck_eq h0 hp₁ h1
  have h2 := hφψ _ hq₁
  rw [hj, hk j _ h0] at h2
  have h3 : k * j = 1 := eq_of_bandDeck_eq b' i' h2
  exact Int.eq_one_or_neg_one_of_mul_eq_one h3

/-- A strip lift between two parametrisations of the same band maps the edges of the strip to
the edges and the open strip to the open strip. -/
theorem abs_snd_eq_one_iff (hψ : IsStripLift b b' i i' ψ) (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') (h : band b i = band b' i') {p : ℝ × ℝ}
    (hp : |p.2| ≤ 1) : |(ψ p).2| = 1 ↔ |p.2| = 1 := by
  constructor
  · intro h1
    exact hb'.abs_eq_one_of_apply_eq hb h.symm h1 hp (hψ.apply_eq hp)
  · intro h1
    exact hb.abs_eq_one_of_apply_eq hb' h h1 (hψ.abs_snd_le hp) (hψ.apply_eq hp).symm

/-- **A strip lift between two parametrisations of the same band maps the two edges of the strip
to the two edges**, in the same or in the opposite order. -/
theorem exists_edge_sign (hψ : IsStripLift b b' i i' ψ) (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') (h : band b i = band b' i') :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ s : ℝ, (ψ (s, 1)).2 = e ∧ (ψ (s, -1)).2 = -e := by
  have hval : ∀ c : ℝ, |c| = 1 → ∀ s, (ψ (s, c)).2 = 1 ∨ (ψ (s, c)).2 = -1 := fun c hc s =>
    (abs_eq (by norm_num)).1 ((hψ.abs_snd_eq_one_iff hb hb' h (p := (s, c)) hc.le).2 hc)
  have hconst : ∀ c : ℝ, |c| = 1 → ∀ s, (ψ (s, c)).2 = (ψ (0, c)).2 := by
    intro c hc s
    have hline : ContinuousOn (fun x : ℝ => (ψ (x, c)).2) (uIcc 0 s) :=
      (continuous_snd.comp_continuousOn hψ.1).comp
        (by fun_prop : Continuous fun x : ℝ => (x, c)).continuousOn
        fun x _ => ⟨mem_univ _, abs_le.1 hc.le⟩
    by_contra hne
    have h0 : (0 : ℝ) ∈ uIcc ((ψ (0, c)).2) ((ψ (s, c)).2) := by
      rcases hval c hc s with h1 | h1 <;> rcases hval c hc 0 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2, mem_uIcc]
        norm_num
      · rw [h1, h2, mem_uIcc]
        norm_num
      · exact absurd (h1.trans h2.symm) hne
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hline h0
    rcases hval c hc x with h1 | h1 <;>
    · simp only at hx
      rw [h1] at hx
      norm_num at hx
  obtain ⟨φ, hφ, -, hφψ⟩ := hψ.exists_inverse hb hb' h
  have hne : (ψ (0, -1)).2 ≠ (ψ (0, 1)).2 := by
    intro heq
    obtain ⟨e, he_def⟩ : ∃ e, (ψ (0, -1)).2 = e := ⟨_, rfl⟩
    have he : e = 1 ∨ e = -1 := he_def ▸ hval (-1) (by simp) 0
    rw [he_def] at heq
    have he1 : |((0 : ℝ), -e).2| ≤ 1 := by
      rcases he with h1 | h1 <;> rw [h1] <;> simp
    -- the point `(0, -e)` of the edge is not reached
    set p := φ (0, -e) with hp
    have hp1 : |p.2| ≤ 1 := hφ.abs_snd_le he1
    have hψp : ψ p = (0, -e) := hφψ _ he1
    have hedge : |p.2| = 1 := by
      rw [← hψ.abs_snd_eq_one_iff hb hb' h hp1, hψp]
      rcases he with h1 | h1 <;> rw [h1] <;> simp
    have hψp' : (ψ p).2 = e := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hedge with h1 | h1
      · have h2 := hconst 1 (by simp) p.1
        rw [← heq] at h2
        rw [show p = (p.1, 1) from Prod.ext rfl h1]
        exact h2
      · have h2 := hconst (-1) (by simp) p.1
        rw [he_def] at h2
        rw [show p = (p.1, -1) from Prod.ext rfl h1]
        exact h2
    rw [hψp] at hψp'
    simp only at hψp'
    rcases he with h1 | h1 <;> rw [h1] at hψp' <;> norm_num at hψp'
  rcases hval (-1) (by simp) 0 with h1 | h1 <;> rcases hval 1 (by simp) 0 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact ⟨-1, Or.inr rfl, fun s => ⟨(hconst 1 (by simp) s).trans h2,
      by rw [neg_neg]; exact (hconst (-1) (by simp) s).trans h1⟩⟩
  · exact ⟨1, Or.inl rfl, fun s => ⟨(hconst 1 (by simp) s).trans h2,
      (hconst (-1) (by simp) s).trans h1⟩⟩
  · exact absurd (h1.trans h2.symm) hne

end IsStripLift

end Skein
