/-
Lemmas only: the bands of the oriented smoothing at a hyperbolic crossing.
-/
import Canon.Lemmas.Skein.CableInvariance
import Canon.Lemmas.Skein.Kauffman.StandardCrossing
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.LimitGerm
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.SmoothingMove

/-!
# The bands of the oriented smoothing

The bands of the oriented smoothing of the crossing of scale `μ` run forward along the cores of the
reference bands outside the ball of the crossing, and inside it along the lines
`X = ± μ smoothAbs (θ / μ)` of the plane `h = 0`, by increasing `θ`.  Framed by the vector field of
the brane their cores have the class of these bands.

## Main definitions

* `SkeinsOnBranes.HyperbolicData.pictureBall`: the ball of the crossing.
* `SkeinsOnBranes.HyperbolicData.Reference.IsSmoothedBands`: the bands considered.

## Main results

* `SkeinsOnBranes.HyperbolicData.Reference.IsSmoothedBands.eventually_core`: outside the window
  they follow the reference cores.
* `SkeinsOnBranes.HyperbolicData.Reference.IsSmoothedBands.deriv_coords_pos`: in the window they
  run by increasing `θ`.
* `SkeinsOnBranes.HyperbolicData.Reference.IsSmoothedBands.exists_germ`: the class.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Skein SkeinStructure.CrossingWindow Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

namespace Hyperbolic

/-- At the end of the move, at radius `0`, the lines are those of the standard smoothing. -/
theorem graphArc_zero_one (μ : ℝ) (w : Fin 2) (θ : ℝ) :
    graphArc μ 0 1 w θ = point (strandSign w * (μ * smoothAbs (θ / μ))) θ 0 := by
  rw [graphArc, zero_div, rounded_zero_one]

/-- These lines are continuous. -/
theorem continuous_graphArc_zero_one (μ : ℝ) (w : Fin 2) : Continuous (graphArc μ 0 1 w) := by
  rw [funext (graphArc_zero_one μ w)]
  exact contDiff_point.continuous.comp
    ((continuous_const.mul (continuous_const.mul
      (Skein.contDiff_smoothAbs.continuous.comp (continuous_id.div_const μ)))).prodMk
        (continuous_id.prodMk continuous_const))

/-- A point on one of the two strands is on one of the lines away from the crossing. -/
theorem exists_graphArc_eq_strand {μ : ℝ} (hμ : 0 < μ) (w : Fin 2) {θ : ℝ}
    (hθ : 3 / 2 * μ ≤ |θ|) :
    ∃ w', point (strandSign w * θ) θ 0 = graphArc μ 0 1 w' θ := by
  have hs : μ * smoothAbs (θ / μ) = |θ| := by
    rw [smoothAbs_eq_abs_of_le (by rwa [abs_div, abs_of_pos hμ, le_div_iff₀ hμ]), abs_div,
      abs_of_pos hμ, mul_div_cancel₀ _ hμ.ne']
  rcases le_total 0 θ with h | h
  · exact ⟨w, by rw [graphArc_zero_one, hs, abs_of_nonneg h]⟩
  · refine ⟨Fin.rev w, ?_⟩
    rw [graphArc_zero_one, hs, abs_of_nonpos h]
    fin_cases w <;> simp [strandSign]

/-- The derivatives of a sheared crossing of scale `μ`, its parameters changed affinely. -/
theorem fderiv_smul_shearedPoint (μ : ℝ) (w : Fin 2) (α β e s : ℝ)
    {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : g =ᶠ[𝓝 (s, 0)] fun q => μ • shearedPoint 1 (-1) 1 w (α + β * q.1, e * q.2)) :
    fderiv ℝ g (s, 0) (1, 0) 0 = strandSign w * (μ * β) ∧ fderiv ℝ g (s, 0) (1, 0) 1 = μ * β ∧
      fderiv ℝ g (s, 0) (0, 1) = point (e * (μ * (ramp (α + β * s) / 4 - 1 / 2)))
        (e * (μ * (strandSign w * ramp (α + β * s) / 4))) 0 := by
  set h : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => μ • shearedPoint 1 (-1) 1 w (α + β * q.1, e * q.2) with hh
  have hs : ContDiff ℝ ∞ h := ((contDiff_shearedPoint 1 (-1) w).comp
    ((contDiff_const (c := (1 : ℝ))).prodMk ((contDiff_const.add
      (contDiff_const.mul contDiff_fst)).prodMk (contDiff_const.mul contDiff_snd)))).const_smul μ
  have hd : HasFDerivAt h (fderiv ℝ h (s, 0)) (s, 0) :=
    (hs.differentiable (by simp) _).hasFDerivAt
  rw [hg.fderiv_eq]
  have hσ : strandSign w * strandSign w = 1 := by fin_cases w <;> simp [strandSign]
  have h10 : ∀ k : Fin 3,
      HasDerivAt (fun x => h (x, 0) k) (fderiv ℝ h (s, 0) (1, 0) k) s := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (hd.comp_hasDerivAt (f := fun x : ℝ => (x, (0 : ℝ))) s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s 0)))
  have haff : HasDerivAt (fun x => μ * (α + β * x)) (μ * β) s := by
    simpa using (((hasDerivAt_id s).const_mul β).const_add α).const_mul μ
  refine ⟨(h10 0).unique ?_, (h10 1).unique ?_, ?_⟩
  · refine (haff.const_mul (strandSign w)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)
    simp [hh, shearedPoint, shearTime, point]
    ring
  · refine haff.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp [hh, shearedPoint, shearTime, point]
  · have h1 : HasDerivAt (fun y => h (s, y)) (fderiv ℝ h (s, 0) (0, 1)) 0 :=
      hd.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id 0))
    refine h1.unique ?_
    have e1 : (fun y => h (s, y)) = fun y => h (s, 0) +
        y • point (e * (μ * (ramp (α + β * s) / 4 - 1 / 2)))
          (e * (μ * (strandSign w * ramp (α + β * s) / 4))) 0 := by
      funext y
      simp only [hh, shearedPoint, shearTime, smul_point, point_add, point_inj]
      refine ⟨?_, ?_, ?_⟩ <;>
        first
          | ring1
          | linear_combination (μ * e * y * ramp (α + β * s) / 4) * hσ
    rw [e1]
    exact ((hasDerivAt_id' (0 : ℝ)).smul_const _ |>.const_add _).congr_deriv (one_smul ℝ _)

end Hyperbolic

open Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

namespace HyperbolicData

variable (d : HyperbolicData S γ t₀ c)

/-- The ball of the crossing of scale `μ`. -/
def pictureBall (μ : ℝ) : Set (Circle × ℂ) :=
  (fun p => d.chart t₀ (μ • picture p)) '' standardBall

variable {d} {μ : ℝ}

/-- The points of the ball, by their coordinates. -/
theorem mem_pictureBall (hμ : 0 < μ) {x θ h : ℝ} (h1 : |x + θ| ≤ 6 * μ) (h2 : |x - θ| ≤ 6 * μ)
    (h3 : |h| ≤ 3 * μ) : d.chart t₀ (point x θ h) ∈ d.pictureBall μ := by
  refine ⟨!₂[(x / μ + θ / μ) / 2, (θ / μ - x / μ) / 2, h / μ], fun k => ?_, ?_⟩
  · have e1 : |x / μ + θ / μ| ≤ 6 := by rwa [← add_div, abs_div, abs_of_pos hμ, div_le_iff₀ hμ]
    have e2 : |x / μ - θ / μ| ≤ 6 := by rwa [← sub_div, abs_div, abs_of_pos hμ, div_le_iff₀ hμ]
    have e3 : |h / μ| ≤ 3 := by rwa [abs_div, abs_of_pos hμ, div_le_iff₀ hμ]
    obtain ⟨a1, b1⟩ := abs_le.1 e1
    obtain ⟨a2, b2⟩ := abs_le.1 e2
    fin_cases k
    · exact abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
    · exact abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
    · simpa using e3
  · simp only [picture_apply, smul_point]
    congr 1
    rw [point_inj]
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> field_simp <;> ring

/-- Points of the ball are in the chart, near its origin. -/
theorem abs_le_of_mem_pictureBall (hμ : 0 < μ) {y : Circle × ℂ} (hy : y ∈ d.pictureBall μ) :
    B.map (S.time (γ t₀)) y ∈ d.dom t₀ ∧ |d.coords t₀ y 0 + d.coords t₀ y 1| ≤ 6 * μ ∧
      |d.coords t₀ y 0 - d.coords t₀ y 1| ≤ 6 * μ := by
  obtain ⟨p, hp, rfl⟩ := hy
  refine ⟨map_chart_mem d.mem_times _, ?_⟩
  rw [coords_chart d.mem_times, picture_apply, smul_point]
  obtain ⟨a0, b0⟩ := abs_le.1 (hp 0)
  obtain ⟨a1, b1⟩ := abs_le.1 (hp 1)
  simp [point]
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

/-- The differential of a map into the chart, read in the coordinates. -/
theorem mfderiv_coords_comp {t : ℝ} (ht : t ∈ d.times) {f : ℝ × ℝ → Circle × ℂ} {p : ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) f p)
    (hd : B.map (S.time (γ t)) (f p) ∈ d.dom t) (v : ℝ × ℝ) :
    (show EuclideanSpace ℝ (Fin 3) from
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (d.coords t) (f p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) f p v)) =
      fderiv ℝ (fun q => d.coords t (f q)) p v := by
  have h := ((contMDiffAt_coords ht hd).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    hf.hasMFDerivAt
  let T₁ : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (d.coords t) (f p)
  let T₂ : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) f p
  have h' : HasFDerivAt (fun q => d.coords t (f q)) (T₁.comp T₂) p :=
    hasMFDerivAt_iff_hasFDerivAt.1 h
  rw [h'.fderiv]
  rfl

/-- The differential of the coordinates is injective. -/
theorem eq_zero_of_mfderiv_coords {t : ℝ} (ht : t ∈ d.times) {y : Circle × ℂ}
    (hy : B.map (S.time (γ t)) y ∈ d.dom t) {x : EuclideanSpace ℝ (Fin 1) × ℂ}
    (hx : (show EuclideanSpace ℝ (Fin 3) from
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (d.coords t) y x) = 0) :
    x = 0 := by
  have hopen : IsOpen (B.map (S.time (γ t)) ⁻¹' d.dom t) :=
    (d.isAdaptedChart t ht).1.preimage (B.isLagrangian _).1.contMDiff.continuous
  let T : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (d.coords t) y
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (d.chart t) (d.coords t y)
  have h := ((contMDiff_chart ht).mdifferentiableAt (by simp)
    (x := d.coords t y)).hasMFDerivAt.comp y
      ((contMDiffAt_coords ht hy).mdifferentiableAt (by simp)).hasMFDerivAt
  have hid := (hasMFDerivAt_id (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) y).congr_of_eventuallyEq
    (f₁ := d.chart t ∘ d.coords t)
    (mem_of_superset (hopen.mem_nhds hy) fun z hz => chart_coords ht hz)
  have e : L (T x) = x := DFunLike.congr_fun (hasMFDerivAt_unique h hid) x
  rw [← e, show T x = 0 from hx, map_zero]

namespace Reference

variable (R : d.Reference)

/-- A core in the chart is on one of the two strands, and near the double point in a window. -/
theorem exists_window_of_mem_dom {j : Fin R.count} {u : ℝ}
    (hu : B.map (S.time (γ t₀)) (SolidTorus.cover (R.core j u)) ∈ d.dom t₀) :
    ∃ w θ, SolidTorus.cover (R.core j u) = d.chart t₀ (point (strandSign w * θ) θ 0) ∧
      (|θ| ≤ R.wins.half →
        R.wins.idx w = j ∧ ∃ m : ℤ, u = R.wins.pos w + R.wins.speed w * θ + m) := by
  have hch := d.isAdaptedChart t₀ d.mem_times
  have hD : ∀ b : Bool, IsModelDomain upperPlane (hyperbolicBranches 0 b) :=
    isModelDomain_hyperbolicBranches 0
  have hp : R.loop j u ∈ ⋃ b, d.branch b '' upperPlane := by
    rw [d.isModelParam.iUnion_image, mem_preimage, ← R.map_core]
    exact hu
  obtain ⟨b, z, hz, hbz⟩ := mem_iUnion.1 hp
  obtain ⟨w, rfl⟩ : ∃ w, branchOf w = b := by
    cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hzi : z ∉ interior upperPlane :=
    (d.isModelParam.mem_boundary_iff hD hch.1 hch.2.2.1.continuousOn hz).1
      (hbz ▸ ((R.isBoundaryLoops.1 j).2 u).2.1)
  rw [interior_upperPlane] at hzi
  have hzθ : ((2 * (z.re / 2) : ℝ) : ℂ) = z :=
    Complex.ext (by simp; ring) (by simpa using le_antisymm hz (not_lt.1 hzi))
  refine ⟨w, z.re / 2, eq_chart d.mem_times hu ?_, fun hhalf => ?_⟩
  · rw [R.map_core, ← hbz, d.isModelParam.eq_model _ _ hz, ← hzθ, realIncl_modelEquiv_line]
    fin_cases w <;> simp [point]
  · have hl := R.loop_window w 0 (z.re / 2) hhalf
    rw [Int.cast_zero, add_zero, hzθ, hbz] at hl
    obtain ⟨hij, n, hn⟩ := R.isBoundaryLoops.eq_iff hl
    exact ⟨hij, -n, by push_cast; linarith⟩

/-- The bands of the oriented smoothing of the crossing of scale `μ`. -/
structure IsSmoothedBands (μ : ℝ) (bp : Fin R.count → ℝ × ℝ → Circle × ℂ) {m : ℕ}
    (bz : Fin m → ℝ × ℝ → Circle × ℂ) : Prop where
  pos : 0 < μ
  le : μ * (radius + 2) ≤ R.wins.half
  eq_sheared : bp = sheared (fun q : EuclideanSpace ℝ (Fin 3) => d.chart t₀ (μ • q)) 1 (-1)
    (crossingBand (d.chart t₀) R.wins R.width R.strip 1 μ) R.wins.idx R.wins.pos
    (fun w => R.wins.speed w * μ) 1
  isBandFamily_crossing : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) bp
  isBandFamily : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) bz
  core : ∀ x, (∃ i s, bz i (s, 0) = x) ↔
    ((∃ i s, bp i (s, 0) = x) ∧ x ∉ d.pictureBall μ) ∨
      x ∈ (fun p => d.chart t₀ (μ • picture p)) '' (KauffmanSphere.zeroArcs ∩ standardBall)
  loc : ∀ i s, (∃ (i₀ : Fin R.count) (a w e : ℝ), 0 < w ∧ |e| = 1 ∧
      ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), bz i q = bp i₀ (a + w * q.1, e * q.2)) ∨
    (bz i (s, 0) ∈ (fun p => d.chart t₀ (μ • picture p)) '' KauffmanSphere.crossBox ∧
      ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
        bz i q ∈ (fun p => d.chart t₀ (μ • picture p)) '' {p | p 2 = 0})

namespace IsSmoothedBands

variable {R} {bp : Fin R.count → ℝ × ℝ → Circle × ℂ} {m : ℕ}
  {bz : Fin m → ℝ × ℝ → Circle × ℂ} (h : R.IsSmoothedBands μ bp bz)
include h

/-- The windows hold eight scales. -/
theorem eight_mul_le : 8 * μ ≤ R.wins.half := by
  nlinarith [h.le, six_le_radius, h.pos]

/-- The crossing bands have the windows and periods needed for the shear. -/
theorem windowed :
    IsWindowed (fun q : EuclideanSpace ℝ (Fin 3) => d.chart t₀ (μ • q)) (crossingPoint 1 (-1))
      (crossingBand (d.chart t₀) R.wins R.width R.strip 1 μ) R.wins.idx R.wins.pos
      (fun w => R.wins.speed w * μ) ∧
    (∀ i s t, crossingBand (d.chart t₀) R.wins R.width R.strip 1 μ i (s + 1, t) =
      crossingBand (d.chart t₀) R.wins R.width R.strip 1 μ i (s, t)) ∧
    InjOn (fun q : EuclideanSpace ℝ (Fin 3) => d.chart t₀ (μ • q)) window :=
  ⟨isWindowed_crossingBand _ _ _ _ 1 h.pos h.le,
    fun i s t => R.wins.glue_add_one (b := fun i p => R.strip i (p.1, μ / (2 * R.width) * p.2))
      (fun i s _ => R.isExactBand.periodic i s _) i s t,
    fun _ _ _ _ e => smul_right_injective (EuclideanSpace ℝ (Fin 3)) h.pos.ne'
      (injective_chart d.mem_times e)⟩

/-- The cores of the sheared bands are those of the crossing bands. -/
theorem bp_core (k : Fin R.count) (u : ℝ) :
    bp k (u, 0) = crossingBand (d.chart t₀) R.wins R.width R.strip 1 μ k (u, 0) := by
  obtain ⟨hW, hper, hinj⟩ := h.windowed
  rw [h.eq_sheared, sheared_center hW hper abs_one (by simp) hinj]

/-- A core of the sheared bands is in the ball or a reference core. -/
theorem bp_core_cases (k : Fin R.count) (u : ℝ) :
    bp k (u, 0) ∈ d.pictureBall μ ∨ bp k (u, 0) = SolidTorus.cover (R.core k u) := by
  by_cases hh : ∃ w, R.wins.Mem R.wins.half w k u ∧ |R.wins.coord w u| ≤ 3 * μ
  · obtain ⟨w, hw, hle⟩ := hh
    left
    rw [h.bp_core, crossingBand, R.wins.glue_of_mem hw, smul_crossingPoint h.pos.ne',
      mul_zero, zero_div, add_zero]
    have hhill : |μ * (1 * strandSign w * hill (R.wins.coord w u / μ))| ≤ 3 * μ := by
      rw [abs_mul, abs_mul, abs_mul, abs_one, abs_strandSign, abs_of_pos h.pos,
        abs_of_nonneg (hill_nonneg _)]
      nlinarith [hill_le_one (R.wins.coord w u / μ), h.pos]
    obtain ⟨a, b⟩ := abs_le.1 hle
    refine mem_pictureBall h.pos ?_ ?_ hhill <;> rw [abs_le] <;> constructor <;>
      (fin_cases w <;> simp [strandSign] at a b ⊢ <;> linarith [h.pos])
  · push Not at hh
    right
    rw [h.bp_core, R.isExactBand.crossingBand_eq_of_le h.pos
      (fun w hw => by linarith [hh w hw, h.pos]), mul_zero, R.strip_core]

/-- The cores in the chart are on the lines of the standard smoothing. -/
theorem exists_arc {k : Fin m} {s : ℝ}
    (hd : B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀) :
    ∃ w, bz k (s, 0) =
      d.chart t₀ (graphArc μ 0 1 w (d.coords t₀ (bz k (s, 0)) 1)) := by
  have hμ := h.pos
  rcases (h.core _).1 ⟨k, s, rfl⟩ with ⟨⟨i, u, he⟩, hout⟩ | ⟨p, ⟨hp, -⟩, he⟩
  · rcases h.bp_core_cases i u with hb | hb
    · exact absurd (he ▸ hb) hout
    · rw [he] at hb
      obtain ⟨w, θ, hθ, -⟩ := R.exists_window_of_mem_dom (hb ▸ hd)
      have hlarge : 3 / 2 * μ ≤ |θ| := by
        by_contra hlt
        rw [not_le] at hlt
        obtain ⟨a, b⟩ := abs_lt.1 hlt
        refine hout (hb ▸ hθ ▸ mem_pictureBall hμ ?_ ?_ (by simp; linarith)) <;> rw [abs_le] <;>
          constructor <;> (fin_cases w <;> simp [strandSign] at a b ⊢ <;> linarith)
      obtain ⟨w', hw'⟩ := exists_graphArc_eq_strand hμ w hlarge
      refine ⟨w', ?_⟩
      rw [hb, hθ, coords_chart d.mem_times, hw']
      simp [graphArc, point]
  · simp only [picture_apply, smul_point] at he
    obtain ⟨hp2, habs⟩ := hp
    have hT : p 0 + p 1 = μ * (p 0 + p 1) / μ := by field_simp
    obtain ⟨w, hw⟩ : ∃ w, strandSign w * smoothAbs (p 0 + p 1) = p 0 - p 1 := by
      rcases le_total 0 (p 0 - p 1) with hle | hle
      · exact ⟨0, by rw [← habs, abs_sub_comm, abs_of_nonneg hle]; simp [strandSign]⟩
      · exact ⟨1, by rw [← habs, abs_sub_comm, abs_of_nonpos hle]; simp [strandSign]⟩
    refine ⟨w, ?_⟩
    rw [← he, coords_chart d.mem_times, graphArc_zero_one]
    congr 1
    simp only [point_inj, hp2, mul_zero, and_true]
    simp only [point]
    simp
    rw [← hT, ← hw]
    ring

/-- The lines of the standard smoothing inside the ball are on the cores. -/
theorem exists_core_arc (w : Fin 2) {θ : ℝ} (hθ : |θ| ≤ 3 * μ) :
    ∃ k s, bz k (s, 0) = d.chart t₀ (graphArc μ 0 1 w θ) := by
  have hμ := h.pos
  refine (h.core _).2 (Or.inr ?_)
  set T := θ / μ with hTdef
  have hT : |T| ≤ 3 := by rwa [hTdef, abs_div, abs_of_pos hμ, div_le_iff₀ hμ]
  set x := strandSign w * smoothAbs T with hx
  have hxabs : |x| = smoothAbs T := by
    rw [hx, abs_mul, abs_strandSign, one_mul, abs_of_pos (smoothAbs_pos T)]
  have hb : |x| + |T| ≤ 6 := by
    rw [hxabs]
    rcases le_or_gt (3 / 2) |T| with h' | h'
    · rw [smoothAbs_eq_abs_of_le h']
      linarith
    · linarith [smoothAbs_le T]
  refine ⟨!₂[(x + T) / 2, (T - x) / 2, 0], ⟨⟨by simp, ?_⟩, fun k => ?_⟩, ?_⟩
  · have e1 : (T - x) / 2 - (x + T) / 2 = -x := by ring
    have e2 : (x + T) / 2 + (T - x) / 2 = T := by ring
    simp [e1, e2, hxabs]
  · obtain ⟨a, b⟩ := abs_le.1 (le_refl |x|)
    obtain ⟨a', b'⟩ := abs_le.1 (le_refl |T|)
    fin_cases k
    · exact abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
    · exact abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
    · simp
  · simp only [← eq_picture, graphArc_zero_one, smul_point, mul_zero]
    congr 1
    rw [point_inj]
    refine ⟨by rw [hx]; ring, by rw [hTdef, mul_div_cancel₀ _ hμ.ne'], rfl⟩

/-- The reference cores away from the crossing are on the cores. -/
theorem exists_core_loop (j : Fin R.count) (u : ℝ)
    (hout : ¬ (B.map (S.time (γ t₀)) (SolidTorus.cover (R.core j u)) ∈ d.dom t₀ ∧
      |d.coords t₀ (SolidTorus.cover (R.core j u)) 1| ≤ 3 * μ)) :
    ∃ k s, bz k (s, 0) = SolidTorus.cover (R.core j u) := by
  have hμ := h.pos
  refine (h.core _).2 (Or.inl ⟨⟨j, u, ?_⟩, fun hb => ?_⟩)
  · rcases h.bp_core_cases j u with hb | hb
    swap
    · exact hb
    rw [h.bp_core, R.isExactBand.crossingBand_eq_of_le hμ (fun w hw => ?_), mul_zero, R.strip_core]
    refine le_of_not_gt fun hlt => hout ?_
    obtain ⟨k, hk⟩ := R.wins.exists_eq_coord w u
    have hc := R.cover_core_window w k hw.2.le
    rw [← hk, hw.1] at hc
    rw [hc, coords_chart d.mem_times]
    refine ⟨map_chart_mem d.mem_times _, ?_⟩
    simp [point]
    linarith
  · obtain ⟨hd, h1, h2⟩ := abs_le_of_mem_pictureBall hμ hb
    refine hout ⟨hd, ?_⟩
    obtain ⟨w, θ, hθ, -⟩ := R.exists_window_of_mem_dom hd
    rw [hθ, coords_chart d.mem_times] at h1 h2 ⊢
    fin_cases w <;> simp [point, strandSign] at h1 h2 ⊢ <;> rw [abs_le] at * <;> constructor <;>
      linarith

/-- A core in the middle of the ball is near the crossing. -/
theorem abs_coords_le_of_mem_box {k : Fin m} {s : ℝ}
    (hb : bz k (s, 0) ∈ (fun p => d.chart t₀ (μ • picture p)) '' KauffmanSphere.crossBox) :
    B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ ∧
      |d.coords t₀ (bz k (s, 0)) 1| ≤ 5 / 2 * μ := by
  have hμ := h.pos
  obtain ⟨p, hp, he⟩ := hb
  have hd : B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ :=
    he ▸ map_chart_mem d.mem_times _
  refine ⟨hd, ?_⟩
  obtain ⟨w, hw⟩ := h.exists_arc hd
  have hp' : μ • picture p = graphArc μ 0 1 w (μ * (p 0 + p 1)) := by
    have := injective_chart d.mem_times (he.trans hw)
    rw [this]
    congr 1
    rw [← he, coords_chart d.mem_times, picture_apply, smul_point]
    simp [point]
  rw [← he, coords_chart d.mem_times, picture_apply, smul_point]
  simp only [point]
  simp
  rw [abs_of_pos hμ, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hμ.le
  by_contra hlt
  rw [not_le] at hlt
  have hx : p 0 - p 1 = strandSign w * |p 0 + p 1| := by
    rw [picture_apply, smul_point, graphArc_zero_one, point_inj,
      mul_div_cancel_left₀ _ hμ.ne', smoothAbs_eq_abs_of_le (by linarith)] at hp'
    refine mul_left_cancel₀ hμ.ne' ?_
    linear_combination hp'.1
  obtain ⟨a0, b0⟩ := abs_le.1 (hp 0)
  obtain ⟨a1, b1⟩ := abs_le.1 (hp 1)
  rcases lt_abs.1 hlt with h' | h'
  · rw [abs_of_pos (by linarith : (0 : ℝ) < p 0 + p 1)] at hx
    fin_cases w <;> simp [strandSign] at hx <;> linarith
  · rw [abs_of_neg (by linarith : p 0 + p 1 < 0)] at hx
    fin_cases w <;> simp [strandSign] at hx <;> linarith

/-- Outside the crossing the cores follow the reference cores forward. -/
theorem eventually_core {k : Fin m} {s : ℝ}
    (hout : ¬ (B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ ∧
      |d.coords t₀ (bz k (s, 0)) 1| ≤ 5 / 2 * μ)) :
    ∃ (j : Fin R.count) (a w : ℝ), 0 < w ∧
      ∀ᶠ x in 𝓝 s, bz k (x, 0) = SolidTorus.cover (R.core j (a + w * x)) := by
  have hμ := h.pos
  rcases h.loc k s with ⟨i, a, w, e, hw, -, hev⟩ | ⟨hb, -⟩
  swap
  · exact absurd (h.abs_coords_le_of_mem_box hb) hout
  refine ⟨i, a, w, hw, ?_⟩
  have hline : ∀ᶠ x in 𝓝 s, bz k (x, 0) = bp i (a + w * x, 0) := by
    have ht : Tendsto (fun x : ℝ => ((x, 0) : ℝ × ℝ)) (𝓝 s) (𝓝 (s, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto s
    filter_upwards [ht.eventually hev] with x hx
    rwa [mul_zero] at hx
  have hfar : ∀ w', R.wins.idx w' = i → μ < |R.wins.coord w' (a + w * s)| := fun w' hw' => by
    by_contra hlt
    rw [not_lt] at hlt
    have hhalf : |R.wins.coord w' (a + w * s)| < R.wins.half := by linarith [h.eight_mul_le]
    refine hout ?_
    rw [hline.self_of_nhds, h.bp_core, crossingBand, R.wins.glue_of_mem ⟨hw', hhalf⟩,
      smul_crossingPoint hμ.ne', coords_chart d.mem_times]
    refine ⟨map_chart_mem d.mem_times _, ?_⟩
    simp [point]
    linarith
  have hev' : ∀ᶠ x in 𝓝 s, ∀ w', R.wins.idx w' = i → μ ≤ |R.wins.coord w' (a + w * x)| := by
    refine eventually_all.2 fun w' => ?_
    by_cases hw' : R.wins.idx w' = i
    · exact (continuousAt_const.eventually_lt
        ((R.wins.continuous_abs_coord w').comp (continuous_const.add
          (continuous_const.mul continuous_id))).continuousAt (hfar w' hw')).mono
            fun _ h' _ => h'.le
    · exact Eventually.of_forall fun _ h' => absurd h' hw'
  filter_upwards [hline, hev'] with x hx hx'
  rw [hx, h.bp_core, R.isExactBand.crossingBand_eq_of_le hμ (fun w' hw' => hx' w' hw'.1),
    mul_zero, R.strip_core]

/-- A sheared band near the crossing follows the sheared picture. -/
theorem eventually_sheared {i : Fin R.count} {u : ℝ}
    (hd : B.map (S.time (γ t₀)) (bp i (u, 0)) ∈ d.dom t₀)
    (hθ : |d.coords t₀ (bp i (u, 0)) 1| < 7 * μ) :
    ∃ (w : Fin 2) (n : ℤ), ∀ᶠ q in 𝓝 ((u, 0) : ℝ × ℝ), bp i q = d.chart t₀
      (μ • shearedPoint 1 (-1) 1 w
        ((q.1 - R.wins.pos w - n) / (R.wins.speed w * μ), q.2)) := by
  have hμ := h.pos
  obtain ⟨w, n, θ, hi, hu, hlt⟩ : ∃ (w : Fin 2) (n : ℤ) (θ : ℝ), R.wins.idx w = i ∧
      u = R.wins.pos w + R.wins.speed w * θ + n ∧ |θ| < 7 * μ := by
    by_cases hm : ∃ w, R.wins.Mem R.wins.half w i u
    · obtain ⟨w, hw⟩ := hm
      obtain ⟨n, hn⟩ := R.wins.exists_eq_coord w u
      refine ⟨w, n, _, hw.1, hn, ?_⟩
      rw [h.bp_core, crossingBand, R.wins.glue_of_mem hw, smul_crossingPoint hμ.ne',
        coords_chart d.mem_times] at hθ
      simpa [point] using hθ
    · push Not at hm
      have he : bp i (u, 0) = SolidTorus.cover (R.core i u) := by
        rw [h.bp_core, R.isExactBand.crossingBand_eq_of_le hμ
          (fun w hw => absurd hw (hm w)), mul_zero, R.strip_core]
      rw [he] at hd hθ
      obtain ⟨w, θ, hc, hwin⟩ := R.exists_window_of_mem_dom hd
      rw [hc, coords_chart d.mem_times] at hθ
      have hθ' : |θ| < 7 * μ := by simpa [point] using hθ
      obtain ⟨hi, n, hn⟩ := hwin (by linarith [h.eight_mul_le])
      exact ⟨w, n, θ, hi, hn, hθ'⟩
  refine ⟨w, n, ?_⟩
  obtain ⟨hW, hper, hinj⟩ := h.windowed
  have hv : 0 < R.wins.speed w * μ := mul_pos (R.wins.speed_pos w) hμ
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (u, 0),
      |(q.1 - R.wins.pos w - n) / (R.wins.speed w * μ)| < radius + 1 := by
    have hc : Continuous fun q : ℝ × ℝ =>
      |(q.1 - R.wins.pos w - n) / (R.wins.speed w * μ)| := by fun_prop
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    rw [show ((u, 0) : ℝ × ℝ).1 = u from rfl, hu,
      show (R.wins.pos w + R.wins.speed w * θ + n - R.wins.pos w - n) / (R.wins.speed w * μ) =
        θ / μ by
        have := (R.wins.speed_pos w).ne'
        field_simp
        ring]
    rw [abs_div, abs_of_pos hμ, div_lt_iff₀ hμ]
    nlinarith [six_le_radius]
  filter_upwards [hev] with q hq
  conv_lhs => rw [← hi, show q = (R.wins.pos w + R.wins.speed w * μ *
    ((q.1 - R.wins.pos w - n) / (R.wins.speed w * μ)) + n, q.2) from
      Prod.ext (by rw [mul_div_cancel₀ _ hv.ne']; ring) rfl]
  rw [h.eq_sheared, sheared_eq hW hper abs_one (by simp) hinj 1 w n hq.le]

/-- A piece of the sheared bands near the crossing follows the sheared picture. -/
theorem eventually_coords_sheared {k : Fin m} {s : ℝ}
    (hd : B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀)
    (hθ : |d.coords t₀ (bz k (s, 0)) 1| < 7 * μ) {i : Fin R.count} {a w e : ℝ}
    (hev : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), bz k q = bp i (a + w * q.1, e * q.2)) :
    ∃ (v : Fin 2) (α : ℝ), (fun q => d.coords t₀ (bz k q)) =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q =>
      μ • shearedPoint 1 (-1) 1 v (α + w / (R.wins.speed v * μ) * q.1, e * q.2) := by
  have h0 : bz k (s, 0) = bp i (a + w * s, 0) := by simpa using hev.self_of_nhds
  rw [h0] at hd hθ
  obtain ⟨v, n, hn⟩ := h.eventually_sheared hd hθ
  refine ⟨v, (a - R.wins.pos v - n) / (R.wins.speed v * μ), ?_⟩
  have ht : Tendsto (fun q : ℝ × ℝ => ((a + w * q.1, e * q.2) : ℝ × ℝ)) (𝓝 (s, 0))
      (𝓝 (a + w * s, 0)) := by
    have hc : Continuous fun q : ℝ × ℝ => ((a + w * q.1, e * q.2) : ℝ × ℝ) := by fun_prop
    simpa using hc.tendsto (s, 0)
  filter_upwards [hev, ht.eventually hn] with q hq hq'
  rw [hq, hq', coords_chart d.mem_times]
  congr 3
  ring

/-- Near a parameter in the chart the cores follow one line. -/
theorem eventually_arc {k : Fin m} {s : ℝ}
    (hd : B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀) :
    ∃ w, ∀ᶠ x in 𝓝 s, B.map (S.time (γ t₀)) (bz k (x, 0)) ∈ d.dom t₀ ∧
      bz k (x, 0) = d.chart t₀ (graphArc μ 0 1 w (d.coords t₀ (bz k (x, 0)) 1)) := by
  have hbc : Continuous fun x => bz k (x, 0) :=
    (h.isBandFamily.1 k).continuous.comp (continuous_id.prodMk continuous_const)
  have hopen : IsOpen (B.map (S.time (γ t₀)) ⁻¹' d.dom t₀) :=
    (d.isAdaptedChart t₀ d.mem_times).1.preimage (B.isLagrangian _).1.contMDiff.continuous
  obtain ⟨w, hw⟩ := h.exists_arc hd
  refine ⟨w, ?_⟩
  have hc : ContinuousAt (fun x => strandSign w * d.coords t₀ (bz k (x, 0)) 0) s :=
    continuousAt_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.comp
        ((contMDiffAt_coords d.mem_times hd).continuousAt.comp
          (f := fun x => bz k (x, 0)) hbc.continuousAt))
  have hpos : 0 < strandSign w * d.coords t₀ (bz k (s, 0)) 0 := by
    rw [hw, coords_chart d.mem_times, graphArc_zero_one]
    simp [point]
    have := mul_pos h.pos (smoothAbs_pos (d.coords t₀ (bz k (s, 0)) 1 / μ))
    fin_cases w <;> simp [strandSign] <;> exact this
  filter_upwards [hc.eventually (Ioi_mem_nhds hpos), hbc.continuousAt.preimage_mem_nhds
    (hopen.mem_nhds hd)] with x hx hxd
  refine ⟨hxd, ?_⟩
  obtain ⟨w', hw'⟩ := h.exists_arc hxd
  suffices w' = w by rwa [this] at hw'
  rw [hw', coords_chart d.mem_times, graphArc_zero_one] at hx
  simp [point] at hx
  have := mul_pos h.pos (smoothAbs_pos (d.coords t₀ (bz k (x, 0)) 1 / μ))
  fin_cases w <;> fin_cases w' <;> simp [strandSign] at hx ⊢ <;> linarith

/-- The coordinates of the bands are smooth at cores in the chart. -/
theorem contDiffAt_coords_bz {k : Fin m} {s : ℝ}
    (hd : B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀) :
    ContDiffAt ℝ ∞ (fun q => d.coords t₀ (bz k q)) (s, 0) :=
  contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_coords d.mem_times hd).comp (s, 0) (h.isBandFamily.1 k).contMDiffAt)

/-- The derivative of `θ` along a core in the chart. -/
theorem hasDerivAt_coords {k : Fin m} {s : ℝ}
    (hd : B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀) :
    HasDerivAt (fun x => d.coords t₀ (bz k (x, 0)) 1)
      (fderiv ℝ (fun q => d.coords t₀ (bz k q)) (s, 0) (1, 0) 1) s :=
  (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
    (((h.contDiffAt_coords_bz hd).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun x : ℝ => (x, (0 : ℝ))) s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s 0)))

/-- In the coordinates a band is immersed at its core. -/
theorem eq_zero_of_fderiv_coords {k : Fin m} {s : ℝ}
    (hd : B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀) {v : ℝ × ℝ}
    (hv : fderiv ℝ (fun q => d.coords t₀ (bz k q)) (s, 0) v = 0) : v = 0 :=
  (injective_iff_map_eq_zero _).1 (h.isBandFamily.2.2.1 k s 0 (by simp)) v
    (eq_zero_of_mfderiv_coords d.mem_times hd ((mfderiv_coords_comp d.mem_times
      ((h.isBandFamily.1 k).mdifferentiableAt (by simp)) hd v).trans hv))

/-- In the plane `h = 0` the bands are flat. -/
theorem fderiv_coords_two_eq_zero {k : Fin m} {s : ℝ}
    (hd : B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀)
    (hplane : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
      bz k q ∈ (fun p => d.chart t₀ (μ • picture p)) '' {p | p 2 = 0}) (v : ℝ × ℝ) :
    fderiv ℝ (fun q => d.coords t₀ (bz k q)) (s, 0) v 2 = 0 := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp (s, (0 : ℝ))
    ((h.contDiffAt_coords_bz hd).differentiableAt (by simp)).hasFDerivAt
  have h2 : (⇑(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ∘
      fun q => d.coords t₀ (bz k q)) =ᶠ[𝓝 (s, 0)] fun _ => (0 : ℝ) := by
    filter_upwards [hplane] with q ⟨p, hp, hpq⟩
    simp only [Function.comp_apply, ← hpq, coords_chart d.mem_times, picture_apply, smul_point]
    simp [point, show p 2 = 0 from hp]
  exact DFunLike.congr_fun
    ((h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_const (0 : ℝ) _)) v

/-- **In the window the cores run by increasing `θ`.** -/
theorem deriv_coords_pos {k : Fin m} {s : ℝ}
    (hd : B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀)
    (hθ : |d.coords t₀ (bz k (s, 0)) 1| < 7 * μ) :
    0 < deriv (fun x => d.coords t₀ (bz k (x, 0)) 1) s := by
  have hμ := h.pos
  set θ : ℝ → ℝ := fun x => d.coords t₀ (bz k (x, 0)) 1 with hθdef
  -- the derivative does not vanish
  have hne : ∀ x, B.map (S.time (γ t₀)) (bz k (x, 0)) ∈ d.dom t₀ → deriv θ x ≠ 0 := by
    intro x hx h0
    obtain ⟨w, hw⟩ := h.eventually_arc hx
    have hφ : DifferentiableAt ℝ (graphArc μ 0 1 w) (θ x) := by
      rw [show graphArc μ 0 1 w = fun y =>
        point (strandSign w * (μ * smoothAbs (y / μ))) y 0 from funext (graphArc_zero_one μ w)]
      exact (contDiff_point.comp ((contDiff_const.mul (contDiff_const.mul
        (Skein.contDiff_smoothAbs.comp (contDiff_id.div_const μ)))).prodMk
          (contDiff_id.prodMk contDiff_const))).differentiable (by simp) _
    have h1 : HasDerivAt (fun y => d.coords t₀ (bz k (y, 0)))
        (deriv θ x • deriv (graphArc μ 0 1 w) (θ x)) x :=
      HasDerivAt.congr_of_eventuallyEq
        (hφ.hasDerivAt.scomp x (h.hasDerivAt_coords hx).differentiableAt.hasDerivAt)
        (hw.mono fun y hy => by
          show d.coords t₀ (bz k (y, 0)) = _
          conv_lhs => rw [hy.2, coords_chart d.mem_times]
          rfl)
    have h2 : HasDerivAt (fun y => d.coords t₀ (bz k (y, 0)))
        (fderiv ℝ (fun q => d.coords t₀ (bz k q)) (x, 0) (1, 0)) x :=
      ((h.contDiffAt_coords_bz hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (f := fun x : ℝ => (x, (0 : ℝ))) x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x 0))
    exact one_ne_zero (congrArg Prod.fst
      (h.eq_zero_of_fderiv_coords hx ((h2.unique h1).trans (by rw [h0, zero_smul]))))
  -- where it is negative the core is in the middle of the ball
  have hneg : ∀ x, B.map (S.time (γ t₀)) (bz k (x, 0)) ∈ d.dom t₀ → |θ x| < 7 * μ →
      deriv θ x < 0 → |θ x| ≤ 5 / 2 * μ := by
    intro x hx hlt hlt0
    rcases h.loc k x with ⟨i, a, w, e, hw, -, hev⟩ | ⟨hb, -⟩
    · obtain ⟨v, α, hα⟩ := h.eventually_coords_sheared hx hlt hev
      rw [(h.hasDerivAt_coords hx).deriv, (fderiv_smul_shearedPoint μ v α _ e x hα).2.1] at hlt0
      exact absurd hlt0 (not_lt.2
        (mul_nonneg hμ.le (div_nonneg hw.le (mul_nonneg (R.wins.speed_pos v).le hμ.le))))
    · exact (h.abs_coords_le_of_mem_box hb).2
  set Z := {x | B.map (S.time (γ t₀)) (bz k (x, 0)) ∈ d.dom t₀ ∧ |θ x| < 3 * μ ∧ deriv θ x < 0}
  have hbc : Continuous fun x => bz k (x, 0) :=
    (h.isBandFamily.1 k).continuous.comp (continuous_id.prodMk continuous_const)
  have hopen : IsOpen (B.map (S.time (γ t₀)) ⁻¹' d.dom t₀) :=
    (d.isAdaptedChart t₀ d.mem_times).1.preimage (B.isLagrangian _).1.contMDiff.continuous
  have hC1 : ∀ x, B.map (S.time (γ t₀)) (bz k (x, 0)) ∈ d.dom t₀ →
      ContinuousAt θ x ∧ ContinuousAt (deriv θ) x := fun x hx => by
    have hc : ContDiffAt ℝ ∞ θ x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp x
        ((h.contDiffAt_coords_bz hx).comp x (f := fun y : ℝ => (y, (0 : ℝ)))
          (contDiffAt_id.prodMk contDiffAt_const))
    exact ⟨hc.continuousAt,
      (((hc.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const) :)⟩
  have hZo : IsOpen Z := isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [hbc.continuousAt.preimage_mem_nhds (hopen.mem_nhds hx.1),
      (hC1 x hx.1).1.abs.eventually (Iio_mem_nhds hx.2.1),
      (hC1 x hx.1).2.eventually (Iio_mem_nhds hx.2.2)] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hZc : IsClosed Z := by
    refine isClosed_iff_forall_filter.2 fun x l hl hlZ hlx => ?_
    set K : Set (Circle × ℂ) :=
      ⋃ w, (d.chart t₀ ∘ graphArc μ 0 1 w) '' Icc (-(5 / 2 * μ)) (5 / 2 * μ) with hKdef
    have hK : IsClosed K := (isCompact_iUnion fun w => isCompact_Icc.image
      ((contMDiff_chart d.mem_times).continuous.comp (continuous_graphArc_zero_one μ w))).isClosed
    have hmem : ∀ᶠ y in l, bz k (y, 0) ∈ K := mem_of_superset
        (le_principal_iff.1 hlZ) fun y hy => by
      obtain ⟨w, hw⟩ := h.exists_arc hy.1
      refine mem_iUnion.2 ⟨w, θ y, abs_le.1 ?_, hw.symm⟩
      exact hneg y hy.1 (hy.2.1.trans (by linarith)) hy.2.2
    obtain ⟨w, y, hy, he⟩ := mem_iUnion.1
      (hK.mem_of_tendsto ((hbc.tendsto x).mono_left hlx) hmem)
    have hxd : B.map (S.time (γ t₀)) (bz k (x, 0)) ∈ d.dom t₀ :=
      he ▸ map_chart_mem d.mem_times _
    have hxθ : θ x = y := by
      simp only [hθdef, ← he, Function.comp_apply, coords_chart d.mem_times, graphArc_zero_one]
      simp [point]
    refine ⟨hxd, ?_, lt_of_le_of_ne ?_ (hne x hxd)⟩
    · rw [hxθ, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    · exact le_of_tendsto ((hC1 x hxd).2.tendsto.mono_left hlx)
        (mem_of_superset (le_principal_iff.1 hlZ) fun y hy => le_of_lt hy.2.2)
  by_contra hcon
  have hlt0 : deriv θ s < 0 := lt_of_le_of_ne (not_lt.1 hcon) (hne s hd)
  have hsZ : s ∈ Z := ⟨hd, lt_of_le_of_lt (hneg s hd hθ hlt0) (by linarith), hlt0⟩
  have huniv : Z = univ := IsClopen.eq_univ ⟨hZc, hZo⟩ ⟨s, hsZ⟩
  have hanti : StrictAnti θ := strictAnti_of_deriv_neg fun x => (huniv.ge (mem_univ x)).2.2
  have hper : θ (s + 1) = θ s := by simp only [hθdef, h.isBandFamily.2.1]
  exact (hanti (lt_add_one s)).ne hper

/-- On one band the pieces of the sheared bands are taken with one sign across. -/
theorem exists_sign (k : Fin m) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∀ s (i : Fin R.count) (a w e : ℝ), 0 < w → |e| = 1 →
      (∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), bz k q = bp i (a + w * q.1, e * q.2)) → e = ε := by
  have hμ := h.pos
  let D : ℝ → ℝ := fun s =>
    fderiv ℝ (fun q => d.coords t₀ (bz k q)) (s, 0) (1, 0) 0 *
        fderiv ℝ (fun q => d.coords t₀ (bz k q)) (s, 0) (0, 1) 1 -
      fderiv ℝ (fun q => d.coords t₀ (bz k q)) (s, 0) (1, 0) 1 *
        fderiv ℝ (fun q => d.coords t₀ (bz k q)) (s, 0) (0, 1) 0
  let P : ℝ → Set ℝ := fun ε => {s |
    (∃ (i : Fin R.count) (a w : ℝ), 0 < w ∧
      ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), bz k q = bp i (a + w * q.1, ε * q.2)) ∨
    (B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ ∧
      |d.coords t₀ (bz k (s, 0)) 1| < 7 * μ ∧ 0 < ε * D s)}
  -- a piece has the sign of the determinant
  have hDe : ∀ (s : ℝ) (i : Fin R.count) (a w e : ℝ), 0 < w → |e| = 1 →
      (∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), bz k q = bp i (a + w * q.1, e * q.2)) →
      B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ →
      |d.coords t₀ (bz k (s, 0)) 1| < 7 * μ → 0 < e * D s := by
    intro s i a w e hw he hev hd hθ
    obtain ⟨v, α, hα⟩ := h.eventually_coords_sheared hd hθ hev
    obtain ⟨e0, e1, e01⟩ := fderiv_smul_shearedPoint μ v α _ e s hα
    have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
    have hσ : strandSign v * strandSign v = 1 := by fin_cases v <;> simp [strandSign]
    have hβ : 0 < w / (R.wins.speed v * μ) := div_pos hw (mul_pos (R.wins.speed_pos v) hμ)
    simp only [D, e0, e1, e01]
    simp [point]
    have key : ∀ r β : ℝ, e * (strandSign v * (μ * β) * (e * (μ * (strandSign v * r / 4))) -
        μ * β * (e * (μ * (r / 4 - 1 / 2)))) = μ * μ * β / 2 := fun r β => by
      linear_combination (μ * μ * β * r / 4 * (e * e)) * hσ + (μ * μ * β / 2) * hee
    have := key (ramp (α + w / (R.wins.speed v * μ) * s)) (w / (R.wins.speed v * μ))
    norm_num at this ⊢
    linarith [mul_pos (mul_pos hμ hμ) hβ]
  -- the two signs exclude each other
  have hex : ∀ (s : ℝ) (i : Fin R.count) (a w e ε : ℝ), 0 < w → |e| = 1 → |ε| = 1 →
      (∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), bz k q = bp i (a + w * q.1, e * q.2)) → s ∈ P ε → e = ε := by
    intro s i a w e ε hw he hε hev hP
    rcases hP with ⟨i', a', w', hw', hev'⟩ | ⟨hd, hθ, hpos⟩
    · have hsmall : ∀ᶠ y in 𝓝 (0 : ℝ), |y| ≤ 1 ∧
          bp i (a + w * s, e * y) = bp i' (a' + w' * s, ε * y) := by
        have ht : Tendsto (fun y : ℝ => ((s, y) : ℝ × ℝ)) (𝓝 0) (𝓝 (s, 0)) :=
          (continuous_const.prodMk continuous_id).tendsto 0
        filter_upwards [ht.eventually hev, ht.eventually hev',
          (continuous_abs.tendsto (0 : ℝ)).eventually
            (Iic_mem_nhds (by simp : |(0 : ℝ)| < 1))] with y h1 h2 h3
        exact ⟨h3, h1.symm.trans h2⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
      obtain ⟨hy1, hy2⟩ := hball (y := δ / 2) (by simp [abs_of_pos hδ]; linarith)
      have := (h.isBandFamily_crossing.2.2.2.1 i i' _ _ _ _ (by rwa [abs_mul, he, one_mul])
        (by rwa [abs_mul, hε, one_mul]) hy2).2.1
      exact mul_right_cancel₀ (half_pos hδ).ne' this
    · have := hDe s i a w e hw he hev hd hθ
      rcases (abs_eq zero_le_one).1 he with rfl | rfl <;>
        rcases (abs_eq zero_le_one).1 hε with rfl | rfl <;> linarith
  have hbc : Continuous fun x => bz k (x, 0) :=
    (h.isBandFamily.1 k).continuous.comp (continuous_id.prodMk continuous_const)
  have hopen : IsOpen (B.map (S.time (γ t₀)) ⁻¹' d.dom t₀) :=
    (d.isAdaptedChart t₀ d.mem_times).1.preimage (B.isLagrangian _).1.contMDiff.continuous
  have hPo : ∀ ε, IsOpen (P ε) := fun ε => isOpen_iff_mem_nhds.2 fun s hs => by
    have ht : Tendsto (fun x : ℝ => ((x, 0) : ℝ × ℝ)) (𝓝 s) (𝓝 (s, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto s
    rcases hs with ⟨i, a, w, hw, hev⟩ | ⟨hd, hθ, hpos⟩
    · filter_upwards [ht.eventually (eventually_eventually_nhds.2 hev)] with x hx
      exact Or.inl ⟨i, a, w, hw, hx⟩
    · have hg := h.contDiffAt_coords_bz hd
      have hF : ContinuousAt (fun x => fderiv ℝ (fun q => d.coords t₀ (bz k q)) (x, 0)) s :=
        (hg.fderiv_right (m := 0) (by simp)).continuousAt.comp (f := fun x : ℝ => (x, (0 : ℝ)))
          (continuous_id.prodMk continuous_const).continuousAt
      have hp : ∀ (v : ℝ × ℝ) (j : Fin 3), ContinuousAt
          (fun x => fderiv ℝ (fun q => d.coords t₀ (bz k q)) (x, 0) v j) s := fun v j =>
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt.comp
          (hF.clm_apply continuousAt_const)
      filter_upwards [hbc.continuousAt.preimage_mem_nhds (hopen.mem_nhds hd),
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousAt.comp
          ((contMDiffAt_coords d.mem_times hd).continuousAt.comp
            (f := fun x => bz k (x, 0)) hbc.continuousAt)).abs.eventually
            (Iio_mem_nhds hθ),
        (continuousAt_const.mul (((hp _ 0).mul (hp _ 1)).sub ((hp _ 1).mul (hp _ 0)))).eventually
          (Ioi_mem_nhds hpos)] with x h1 h2 h3
      exact Or.inr ⟨h1, h2, h3⟩
  have hcover : ∀ s, s ∈ P 1 ∨ s ∈ P (-1) := fun s => by
    rcases h.loc k s with ⟨i, a, w, e, hw, he, hev⟩ | ⟨hb, hplane⟩
    · rcases (abs_eq zero_le_one).1 he with rfl | rfl
      · exact Or.inl (Or.inl ⟨i, a, w, hw, hev⟩)
      · exact Or.inr (Or.inl ⟨i, a, w, hw, hev⟩)
    · obtain ⟨hd, hθ⟩ := h.abs_coords_le_of_mem_box hb
      have hθ' : |d.coords t₀ (bz k (s, 0)) 1| < 7 * μ := by linarith
      rcases lt_trichotomy (D s) 0 with hD | hD | hD
      · exact Or.inr (Or.inr ⟨hd, hθ', by linarith⟩)
      · exfalso
        have hflat := h.fderiv_coords_two_eq_zero hd hplane
        set X₁ := fderiv ℝ (fun q => d.coords t₀ (bz k q)) (s, 0) (1, 0)
        set X₂ := fderiv ℝ (fun q => d.coords t₀ (bz k q)) (s, 0) (0, 1)
        have hzero : ∀ (v : ℝ × ℝ), v.1 • X₁ + v.2 • X₂ = 0 → v = 0 := fun v hv => by
          refine h.eq_zero_of_fderiv_coords hd ?_
          rw [← hv, ← map_smul, ← map_smul, ← map_add]
          congr 1
          ext <;> simp
        have hD' : X₁ 0 * X₂ 1 - X₁ 1 * X₂ 0 = 0 := hD
        have hX1 : X₁ ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.fst
          (hzero (1, 0) (by simp [h0])))
        by_cases h00 : X₁ 0 = 0
        · have h10 : X₁ 1 ≠ 0 := fun h1 => hX1 (by
            ext j; fin_cases j <;> simp [h00, h1, hflat (1, 0), X₁])
          refine h10 (congrArg Prod.snd (hzero (-(X₂ 1), X₁ 1) ?_))
          rw [h00, zero_mul, zero_sub, neg_eq_zero] at hD'
          have h20 : X₂ 0 = 0 := (mul_eq_zero.1 hD').resolve_left h10
          ext j
          fin_cases j
          · simp [h00, h20]
          · simp; ring
          · simp [X₁, X₂, hflat]
        · refine h00 (congrArg Prod.snd (hzero (-(X₂ 0), X₁ 0) ?_))
          ext j
          fin_cases j
          · simp; ring
          · simp; linarith
          · simp [X₁, X₂, hflat]
      · exact Or.inl (Or.inr ⟨hd, hθ', by linarith⟩)
  have hdisj : ∀ s, s ∈ P 1 → s ∈ P (-1) → False := fun s h1 h2 => by
    rcases h1 with ⟨i, a, w, hw, hev⟩ | ⟨hd, hθ, hpos⟩
    · have := hex s i a w 1 (-1) hw abs_one (by simp) hev h2
      norm_num at this
    · rcases h2 with ⟨i, a, w, hw, hev⟩ | ⟨-, -, hpos'⟩
      · have := hex s i a w (-1) 1 hw (by simp) abs_one hev (Or.inr ⟨hd, hθ, hpos⟩)
        norm_num at this
      · linarith
  have hclopen : IsClopen (P 1) := by
    refine ⟨?_, hPo 1⟩
    have : (P 1)ᶜ = P (-1) := by
      ext s
      exact ⟨fun hs => (hcover s).resolve_left hs, fun h2 h1 => hdisj s h1 h2⟩
    exact ⟨this ▸ hPo (-1)⟩
  obtain ⟨ε, hε, hall⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s, s ∈ P ε := by
    rcases isClopen_iff.1 hclopen with h0 | h1
    · exact ⟨-1, Or.inr rfl, fun s =>
        (hcover s).resolve_left fun hs => by rw [h0] at hs; exact hs⟩
    · exact ⟨1, Or.inl rfl, fun s => h1 ▸ mem_univ s⟩
  exact ⟨ε, hε, fun s i a w e hw he hev =>
    hex s i a w e ε hw he (by rcases hε with rfl | rfl <;> simp) hev (hall s)⟩

/-- With the signs of the pieces, no combination with non-negative coefficients of the fields of
the bands and of the vector field is along the core. -/
theorem eq_zero_of_combination {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {k : Fin m}
    (hsign : ∀ s (i : Fin R.count) (a w e : ℝ), 0 < w → |e| = 1 →
      (∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), bz k q = bp i (a + w * q.1, e * q.2)) → e = ε)
    (s : ℝ) {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (heq : x • (show EuclideanSpace ℝ (Fin 1) × ℂ from mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ))
          (fun p => bz k (p.1, ε * p.2)) (s, 0) (0, 1)) +
        y • (show EuclideanSpace ℝ (Fin 1) × ℂ from
          B.vectorField (S.time (γ t₀)) (bz k (s, 0))) =
      q • (show EuclideanSpace ℝ (Fin 1) × ℂ from mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ))
        (fun p => bz k (p.1, ε * p.2)) (s, 0) (1, 0))) :
    x = 0 ∧ y = 0 := by
  have hμ := h.pos
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hbd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (bz k) (s, ε * 0) :=
    (h.isBandFamily.1 k).mdifferentiableAt (by simp)
  rw [mfderiv_comp_scale hbd, mfderiv_comp_scale hbd] at heq
  simp only [mul_zero, mul_one] at heq
  generalize hz : ε * 0 = z at heq
  rw [mul_zero] at hz
  subst hz
  let D : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (bz k) (s, 0)
  have hD : x • D (0, ε) + y • (show EuclideanSpace ℝ (Fin 1) × ℂ from
      B.vectorField (S.time (γ t₀)) (bz k (s, 0))) = q • D (1, 0) := heq
  -- in the chart
  have chart_case : ∀ (hd : B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀)
      (a : ℝ), a ≠ 0 →
      (show EuclideanSpace ℝ (Fin 3) from mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (d.coords t₀) (bz k (s, 0))
          (B.vectorField (S.time (γ t₀)) (bz k (s, 0)))) = point 0 0 a →
      x • fderiv ℝ (fun p => d.coords t₀ (bz k p)) (s, 0) (0, ε) + y • point 0 0 a =
        q • fderiv ℝ (fun p => d.coords t₀ (bz k p)) (s, 0) (1, 0) := by
    intro hd a _ hξ
    have hm := (h.isBandFamily.1 k).mdifferentiableAt (by simp) (x := (s, (0 : ℝ)))
    let T : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (d.coords t₀) (bz k (s, 0))
    have h1 := congrArg T hD
    rw [map_add, map_smul, map_smul, map_smul] at h1
    rw [← mfderiv_coords_comp d.mem_times hm hd, ← mfderiv_coords_comp d.mem_times hm hd, ← hξ]
    exact h1
  rcases h.loc k s with ⟨i, a, w, e, hw, he, hev⟩ | ⟨hb, hplane⟩
  · obtain rfl := hsign s i a w e hw he hev
    obtain ⟨hW, hper, hinj⟩ := h.windowed
    rcases sheared_eventually hW hper abs_one (by simp : |(-1 : ℝ)| = 1) hinj i (a + w * s) with
      ⟨v, n, T, -, hT, hu, hsh⟩ | hout
    · have hA : ∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℝ), bz k p = d.chart t₀ (μ • shearedPoint 1 (-1) 1 v
          ((a - R.wins.pos v - n) / (R.wins.speed v * μ) +
            w / (R.wins.speed v * μ) * p.1, e * p.2)) := by
        have ht : Tendsto (fun p : ℝ × ℝ => a + w * p.1) (𝓝 (s, 0)) (𝓝 (a + w * s)) :=
          (continuous_const.add (continuous_const.mul continuous_fst)).tendsto _
        filter_upwards [hev, ht.eventually hsh] with p hp hp'
        rw [hp, h.eq_sheared, hp']
        congr 4
        ring
      have hd : B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ := by
        rw [hA.self_of_nhds]; exact map_chart_mem d.mem_times _
      obtain ⟨a', ha', hξ⟩ := vectorField_coords d.mem_times hd
      have key := chart_case hd a' ha' hξ
      obtain ⟨e0, e1, e01⟩ := fderiv_smul_shearedPoint μ v _ _ e s
        (g := fun p => d.coords t₀ (bz k p)) (hA.mono fun p hp => by
          show d.coords t₀ (bz k p) = _
          rw [hp, coords_chart d.mem_times])
      rw [show ((0 : ℝ), e) = e • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, e01] at key
      have k0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) key
      have k1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) key
      have k2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) key
      simp [point, e0, e1] at k0 k1 k2
      have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
      have hσ : strandSign v * strandSign v = 1 := by fin_cases v <;> simp [strandSign]
      have hx0 : x = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_right hμ.ne'
        linear_combination (-2) * k0 + (2 * strandSign v) * k1 - (x * μ) * hee +
          (-(x * (e * e) * μ * ramp ((a - R.wins.pos v - n) / (R.wins.speed v * μ) +
            w / (R.wins.speed v * μ) * s)) / 2) * hσ
      have hq : q = 0 := by
        rw [hx0, zero_mul, eq_comm] at k1
        refine (mul_eq_zero.1 k1).resolve_right (mul_ne_zero hμ.ne' ?_)
        exact (div_pos hw (mul_pos (R.wins.speed_pos v) hμ)).ne'
      refine ⟨hx0, ?_⟩
      rw [hq, zero_mul] at k2
      exact (mul_eq_zero.1 k2).resolve_right ha'
    · set cb := crossingBand (d.chart t₀) R.wins R.width R.strip 1 μ i with hcb
      have hev' : bz k =ᶠ[𝓝 (s, 0)] fun p => cb (a + w * p.1, e * p.2) := by
        have ht : Tendsto (fun p : ℝ × ℝ => a + w * p.1) (𝓝 (s, 0)) (𝓝 (a + w * s)) :=
          (continuous_const.add (continuous_const.mul continuous_fst)).tendsto _
        filter_upwards [hev, ht.eventually hout] with p hp hp'
        rw [hp, h.eq_sheared, hp']
      have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ cb :=
        R.isExactBand.contMDiff_crossingBand (contMDiff_chart d.mem_times) 1 hμ
          (by linarith [h.eight_mul_le]) i
      have hA : HasFDerivAt (fun p : ℝ × ℝ => ((a + w * p.1, e * p.2) : ℝ × ℝ))
          ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) :=
        ((hasFDerivAt_fst.const_mul w).const_add a).prodMk (hasFDerivAt_snd.const_mul e)
      let Dc : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
        mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cb (a + w * s, 0)
      have hz : ∀ z : ℝ, z = 0 → ∀ u : ℝ × ℝ, (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cb (a + w * s, z) u) = Dc u := by
        rintro z rfl u
        rfl
      have hchain : ∀ v : ℝ × ℝ, D v = Dc (w * v.1, e * v.2) := fun v => by
        have h1 := ((hsm.mdifferentiableAt (by simp) (x := (a + w * s, e * 0))).hasMFDerivAt.comp
          (s, (0 : ℝ)) hA.hasMFDerivAt).congr_of_eventuallyEq hev'
        exact (DFunLike.congr_fun h1.mfderiv v).trans (hz _ (mul_zero e) (w * v.1, e * v.2))
      have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
      rw [hchain, hchain] at hD
      simp only [mul_zero, mul_one, hee] at hD
      have h0 : bz k (s, 0) = cb (a + w * s, 0) := by
        have := hev'.self_of_nhds
        simpa using this
      refine R.eq_zero_of_crossingBand (ζ := 1) hμ (by linarith [h.eight_mul_le]) i (a + w * s)
        (q := q * w) hx hy ?_
      rw [h0] at hD
      refine Eq.trans ?_ (hD.trans ?_)
      · rfl
      · rw [mul_smul]
        refine congrArg (q • ·) ?_
        show Dc (w, 0) = w • Dc (1, 0)
        rw [← map_smul]
        simp
  · have hd := (h.abs_coords_le_of_mem_box hb).1
    obtain ⟨a', ha', hξ⟩ := vectorField_coords d.mem_times hd
    have key := chart_case hd a' ha' hξ
    have hflat := h.fderiv_coords_two_eq_zero hd hplane
    have k2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) key
    simp [point, hflat] at k2
    have hy0 : y = 0 := k2.resolve_right ha'
    refine ⟨?_, hy0⟩
    rw [hy0, zero_smul, add_zero, ← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub] at key
    have := congrArg Prod.snd (h.eq_zero_of_fderiv_coords hd key)
    simpa [hε0] using this

/-- **The class of the smoothing.**  Lifts of the cores of the smoothed bands, framed by the vector
field, give germs of the class of these bands. -/
theorem exists_germ {V : ℝ × (ℝ × ℂ) → ℝ × ℂ} (hV : ContDiff ℝ ∞ V)
    (hVξ : ∀ s x, tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover ⟨x, V (s, x)⟩ =
      ⟨SolidTorus.cover x, B.vectorField s (SolidTorus.cover x)⟩) :
    ∃ a₀ : Fin m → ℝ → ℝ × ℂ, (∀ k, ContDiff ℝ ∞ (a₀ k)) ∧
      (∀ k s, SolidTorus.cover (a₀ k s) = bz k (s, 0)) ∧
      ∃ (_ : IsBandGermMod SolidTorus.deck fun k =>
          SolidTorus.fieldLift (a₀ k) fun s => V (S.time (γ t₀), a₀ k s))
        (hg : IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ)) fun k p => SolidTorus.cover
          (SolidTorus.fieldLift (a₀ k) (fun s => V (S.time (γ t₀), a₀ k s)) p)),
        hg.linkClass = OrientedLinkClass.mk bz h.isBandFamily := by
  choose ε hε hsign using h.exists_sign
  choose g hg hgb using fun k => SolidTorus.exists_lift (h.isBandFamily.1 k)
  let a₀ : Fin m → ℝ → ℝ × ℂ := fun k s => g k (s, 0)
  have ha₀ : ∀ k, ContDiff ℝ ∞ (a₀ k) := fun k =>
    (hg k).comp (contDiff_id.prodMk contDiff_const)
  have hb' : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) fun k p => bz k (p.1, ε k * p.2) :=
    h.isBandFamily.comp_sign hε
  have hmk : OrientedLinkClass.mk _ hb' = OrientedLinkClass.mk bz h.isBandFamily :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨fun _ k p => bz k (p.1, ε k * p.2), Equiv.refl _, ε,
      fun k => (hb'.1 k).comp contDiff_snd.contMDiff, fun _ _ => hb',
      fun k => by rcases hε k with h' | h' <;> simp [h'], rfl, fun k s t => by simp⟩)
  obtain ⟨hgm, hgg, hcls⟩ := linkClass_eq_mk_of_transverse hb'
    (Ξ := fun y => (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField (S.time (γ t₀)) y))
    ha₀ (fun k => hV.comp (contDiff_const.prodMk (ha₀ k)))
    (fun k s => (hgb k (s, 0)).trans (by simp))
    (fun k s => congrArg (fun y : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) =>
      (y.2 : EuclideanSpace ℝ (Fin 1) × ℂ)) (hVξ (S.time (γ t₀)) (a₀ k s)))
    fun k s x y q hx hy heq => h.eq_zero_of_combination (hε k) (hsign k) s (q := q) hx hy (by
      generalize hz : ε k * 0 = z at heq
      rw [mul_zero] at hz
      subst hz
      exact heq)
  exact ⟨a₀, ha₀, fun k s => hgb k (s, 0), hgm, hgg, hcls.trans hmk⟩

end IsSmoothedBands

end Reference

end HyperbolicData

end SkeinsOnBranes

end
