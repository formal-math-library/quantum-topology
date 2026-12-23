/-
Coordinates of Seifert blocks over the plane without two points.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.Action
import Canon.Lemmas.Manifold3.SeifertBlocks.CuspModel
import Canon.Lemmas.Manifold3.SeifertBlocks.Flattening
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Coordinates over the plane without two points

Seifert blocks with positive multiplicities `β i` give a positive map of `ℝ × (ℂ ∖ {0, 1})` into
the manifold, of period `2π` in the fibre coordinate `φ`, in whose second coordinate the orbifold
structure of the base is standard: at the point `w = e^(u + θ I)`, `u ≤ 0`, of the `i`-th solid
torus the coordinate is `cusp i` of `conj w ^ β i e^(-b i t I)`, where `cusp i` is a multiple of
the inverse coordinate at `∞`, `0` or `1` for `i = 0`, `1`, `2`.

## Main results

* `Manifold3.SeifertBlocks.chart`: the coordinates.
* `Manifold3.SeifertBlocks.torus_eq_chart`: the solid tori in the coordinates.
* `Manifold3.SeifertBlocks.preservesAt_chart`, `isLocalDiffeomorphAt_chart`: the map is a positive
  local diffeomorphism.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- The pants in the flattened coordinate. -/
def chart (B : SeifertBlocks o α β a b) (p : ℝ × ℂ) : M :=
  B.pants (p.1, unflatten β p.2)

/-- The flattened circles with nonpositive parameter are those of the coordinate at the end. -/
theorem flatCircle_of_nonpos (hβ : ∀ i, 0 < β i) (i : Fin 3) {u : ℝ} (hu : u ≤ 0) (χ : ℝ) :
    flatCircle β i u χ = cusp i (Complex.exp (((β i * u : ℝ) : ℂ) - (χ : ℂ) * Complex.I)) := by
  have hk : ∀ j, (0 : ℝ) < β j := fun j => by exact_mod_cast hβ j
  revert i
  simp only [flatCircle, cusp, Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val, and_true]
  refine ⟨?_, ?_, ?_⟩
  · rw [outerProfile_of_nonpos (hk 0) hu, div_eq_mul_inv (4 : ℂ), ← Complex.exp_neg,
      Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_exp, neg_sub, sub_eq_add_neg, Complex.exp_add,
      ← Complex.ofReal_neg]
    push_cast
    ring
  · rw [innerProfile_of_nonpos (hk 1) hu, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_exp, sub_eq_add_neg, Complex.exp_add, neg_mul]
    push_cast
    ring
  · rw [innerProfile_of_nonpos (hk 2) hu, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_exp, sub_eq_add_neg, Complex.exp_add, neg_mul]
    push_cast
    ring

variable (B : SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i)

include hβ in
/-- **The solid tori in the coordinates.** -/
theorem torus_eq_chart (i : Fin 3) (t : ℝ) {u : ℝ} (hu : u ≤ 0) (θ : ℝ) :
    B.torus i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      B.chart ((α i : ℝ) * θ + (a i : ℝ) * t, cusp i (Complex.exp (((β i * u : ℝ) : ℂ) -
        (((β i : ℝ) * θ + (b i : ℝ) * t : ℝ) : ℂ) * Complex.I))) := by
  rw [B.torus_exp, chart, ← flatCircle_of_nonpos hβ i hu, unflatten_flatCircle hβ]

include hβ in
/-- The coordinates with one image. -/
theorem chart_eq_iff (φ φ' : ℝ) {z z' : ℂ} (hz : z ∈ ({0, 1}ᶜ : Set ℂ))
    (hz' : z' ∈ ({0, 1}ᶜ : Set ℂ)) :
    B.chart (φ, z) = B.chart (φ', z') ↔ z = z' ∧ ∃ k : ℤ, φ - φ' = k * (2 * Real.pi) := by
  obtain ⟨h, he⟩ := flatten_unflatten hβ hz
  obtain ⟨h', he'⟩ := flatten_unflatten hβ hz'
  refine (B.pants_eq_iff φ φ' _ _ h h').trans (and_congr_left fun _ => ⟨fun hu => ?_, fun hu => ?_⟩)
  · rw [← he, ← he', hu]
  · rw [hu]

include hβ in
/-- The coordinates are smooth. -/
theorem contMDiffOn_chart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ B.chart (univ ×ˢ {0, 1}ᶜ) := by
  refine B.contMDiffOn_pants.comp
    ((contDiffOn_fst.prodMk ((contDiffOn_unflatten hβ).comp contDiffOn_snd
      fun p hp => hp.2)).contMDiffOn) fun p hp => ⟨mem_univ _, (flatten_unflatten hβ hp.2).1⟩

include hβ in
/-- The coordinates are smooth at each point. -/
theorem contMDiffAt_chart {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ B.chart p :=
  (B.contMDiffOn_chart hβ).contMDiffAt
    ((isOpen_univ.prod ((toFinite _).isClosed.isOpen_compl)).mem_nhds ⟨mem_univ _, hp⟩)

include hβ in
/-- The differential of the coordinates is bijective. -/
theorem bijective_mfderiv_chart {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p) := by
  obtain ⟨hd, hf⟩ := flatten_unflatten hβ hp
  set g : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, unflatten β q.2)
  set f : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, flatten β q.2)
  have hU : IsOpen ({0, 1}ᶜ : Set ℂ) := (toFinite _).isClosed.isOpen_compl
  have hgd : DifferentiableAt ℝ g p := differentiableAt_fst.prodMk
    ((((contDiffOn_unflatten hβ).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).comp p
      differentiableAt_snd)
  have hgp : g p = (p.1, unflatten β p.2) := rfl
  have hfd : DifferentiableAt ℝ f (g p) := differentiableAt_fst.prodMk
    (((contDiffAt_flatten hβ hd).differentiableAt (by simp)).comp (g := flatten β) (f := Prod.snd)
      (g p) differentiableAt_snd)
  have hfg : f ∘ g =ᶠ[𝓝 p] id := by
    filter_upwards [(hU.preimage continuous_snd).mem_nhds hp] with q hq
    exact Prod.ext rfl (flatten_unflatten hβ hq).2
  have hinj : Injective (fderiv ℝ g p) := by
    have h := fderiv_comp p hfd hgd
    rw [hfg.fderiv_eq, fderiv_id] at h
    exact LeftInverse.injective (g := fderiv ℝ f (g p)) fun x =>
      (congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ × ℂ => L x) h).symm
  have hg : Bijective (fderiv ℝ g p) :=
    ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ g p : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ))).1 hinj⟩
  have hpd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.pants (g p) :=
    (B.contMDiffOn_pants.contMDiffAt
      ((isOpen_univ.prod isOpen_domain).mem_nhds ⟨mem_univ _, hd⟩)).mdifferentiableAt (by simp)
  have hb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.pants (g p)) :=
    SurgeryData.bijective_mfderiv_of_preservesAt (B.preservesAt_pants _ ⟨mem_univ _, hd⟩)
  change Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.pants ∘ g) p)
  rw [mfderiv_comp p hpd hgd.mdifferentiableAt, mfderiv_eq_fderiv]
  exact hb.comp hg

include hβ in
/-- The coordinates are positive. -/
theorem preservesAt_chart {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt o B.chart
      p := by
  let s : Set (ℝ × ℂ) := univ ×ˢ {0, 1}ᶜ
  have hconn : IsPreconnected s := isPreconnected_univ.prod
    ((toFinite _).countable.isConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])).isPreconnected
  set y₀ : ℂ := ((4 / 3 : ℝ) : ℂ) * Complex.I
  have hI0 : Complex.I ∈ domain := by
    refine ⟨mem_ball_zero_iff.2 (by simp), ?_⟩
    rintro (h | h)
    · exact Complex.I_ne_zero h
    · exact absurd (congrArg Complex.im h) (by simp)
  have hfar : ∀ i, ¬NearEnd i Complex.I := by
    have h : ‖Complex.I - ((3 / 4 : ℝ) : ℂ)‖ ^ 2 = 25 / 16 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      norm_num
    simp only [NearEnd, Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Matrix.cons_val, and_true, not_lt, h, Complex.norm_I]
    norm_num
  have hy : y₀ ∈ ({0, 1}ᶜ : Set ℂ) := by
    rw [show y₀ = flatten β Complex.I from (flatten_of_forall_not_nearEnd β hfar).symm]
    exact (bijOn_flatten hβ).mapsTo hI0
  let L : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap ((3 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℂ)
  have hL : ∀ q : ℝ × ℂ, L q = (q.1, ((3 / 4 : ℝ) : ℂ) * q.2) := fun q =>
    Prod.ext rfl Complex.real_smul
  have hdet : 0 < LinearMap.det (L : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) := by
    change 0 < LinearMap.det (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      ((3 / 4 : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)))
    rw [LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id]
    positivity
  have hev : B.pants ∘ L =ᶠ[𝓝 ((0 : ℝ), y₀)] B.chart := by
    have hsc : ((3 / 4 : ℝ) : ℂ) * y₀ = Complex.I := by
      rw [← mul_assoc, show ((3 / 4 : ℝ) : ℂ) * ((4 / 3 : ℝ) : ℂ) = 1 by push_cast; norm_num,
        one_mul]
    have hc : Tendsto (fun q : ℝ × ℂ => ((3 / 4 : ℝ) : ℂ) * q.2) (𝓝 (0, y₀)) (𝓝 Complex.I) :=
      hsc ▸ (continuous_const.mul continuous_snd).tendsto _
    filter_upwards [hc.eventually (flatten_eventuallyEq hβ hI0 hfar),
      hc.eventually (isOpen_domain.mem_nhds hI0)] with q hq hqd
    have hu : unflatten β q.2 = ((3 / 4 : ℝ) : ℂ) * q.2 := by
      refine Eq.trans (congrArg (unflatten β) ?_)
        ((injOn_flatten hβ).leftInvOn_invFunOn hqd)
      rw [hq, ← mul_assoc, show ((4 / 3 : ℝ) : ℂ) * ((3 / 4 : ℝ) : ℂ) = 1 by push_cast; norm_num,
        one_mul]
    simp only [comp_apply, hL, chart, hu]
  have hLy : L (0, y₀) ∈ (univ : Set ℝ) ×ˢ domain := by
    rw [hL, ← mul_assoc, show ((3 / 4 : ℝ) : ℂ) * ((4 / 3 : ℝ) : ℂ) = 1 by push_cast; norm_num,
      one_mul]
    exact ⟨mem_univ _, hI0⟩
  have h0 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt o
      B.chart ((0 : ℝ), y₀) := by
    refine ((B.preservesAt_pants _ hLy).comp
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
      ((B.contMDiffOn_pants.contMDiffAt ((isOpen_univ.prod isOpen_domain).mem_nhds
        hLy)).mdifferentiableAt (by simp)) L.differentiableAt.mdifferentiableAt
      ).congr_of_eventuallyEq hev
    rw [L.fderiv]
    exact hdet
  exact Manifold.Orientation.PreservesAt.of_isPreconnected hconn
    (fun q hq => (B.contMDiffAt_chart hβ hq.2).of_le (by simp))
    (fun q hq => B.bijective_mfderiv_chart hβ hq.2) ⟨mem_univ _, hy⟩ h0 ⟨mem_univ _, hp⟩

include hβ in
/-- The coordinates are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_chart {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ B.chart p := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ (B.bijective_mfderiv_chart hβ hp)
  filter_upwards [((toFinite _).isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hp]
      with q hq
  exact B.contMDiffAt_chart hβ hq

include hβ in
/-- Every point is on a core or has coordinates. -/
theorem exists_eq_chart_or_core (x : M) :
    (∃ φ, ∃ z ∈ ({0, 1}ᶜ : Set ℂ), B.chart (φ, z) = x) ∨ ∃ i t, B.torus i (t, 0) = x := by
  refine (B.cover x).imp_left ?_
  rintro ⟨φ, z, hz, rfl⟩
  exact ⟨φ, flatten β z, (bijOn_flatten hβ).mapsTo hz,
    congrArg (fun w => B.pants (φ, w)) ((injOn_flatten hβ).leftInvOn_invFunOn hz)⟩

include hβ in
/-- The cores are outside the coordinates. -/
theorem torus_zero_ne_chart (i : Fin 3) (t φ : ℝ) {z : ℂ} (hz : z ∈ ({0, 1}ᶜ : Set ℂ)) :
    B.torus i (t, 0) ≠ B.chart (φ, z) :=
  B.torus_zero_ne i t φ _ (flatten_unflatten hβ hz).1

include hβ in
/-- The circle action translates the fibre coordinate. -/
theorem circleAction_chart (s φ : ℝ) {z : ℂ} (hz : z ∈ ({0, 1}ᶜ : Set ℂ)) :
    B.circleAction s (B.chart (φ, z)) = B.chart (φ + s, z) :=
  B.circleAction_pants s φ (flatten_unflatten hβ hz).1

end Manifold3.SeifertBlocks
