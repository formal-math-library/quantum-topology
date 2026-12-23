/-
Sweep-outs in a given class of maps of the three-sphere.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.SweepOutSphere
import Canon.Lemmas.Riemannian.Surgery.Width.SmallEnergy
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension

/-!
# Sweep-outs in a class

A sweep-out is in the class of a map of the 3-sphere when it is, along `sweepMap`, a map of the
3-sphere homotopic to it.  In a neighbourhood retract every class has sweep-outs, a class is kept
under small moves of a sweep-out, and a class that is not trivial has a positive lower bound for
the largest energy of a member.

## Main definitions

* `Riemannian.Width.IsSweepOutOf`.

## Main results

* `Riemannian.Width.exists_isSweepOutOf`, `Riemannian.Width.IsSweepOutOf.of_homotopic`.
* `Riemannian.Width.IsSweepOutOf.of_dist_le`.
* `Riemannian.Width.exists_pos_le_energy`.
-/

open Filter Set Topology MeasureTheory
open scoped unitInterval ContDiff

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K U : Set E} {π : E → E}

/-- A sweep-out in the class of a map of the 3-sphere. -/
def IsSweepOutOf (g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, K)) (u : ℝ → ℂ → E) : Prop
    :=
  IsSweepOut K u ∧ ∃ G : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, K),
    (∀ (s : I) (z : ℂ), (G (sweepMap (s, (z : OnePoint ℂ))) : E) = u s z) ∧ G.Homotopic g

/-- The class of a sweep-out is unique up to homotopy. -/
theorem IsSweepOutOf.homotopic {g g' : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, K)} {u : ℝ
    → ℂ → E} (h : IsSweepOutOf g u)
    (h' : IsSweepOutOf g' u) : g.Homotopic g' := by
  obtain ⟨-, G, hG, hh⟩ := h
  obtain ⟨-, G', hG', hh'⟩ := h'
  obtain rfl : G = G' := sphereMap_ext fun s z => Subtype.ext (by rw [hG, hG'])
  exact hh.symm.trans hh'

/-- Sweep-outs of a class are sweep-outs of every homotopic map. -/
theorem IsSweepOutOf.of_homotopic {g g' : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, K)} {u :
    ℝ → ℂ → E} (h : IsSweepOutOf g u)
    (hg : g.Homotopic g') : IsSweepOutOf g' u := by
  obtain ⟨hu, G, hG, hh⟩ := h
  exact ⟨hu, G, hG, hh.trans hg⟩

/-- Maps into a neighbourhood retract joined by segments in the neighbourhood are homotopic. -/
theorem homotopic_of_segment_subset {X : Type*} [TopologicalSpace X] (hπ : ContinuousOn π U)
    (hπK : MapsTo π U K) (hπid : ∀ v ∈ K, π v = v) {f g : C(X, K)}
    (h : ∀ x, segment ℝ (f x : E) (g x) ⊆ U) : f.Homotopic g := by
  have hU : ∀ p : I × X, (1 - (p.1 : ℝ)) • (f p.2 : E) + (p.1 : ℝ) • (g p.2 : E) ∈ U := fun p =>
    h p.2 ⟨1 - p.1, p.1, sub_nonneg.2 p.1.2.2, p.1.2.1, by ring, rfl⟩
  exact ⟨{
    toFun := fun p => ⟨π ((1 - (p.1 : ℝ)) • (f p.2 : E) + (p.1 : ℝ) • (g p.2 : E)), hπK (hU p)⟩
    continuous_toFun := (hπ.comp_continuous (by fun_prop) hU).subtype_mk _
    map_zero_left := fun x => Subtype.ext (by simp [hπid _ (f x).2])
    map_one_left := fun x => Subtype.ext (by simp [hπid _ (g x).2]) }⟩

/-- A class is kept when the sweep-out moves less than a fixed distance that keeps segments in
the neighbourhood. -/
theorem IsSweepOutOf.of_dist_le (hK : IsClosed K) (hπ : ContinuousOn π U)
    (hπK : MapsTo π U K) (hπid : ∀ v ∈ K, π v = v) {δ : ℝ} (hδ : Metric.cthickening δ K ⊆ U)
    {g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, K)} {u u' : ℝ → ℂ → E} (h : IsSweepOutOf
        g u) (hu' : IsSweepOut K u')
    (hd : ∀ s z, dist (u s z) (u' s z) ≤ δ) : IsSweepOutOf g u' := by
  have hsub : ∀ a ∈ K, ∀ b, dist a b ≤ δ → segment ℝ a b ⊆ U := fun a ha b hb => fun x hx => by
    refine hδ (Metric.mem_cthickening_of_dist_le x a δ K ha ?_)
    exact (Metric.mem_closedBall.1 (segment_subset_closedBall_left a b hx)).trans hb
  obtain ⟨hu, G, hG, hh⟩ := h
  obtain ⟨G', hG'⟩ := hu'.exists_sphereMap hK
  refine ⟨hu', G', hG', (homotopic_of_segment_subset hπ hπK hπid fun x => ?_).symm.trans hh⟩
  obtain ⟨⟨s, p⟩, rfl⟩ := sweepMap_surjective x
  refine hsub _ (G _).2 _ ?_
  refine OnePoint.denseRange_coe.induction_on
    (p := fun p => dist (G (sweepMap (s, p)) : E) (G' (sweepMap (s, p))) ≤ δ) p
    (isClosed_le (by fun_prop) continuous_const) fun z => ?_
  rw [hG, hG']
  exact hd s z

/-- Every class has a sweep-out. -/
theorem exists_isSweepOutOf [FiniteDimensional ℝ E] (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hπ : ContDiffOn ℝ ∞ π U) (hπK : MapsTo π U K) (hπid : ∀ v ∈ K, π v = v)
    (g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, K)) : ∃ u, IsSweepOutOf g u := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  let b := Module.finBasis ℝ E
  let e := b.equivFunL
  obtain ⟨F₀, hF₀⟩ := ContinuousMap.exists_restrict_eq (Y := Fin (Module.finrank ℝ E) → ℝ)
    Metric.isClosed_sphere ⟨fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => e (g x : E),
        by fun_prop⟩
  have hF : ∀ x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), e.symm (F₀ x) = g x := fun x =>
      by
    have := DFunLike.congr_fun hF₀ x
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk] at this
    rw [this, e.symm_apply_apply]
  obtain ⟨f, hf, hfd, -⟩ := ((e.symm.continuous.comp F₀.continuous).exists_contDiff_approx
    (⊤ : ℕ∞) continuous_const fun _ => hδ)
  have hnear : ∀ x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), dist (g x : E) (f x) ≤ δ :=
      fun x => by
    rw [dist_comm, ← hF x]
    exact (hfd x).le
  have hfU : ∀ x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), f x ∈ U := fun x =>
    hδU (Metric.mem_cthickening_of_dist_le _ _ δ K (g x).2 (by rw [dist_comm]; exact hnear x))
  obtain ⟨v, hv, hvS, huv⟩ := exists_sweepPoint_inv
  set u : ℝ → ℂ → E := fun s z => π (f (sweepPoint s z)) with hu
  have hsw : IsSweepOut K u :=
    ⟨hπ.comp_contDiff (hf.comp contDiff_sweepPoint) fun p => hfU ⟨_, sweepPoint_mem p.1 p.2⟩,
      ⟨fun s z => π (f (v s z)), hπ.comp_contDiff (hf.comp hv) fun p => hfU ⟨_, hvS p.1 p.2⟩,
        fun s z hz => by simp only [hu, huv s z hz]⟩,
      fun s z => hπK (hfU ⟨_, sweepPoint_mem s z⟩),
      fun s hs z => by simp only [hu, sweepPoint_of_nonpos hs z],
      fun s hs z => by simp only [hu, sweepPoint_of_one_le hs z]⟩
  refine ⟨u, hsw, ⟨fun x => ⟨π (f x), hπK (hfU x)⟩,
    (hπ.continuousOn.comp_continuous (hf.continuous.comp continuous_subtype_val) hfU).subtype_mk _⟩,
    fun s z => rfl, ?_⟩
  -- the homotopy to `g` runs along the segments from `g` to `f`, then retracts
  have hseg : ∀ p : I × (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), (1 - (p.1 : ℝ)) • (g p.2 :
      E) + (p.1 : ℝ) • f p.2 ∈ U := fun p => by
    refine hδU (Metric.mem_cthickening_of_dist_le _ _ δ K (g p.2).2 ?_)
    refine (Metric.mem_closedBall.1 (segment_subset_closedBall_left _ _ ?_)).trans (hnear p.2)
    exact ⟨1 - p.1, p.1, sub_nonneg.2 p.1.2.2, p.1.2.1, by ring, rfl⟩
  exact ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p => ⟨π ((1 - (p.1 : ℝ)) • (g p.2 : E) + (p.1 : ℝ) • f p.2), hπK (hseg p)⟩
    continuous_toFun := (hπ.continuousOn.comp_continuous (by fun_prop) hseg).subtype_mk _
    map_zero_left := fun x => Subtype.ext (by simp [hπid _ (g x).2])
    map_one_left := fun x => Subtype.ext (by simp) }⟩

/-- The energy of a map of the sphere with non-negative density is finite. -/
theorem IsSphereMap.integrable_meanDensity {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hs : ∀ x v w, G x v w = G x w v) (hG : Continuous G) {u : ℂ → E} (hu : IsSphereMap u)
    (h0 : ∀ z, 0 ≤ meanDensity G u z) : Integrable (meanDensity G u) := by
  obtain ⟨B, hB⟩ := hu.exists_bound hs hG
  have hd := hu.1.continuous_fderiv (by simp)
  have hc : Continuous (meanDensity G u) :=
    ((((hG.comp hu.1.continuous).clm_apply (hd.clm_apply continuous_const)).clm_apply
      (hd.clm_apply continuous_const)).add (((hG.comp hu.1.continuous).clm_apply
      (hd.clm_apply continuous_const)).clm_apply (hd.clm_apply continuous_const))).div_const 2
  refine (integrable_roundDensity.const_mul B).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 z), ← div_le_iff₀ (roundDensity_pos z)]
  exact hB z

/-- A real linear map of the plane is bounded by its values at `1` and `I`. -/
theorem sq_norm_le_add_sq (L : ℂ →L[ℝ] E) : ‖L‖ ^ 2 ≤ ‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2 := by
  have h : ‖L‖ ≤ Real.sqrt (‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2) := by
    refine L.opNorm_le_bound (Real.sqrt_nonneg _) fun z => ?_
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := Complex.ext (by simp) (by simp)
    calc ‖L z‖ = ‖z.re • L 1 + z.im • L Complex.I‖ := by
          rw [← map_smul, ← map_smul, ← map_add, ← hz]
      _ ≤ |z.re| * ‖L 1‖ + |z.im| * ‖L Complex.I‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ Real.sqrt (‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2) * ‖z‖ := by
          rw [Complex.norm_def, ← Real.sqrt_mul (by positivity), Complex.normSq_apply]
          refine Real.le_sqrt_of_sq_le ?_
          nlinarith [sq_nonneg (|z.re| * ‖L Complex.I‖ - |z.im| * ‖L 1‖), sq_abs z.re, sq_abs z.im]
  calc ‖L‖ ^ 2 ≤ Real.sqrt (‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt (by positivity)

/-- A class that is not trivial has a positive lower bound for the largest energy of a member
of a sweep-out. -/
theorem exists_pos_le_energy {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {K U : Set V} {π : V → V} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hπ : ContinuousOn π U) (hπK : MapsTo π U K) (hπid : ∀ v ∈ K, π v = v)
    {G : V → V →L[ℝ] V →L[ℝ] ℝ} (hs : ∀ x v w, G x v w = G x w v) (hGc : Continuous G)
    {c : ℝ} (hc : 0 < c)
    (hG : ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ G x v v) {g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4))
        1, K)} (hg : ¬ g.Nullhomotopic) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ u, IsSweepOutOf g u → ∃ s ∈ Icc (0 : ℝ) 1, θ ≤ energy G (u s) := by
  obtain ⟨ε, hε, h⟩ := exists_pos_nullhomotopic_of_small_energy.{0} hK hU hKU hπ hπK hπid
  refine ⟨c * ε ^ 2 / 2, by positivity, fun u hu => ?_⟩
  by_contra hne
  push Not at hne
  have hu₁ := hu.1
  obtain ⟨⟨hsm, -, hmem, -⟩, G₀, hG₀, hh⟩ := hu
  refine hg ?_
  obtain ⟨y, hy⟩ := h (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) sweepMap G₀
    sweepMap_surjective (fun a b hab => sweepMap_eq_iff hab)
    (fun s => by simp only [hG₀]; exact (hsm.comp (contDiff_prodMk_right (s : ℝ))).of_le (by simp))
    (fun s z₀ r hr => by
      simp only [hG₀]
      have hlow : ∀ z, c / 2 * ‖fderiv ℝ (u s) z‖ ^ 2 ≤ meanDensity G (u s) z := fun z => by
        rw [meanDensity]
        nlinarith [hG _ (hmem s z) (fderiv ℝ (u s) z 1), hG _ (hmem s z) (fderiv ℝ (u s) z
            Complex.I),
          sq_norm_le_add_sq (fderiv ℝ (u s) z)]
      have hint := (hu₁.isSphereMap s).integrable_meanDensity hs hGc
        fun z => le_trans (by positivity) (hlow z)
      have hint' : Integrable fun z => ‖fderiv ℝ (u s) z‖ ^ 2 := by
        refine (hint.const_mul (2 / c)).mono'
          (((hu₁.isSphereMap s).1.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_eq_mul_div,
          le_div_iff₀ hc]
        linarith [hlow z]
      refine (intervalIntegral_sq_norm_fderiv_le hint' (by linarith) (by linarith)).trans ?_
      have hE : c / 2 * ∫ z, ‖fderiv ℝ (u s) z‖ ^ 2 ≤ energy G (u s) := by
        rw [← integral_const_mul]
        exact integral_mono (hint'.const_mul _) hint hlow
      have := hne s s.2
      nlinarith)
  exact ⟨y, hh.symm.trans hy⟩

end Riemannian.Width
