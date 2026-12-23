/-
Riemannian coverings: lengths, balls, completeness and volume.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Riemannian.Complete
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Homotopy.Lifting

/-!
# Riemannian coverings

Let the local diffeomorphism `p` pull `g` back to `h`.  It keeps lengths of paths, and if it is a
covering map every path lifts to one of the same length.

* `Riemannian.IsPullbackMetric`: `h = p^* g`.
* `Riemannian.IsPullbackMetric.image_ball`: balls map onto balls.
* `Riemannian.IsPullbackMetric.isComplete`: a covering of a complete manifold is complete.
* `Riemannian.IsPullbackMetric.volumeMeasure_ball_le`: the volume of a ball downstairs is at most
  that of the ball upstairs.
-/

open Bundle Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal
open Manifold (riemannianEDist pathELength)

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {p : N → M}

/-- The smooth map `p` is a local diffeomorphism that pulls `g` back to `h`. -/
structure IsPullbackMetric
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x)) (p : N → M) : Prop where
  /-- The map is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ p
  /-- The upper metric is the pullback of the lower one. -/
  inner_eq : ∀ x v w, h.inner x v w =
    g.inner (p x) (mfderiv (𝓡 n) (𝓡 n) p x v) (mfderiv (𝓡 n) (𝓡 n) p x w)

namespace IsPullbackMetric

/-- Lengths of paths are kept. -/
theorem pathELength_comp (hp : IsPullbackMetric g h p) {γ : ℝ → N}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 γ (Icc 0 1)) :
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    pathELength (𝓡 n) (p ∘ γ) 0 1) =
      (letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
      pathELength (𝓡 n) γ 0 1) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo, Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hchain : mfderiv 𝓘(ℝ) (𝓡 n) (p ∘ γ) t =
      (mfderiv (𝓡 n) (𝓡 n) p (γ t)).comp (mfderiv 𝓘(ℝ) (𝓡 n) γ t) :=
    mfderiv_comp t ((hp.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero)
  rw [enorm_tangentSpace_eq g, enorm_tangentSpace_eq h, hchain, hp.inner_eq]
  rfl

/-- The map does not increase distances. -/
theorem riemannianEDist_map_le (hp : IsPullbackMetric g h p) (a b : N) :
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    riemannianEDist (𝓡 n) (p a) (p b)) ≤
      (letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
      riemannianEDist (𝓡 n) a b) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  refine le_of_forall_gt_imp_ge_of_dense fun L hL => ?_
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hL
  have hσ : ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 (p ∘ γ) (Icc 0 1) :=
    (hp.isLocalDiffeomorph.contMDiff.of_le (by simp)).comp_contMDiffOn hγ
  refine le_trans ?_ hlen.le
  rw [← hp.pathELength_comp hγ]
  exact Manifold.riemannianEDist_le_pathELength hσ (by simp [hγ0]) (by simp [hγ1]) zero_le_one

/-- **Paths lift** with their length. -/
theorem exists_lift_path (hp : IsPullbackMetric g h p) (hc : IsCoveringMap p) {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 γ (Icc 0 1)) {a : N} (ha : p a = γ 0) :
    ∃ Γ : ℝ → N, Γ 0 = a ∧ ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 Γ (Icc 0 1) ∧ EqOn (p ∘ Γ) γ (Icc 0 1) ∧
      (letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩;
        pathELength (𝓡 n) Γ 0 1) =
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩;
        pathELength (𝓡 n) γ 0 1) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let γI : C(unitInterval, M) := ⟨fun t => γ t, hγ.continuousOn.domRestrict⟩
  have h0 : γI 0 = p a := ha.symm
  let Γ : ℝ → N := IccExtend zero_le_one (hc.liftPath γI a h0)
  have hcont : Continuous Γ := (hc.liftPath γI a h0).continuous.Icc_extend'
  have heq : EqOn (p ∘ Γ) γ (Icc 0 1) := fun t ht => by
    simp only [comp_apply, Γ, IccExtend_of_mem zero_le_one _ ht]
    exact congrFun (hc.liftPath_lifts γI a h0) ⟨t, ht⟩
  have hΓ : ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 Γ (Icc 0 1) := fun t ht => by
    obtain ⟨Φ, hΦt, hΦ⟩ := hp.isLocalDiffeomorph (Γ t)
    have hγt : γ t = Φ (Γ t) := (heq ht).symm.trans (hΦ hΦt)
    have hinv : ContMDiffAt (𝓡 n) (𝓡 n) 1 Φ.symm (γ t) :=
      (Φ.symm.contMDiffOn.contMDiffAt
        (Φ.open_target.mem_nhds (hγt ▸ Φ.map_source hΦt))).of_le (by simp)
    refine (hinv.comp_contMDiffWithinAt t (hγ t ht)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        hcont.continuousWithinAt.preimage_mem_nhdsWithin (Φ.open_source.mem_nhds hΦt)] with s hs hs'
      rw [comp_apply, ← heq hs, comp_apply, hΦ hs']
      exact (Φ.left_inv hs').symm
    · rw [comp_apply, hγt]
      exact (Φ.left_inv hΦt).symm
  refine ⟨Γ, ?_, hΓ, heq, ?_⟩
  · show IccExtend zero_le_one _ 0 = a
    rw [IccExtend_of_mem zero_le_one _ (left_mem_Icc.2 zero_le_one)]
    exact hc.liftPath_zero γI a h0
  · rw [← hp.pathELength_comp hΓ]
    exact Manifold.pathELength_congr heq

/-- Points downstairs lift from nearby points without increase of distance. -/
theorem exists_lift_riemannianEDist_lt (hp : IsPullbackMetric g h p) (hc : IsCoveringMap p) {a : N}
    {y : M} {r : ℝ≥0∞}
    (hy : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      riemannianEDist (𝓡 n) (p a) y < r) :
    letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
    ∃ b, p b = y ∧ riemannianEDist (𝓡 n) a b < r := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hy
  obtain ⟨Γ, hΓ0, hΓ, heq, hlenΓ⟩ := hp.exists_lift_path hc hγ hγ0.symm
  exact ⟨Γ 1, (heq (right_mem_Icc.2 zero_le_one)).trans hγ1,
    (Manifold.riemannianEDist_le_pathELength hΓ hΓ0 rfl zero_le_one).trans_lt (hlenΓ ▸ hlen)⟩

/-- **Balls map onto balls.** -/
theorem image_ball (hp : IsPullbackMetric g h p) (hc : IsCoveringMap p) (a : N) (r : ℝ) :
    p '' ball h a r = ball g (p a) r := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨b, hb, rfl⟩
    exact (hp.riemannianEDist_map_le a b).trans_lt hb
  · obtain ⟨b, rfl, hb⟩ := hp.exists_lift_riemannianEDist_lt hc hy
    exact ⟨b, hb, rfl⟩

/-- Two points of a fibre that are near are equal. -/
theorem exists_separation [T2Space M] (hp : IsPullbackMetric g h p) (hc : IsCoveringMap p) (x : M) :
    letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
    ∃ δ > (0 : ℝ≥0∞), ∀ a b, p a = x → p b = x → riemannianEDist (𝓡 n) a b < δ → a = b := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) := isContinuousRiemannianBundle g
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨hdisc, U, hxU, hU, -, H, hH⟩ := hc x
  obtain ⟨δ, hδ, hδU⟩ := setOfPred_riemannianEDist_lt_subset_nhds (𝓡 n) (hU.mem_nhds hxU)
  refine ⟨δ, ENNReal.coe_pos.2 hδ, fun a b ha hb hab => ?_⟩
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hab
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ p ⁻¹' U := fun t ht => hδU <| by
    show riemannianEDist (𝓡 n) x (p (γ t)) < δ
    rw [← ha, ← hγ0]
    exact ((hp.riemannianEDist_map_le _ _).trans ((Manifold.riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc le_rfl ht.2)) rfl rfl ht.1).trans
        (Manifold.pathELength_mono le_rfl ht.2))).trans_lt hlen
  let σ : Icc (0 : ℝ) 1 → _ := fun t => (H ⟨γ t, hmem t t.2⟩).2
  have hσ : Continuous σ := continuous_snd.comp (H.continuous.comp
    (hγ.continuousOn.domRestrict.subtype_mk fun t => hmem t t.2))
  have hconst := PreconnectedSpace.constant (α := Icc (0 : ℝ) 1)
    (Subtype.preconnectedSpace isPreconnected_Icc) hσ
    (x := ⟨0, left_mem_Icc.2 zero_le_one⟩) (y := ⟨1, right_mem_Icc.2 zero_le_one⟩)
  have key : (⟨γ 0, hmem 0 (left_mem_Icc.2 zero_le_one)⟩ : p ⁻¹' U) =
      ⟨γ 1, hmem 1 (right_mem_Icc.2 zero_le_one)⟩ := H.injective (Prod.ext (Subtype.ext (by
    rw [hH, hH]
    show p (γ 0) = p (γ 1)
    rw [hγ0, hγ1, ha, hb])) hconst)
  rw [← hγ0, ← hγ1]
  exact congrArg Subtype.val key

/-- **A covering of a complete manifold is complete.** -/
theorem isComplete [T2Space M] (hp : IsPullbackMetric g h p) (hc : IsCoveringMap p)
    (hg : IsComplete g) : IsComplete h := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  intro u hu
  obtain ⟨x, hx⟩ := hg (p ∘ u) fun ε hε => by
    obtain ⟨m₀, hm₀⟩ := hu ε hε
    exact ⟨m₀, fun m hm k hk => (hp.riemannianEDist_map_le _ _).trans_lt (hm₀ m hm k hk)⟩
  obtain ⟨δ, hδ, hsep⟩ := hp.exists_separation hc x
  obtain ⟨η, -, hη, hηδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
  have hη0 : 0 < η := ENNReal.ofReal_pos.1 hη
  obtain ⟨m₁, hm₁⟩ := hu (η / 3) (by positivity)
  obtain ⟨m₂, hm₂⟩ := hx (η / 3) (by positivity)
  obtain ⟨b, hbx, hb⟩ :=
    hp.exists_lift_riemannianEDist_lt hc (a := u (max m₁ m₂)) (hm₂ _ (le_max_right _ _))
  refine ⟨b, fun ε hε => ?_⟩
  obtain ⟨m₃, hm₃⟩ := hx (min ε (η / 3)) (lt_min hε (by positivity))
  refine ⟨max m₁ (max m₂ m₃), fun m hm => ?_⟩
  obtain ⟨c, hcx, hc'⟩ := hp.exists_lift_riemannianEDist_lt hc (a := u m)
    (hm₃ m (le_trans (le_max_of_le_right (le_max_right _ _)) hm))
  have hcb : c = b := hsep c b hcx hbx <| by
    refine lt_of_lt_of_le ?_ hηδ.le
    have h1 : riemannianEDist (𝓡 n) c (u m) < ENNReal.ofReal (η / 3) := by
      rw [Manifold.riemannianEDist_comm]
      exact hc'.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    calc riemannianEDist (𝓡 n) c b
        ≤ riemannianEDist (𝓡 n) c (u m) + riemannianEDist (𝓡 n) (u m) b :=
          Manifold.riemannianEDist_triangle
      _ ≤ riemannianEDist (𝓡 n) c (u m) + (riemannianEDist (𝓡 n) (u m) (u (max m₁ m₂)) +
            riemannianEDist (𝓡 n) (u (max m₁ m₂)) b) := by
          gcongr
          exact Manifold.riemannianEDist_triangle
      _ < ENNReal.ofReal (η / 3) + (ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3)) :=
          ENNReal.add_lt_add h1 (ENNReal.add_lt_add
            (hm₁ m (le_trans (le_max_left _ _) hm) _ (le_max_left _ _)) hb)
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  rw [← hcb]
  exact hc'.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))

variable [MeasurableSpace N] [BorelSpace N] [MeasurableSpace M] [BorelSpace M]

/-- **Volumes of balls** do not drop on passing to a complete cover. -/
theorem volumeMeasure_ball_le [T2Space N] (hp : IsPullbackMetric g h p) (hc : IsCoveringMap p)
    (hh : IsComplete h) (a : N) (r : ℝ) :
    Riemannian.volumeMeasure g (ball g (p a) r) ≤ Riemannian.volumeMeasure h (ball h a r) := by
  let _ : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) N
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x) := isContinuousRiemannianBundle h
  choose Φ hxΦ hΦ using fun x => hp.isLocalDiffeomorph x
  choose K hK hKx hKΦ using fun x =>
    exists_compact_subset (Φ x).open_source (hxΦ x)
  obtain ⟨t, -, ht⟩ := (isCompact_setOf_riemannianEDist_le h hh a r).elim_nhds_subcover
    (fun x => interior (K x)) fun x _ => isOpen_interior.mem_nhds (hKx x)
  obtain ⟨m, e⟩ : ∃ m, Nonempty (Fin m ≃ t) := ⟨t.card, ⟨t.equivFin.symm⟩⟩
  obtain ⟨e⟩ := e
  set B := ball h a r
  have hB : MeasurableSet B := (Manifold.isOpen_setOf_riemannianEDist_lt a _).measurableSet
  let s : Fin m → Set N := fun i => B ∩ (K (e i : N) \ ⋃ (j : Fin m) (_ : j < i), K (e j : N))
  have hs : ∀ i, MeasurableSet (s i) := fun i =>
    hB.inter ((hK _).measurableSet.diff
      (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => (hK _).measurableSet))
  have hdisj : Pairwise (Disjoint on s) := by
    intro i j hij
    refine Set.disjoint_left.2 fun b hbi hbj => ?_
    rcases hij.lt_or_gt with hlt | hgt
    · exact hbj.2.2 (mem_iUnion₂.2 ⟨i, hlt, hbi.2.1⟩)
    · exact hbi.2.2 (mem_iUnion₂.2 ⟨j, hgt, hbj.2.1⟩)
  have hcover : B = ⋃ i, s i := by
    refine Subset.antisymm (fun b hb => ?_) (iUnion_subset fun i => inter_subset_left)
    have hle : riemannianEDist (𝓡 n) a b ≤ ENNReal.ofReal r :=
      le_of_lt (show riemannianEDist (𝓡 n) a b < ENNReal.ofReal r from hb)
    obtain ⟨x, hx, hbx⟩ := mem_iUnion₂.1 (ht hle)
    classical
    have hne : (Finset.univ.filter fun i => b ∈ K (e i : N)).Nonempty :=
      ⟨e.symm ⟨x, hx⟩, by simpa using interior_subset hbx⟩
    refine mem_iUnion.2 ⟨_, hb, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun hbj => ?_⟩
    obtain ⟨j, hj, hbj'⟩ := mem_iUnion₂.1 hbj
    exact (Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hbj'⟩)).not_gt hj
  calc Riemannian.volumeMeasure g (ball g (p a) r)
      = Riemannian.volumeMeasure g (⋃ i, p '' s i) := by rw [← image_iUnion, ← hcover,
          hp.image_ball hc]
    _ ≤ ∑' i, Riemannian.volumeMeasure g (p '' s i) := measure_iUnion_le _
    _ ≤ ∑' i, Riemannian.volumeMeasure h (s i) := ENNReal.tsum_le_tsum fun i => by
        have hsub : s i ⊆ K (e i : N) := fun b hb => hb.2.1
        rw [((hΦ (e i : N)).mono (hsub.trans (hKΦ _))).image_eq]
        refine (volumeMeasure_image_le_of_subset (g := h) (h := g) (C := 1)
          (Φ := (Φ (e i : N)).toOpenPartialHomeomorph)
          (Φ (e i : N)).contMDiffOn_toFun zero_le_one (fun x hx v => ?_) (hK _) (hKΦ _) (hs i)
          hsub).trans_eq (by simp)
        have hev : p =ᶠ[𝓝 x] Φ (e i : N) :=
          eventually_of_mem ((Φ (e i : N)).open_source.mem_nhds hx) (hΦ _)
        rw [one_pow, one_mul, hp.inner_eq]
        refine le_of_eq ?_
        show g.inner (Φ (e i : N) x) (mfderiv (𝓡 n) (𝓡 n) (Φ (e i : N)) x v)
          (mfderiv (𝓡 n) (𝓡 n) (Φ (e i : N)) x v) = _
        rw [← hev.mfderiv_eq, ← hev.self_of_nhds]
    _ = Riemannian.volumeMeasure h B := by
        rw [hcover, measure_iUnion hdisj hs]

end IsPullbackMetric

end Riemannian
