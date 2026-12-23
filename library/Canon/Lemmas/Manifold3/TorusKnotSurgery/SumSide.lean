/-
One summand of the reducible surgery on a torus knot.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumModel
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumSqueeze

/-!
# One side of the connected sum

Let `A` be modelled on the sphere minus the circle of plane coordinate `1` and `M` on the sphere
minus the circles of plane coordinate `1` and `-1`, each off exceptional fibres, with the same
orbit coordinates near the fibre `b = 0`.  Then `A` minus the pole is carried into `M`: by the
squeeze of the latitude on the model, and by the common fibre coordinates on the exceptional fibre.

## Main results

* `Manifold3.TorusKnotSum.exists_side_of_germ`: the general exceptional set.
* `Manifold3.TorusKnotSum.exists_side`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff
open Metric Manifold3.WeightedAction

noncomputable section

namespace Manifold3.TorusKnotSum

variable {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The latitude is the real part of the first coordinate. -/
theorem lat_eq_re (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : lat x = (fstCoord x).re := rfl

/-- A point of latitude below `1/2` is off the circle of plane coordinate `1`. -/
theorem mem_axisDomain_of_lat_lt (hx : lat x < 1 / 2) : x ∈ axisDomain := by
  intro h
  have h2 := norm_sq_add_norm_sq x
  rw [lat_eq_re, h, Complex.ofReal_re] at hx
  rw [h, Complex.norm_real, norm_norm] at h2
  nlinarith [norm_nonneg (sndCoord x)]

/-- A point of the axis domain with latitude above `-1/4` lies in the knot domain. -/
theorem mem_knotDomain_of_lat (hx : x ∈ axisDomain) (h' : -(1 / 4) < lat x) : x ∈ knotDomain := by
  refine ⟨hx, fun h => ?_⟩
  have h2 := norm_sq_add_norm_sq x
  rw [lat_eq_re, h, Complex.neg_re, Complex.ofReal_re] at h'
  rw [h, norm_neg, Complex.norm_real, norm_norm] at h2
  nlinarith [norm_nonneg (sndCoord x)]

/-- Only the centre of the chart at the pole has latitude `-1`. -/
theorem eq_poleChart_zero_iff : x = poleChart 0 ↔ lat x = -1 := by
  refine ⟨fun h => h ▸ poleChart_zero, fun h => ext_lat (h.trans poleChart_zero.symm) ?_⟩
  have h0 : ∀ y, lat y = -1 → rest y = 0 := fun y hy => by
    have h2 := lat_sq_add_norm_rest_sq y
    rw [hy] at h2
    simpa using h2
  rw [h0 x h, h0 _ poleChart_zero]

/-- Every other point has latitude above `-1`. -/
theorem lat_gt_of_ne_pole (hx : x ≠ poleChart 0) : -1 < lat x :=
  lt_of_le_of_ne (lat_mem_Icc x).1 fun h => hx (eq_poleChart_zero_iff.2 h.symm)

/-- The chart at the pole takes values in the axis domain. -/
theorem poleChart_mem_axisDomain (v : EuclideanSpace ℝ (Fin 3)) : poleChart v ∈ axisDomain :=
  mem_axisDomain_of_lat_lt (lat_poleChart_lt v)

/-- The squeeze carries the model of a summand into that of the sum. -/
theorem latShift_squeeze_mem (hx : x ∈ axisDomain) (h : x ≠ poleChart 0) :
    latShift squeeze x ∈ knotDomain := by
  have hlat := lat_gt_of_ne_pole h
  obtain ⟨h1, h2⟩ := lat_latShift_squeeze hlat
  refine mem_knotDomain_of_lat ?_ h2
  rcases lt_or_ge (lat x) (1 / 2) with hlt | hge
  · refine mem_axisDomain_of_lat_lt ?_
    rw [h1, ← squeeze_of_ge (le_refl (1 / 2 : ℝ))]
    exact strictMono_squeeze hlt
  · rwa [latShift_of_ge (fun _ => squeeze_of_ge) hge]

/-- The squeeze along meridians preserves the orientation. -/
theorem preservesAt_latShift_squeeze (hx : -1 < lat x) :
    (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3)
      (latShift squeeze) x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set P : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := poleChart 0
  have hU : IsPreconnected ({P}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [← stereographic'_source (n := 3) P, ← (stereographic' 3 P).symm_image_target_eq_source,
      stereographic'_target]
    exact isPreconnected_univ.image _
      (by simpa using (stereographic' 3 P).continuousOn_symm)
  obtain ⟨h1, h2⟩ := lat_latPoint (a := 1) (v := 0) (by simp)
  have hne : latPoint 1 0 ≠ P := fun h => by
    rw [eq_poleChart_zero_iff, h1] at h
    norm_num at h
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) hU (fun y hy => isLocalDiffeomorphAt_latShift_squeeze (lat_gt_of_ne_pole hy))
    (x₀ := latPoint 1 0) hne ?_ fun h => ?_
  · refine ((Manifold.sphereOrientation 3).preservesAt_id _).congr_of_eventuallyEq ?_
    filter_upwards [contMDiff_lat.continuous.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show (1 / 2 : ℝ) < lat (latPoint 1 0) by rw [h1]; norm_num))] with y hy
    exact (latShift_of_ge (fun _ => squeeze_of_ge) (le_of_lt hy)).symm
  · rw [eq_poleChart_zero_iff.1 h] at hx
    exact lt_irrefl _ hx

/-- Points of plane coordinate near `1` have latitude at least `1 / 2`. -/
theorem half_le_lat_planePoint {w f : ℂ} (hf : f ≠ 0) (h1 : 9 / 10 < w.re)
    (h2 : Complex.normSq w < 3 / 2) : 1 / 2 ≤ lat (planePoint w f) := by
  obtain ⟨c, hc, e1, e2⟩ := exists_coord_ofPair (a := w) (Or.inr (dir_ne_zero hf))
  have h := norm_sq_add_norm_sq (planePoint w f)
  rw [planePoint, e1, e2, norm_mul, norm_mul, norm_dir hf, Complex.norm_real,
    Real.norm_of_nonneg hc.le, mul_pow, Complex.sq_norm w] at h
  rw [lat_eq_re, planePoint, e1, Complex.re_ofReal_mul]
  have hc2 : (2 : ℝ) / 5 < c ^ 2 := by nlinarith [pow_pos hc 2]
  have hc3 : (3 : ℝ) / 5 < c := by nlinarith
  nlinarith [mul_lt_mul hc3 h1.le (by norm_num) hc.le]

variable {u v r s : ℤ}
  {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
  [IsManifold (𝓡 3) ∞ A] {oA : Manifold.Orientation (𝓡 3) A}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {LA gA : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → A}
  {LM gM : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- An injective local diffeomorphism of the axis domain composed with the chart at the pole
is one of space.
-/
theorem isLocalDiffeomorph_comp_poleChart
    (hA : ∀ x ∈ axisDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ LA x ∧
      (Manifold.sphereOrientation 3).PreservesAt oA LA x)
    (hAinj : InjOn LA axisDomain) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ (LA ∘ poleChart) ∧
      Injective (LA ∘ poleChart) :=
  ⟨fun v => (isLocalDiffeomorph_poleChart v).comp (K := 𝓡 3) (P := A)
      (hA _ (poleChart_mem_axisDomain v)).1,
    fun v w h => injective_poleChart
      (hAinj (poleChart_mem_axisDomain v) (poleChart_mem_axisDomain w) h)⟩

omit [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A] [IsManifold (𝓡 3) ∞ A]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Near the fibre `b = 0` the two models are joined through points of latitude at least `1 / 2`. -/
theorem eventually_exists_lat (huv : u * r + v * s = 1)
    (hAgerm : ∀ y₀, sndCoord y₀ = 0 → ∀ᶠ y in 𝓝 y₀, sndCoord y ≠ 0 →
      LA (planePoint ((1 + orbitCoord r s y) / (1 - orbitCoord r s y)) (fibreCoord u v y)) = gA y)
    (hMg : ∀ x ∈ knotDomain, sndCoord x ≠ 0 →
      LM x = gM (point u v r s (sndCoord x) ((planeCoord x - 1) / (planeCoord x + 1))))
    {y₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy₀ : sndCoord y₀ = 0) :
    ∀ᶠ y in 𝓝 y₀, sndCoord y ≠ 0 →
      ∃ x ∈ axisDomain, 1 / 2 ≤ lat x ∧ LA x = gA y ∧ LM x = gM y := by
  have hfst := fstCoord_ne_zero_of_sndCoord hy₀
  have hμ : ∀ᶠ z in 𝓝 (0 : ℂ), 9 / 10 < ((1 + z) / (1 - z)).re ∧
      Complex.normSq ((1 + z) / (1 - z)) < 3 / 2 := by
    have hc : ContinuousAt (fun z : ℂ => (1 + z) / (1 - z)) 0 :=
      (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (by simp)
    exact ((Complex.continuous_re.continuousAt.comp hc).eventually_const_lt (by norm_num)).and
      ((Complex.continuous_normSq.continuousAt.comp hc).eventually_lt_const (by norm_num))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hμ
  have hc : ContinuousAt (fun y => ‖sndCoord y‖ / ‖fstCoord y‖) y₀ :=
    continuous_sndCoord.norm.continuousAt.div continuous_fstCoord.norm.continuousAt
      (norm_ne_zero_iff.2 hfst)
  filter_upwards [hAgerm y₀ hy₀, hc.preimage_mem_nhds (Iio_mem_nhds
    (show ‖sndCoord y₀‖ / ‖fstCoord y₀‖ < min ε 1 by simp [hy₀, hε])),
    (isOpen_ne_fun continuous_fstCoord continuous_const).mem_nhds hfst] with y hy hyε ha
  intro hb
  have hn : ‖orbitCoord r s y‖ < min ε 1 := by
    rw [norm_orbitCoord ha hb]
    exact hyε
  obtain ⟨b1, b2⟩ := hball (y := orbitCoord r s y)
    (by rw [dist_zero_right]; exact hn.trans_le (min_le_left _ _))
  have hζ0 := orbitCoord_ne_zero (r := r) (s := s) ha hb
  have hζ1 : 1 - orbitCoord r s y ≠ 0 := one_sub_ne_zero (hn.trans_le (min_le_right _ _))
  have hf0 := fibreCoord_ne_zero (u := u) (v := v) ha hb
  set x := planePoint ((1 + orbitCoord r s y) / (1 - orbitCoord r s y)) (fibreCoord u v y)
  obtain ⟨e1, e2⟩ := planeCoord_planePoint
    (w := (1 + orbitCoord r s y) / (1 - orbitCoord r s y)) hf0
  have hxne : sndCoord x ≠ 0 := planePoint_snd_ne_zero hf0
  have hxA : x ∈ axisDomain := (mem_axisDomain_iff hxne).2 (by
    rw [e1, Ne, div_eq_one_iff_eq hζ1]
    exact fun e => hζ0 (by linear_combination e / 2))
  have hlat : 1 / 2 ≤ lat x := half_le_lat_planePoint hf0 b1 b2
  refine ⟨x, hxA, hlat, hy hb, ?_⟩
  rw [hMg x (mem_knotDomain_of_lat hxA (by linarith)) hxne, e1, point_congr e2]
  refine congrArg gM ((congrArg (point u v r s _) ?_).trans (point_coord huv ha hb))
  field_simp
  ring

/-- **One side of a connected sum**, with any exceptional set `Z` near which the two models are
joined through points of latitude at least `1 / 2`. -/
theorem exists_side_of_germ {Z : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hA : ∀ x ∈ axisDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ LA x ∧
      (Manifold.sphereOrientation 3).PreservesAt oA LA x)
    (hAinj : InjOn LA axisDomain)
    (hcompat : ∀ y₀, y₀ ∈ Z → ∀ᶠ y in 𝓝 y₀, y ∉ Z →
      ∃ x ∈ axisDomain, 1 / 2 ≤ lat x ∧ LA x = gA y ∧ LM x = gM y)
    (hgA : ∀ y, y ∈ Z → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ gA y ∧
      (Manifold.sphereOrientation 3).PreservesAt oA gA y)
    (hgAinj : InjOn gA Z)
    (hAdisj : ∀ x ∈ axisDomain, ∀ y, y ∈ Z → LA x ≠ gA y)
    (hAcov : ∀ a, (∃ x ∈ axisDomain, LA x = a) ∨ ∃ y, y ∈ Z ∧ gA y = a)
    (hM : ∀ x ∈ knotDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ LM x ∧
      (Manifold.sphereOrientation 3).PreservesAt oM LM x)
    (hMinj : InjOn LM knotDomain)
    (hgM : ∀ y, y ∈ Z → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ gM y ∧
      (Manifold.sphereOrientation 3).PreservesAt oM gM y)
    (hgMinj : InjOn gM Z)
    (hMdisj : ∀ x ∈ knotDomain, ∀ y, y ∈ Z → LM x ≠ gM y) :
    ∃ j : A → M,
      (∀ a, a ≠ LA (poleChart 0) →
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j a ∧ oA.PreservesAt oM j a) ∧
      InjOn j {LA (poleChart 0)}ᶜ ∧
      j '' {LA (poleChart 0)}ᶜ =
        LM '' {x | x ∈ knotDomain ∧ -(1 / 4) < lat x} ∪ gM '' Z ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → j (LA (poleChart v)) = LM (bandPoint v) := by
  classical
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨poleChart 0⟩
  set P := poleChart 0 with hP_def
  have hP : P ∈ axisDomain := poleChart_mem_axisDomain 0
  set j : A → M := fun a =>
    if h : ∃ x ∈ axisDomain, LA x = a then LM (latShift squeeze h.choose)
    else gM (invFunOn gA Z a)
  have hjL : ∀ x ∈ axisDomain, j (LA x) = LM (latShift squeeze x) := by
    intro x hx
    have h : ∃ x' ∈ axisDomain, LA x' = LA x := ⟨x, hx, rfl⟩
    simp only [j, dif_pos h, hAinj h.choose_spec.1 hx h.choose_spec.2]
  have hjg : ∀ y, y ∈ Z → j (gA y) = gM y := by
    intro y hy
    have h : ¬∃ x ∈ axisDomain, LA x = gA y := fun ⟨x, hx, e⟩ => hAdisj x hx y hy e
    simp only [j, dif_neg h]
    rw [hgAinj.leftInvOn_invFunOn (show y ∈ Z from hy)]
  have hgP : ∀ y, y ∈ Z → gA y ≠ LA P := fun y hy e => hAdisj P hP y hy e.symm
  have hcase : ∀ a, a ≠ LA P →
      (∃ x ∈ axisDomain, x ≠ P ∧ LA x = a) ∨ ∃ y, y ∈ Z ∧ gA y = a := by
    intro a ha
    rcases hAcov a with ⟨x, hx, rfl⟩ | h
    · exact Or.inl ⟨x, hx, fun e => ha (by rw [e]), rfl⟩
    · exact Or.inr h
  refine ⟨j, fun a ha => ?_, ?_, ?_, fun w hw => ?_⟩
  · rcases hcase a ha with ⟨x, hx, hxP, rfl⟩ | ⟨y₀, hy₀, rfl⟩
    · have hlat := lat_gt_of_ne_pole hxP
      have hmem := latShift_squeeze_mem hx hxP
      have hev : (fun z => j (LA z)) =ᶠ[𝓝 x] LM ∘ latShift squeeze := by
        filter_upwards [isOpen_axisDomain.mem_nhds hx] with z hz using hjL z hz
      have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (LM ∘ latShift squeeze) x :=
        (isLocalDiffeomorphAt_latShift_squeeze hlat).comp (K := 𝓡 3) (P := M) (hM _ hmem).1
      have hj := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hA x hx).1 hd hev
      refine ⟨hj, Manifold.Orientation.PreservesAt.of_comp_right (hA x hx).2 ?_
        (hj.contMDiffAt.mdifferentiableAt (by simp))
        ((hA x hx).1.contMDiffAt.mdifferentiableAt (by simp))⟩
      refine ((hM _ hmem).2.comp (preservesAt_latShift_squeeze hlat)
        ((hM _ hmem).1.contMDiffAt.mdifferentiableAt (by simp))
        ((contMDiffAt_latShift_squeeze hlat).mdifferentiableAt (by simp))).congr_of_eventuallyEq
        hev.symm
    · have hev : (fun y => j (gA y)) =ᶠ[𝓝 y₀] gM := by
        filter_upwards [hcompat y₀ hy₀] with y hy
        by_cases hb : y ∈ Z
        · exact hjg y hb
        obtain ⟨x, hx, hlat, e1, e2⟩ := hy hb
        rw [← e1, hjL x hx, latShift_of_ge (fun _ => squeeze_of_ge) hlat, e2]
      have hj := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hgA y₀ hy₀).1
        (hgM y₀ hy₀).1 hev
      exact ⟨hj, Manifold.Orientation.PreservesAt.of_comp_right (hgA y₀ hy₀).2
        ((hgM y₀ hy₀).2.congr_of_eventuallyEq hev.symm)
        (hj.contMDiffAt.mdifferentiableAt (by simp))
        ((hgA y₀ hy₀).1.contMDiffAt.mdifferentiableAt (by simp))⟩
  · intro a ha b hb hab
    rcases hcase a ha with ⟨x, hx, hxP, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases hcase b hb with ⟨x', hx', hxP', rfl⟩ | ⟨y', hy', rfl⟩
    · rw [hjL x hx, hjL x' hx'] at hab
      have e := hMinj (latShift_squeeze_mem hx hxP) (latShift_squeeze_mem hx' hxP') hab
      rw [← latShift_squeezeInv_squeeze (lat_gt_of_ne_pole hxP), e,
        latShift_squeezeInv_squeeze (lat_gt_of_ne_pole hxP')]
    · rw [hjL x hx, hjg y' hy'] at hab
      exact absurd hab (hMdisj _ (latShift_squeeze_mem hx hxP) y' hy')
    · rw [hjg y hy, hjL x' hx'] at hab
      exact absurd hab.symm (hMdisj _ (latShift_squeeze_mem hx' hxP') y hy)
    · rw [hjg y hy, hjg y' hy'] at hab
      rw [hgMinj hy hy' hab]
  · ext m
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases hcase a ha with ⟨x, hx, hxP, rfl⟩ | ⟨y, hy, rfl⟩
      · exact Or.inl ⟨_, ⟨latShift_squeeze_mem hx hxP,
          (lat_latShift_squeeze (lat_gt_of_ne_pole hxP)).2⟩, (hjL x hx).symm⟩
      · exact Or.inr ⟨y, hy, (hjg y hy).symm⟩
    · rintro (⟨z, ⟨hz, hzl⟩, rfl⟩ | ⟨y, hy, rfl⟩)
      · obtain ⟨h1, h2⟩ := lat_latShift_squeezeInv hzl
        have hx : latShift squeezeInv z ∈ axisDomain := by
          rcases lt_or_ge (lat (latShift squeezeInv z)) (1 / 2) with hlt | hge
          · exact mem_axisDomain_of_lat_lt hlt
          · have e := latShift_squeeze_squeezeInv hzl
            rw [latShift_of_ge (fun _ => squeeze_of_ge) hge] at e
            rw [e]
            exact hz.1
        refine ⟨LA (latShift squeezeInv z), fun e => ?_, ?_⟩
        · rw [hAinj hx hP e, hP_def, poleChart_zero] at h2
          exact lt_irrefl _ h2
        · rw [hjL _ hx, latShift_squeeze_squeezeInv hzl]
      · exact ⟨gA y, hgP y hy, hjg y hy⟩
  · rw [hjL _ (poleChart_mem_axisDomain w), latShift_squeeze_poleChart hw]

/-- **One side of the connected sum.** -/
theorem exists_side (huv : u * r + v * s = 1)
    (hA : ∀ x ∈ axisDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ LA x ∧
      (Manifold.sphereOrientation 3).PreservesAt oA LA x)
    (hAinj : InjOn LA axisDomain)
    (hAgerm : ∀ y₀, sndCoord y₀ = 0 → ∀ᶠ y in 𝓝 y₀, sndCoord y ≠ 0 →
      LA (planePoint ((1 + orbitCoord r s y) / (1 - orbitCoord r s y)) (fibreCoord u v y)) = gA y)
    (hgA : ∀ y, sndCoord y = 0 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ gA y ∧
      (Manifold.sphereOrientation 3).PreservesAt oA gA y)
    (hgAinj : InjOn gA {y | sndCoord y = 0})
    (hAdisj : ∀ x ∈ axisDomain, ∀ y, sndCoord y = 0 → LA x ≠ gA y)
    (hAcov : ∀ a, (∃ x ∈ axisDomain, LA x = a) ∨ ∃ y, sndCoord y = 0 ∧ gA y = a)
    (hM : ∀ x ∈ knotDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ LM x ∧
      (Manifold.sphereOrientation 3).PreservesAt oM LM x)
    (hMinj : InjOn LM knotDomain)
    (hMg : ∀ x ∈ knotDomain, sndCoord x ≠ 0 →
      LM x = gM (point u v r s (sndCoord x) ((planeCoord x - 1) / (planeCoord x + 1))))
    (hgM : ∀ y, sndCoord y = 0 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ gM y ∧
      (Manifold.sphereOrientation 3).PreservesAt oM gM y)
    (hgMinj : InjOn gM {y | sndCoord y = 0})
    (hMdisj : ∀ x ∈ knotDomain, ∀ y, sndCoord y = 0 → LM x ≠ gM y) :
    ∃ j : A → M,
      (∀ a, a ≠ LA (poleChart 0) →
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j a ∧ oA.PreservesAt oM j a) ∧
      InjOn j {LA (poleChart 0)}ᶜ ∧
      j '' {LA (poleChart 0)}ᶜ =
        LM '' {x | x ∈ knotDomain ∧ -(1 / 4) < lat x} ∪ gM '' {y | sndCoord y = 0} ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → j (LA (poleChart v)) = LM (bandPoint v) :=
  exists_side_of_germ hA hAinj
    (fun y₀ hy₀ => eventually_exists_lat huv hAgerm hMg (y₀ := y₀) hy₀)
    hgA hgAinj hAdisj hAcov hM hMinj hgM hgMinj hMdisj

end Manifold3.TorusKnotSum
