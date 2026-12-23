import Canon.Other.Proofs.Lemmas.Analysis.HalfDiscMap
import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.BoundaryChart
import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.SmoothQuad
import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.TriangleBoundary
import Canon.Other.Proofs.Lemmas.Topology.Plane.SmoothStraightening
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The standard triangle as a half disc, straightened along a side

A parametrisation of the triangle near one side, smooth off the side only, is completed to a
homeomorphism of the closed upper half disc onto the triangle that is a diffeomorphism inside and
is, in this parametrisation, smooth along the diameter.

## Main results

* `Canon.exists_triangleHalf`
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology ContDiff Manifold

namespace Canon

/-- The closed upper half of the unit disc in coordinates. -/
def seamUpper : Set (ℝ × ℝ) := seamClosedDisc ∩ {p | 0 ≤ p.2}

/-- The open upper half of the unit disc in coordinates. -/
def seamUpperInterior : Set (ℝ × ℝ) := seamDisc ∩ {p | 0 < p.2}

/-- A parametrisation of the standard triangle by the closed upper half disc, smooth inside, with
the diameter on the `k`-th side and the top at the opposite corner. -/
structure IsTriangleHalf (k : Fin 3) (L : ℝ × ℝ → EuclideanPlane) : Prop where
  continuousOn : ContinuousOn L seamUpper
  bijOn : BijOn L seamUpperInterior stdTriangleInterior
  contDiffAt : ∀ p ∈ seamUpperInterior, ContDiffAt ℝ ∞ L p
  det_pos : ∀ p ∈ seamUpperInterior, 0 < fderiv ℝ L p (1, 0) 0 * fderiv ℝ L p (0, 1) 1 -
    fderiv ℝ L p (0, 1) 0 * fderiv ℝ L p (1, 0) 1
  top : L (0, 1) = stdTriangleVertex (k + 2)
  seam : BijOn (fun X => L (X, 0)) (Ioo (-1) 1) (stdTriangleSide k)
  northEast : BijOn L (quarterArc 1 1) (stdTriangleSide (k + 1))
  northWest : BijOn L (quarterArc (-1) 1) (stdTriangleSide (k + 2))

/-- The triangle boundary as an oriented line through the straightening at the top corner. -/
lemma exists_line_parameter (k : Fin 3) (c : BoundaryCollar complexTriangleInterior)
    (harc : BijOn (fun s => c (s, 0)) univ (planeToComplex '' stdTriangleSide k))
    (hleft : c.left = planeToComplex (stdTriangleVertex k))
    (hright : c.right = planeToComplex (stdTriangleVertex (k + 1)))
    {F : ℂ → ℂ} (hFc : ContinuousOn F (closedBall 0 1)) (hFi : InjOn F (closedBall 0 1))
    (hFb : F '' ball 0 1 = complexTriangleInterior)
    (hFf : F '' sphere 0 1 = frontier complexTriangleInterior)
    (hFs : ContDiffOn ℝ ∞ F (ball 0 1))
    (hFd : ∀ z ∈ ball (0 : ℂ) 1, 0 < planeWedge (fderiv ℝ F z 1) (fderiv ℝ F z Complex.I))
    (hG : ∀ ζ s, ‖ζ‖ = 1 → F ζ = c (s, 0) →
      ∃ G : ℂ → ℝ × ℝ, (∀ᶠ w in 𝓝 ζ, ContDiffAt ℝ ∞ G w) ∧ G ζ = (s, 0) ∧
        Bijective (fderiv ℝ G ζ) ∧
        ∀ᶠ w in 𝓝[closedBall 0 1] ζ, G w ∈ halfStrip ∧ c (G w) = F w) :
    ∃ (P : ℂ) (a b : ℝ), ‖P‖ = 1 ∧ a < b ∧ F P = planeToComplex (stdTriangleVertex (k + 2)) ∧
      BijOn (fun x : ℝ => F (lineToCircle P x)) (Ioo a b) (planeToComplex '' stdTriangleSide k) ∧
      BijOn (fun x : ℝ => F (lineToCircle P x)) (Ioi b)
        (planeToComplex '' stdTriangleSide (k + 1)) ∧
      BijOn (fun x : ℝ => F (lineToCircle P x)) (Iio a)
        (planeToComplex '' stdTriangleSide (k + 2)) := by
  have hU := isJordanDomain_complexTriangleInterior
  set e := planeToComplex with he
  set B := stdTriangle \ stdTriangleInterior with hB
  have hfr : frontier complexTriangleInterior = e '' B := frontier_complexTriangleInterior
  rw [hfr] at hFf
  -- the inverse on the boundary
  set Fi := invFunOn F (sphere 0 1)
  have hFiS : ∀ y ∈ e '' B, ‖Fi y‖ = 1 ∧ F (Fi y) = y := fun y hy => by
    obtain ⟨h₁, h₂⟩ := invFunOn_pos (f := F) (s := sphere (0 : ℂ) 1) (b := y) (hFf.ge hy)
    exact ⟨mem_sphere_zero_iff_norm.1 h₁, h₂⟩
  have hFsph : InjOn F (sphere 0 1) := hFi.mono sphere_subset_closedBall
  have hFic : ContinuousOn Fi (e '' B) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨F '' (sphere 0 1 ∩ C),
      (((isCompact_sphere 0 1).inter_right hC).image_of_continuousOn
        (hFc.mono (inter_subset_left.trans sphere_subset_closedBall))).isClosed, ?_⟩
    ext y
    refine ⟨fun ⟨hy, hyB⟩ => ⟨⟨Fi y, ⟨mem_sphere_zero_iff_norm.2 (hFiS y hyB).1, hy⟩,
      (hFiS y hyB).2⟩, hyB⟩, ?_⟩
    rintro ⟨⟨z, ⟨hz, hzC⟩, rfl⟩, hyB⟩
    refine ⟨?_, hyB⟩
    show Fi (F z) ∈ C
    rwa [hFsph (mem_sphere_zero_iff_norm.2 (hFiS _ hyB).1) hz (hFiS _ hyB).2]
  have hvB : ∀ j, e (stdTriangleVertex j) ∈ e '' B := fun j =>
    mem_image_of_mem _ (stdTriangleVertex_mem_boundary j)
  have hsB : ∀ j, e '' stdTriangleSide j ⊆ e '' B := fun j =>
    image_mono (stdTriangleSide_subset_boundary j)
  set P := Fi (e (stdTriangleVertex (k + 2))) with hP_def
  obtain ⟨hP, hFP⟩ := hFiS _ (hvB (k + 2))
  have hP0 : P ≠ 0 := fun h => by rw [← hP_def, h, norm_zero] at hP; exact zero_ne_one hP
  -- the coordinate on the circle less `P`
  set crd : ℂ → ℝ := fun ζ => (Complex.I * (P + ζ) / (P - ζ)).re
  have hcrd : ∀ x : ℝ, crd (lineToCircle P x) = x := fun x => by
    have h0 := add_I_ne_zero (u := (x : ℂ)) (by simp)
    have e1 : Complex.I * (P + lineToCircle P x) / (P - lineToCircle P x) = x := by
      rw [div_eq_iff (sub_ne_zero.2 (lineToCircle_ne hP (u := (x : ℂ)) (by simp)).symm),
        lineToCircle]
      field_simp
      ring
    simp only [crd, e1, Complex.ofReal_re]
  have hcrd' : ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ ≠ P → lineToCircle P (crd ζ : ℂ) = ζ := fun ζ hζ hne => by
    obtain ⟨x, rfl⟩ := exists_lineToCircle_eq hP hζ hne
    rw [hcrd]
  have hcrdc : ∀ ζ, ζ ≠ P → ContinuousAt crd ζ := fun ζ hne =>
    Complex.continuous_re.continuousAt.comp ((by fun_prop : Continuous fun z : ℂ =>
      Complex.I * (P + z)).continuousAt.div (by fun_prop) (sub_ne_zero.2 hne.symm))
  set M : ℝ → ℂ := fun x => F (lineToCircle P x)
  have hMs : ∀ x : ℝ, lineToCircle P x ∈ sphere (0 : ℂ) 1 := fun x =>
    mem_sphere_zero_iff_norm.2 ((norm_lineToCircle hP (u := (x : ℂ)) (by simp)).2 (by simp))
  have hMc : Continuous M := (hFc.mono sphere_subset_closedBall).comp_continuous
    (continuous_iff_continuousAt.2 fun x => ((contDiffAt_lineToCircle (P := P) (u := (x : ℂ))
      (by simp)).continuousAt.comp Complex.continuous_ofReal.continuousAt)) hMs
  have hMi : Injective M := fun x y h => by
    simpa using lineToCircle_injective hP (u := (x : ℂ)) (v := (y : ℂ)) (by simp) (by simp)
      (hFsph (hMs x) (hMs y) h)
  have hMB : ∀ x, M x ∈ e '' B := fun x => hFf.le (mem_image_of_mem F (hMs x))
  have hneP : ∀ y ∈ e '' B, y ≠ e (stdTriangleVertex (k + 2)) → Fi y ≠ P := fun y hy hne h =>
    hne (by rw [← (hFiS y hy).2, h, hFP])
  set ψ : ℂ → ℝ := fun y => crd (Fi y)
  have hψ : ∀ y ∈ e '' B, y ≠ e (stdTriangleVertex (k + 2)) → M (ψ y) = y := fun y hy hne => by
    show F (lineToCircle P (crd (Fi y))) = y
    rw [hcrd' _ (hFiS y hy).1 (hneP y hy hne), (hFiS y hy).2]
  have hMP : ∀ x, M x ≠ e (stdTriangleVertex (k + 2)) := fun x h => by
    refine lineToCircle_ne hP (u := (x : ℂ)) (by simp) (hFsph (hMs x) ?_ (h.trans hFP.symm))
    exact mem_sphere_zero_iff_norm.2 hP
  have hk : k + 2 ≠ k ∧ k + 2 ≠ k + 1 ∧ k + 1 ≠ k :=
    (show ∀ k : Fin 3, k + 2 ≠ k ∧ k + 2 ≠ k + 1 ∧ k + 1 ≠ k by decide) k
  have hsideP : ∀ j, ∀ y ∈ e '' stdTriangleSide j, y ≠ e (stdTriangleVertex (k + 2)) := by
    rintro j _ ⟨z, hz, rfl⟩ h
    exact stdTriangleVertex_notMem_side j (k + 2) (e.injective h ▸ hz)
  -- the arc in the coordinate
  set xs : ℝ → ℝ := fun s => ψ (c (s, 0))
  have hcs : ∀ s, c (s, 0) ∈ e '' stdTriangleSide k := fun s => harc.mapsTo (mem_univ s)
  have hxs : ∀ s, M (xs s) = c (s, 0) := fun s =>
    hψ _ (hsB k (hcs s)) (hsideP k _ (hcs s))
  have hxsc : Continuous xs := continuous_iff_continuousAt.2 fun s =>
    ContinuousAt.comp (g := crd) (f := fun s => Fi (c (s, 0)))
      (hcrdc _ (hneP _ (hsB k (hcs s)) (hsideP k _ (hcs s))))
      ((hFic.comp_continuous (c.continuousOn.comp_continuous (Continuous.prodMk_left 0) fun s =>
        mk_zero_mem_halfStrip s) fun s => hsB k (hcs s)).continuousAt)
  have hxsi : Injective xs := fun s t h =>
    harc.injOn (mem_univ s) (mem_univ t) (by rw [← hxs, ← hxs, h])
  set a := ψ (e (stdTriangleVertex k)) with ha_def
  set b := ψ (e (stdTriangleVertex (k + 1))) with hb_def
  have hMa : M a = e (stdTriangleVertex k) := hψ _ (hvB k) fun h =>
    hk.1 (injective_stdTriangleVertex (e.injective h)).symm
  have hMb : M b = e (stdTriangleVertex (k + 1)) := hψ _ (hvB (k + 1)) fun h =>
    hk.2.1 (injective_stdTriangleVertex (e.injective h)).symm
  have hlim : ∀ (l : Filter ℝ) (j : Fin 3), j ≠ k + 2 →
      Tendsto (fun s => c (s, 0)) l (𝓝 (e (stdTriangleVertex j))) →
      Tendsto xs l (𝓝 (ψ (e (stdTriangleVertex j)))) := fun l j hj h => by
    refine (hcrdc _ (hneP _ (hvB j) fun hh => hj (injective_stdTriangleVertex (e.injective hh)))
      ).tendsto.comp ((hFic _ (hvB j)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h, ?_⟩))
    exact Eventually.of_forall fun s => hsB k (hcs s)
  have hta : Tendsto xs atBot (𝓝 a) := hlim _ k hk.1.symm (hleft ▸ c.tendsto_left)
  have htb : Tendsto xs atTop (𝓝 b) := hlim _ (k + 1) hk.2.1.symm (hright ▸ c.tendsto_right)
  have hmono : StrictMono xs := by
    refine (hxsc.strictMono_of_inj hxsi).resolve_right fun hanti => ?_
    have hQ : ∀ᶠ z in 𝓝 (xs 0 : ℂ), ContDiffAt ℝ ∞ (lineToCircle P) z := by
      have h0 : ∀ᶠ z in 𝓝 (xs 0 : ℂ), z + Complex.I ≠ 0 :=
        (continuous_id.add continuous_const).continuousAt.eventually_ne
          (add_I_ne_zero (u := (xs 0 : ℂ)) (by simp))
      filter_upwards [h0] with z hz
      exact (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).mul
        ((contDiffAt_id.add contDiffAt_const).inv hz)
    have hQb : ∀ᶠ z in 𝓝 (xs 0 : ℂ), (z.im = 0 → ‖lineToCircle P z‖ = 1) ∧ (0 < z.im →
        ‖lineToCircle P z‖ < 1 ∧ ∃ d, d ≠ 0 ∧ HasDerivAt (lineToCircle P) d z) :=
      Eventually.of_forall fun z => ⟨fun h => (norm_lineToCircle hP h.ge).2 h,
        fun h => ⟨(norm_lineToCircle hP h.le).1 h, hasDerivAt_lineToCircle hP h.le⟩⟩
    obtain ⟨Φ, -, hΦ0, hΦev, hΦ1, hΦ2, -⟩ := c.exists_chart_comp hU.isOpen
      (fun z hz => hFb.le (mem_image_of_mem F hz))
      (fun z hz => hfr.ge (hFf.le (mem_image_of_mem F hz))) hFs hFd hG (Q := lineToCircle P)
      (x := xs 0) (s := 0) hQ (hasDerivAt_lineToCircle hP (by simp)) hQb (hxs 0)
    have hd : HasDerivAt (fun t : ℝ => (Φ t).1) (fderiv ℝ Φ (xs 0) 1).1 (xs 0) := by
      have hΦd : DifferentiableAt ℝ Φ (xs 0 : ℂ) := by
        by_contra hn
        simp [fderiv_zero_of_not_differentiableAt hn] at hΦ1
      exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (xs 0)
        (hΦd.hasFDerivAt.comp_hasDerivAt (xs 0)
          (by simpa using (hasDerivAt_id (xs 0)).ofReal_comp))
    have hslope := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (eventually_gt_nhds hΦ1)
    have hxlim : Tendsto xs (𝓝[>] 0) (𝓝[≠] xs 0) := tendsto_nhdsWithin_iff.2
      ⟨(hxsc.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_of_mem self_mem_nhdsWithin fun s hs => hxsi.ne (ne_of_gt hs)⟩
    have hΦxs : ∀ᶠ s in 𝓝[>] (0 : ℝ), (Φ (xs s)).1 = s := by
      have ht : Tendsto (fun s => (xs s : ℂ)) (𝓝[>] 0) (𝓝 (xs 0 : ℂ)) :=
        ((Complex.continuous_ofReal.comp hxsc).tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [ht.eventually hΦev] with s hs
      obtain ⟨h₁, h₂⟩ := hs (by simp)
      rw [show Φ (xs s) = (s, 0) from c.injOn h₁ (mk_zero_mem_halfStrip s) (h₂.trans (hxs s))]
    obtain ⟨s, hs₁, hs₂, hs₃⟩ :=
      ((hxlim.eventually hslope).and (hΦxs.and eventually_mem_nhdsWithin)).exists
    rw [slope_def_field, hs₂, hΦ0] at hs₁
    rcases div_pos_iff.1 hs₁ with ⟨-, h⟩ | ⟨h, -⟩
    · linarith [hanti (show (0 : ℝ) < s from hs₃)]
    · linarith [show (0 : ℝ) < s from hs₃]
  have hax : ∀ s, a < xs s := fun s => lt_of_le_of_lt
    (le_of_tendsto hta (eventually_atBot.2 ⟨s - 1, fun t ht => hmono.monotone ht⟩))
    (hmono (sub_one_lt s))
  have hxb : ∀ s, xs s < b := fun s => lt_of_lt_of_le (hmono (lt_add_one s))
    (ge_of_tendsto htb (eventually_atTop.2 ⟨s + 1, fun t ht => hmono.monotone ht⟩))
  have hab : a < b := (hax 0).trans (hxb 0)
  have hrange : ∀ x ∈ Ioo a b, ∃ s, xs s = x := fun x hx => by
    obtain ⟨s₁, h₁⟩ := (hta.eventually (eventually_lt_nhds hx.1)).exists
    obtain ⟨s₂, h₂⟩ := (htb.eventually (eventually_gt_nhds hx.2)).exists
    exact mem_range_of_exists_le_of_exists_ge hxsc ⟨s₁, h₁.le⟩ ⟨s₂, h₂.le⟩
  have hmid : BijOn M (Ioo a b) (e '' stdTriangleSide k) := by
    refine ⟨fun x hx => ?_, hMi.injOn, fun y hy => ?_⟩
    · obtain ⟨s, rfl⟩ := hrange x hx
      rw [hxs]; exact hcs s
    · obtain ⟨s, -, rfl⟩ := harc.surjOn hy
      exact ⟨xs s, ⟨hax s, hxb s⟩, hxs s⟩
  -- the two outer intervals
  set m : ℝ → EuclideanPlane := fun x => e.symm (M x)
  have hmc : Continuous m := e.symm.continuous.comp hMc
  have houter : ∀ x, x < a ∨ b < x →
      m x ∈ stdTriangleSide (k + 1) ∪ stdTriangleSide (k + 2) := fun x hx => by
    obtain ⟨z, hz, hzx⟩ := hMB x
    have hmz : m x = z := by simp [m, ← hzx]
    rw [hmz]
    obtain ⟨j, hj⟩ := exists_mem_stdTriangleSide hz fun j hj => by
      rw [hj] at hzx
      rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) j k with
        rfl | rfl | rfl
      · exact absurd (hMi (hzx.symm.trans hMa.symm)) (by rcases hx with h | h <;> linarith)
      · exact absurd (hMi (hzx.symm.trans hMb.symm)) (by rcases hx with h | h <;> linarith)
      · exact hMP x hzx.symm
    rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) j k with rfl | rfl | rfl
    · obtain ⟨x', hx', e'⟩ := hmid.surjOn (mem_image_of_mem e hj)
      have := hMi (e'.trans hzx)
      rcases hx with h | h <;> linarith [hx'.1, hx'.2]
    · exact .inl hj
    · exact .inr hj
  have hright' : MapsTo M (Ioi b) (e '' stdTriangleSide (k + 1)) := by
    intro x hx
    refine ⟨m x, subset_side_succ ((isPreconnected_Ioi (a := b)).image m hmc.continuousOn)
      (fun z ⟨y, hy, hyz⟩ => hyz ▸ houter y (.inr hy)) ?_ (mem_image_of_mem m hx), by simp [m]⟩
    refine mem_closure_of_tendsto (f := m) (b := 𝓝[>] b) ?_
      (eventually_of_mem self_mem_nhdsWithin fun y hy => mem_image_of_mem m hy)
    have h := (hmc.tendsto b).mono_left (nhdsWithin_le_nhds (s := Ioi b))
    rwa [show m b = stdTriangleVertex (k + 1) by simp [m, hMb]] at h
  have hleft' : MapsTo M (Iio a) (e '' stdTriangleSide (k + 2)) := by
    intro x hx
    refine ⟨m x, subset_side_pred ((isPreconnected_Iio (a := a)).image m hmc.continuousOn)
      (fun z ⟨y, hy, hyz⟩ => hyz ▸ houter y (.inl hy)) ?_ (mem_image_of_mem m hx), by simp [m]⟩
    refine mem_closure_of_tendsto (f := m) (b := 𝓝[<] a) ?_
      (eventually_of_mem self_mem_nhdsWithin fun y hy => mem_image_of_mem m hy)
    have h := (hmc.tendsto a).mono_left (nhdsWithin_le_nhds (s := Iio a))
    rwa [show m a = stdTriangleVertex k by simp [m, hMa]] at h
  have hsdisj : ∀ {i j : Fin 3}, i ≠ j →
      Disjoint (e '' stdTriangleSide i) (e '' stdTriangleSide j) := fun h =>
    (disjoint_image_iff e.injective).2 (disjoint_stdTriangleSide h)
  have hnotv : ∀ (j i : Fin 3) y, y ∈ e '' stdTriangleSide j → y ≠ e (stdTriangleVertex i) := by
    rintro j i _ ⟨z, hz, rfl⟩ h
    exact stdTriangleVertex_notMem_side j i (e.injective h ▸ hz)
  refine ⟨P, a, b, hP, hab, hFP, hmid, ⟨hright', hMi.injOn, fun y hy => ?_⟩,
    ⟨hleft', hMi.injOn, fun y hy => ?_⟩⟩
  all_goals
    refine ⟨ψ y, ?_, hψ y (hsB _ hy) (hsideP _ y hy)⟩
    have hM := hψ y (hsB _ hy) (hsideP _ y hy)
    rcases lt_trichotomy (ψ y) a with h | h | h
    rotate_left
    · exact absurd (hM ▸ h ▸ hMa) (hnotv _ k y hy)
    · rcases lt_trichotomy (ψ y) b with h' | h' | h'
      · have hy' : y ∈ e '' stdTriangleSide k := hM ▸ hmid.mapsTo ⟨h, h'⟩
        exact absurd hy' ((hsdisj (by simp [hk.1, hk.2.2])).notMem_of_mem_left hy)
      · exact absurd (hM ▸ h' ▸ hMb) (hnotv _ (k + 1) y hy)
      · first
          | exact h'
          | exact absurd (hM ▸ hright' h' : y ∈ e '' stdTriangleSide (k + 1))
              ((hsdisj hk.2.1).notMem_of_mem_left hy)
    first
      | exact h
      | exact absurd (hM ▸ hleft' h : y ∈ e '' stdTriangleSide (k + 2))
          ((hsdisj hk.2.1.symm).notMem_of_mem_left hy)

/-- A point of the closed upper half disc as a complex number. -/
lemma mem_upperHalfBall_iff (p : ℝ × ℝ) :
    (Complex.equivRealProdCLM.symm p ∈ upperHalfBall ↔ p ∈ seamUpper) ∧
      (‖Complex.equivRealProdCLM.symm p‖ < 1 ↔ p ∈ seamDisc) ∧
      (‖Complex.equivRealProdCLM.symm p‖ = 1 ↔ p.1 ^ 2 + p.2 ^ 2 = 1) := by
  have e : ‖Complex.equivRealProdCLM.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.equivRealProdCLM_symm_apply]
    ring
  have hle : ‖Complex.equivRealProdCLM.symm p‖ ≤ 1 ↔ p.1 ^ 2 + p.2 ^ 2 ≤ 1 := by
    rw [← e, sq_le_one_iff₀ (norm_nonneg _)]
  refine ⟨?_, ?_, ?_⟩
  · simp only [upperHalfBall, seamUpper, seamClosedDisc, mem_inter_iff, mem_closedBall_zero_iff,
      mem_ofPred_eq, hle]
    simp [Complex.equivRealProdCLM_symm_apply]
  · rw [seamDisc, mem_ofPred_eq, ← e, sq_lt_one_iff₀ (norm_nonneg _)]
  · rw [← e, sq_eq_one_iff]
    exact ⟨Or.inl, fun h => h.resolve_right fun h' => by
      linarith [norm_nonneg (Complex.equivRealProdCLM.symm p)]⟩

/-- **The triangle straightened along a side.** -/
theorem exists_triangleHalf (k : Fin 3) {l : ℝ × ℝ → EuclideanPlane}
    (hc : ContinuousOn l {z | 0 ≤ z.2}) (hi : InjOn l {z | 0 ≤ z.2})
    (hm : ∀ z : ℝ × ℝ, 0 < z.2 → l z ∈ stdTriangleInterior)
    (hline : BijOn (fun s => l (s, 0)) univ (stdTriangleSide k))
    (hl₀ : Tendsto (fun s => l (s, 0)) atBot (𝓝 (stdTriangleVertex k)))
    (hl₁ : Tendsto (fun s => l (s, 0)) atTop (𝓝 (stdTriangleVertex (k + 1))))
    (hs : ∀ z : ℝ × ℝ, 0 < z.2 → ContDiffAt ℝ ∞ l z ∧
      0 < fderiv ℝ l z (1, 0) 0 * fderiv ℝ l z (0, 1) 1 -
        fderiv ℝ l z (0, 1) 0 * fderiv ℝ l z (1, 0) 1) :
    ∃ L, IsTriangleHalf k L ∧ ∃ (O : Set (ℝ × ℝ)) (Ψ : ℝ × ℝ → ℝ × ℝ) (g : ℝ → ℝ),
      IsOpen O ∧ O ⊆ seamDisc ∧ (∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ O) ∧ ContDiffOn ℝ ∞ Ψ O ∧
      (∀ X ∈ Ioo (-1 : ℝ) 1, Ψ (X, 0) = (g X, 0)) ∧ BijOn g (Ioo (-1) 1) univ ∧
      (∀ X ∈ Ioo (-1 : ℝ) 1, 0 < (fderiv ℝ Ψ (X, 0) (1, 0)).1) ∧
      (∀ X ∈ Ioo (-1 : ℝ) 1, 0 < (fderiv ℝ Ψ (X, 0) (0, 1)).2) ∧
      ∀ p ∈ O, 0 ≤ p.2 → 0 ≤ (Ψ p).2 ∧ l (Ψ p) = L p := by
  classical
  have hU := isJordanDomain_complexTriangleInterior
  set e := planeToComplex with he
  have hfr : frontier complexTriangleInterior = e '' (stdTriangle \ stdTriangleInterior) :=
    frontier_complexTriangleInterior
  let c : BoundaryCollar complexTriangleInterior :=
    { toFun := fun p => e (l p)
      left := e (stdTriangleVertex k)
      right := e (stdTriangleVertex (k + 1))
      continuousOn := e.continuous.comp_continuousOn (hc.mono fun z hz => hz.1)
      injOn := e.injective.comp_injOn (hi.mono fun z hz => hz.1)
      mapsTo := fun z hz => mem_image_of_mem e (hm z hz.1)
      base_mem_frontier := fun s => hfr ▸ mem_image_of_mem e
        (stdTriangleSide_subset_boundary k (hline.mapsTo (mem_univ s)))
      contDiffOn := fun z hz => (e.contDiff.contDiffAt.comp z (hs z hz.1).1).contDiffWithinAt
      det_pos := fun z hz => by
        rw [show (fun p => e (l p)) = e ∘ l from rfl, fderiv_comp z e.differentiableAt
          ((hs z hz.1).1.differentiableAt (by simp)), e.fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he,
          planeWedge_planeToComplex]
        exact (hs z hz.1).2
      tendsto_left := (e.continuous.tendsto _).comp hl₀
      tendsto_right := (e.continuous.tendsto _).comp hl₁
      left_notMem := fun s h =>
        stdTriangleVertex_notMem_side k k (e.injective h ▸ hline.mapsTo (mem_univ s))
      right_notMem := fun s h =>
        stdTriangleVertex_notMem_side k (k + 1) (e.injective h ▸ hline.mapsTo (mem_univ s))
      left_mem_frontier := hfr ▸ mem_image_of_mem e (stdTriangleVertex_mem_boundary k)
      right_mem_frontier := hfr ▸ mem_image_of_mem e (stdTriangleVertex_mem_boundary (k + 1)) }
  have harc : BijOn (fun s => c (s, 0)) univ (e '' stdTriangleSide k) :=
    (e.injective.injOn.bijOn_image).comp hline
  obtain ⟨F, hFc, hFi, hFb, hFf, -, hFs, hFd, hG⟩ :=
    BoundaryCollar.exists_straightening (fun _ : Unit => c) hU Subsingleton.pairwise
  obtain ⟨P, a, b, hP, hab, hFP, hmid, hright, hleft⟩ :=
    exists_line_parameter k c harc rfl rfl hFc hFi hFb hFf hFs hFd (hG ())
  set α := (b - a) / 2 with hαdef
  set β := (b + a) / 2 with hβdef
  have hα : 0 < α := half_pos (by linarith)
  set q := halfDiscMap P α β
  set toC := Complex.equivRealProdCLM.symm
  set H : ℝ × ℝ → ℂ := fun p => F (q (toC p))
  set L : ℝ × ℝ → EuclideanPlane := fun p => e.symm (H p)
  have hmem : ∀ p ∈ seamUpper, toC p ∈ upperHalfBall := fun p hp =>
    (mem_upperHalfBall_iff p).1.2 hp
  have him : ∀ p : ℝ × ℝ, (toC p).im = p.2 := fun p => by
    simp [toC, Complex.equivRealProdCLM_symm_apply]
  have hqball : ∀ p ∈ seamUpperInterior, q (toC p) ∈ ball (0 : ℂ) 1 := fun p hp => by
    refine mem_ball_zero_iff.2
        ((norm_halfDiscMap hP hα (hmem p ⟨?_, show (0 : ℝ) ≤ p.2 from le_of_lt hp.2⟩)).2.1
      (by rw [him]; exact hp.2) ((mem_upperHalfBall_iff p).2.1.2 hp.1))
    exact (show p.1 ^ 2 + p.2 ^ 2 < 1 from hp.1).le
  have hqcl : ∀ p ∈ seamUpper, q (toC p) ∈ closedBall (0 : ℂ) 1 := fun p hp =>
    mem_closedBall_zero_iff.2 (norm_halfDiscMap hP hα (hmem p hp)).1
  have hHinj : InjOn H seamUpper := fun p hp r hr h =>
    toC.injective (injOn_halfDiscMap hP hα (hmem p hp) (hmem r hr)
      (hFi (hqcl p hp) (hqcl r hr) h))
  have hLinj : InjOn L seamUpper := e.symm.injective.comp_injOn hHinj
  have hLc : ContinuousOn L seamUpper :=
    e.symm.continuous.comp_continuousOn (hFc.comp
      ((continuousOn_halfDiscMap hα).comp toC.continuous.continuousOn hmem) hqcl)
  have hopen_sub : seamUpperInterior ⊆ seamUpper := fun p hp =>
    ⟨show p.1 ^ 2 + p.2 ^ 2 ≤ 1 from le_of_lt hp.1, show (0 : ℝ) ≤ p.2 from le_of_lt hp.2⟩
  -- the inner part
  have hbij : BijOn L seamUpperInterior stdTriangleInterior := by
    refine ⟨fun p hp => ?_, hLinj.mono hopen_sub, fun z hz => ?_⟩
    · obtain ⟨w, hw, hwe⟩ := hFb.le (mem_image_of_mem F (hqball p hp))
      rwa [show L p = w by simp [L, H, ← hwe, he]]
    · obtain ⟨ξ, hξ, hξe⟩ := hFb.ge (mem_image_of_mem e hz)
      obtain ⟨w, hw, hwξ⟩ := exists_halfDiscMap_eq (β := β) hP hα (mem_ball_zero_iff.1 hξ).le
      obtain ⟨p, rfl⟩ := toC.surjective w
      refine ⟨p, ?_, by simp [L, H, q, hwξ, hξe]⟩
      have hpu := (mem_upperHalfBall_iff p).1.1 hw
      have hne : ¬((toC p).im = 0 ∨ ‖toC p‖ = 1) := fun h => by
        have h1 := (norm_halfDiscMap (β := β) hP hα hw).2.2 h
        rw [hwξ] at h1
        exact (mem_ball_zero_iff.1 hξ).ne h1
      rw [not_or, him] at hne
      refine ⟨(mem_upperHalfBall_iff p).2.1.1 ?_,
        show 0 < p.2 from lt_of_le_of_ne hpu.2 (Ne.symm hne.1)⟩
      exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw.1) hne.2
  have hsmul : ∀ d v : ℂ, (d • (1 : ℂ →L[ℝ] ℂ)) v = d * v := fun d v => by simp
  have hne1 : ∀ z : ℂ, ‖z‖ < 1 → 1 - z ^ 2 ≠ 0 := fun z hz h => by
    have h2 : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, ← sub_eq_zero.1 h, norm_one]
    nlinarith [norm_nonneg z]
  have hsmooth : ∀ p ∈ seamUpperInterior, ContDiffAt ℝ ∞ L p := fun p hp =>
    (e.symm.contDiff.contDiffAt).comp p
        ((hFs.contDiffAt (isOpen_ball.mem_nhds (hqball p hp))).comp p
      ((contDiffAt_halfDiscMap (P := P) hα (hmem p (hopen_sub hp))).comp p
        toC.contDiff.contDiffAt))
  have hdet : ∀ p ∈ seamUpperInterior, 0 < fderiv ℝ L p (1, 0) 0 * fderiv ℝ L p (0, 1) 1 -
      fderiv ℝ L p (0, 1) 0 * fderiv ℝ L p (1, 0) 1 := by
    intro p hp
    obtain ⟨d, hd, hqd⟩ := hasDerivAt_halfDiscMap (P := P) (β := β) hP hα (hmem p (hopen_sub hp))
      (hne1 _ ((mem_upperHalfBall_iff p).2.1.2 hp.1))
    have hFq := (hFs.contDiffAt (isOpen_ball.mem_nhds (hqball p hp))).differentiableAt (by simp)
    have hH : HasFDerivAt H ((fderiv ℝ F (q (toC p))).comp
        ((d • (1 : ℂ →L[ℝ] ℂ)).comp (toC : ℝ × ℝ →L[ℝ] ℂ))) p :=
      hFq.hasFDerivAt.comp p (hqd.complexToReal_fderiv.comp p toC.hasFDerivAt)
    have hLd : fderiv ℝ L p = (e.symm : ℂ →L[ℝ] EuclideanPlane).comp _ :=
      (e.symm.hasFDerivAt.comp p hH).fderiv
    have h1 : toC ((1 : ℝ), (0 : ℝ)) = 1 := by simp [toC, Complex.equivRealProdCLM_symm_apply]
    have h2 : toC ((0 : ℝ), (1 : ℝ)) = Complex.I := by
      simp [toC, Complex.equivRealProdCLM_symm_apply]
    rw [← planeWedge_planeToComplex, hLd]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hsmul, h1, h2,
      mul_one, ← he, ContinuousLinearEquiv.apply_symm_apply]
    rw [show d = d.re • (1 : ℂ) + d.im • Complex.I by simp [Complex.re_add_im],
      show (d.re • (1 : ℂ) + d.im • Complex.I) * Complex.I =
          (-d.im) • (1 : ℂ) + d.re • Complex.I by apply Complex.ext <;> simp,
      planeWedge_map]
    refine mul_pos ?_ (hFd _ (hqball p hp))
    nlinarith [Complex.normSq_pos.2 hd, Complex.normSq_apply d]
  -- the boundary
  set m : ℝ → EuclideanPlane := fun u => e.symm (F (lineToCircle P u))
  have hval : ∀ p r, 1 + toC p ^ 2 ≠ 0 → 2 * toC p / (1 + toC p ^ 2) = (r : ℝ) →
      L p = m (α * r + β) := fun p r h0 h => by
    simp only [L, H, q, m, halfDiscMap_eq_lineToCircle h0, h, Complex.ofReal_add,
      Complex.ofReal_mul]
  have hseamv : ∀ X : ℝ, L (X, 0) = m (α * (2 * X / (1 + X ^ 2)) + β) := fun X => by
    have ht : toC (X, 0) = (X : ℂ) := by simp [toC, Complex.equivRealProdCLM_symm_apply]
    refine hval _ _ ?_ ?_
    · rw [ht]
      exact_mod_cast (show (1 : ℝ) + X ^ 2 ≠ 0 by positivity)
    · rw [ht]
      push_cast
      rfl
  have harcv : ∀ p : ℝ × ℝ, p.1 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 = 1 → L p = m (α / p.1 + β) := by
    intro p hp1 hp
    have hsum : 1 + toC p ^ 2 = (2 * p.1 : ℝ) * toC p := by
      apply Complex.ext <;>
        simp [toC, Complex.equivRealProdCLM_symm_apply, pow_two] <;> nlinarith
    have hz : toC p ≠ 0 := fun h => by
      have := (mem_upperHalfBall_iff p).2.2.2 hp
      simp [toC, h] at this
    have h0 : 1 + toC p ^ 2 ≠ 0 := by
      rw [hsum]
      exact mul_ne_zero (by exact_mod_cast mul_ne_zero two_ne_zero hp1) hz
    rw [hval p (1 / p.1) h0 ?_, mul_one_div]
    rw [hsum]
    have : (p.1 : ℂ) ≠ 0 := by exact_mod_cast hp1
    push_cast
    field_simp
  have hm_of : ∀ {j : Fin 3} {s : Set ℝ},
      BijOn (fun x : ℝ => F (lineToCircle P x)) s (e '' stdTriangleSide j) →
      MapsTo m s (stdTriangleSide j) ∧ SurjOn m s (stdTriangleSide j) := fun h => by
    refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · obtain ⟨w, hw, hwe⟩ := h.mapsTo hx
      rwa [show m x = w by simp [m, ← hwe]]
    · obtain ⟨x, hx, hxe⟩ := h.surjOn (mem_image_of_mem e hz)
      exact ⟨x, hx, by simp [m] at hxe ⊢; simp [hxe]⟩
  have harc_sub : ∀ s : ℝ, quarterArc s 1 ⊆ seamUpper := fun s p hp =>
    ⟨show p.1 ^ 2 + p.2 ^ 2 ≤ 1 from hp.2.2.le, show (0 : ℝ) ≤ p.2 by linarith [hp.2.1]⟩
  have hNE : BijOn L (quarterArc 1 1) (stdTriangleSide (k + 1)) := by
    obtain ⟨hmaps, hsurj⟩ := hm_of hright
    refine ⟨fun p hp => ?_, hLinj.mono (harc_sub 1), fun z hz => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hp
      rw [one_mul] at h1 h2
      rw [harcv p h1.ne' h3]
      refine hmaps (show b < α / p.1 + β from ?_)
      have hx : p.1 < 1 := by nlinarith
      have : α < α / p.1 := by rw [lt_div_iff₀ h1]; nlinarith
      linarith
    · obtain ⟨u, hu, hue⟩ := hsurj hz
      have hu' : α < u - β := by linarith [show b < u from hu]
      have hr0 : 0 < α / (u - β) := div_pos hα (hα.trans hu')
      have hr1 : α / (u - β) < 1 := (div_lt_one (hα.trans hu')).2 hu'
      have hsq : 0 < 1 - (α / (u - β)) ^ 2 := by nlinarith
      refine ⟨(α / (u - β), √(1 - (α / (u - β)) ^ 2)),
        ⟨by simpa using hr0, by simpa using hsq, ?_⟩, ?_⟩
      · simp [Real.sq_sqrt hsq.le]
      · rw [harcv _ hr0.ne' (by simp [Real.sq_sqrt hsq.le]), ← hue]
        congr 1
        field_simp
        ring
  have hNW : BijOn L (quarterArc (-1) 1) (stdTriangleSide (k + 2)) := by
    obtain ⟨hmaps, hsurj⟩ := hm_of hleft
    refine ⟨fun p hp => ?_, hLinj.mono (harc_sub (-1)), fun z hz => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hp
      rw [one_mul] at h2
      have h1' : p.1 < 0 := by linarith
      rw [harcv p h1'.ne h3]
      refine hmaps (show α / p.1 + β < a from ?_)
      have hx : -1 < p.1 := by nlinarith
      have : α / p.1 < -α := by rw [div_lt_iff_of_neg h1']; nlinarith
      linarith
    · obtain ⟨u, hu, hue⟩ := hsurj hz
      have hu' : u - β < -α := by linarith [show u < a from hu]
      have hr0 : α / (u - β) < 0 := div_neg_of_pos_of_neg hα (by linarith)
      have hr1 : -1 < α / (u - β) := by rw [lt_div_iff_of_neg (by linarith)]; linarith
      have hsq : 0 < 1 - (α / (u - β)) ^ 2 := by nlinarith
      refine ⟨(α / (u - β), √(1 - (α / (u - β)) ^ 2)),
        ⟨by simpa using hr0, by simpa using hsq, ?_⟩, ?_⟩
      · simp [Real.sq_sqrt hsq.le]
      · have hd : u - β ≠ 0 := by linarith
        rw [harcv _ hr0.ne (by simp [Real.sq_sqrt hsq.le]), ← hue]
        congr 1
        field_simp
        ring
  have hseamU : ∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ seamUpper := fun X hX =>
    ⟨show X ^ 2 + (0 : ℝ) ^ 2 ≤ 1 by nlinarith [hX.1, hX.2], show (0 : ℝ) ≤ 0 from le_rfl⟩
  have hseam : BijOn (fun X => L (X, 0)) (Ioo (-1) 1) (stdTriangleSide k) := by
    obtain ⟨hmaps, hsurj⟩ := hm_of hmid
    refine ⟨fun X hX => ?_, fun X hX Y hY h =>
      congrArg Prod.fst (hLinj (hseamU X hX) (hseamU Y hY) h), fun z hz => ?_⟩
    · show L (X, 0) ∈ _
      rw [hseamv]
      have h0 : (0 : ℝ) < 1 + X ^ 2 := by positivity
      have h1 : -1 < 2 * X / (1 + X ^ 2) := by rw [lt_div_iff₀ h0]; nlinarith [hX.1]
      have h2 : 2 * X / (1 + X ^ 2) < 1 := by rw [div_lt_one h0]; nlinarith [hX.2]
      refine hmaps ⟨?_, ?_⟩ <;> nlinarith
    · obtain ⟨u, hu, hue⟩ := hsurj hz
      have hr : (u - β) / α ∈ Ioo (-1 : ℝ) 1 := ⟨by rw [lt_div_iff₀ hα]; linarith [hu.1],
        by rw [div_lt_one hα]; linarith [hu.2]⟩
      have hf : ContinuousOn (fun X : ℝ => 2 * X / (1 + X ^ 2)) (Icc (-1) 1) :=
        (continuous_const.mul continuous_id).continuousOn.div (by fun_prop) fun X _ =>
          by positivity
      obtain ⟨X, hX, hXe⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hf
        (show (u - β) / α ∈ Icc _ _ by constructor <;> norm_num <;> linarith [hr.1, hr.2])
      have hXe' : 2 * X / (1 + X ^ 2) = (u - β) / α := hXe
      refine ⟨X, ⟨lt_of_le_of_ne hX.1 fun h => ?_, lt_of_le_of_ne hX.2 fun h => ?_⟩, ?_⟩
      · rw [← h] at hXe'
        norm_num at hXe'
        linarith [hr.1]
      · rw [h] at hXe'
        norm_num at hXe'
        linarith [hr.2]
      · show L (X, 0) = z
        rw [hseamv, hXe', ← hue]
        congr 1
        field_simp
        ring
  have htop : L (0, 1) = stdTriangleVertex (k + 2) := by
    have h : toC ((0 : ℝ), (1 : ℝ)) = Complex.I := by
      simp [toC, Complex.equivRealProdCLM_symm_apply]
    simp [L, H, q, h, halfDiscMap_I hα, hFP, he]
  refine ⟨L, ⟨hLc, hbij, hsmooth, hdet, htop, hseam, hNE, hNW⟩, ?_⟩
  -- the collar coordinate along the seam
  have hvert : ∀ X ∈ Ioo (-1 : ℝ) 1, ∃ s, H (X, 0) = c (s, 0) := fun X hX => by
    obtain ⟨s, -, hse⟩ := harc.surjOn (mem_image_of_mem e (hseam.mapsTo hX))
    exact ⟨s, by simpa [L] using hse.symm⟩
  have hloc : ∀ X ∈ Ioo (-1 : ℝ) 1, ∃ (V : Set (ℝ × ℝ)) (Φ : ℂ → ℝ × ℝ), IsOpen V ∧
      (X, (0 : ℝ)) ∈ V ∧ V ⊆ seamDisc ∧
      (∀ p ∈ V, ContDiffAt ℝ ∞ Φ (toC p) ∧
        (0 ≤ p.2 → Φ (toC p) ∈ halfStrip ∧ c (Φ (toC p)) = H p)) ∧
      0 < (fderiv ℝ Φ X 1).1 ∧ 0 < (fderiv ℝ Φ X Complex.I).2 := by
    intro X hX
    obtain ⟨s, hs'⟩ := hvert X hX
    have ht : toC (X, 0) = (X : ℂ) := by simp [toC, Complex.equivRealProdCLM_symm_apply]
    have hXu : (X : ℂ) ∈ upperHalfBall := ht ▸ hmem _ (hseamU X hX)
    have hXn : ‖(X : ℂ)‖ < 1 := by
      rw [Complex.norm_real]; exact abs_lt.2 ⟨hX.1, hX.2⟩
    have hsmooth' : ∀ᶠ z in 𝓝 (X : ℂ), ContDiffAt ℝ ∞ q z := by
      have hcont : Continuous fun z : ℂ => 2 * α * z + (β + Complex.I) * (1 + z ^ 2) := by fun_prop
      filter_upwards [hcont.continuousAt.eventually_ne (halfDisc_den_ne_zero hα hXu)] with z hz
      have h : ∀ c : ℂ, ContDiffAt ℝ ∞ (fun w : ℂ => 2 * α * w + c * (1 + w ^ 2)) z := fun c =>
        (contDiffAt_const.mul contDiffAt_id).add
          (contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_id.pow 2)))
      exact (contDiffAt_const.mul (h (β - Complex.I))).mul ((h (β + Complex.I)).inv hz)
    have hside : ∀ᶠ z in 𝓝 (X : ℂ), (z.im = 0 → ‖q z‖ = 1) ∧
        (0 < z.im → ‖q z‖ < 1 ∧ ∃ d, d ≠ 0 ∧ HasDerivAt q d z) := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hXn] with z hz
      have hu : 0 ≤ z.im → z ∈ upperHalfBall := fun h =>
        ⟨mem_closedBall_zero_iff.2 hz.le, h⟩
      exact ⟨fun h => (norm_halfDiscMap hP hα (hu h.ge)).2.2 (.inl h), fun h =>
        ⟨(norm_halfDiscMap hP hα (hu h.le)).2.1 h hz,
          hasDerivAt_halfDiscMap hP hα (hu h.le) (hne1 z hz)⟩⟩
    obtain ⟨Φ, hΦs, -, hΦe, hΦ1, -, hΦ2⟩ := c.exists_chart_comp hU.isOpen
      (fun z hz => hFb.le (mem_image_of_mem F hz)) (fun z hz => hFf.le (mem_image_of_mem F hz))
      hFs hFd (hG ()) (Q := q) (x := X) (s := s) hsmooth'
      (hasDerivAt_halfDiscMap hP hα hXu (hne1 _ hXn)) hside (by rw [← ht]; exact hs')
    obtain ⟨N, hN, hNo, hXN⟩ := _root_.eventually_nhds_iff.1 (hΦs.and hΦe)
    refine ⟨toC ⁻¹' N ∩ seamDisc, Φ, (hNo.preimage toC.continuous).inter isOpen_seamDisc,
      ⟨by simpa [ht] using hXN, (mem_upperHalfBall_iff _).2.1.1 (by rw [← ht] at hXn; exact hXn)⟩,
      inter_subset_right, fun p hp => ⟨(hN _ hp.1).1, fun h => (hN _ hp.1).2 (by rwa [him])⟩,
      hΦ1, hΦ2⟩
  choose! V Φ hVo hVX hVd hVp hV1 hV2 using hloc
  set O : Set (ℝ × ℝ) := ⋃ (X : ℝ) (_ : X ∈ Ioo (-1 : ℝ) 1), V X with hOdef
  have hO : IsOpen O := isOpen_biUnion hVo
  set val : ℝ × ℝ → ℝ × ℝ := fun p => c.inv (H p)
  let t : (⟨O, hO⟩ : TopologicalSpace.Opens (ℝ × ℝ)) → Set (ℝ × ℝ) :=
    fun p => {v | 0 ≤ (p : ℝ × ℝ).2 → v = val p}
  have : LocallyCompactSpace (⟨O, hO⟩ : TopologicalSpace.Opens (ℝ × ℝ)) :=
    hO.locallyCompactSpace
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local (M :=
      (⟨O, hO⟩ : TopologicalSpace.Opens (ℝ × ℝ))) 𝓘(ℝ, ℝ × ℝ) (n := (⊤ : ℕ∞)) (t := t)
    (fun p v hv w hw x y _ _ hxy h => by rw [hv h, hw h, ← add_smul, hxy, one_smul])
    (fun p => by
      obtain ⟨X, hX, hp⟩ := mem_iUnion₂.1 p.2
      refine ⟨Subtype.val ⁻¹' V X, ((hVo X hX).preimage continuous_subtype_val).mem_nhds hp,
        fun y => Φ X (toC y), fun y hy => ?_, fun y hy h => ?_⟩
      · exact (((hVp X hX _ hy).1.comp (y : ℝ × ℝ) toC.contDiff.contDiffAt).contMDiffAt.comp y
          contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt
      · obtain ⟨h₁, h₂⟩ := (hVp X hX _ hy).2 h
        show Φ X (toC y) = c.inv (H y)
        rw [← h₂, c.inv_apply h₁])
  set Ψ : ℝ × ℝ → ℝ × ℝ := fun p => if h : p ∈ O then f ⟨p, h⟩ else 0 with hΨdef
  have hΨs : ContDiffOn ℝ ∞ Ψ O := fun p hp => by
    have hfeq : (fun x : (⟨O, hO⟩ : TopologicalSpace.Opens (ℝ × ℝ)) => Ψ x) = f :=
      funext fun x => dif_pos x.2
    have h : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ Ψ p :=
      (contMDiffAt_subtype_iff (x := (⟨p, hp⟩ : (⟨O, hO⟩ : TopologicalSpace.Opens (ℝ × ℝ))))).1
        (hfeq ▸ f.contMDiff.contMDiffAt)
    exact h.contDiffAt.contDiffWithinAt
  have hΨval : ∀ p ∈ O, 0 ≤ p.2 → Ψ p ∈ halfStrip ∧ c (Ψ p) = H p := fun p hp h => by
    obtain ⟨X, hX, hpV⟩ := mem_iUnion₂.1 hp
    obtain ⟨h₁, h₂⟩ := (hVp X hX p hpV).2 h
    have : Ψ p = c.inv (H p) := by
      show (if h : p ∈ O then f ⟨p, h⟩ else 0) = _
      rw [dif_pos hp]; exact hf ⟨p, hp⟩ h
    rw [this, ← h₂, c.inv_apply h₁]
    exact ⟨h₁, rfl⟩
  have hOseam : ∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ O := fun X hX =>
    mem_iUnion₂.2 ⟨X, hX, hVX X hX⟩
  have hbase : ∀ X ∈ Ioo (-1 : ℝ) 1, ∃ s, H (X, 0) = c (s, 0) ∧ Ψ (X, 0) = (s, 0) := fun X hX => by
    obtain ⟨s, hs'⟩ := hvert X hX
    obtain ⟨h₁, h₂⟩ := hΨval _ (hOseam X hX) le_rfl
    exact ⟨s, hs', c.injOn h₁ (mk_zero_mem_halfStrip s) (h₂.trans hs')⟩
  have hg : ∀ X ∈ Ioo (-1 : ℝ) 1, Ψ (X, 0) = ((Ψ (X, 0)).1, 0) := fun X hX => by
    obtain ⟨s, -, e'⟩ := hbase X hX
    rw [e']
  have hfd : ∀ X ∈ Ioo (-1 : ℝ) 1, fderiv ℝ Ψ (X, 0) =
      (fderiv ℝ (Φ X) (X : ℂ)).comp (toC : ℝ × ℝ →L[ℝ] ℂ) := by
    intro X hX
    have ht : toC (X, 0) = (X : ℂ) := by simp [toC, Complex.equivRealProdCLM_symm_apply]
    have hΦd : HasFDerivAt (fun p => Φ X (toC p))
        ((fderiv ℝ (Φ X) (toC (X, 0))).comp (toC : ℝ × ℝ →L[ℝ] ℂ)) (X, 0) :=
      (((hVp X hX _ (hVX X hX)).1.differentiableAt (by simp)).hasFDerivAt).comp _ toC.hasFDerivAt
    rw [ht] at hΦd
    have hΨd :=
      ((hΨs.contDiffAt (hO.mem_nhds (hOseam X hX))).differentiableAt (by simp)).hasFDerivAt
    have hconv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.2} :=
      convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
    have hne : (interior {p : ℝ × ℝ | 0 ≤ p.2}).Nonempty :=
      ⟨(0, 1), mem_interior.2 ⟨{p | 0 < p.2}, fun p hp => show (0 : ℝ) ≤ p.2 from le_of_lt hp,
        isOpen_lt continuous_const continuous_snd, show (0 : ℝ) < 1 from one_pos⟩⟩
    refine ((uniqueDiffOn_convex hconv hne) (X, 0) (show (0 : ℝ) ≤ 0 from le_rfl)).eq
      hΨd.hasFDerivWithinAt (hΦd.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_)
    · filter_upwards [nhdsWithin_le_nhds ((hVo X hX).mem_nhds (hVX X hX)), self_mem_nhdsWithin]
        with p hp h
      obtain ⟨h₁, h₂⟩ := hΨval p (mem_iUnion₂.2 ⟨X, hX, hp⟩) h
      obtain ⟨h₃, h₄⟩ := (hVp X hX p hp).2 h
      exact c.injOn h₁ h₃ (h₂.trans h₄.symm)
    · obtain ⟨h₁, h₂⟩ := hΨval _ (hOseam X hX) le_rfl
      obtain ⟨h₃, h₄⟩ := (hVp X hX _ (hVX X hX)).2 le_rfl
      exact c.injOn h₁ h₃ (h₂.trans h₄.symm)
  refine ⟨O, Ψ, fun X => (Ψ (X, 0)).1, hO, iUnion₂_subset hVd, hOseam, hΨs, hg,
    ⟨fun X _ => mem_univ _, fun X hX Y hY h => ?_, fun s _ => ?_⟩, fun X hX => ?_, fun X hX => ?_,
    fun p hp h => ?_⟩
  · have hh : H (X, 0) = H (Y, 0) := by
      rw [← (hΨval _ (hOseam X hX) le_rfl).2, ← (hΨval _ (hOseam Y hY) le_rfl).2, hg X hX,
        hg Y hY]
      exact congrArg (fun r => c (r, 0)) h
    exact congrArg Prod.fst (hHinj (hseamU X hX) (hseamU Y hY) hh)
  · obtain ⟨X, hX, hXe⟩ := hseam.surjOn (hline.mapsTo (mem_univ s))
    obtain ⟨s', hs', e'⟩ := hbase X hX
    refine ⟨X, hX, ?_⟩
    have hcc : c (s', 0) = c (s, 0) := by
      rw [← hs']
      simpa [L, c] using congrArg e hXe
    have := c.injOn (mk_zero_mem_halfStrip s') (mk_zero_mem_halfStrip s) hcc
    show (Ψ (X, 0)).1 = s
    rw [e']
    exact congrArg Prod.fst this
  · rw [hfd X hX]
    simpa [toC, Complex.equivRealProdCLM_symm_apply] using hV1 X hX
  · rw [hfd X hX]
    simpa [toC, Complex.equivRealProdCLM_symm_apply] using hV2 X hX
  · obtain ⟨h₁, h₂⟩ := hΨval p hp h
    refine ⟨h₁.1, ?_⟩
    show l (Ψ p) = e.symm (H p)
    rw [← h₂]
    simp [c]

end Canon
