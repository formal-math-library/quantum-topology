import Canon.Other.Proofs.Lemmas.Knot.SmoothTube
import Canon.Other.Proofs.Lemmas.Manifold.Aspherical.ExteriorCover
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSphere
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The exterior of a smooth knot as a compact side in space

Seen from a point of the knot, the exteriors of the concentric tubes about a smooth knot are
compact sides in space, inside an open set in which spheres bound balls and which retracts to
them.

## Main results

* `Canon.Chartwise.exists_tubeExterior_function`: the exterior of a smooth tube as a side.
* `Canon.Chartwise.spheresBoundBalls_preimage_chart`: spheres bound balls in the complement of a
  connected set through the pole.
* `Canon.Chartwise.exists_tubeExterior_sides`: the exteriors of a given smooth tube as sides in
  space.
* `Canon.IsSmoothKnot.exists_compactSide_exterior`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

namespace Chartwise

/-- For a smooth tube in the sphere, each exterior is where a smooth function, regular at its
zeros, is nonnegative. -/
theorem exists_tubeExterior_function {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    (hfs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hfd : ∀ p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p)) {r : ℝ} (hr : 0 < r) :
    ∃ h : SphereThree → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ y, h y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0) ∧
      {y | 0 ≤ h y} = (f '' (univ ×ˢ ball 0 r))ᶜ ∧
      {y | 0 < h y} = (f '' (univ ×ˢ closedBall 0 r))ᶜ := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  -- the inverse of the tube is smooth
  set g := invFunOn f univ
  have hgf : ∀ p, g (f p) = p := fun p => hf.injective.injOn.leftInvOn_invFunOn (mem_univ p)
  have hg : ∀ p, ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ g (f p) := fun p =>
    (map_nhds_and_contMDiffAt_invFunOn isOpen_univ hfs.contMDiffOn hf.injective.injOn (mem_univ p)
      (by
        let D : (EuclideanSpace ℝ (Fin 1) × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
          mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p
        have hD : Injective D.toLinearMap := hfd p
        exact ⟨hfd p, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := D.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hD⟩)).2
  -- the profile in the square of the distance from the core
  let s : ℝ → ℝ := fun u => (1 - Real.smoothTransition ((u - 2 * r ^ 2) / r ^ 2)) * (u - r ^ 2) +
    Real.smoothTransition ((u - 2 * r ^ 2) / r ^ 2)
  have hs : ContDiff ℝ ∞ s := by
    have hτ : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition ((u - 2 * r ^ 2) / r ^ 2) :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    exact ((contDiff_const.sub hτ).mul (contDiff_id.sub contDiff_const)).add hτ
  have hs₂ : ∀ u, u ≤ 2 * r ^ 2 → s u = u - r ^ 2 := fun u hu => by
    simp [s, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hu) (sq_nonneg r))]
  have hs₃ : ∀ u, 3 * r ^ 2 ≤ u → s u = 1 := fun u hu => by
    simp [s, Real.smoothTransition.one_of_one_le
      ((one_le_div (by positivity)).2 (by linarith : r ^ 2 ≤ u - 2 * r ^ 2))]
  have hs_pos : ∀ u, r ^ 2 < u → 0 < s u := fun u hu => by
    have h0 := Real.smoothTransition.nonneg ((u - 2 * r ^ 2) / r ^ 2)
    have h1 := Real.smoothTransition.le_one ((u - 2 * r ^ 2) / r ^ 2)
    rcases h1.lt_or_eq with h1 | h1
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) (sub_pos.2 hu)) h0
    · simp only [s, h1]
      norm_num
  have hs_neg : ∀ u, u < r ^ 2 → s u < 0 := fun u hu => by
    rw [hs₂ u (by nlinarith)]
    linarith
  have hs_zero : s (r ^ 2) = 0 := by rw [hs₂ _ (by nlinarith), sub_self]
  let h : SphereThree → ℝ := fun y => if y ∈ range f then s (‖(g y).2‖ ^ 2) else 1
  have hh : ∀ p, h (f p) = s (‖p.2‖ ^ 2) := fun p => by
    simp only [h, if_pos (mem_range_self p), hgf]
  set C := f '' (univ ×ˢ closedBall (0 : ℂ) (2 * r))
  have hC : IsClosed C :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hf.continuous).isClosed
  have hout : ∀ y ∉ C, h y = 1 := fun y hy => by
    by_cases hyf : y ∈ range f
    · obtain ⟨p, rfl⟩ := hyf
      refine (hh p).trans (hs₃ _ ?_)
      have : 2 * r < ‖p.2‖ := not_le.1 fun hp =>
        hy (mem_image_of_mem _ ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩)
      nlinarith
    · exact if_neg hyf
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := fun y => by
    by_cases hyf : y ∈ range f
    · obtain ⟨p, rfl⟩ := hyf
      refine ((hs.comp (contDiff_norm_sq ℝ)).contMDiff.contMDiffAt.comp (f p)
        (contMDiffAt_snd.comp (f p) (hg p))).congr_of_eventuallyEq ?_
      filter_upwards [hf.isOpen_range.mem_nhds (mem_range_self p)] with z hz
      exact if_pos hz
    · exact contMDiffAt_const.congr_of_eventuallyEq (mem_of_superset
        (hC.isOpen_compl.mem_nhds fun hy => hyf (image_subset_range _ _ hy)) hout)
  have hzero : ∀ y, h y = 0 → ∃ p, f p = y ∧ ‖p.2‖ = r := fun y hy => by
    by_cases hyf : y ∈ range f
    · obtain ⟨p, rfl⟩ := hyf
      refine ⟨p, rfl, (sq_eq_sq₀ (norm_nonneg _) hr.le).1 ?_⟩
      rw [hh] at hy
      by_contra hne
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact (hs_neg _ h').ne hy
      · exact (hs_pos _ h').ne' hy
    · exact absurd ((if_neg hyf).symm.trans hy) one_ne_zero
  refine ⟨h, hsm, fun y hy hd => ?_, ?_, ?_⟩
  · -- along a radius of the tube the function has a simple zero
    obtain ⟨p, rfl, hp⟩ := hzero y hy
    let c : ℝ → SphereThree := fun t => f (p.1, t • p.2)
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c :=
      hfs.comp (contMDiff_const.prodMk (contDiff_id.smul contDiff_const).contMDiff)
    have hc1 : c 1 = f p := congrArg f (Prod.ext rfl (one_smul ℝ p.2))
    have h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (h ∘ c) 1 = 0 := by
      rw [mfderiv_comp 1 ((hsm _).mdifferentiableAt (by simp))
        ((hc 1).mdifferentiableAt (by simp)), hc1, hd]
      exact ContinuousLinearMap.zero_comp _
    have hev : h ∘ c =ᶠ[𝓝 (1 : ℝ)] fun t => t ^ 2 * r ^ 2 - r ^ 2 := by
      filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num)
        (show (1 : ℝ) < 6 / 5 by norm_num)] with t ht
      show h (f _) = _
      rw [hh, norm_smul, Real.norm_of_nonneg ht.1.le, hp, mul_pow,
        hs₂ _ (mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2]) (sq_nonneg r))]
    have h1 : deriv (h ∘ c) 1 = 2 * r ^ 2 := by
      rw [hev.deriv_eq]
      simp [(((hasDerivAt_pow 2 (1 : ℝ)).mul_const (r ^ 2)).sub_const (r ^ 2)).deriv]
    have h2 : fderiv ℝ (h ∘ c) 1 = 0 := by
      rw [← mfderiv_eq_fderiv]
      exact h0
    rw [← fderiv_apply_one_eq_deriv, h2] at h1
    exact absurd h1.symm (by simp [hr.ne'])
  · ext y
    constructor
    · rintro hy ⟨p, ⟨-, hp⟩, rfl⟩
      refine (hs_neg (‖p.2‖ ^ 2) ?_).not_ge (hh p ▸ hy)
      exact pow_lt_pow_left₀ (mem_ball_zero_iff.1 hp) (norm_nonneg _) two_ne_zero
    · intro hy
      show 0 ≤ h y
      by_cases hyf : y ∈ range f
      · obtain ⟨p, rfl⟩ := hyf
        rw [hh]
        have hp : r ≤ ‖p.2‖ := not_lt.1 fun hp =>
          hy (mem_image_of_mem _ ⟨mem_univ _, mem_ball_zero_iff.2 hp⟩)
        rcases hp.eq_or_lt with h' | h'
        · rw [← h', hs_zero]
        · exact (hs_pos _ (pow_lt_pow_left₀ h' hr.le two_ne_zero)).le
      · simp only [h, if_neg hyf]
        exact zero_le_one
  · ext y
    constructor
    · rintro hy ⟨p, ⟨-, hp⟩, rfl⟩
      refine lt_irrefl (0 : ℝ) ((hy : 0 < h (f p)).trans_le ?_)
      rw [hh]
      rcases (mem_closedBall_zero_iff.1 hp).eq_or_lt with h' | h'
      · rw [h', hs_zero]
      · exact (hs_neg _ (pow_lt_pow_left₀ h' (norm_nonneg _) two_ne_zero)).le
    · intro hy
      show 0 < h y
      by_cases hyf : y ∈ range f
      · obtain ⟨p, rfl⟩ := hyf
        rw [hh]
        exact hs_pos _ (pow_lt_pow_left₀ (not_le.1 fun hp =>
          hy (mem_image_of_mem _ ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩)) hr.le two_ne_zero)
      · simp only [h, if_neg hyf]
        exact one_pos

/-- Seen in a chart that covers all but a point of a connected set, the complement of the set is
one in which spheres bound balls. -/
theorem spheresBoundBalls_preimage_chart {N : Type*} [TopologicalSpace N] [T2Space N]
    {φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))} (ht : φ.target = univ)
    {O : Set N} (hO : IsPreconnected Oᶜ) {p : N} (hp : p ∉ O) (hpφ : p ∉ φ.source) :
    SpheresBoundBalls (φ.symm ⁻¹' O) := by
  intro U f hU hf hreg hsub hsph
  set Z := {x | x ∈ U ∧ f x = 0}
  have hZ : IsLevelSphere Z := ⟨hsph, U, f, hU, hf, hreg, rfl⟩
  obtain ⟨Φ, h1, h2, h3, -, h5⟩ := hZ.exists_chart
    (φ := OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 3))) contMDiff_id.contMDiffOn
    contMDiff_id.contMDiffOn rfl (subset_univ _)
  refine ⟨Φ, h1, h2, h3, h5, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  by_contra hqO
  have hY : Disjoint Oᶜ ((φ.trans Φ).symm '' sphere 0 1) := by
    refine disjoint_left.2 ?_
    rintro _ hy ⟨w, hw, rfl⟩
    exact hy (hsub (h5.superset (mem_image_of_mem _ hw)) : φ.symm (Φ.symm w) ∈ O)
  exact disjoint_left.1 (disjoint_closedBall_of_notMem (Φ := φ.trans Φ) (by simp [ht, h3]) hO hY
    (x := p) hp (fun hps => hpφ hps.1)) ⟨q, hq, rfl⟩ hqO

/-- Seen from a point of the core, the exteriors of the concentric tubes of a smooth tube are
compact sides in an open set of space in which spheres bound balls and which retracts to them,
with the boundary tori for edges. -/
theorem exists_tubeExterior_sides {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    (hfs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hfd : ∀ p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p)) :
    ∃ O : Set (EuclideanSpace ℝ (Fin 3)), IsOpen O ∧ SpheresBoundBalls O ∧
      ∀ r : ℝ, 0 < r → ∃ h : EuclideanSpace ℝ (Fin 3) → ℝ, IsCompactSide h ∧
        IsConnected {x | 0 ≤ h x} ∧ IsConnected {x | 0 < h x} ∧ {x | 0 ≤ h x} ⊆ O ∧
        SpheresBoundBalls {x | 0 < h x} ∧
        (∃ ρ : C(O, {x | 0 ≤ h x}), ∀ a : O, 0 ≤ h a → (ρ a : EuclideanSpace ℝ (Fin 3)) = a) ∧
        ∃ Θ : {x | 0 ≤ h x} ≃ₜ ↥(f '' (univ ×ˢ ball (0 : ℂ) r))ᶜ,
          ∀ x : {x | 0 ≤ h x}, h x = 0 ↔ (Θ x : SphereThree) ∈ f '' (univ ×ˢ sphere (0 : ℂ) r) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set K := range fun z => f (z, 0) with hfK'
  have hfK : (range fun z => f (z, 0)) = K := rfl
  set p := f (1, 0)
  have hpK : p ∈ K := mem_range_self 1
  set φ := chartAt (EuclideanSpace ℝ (Fin 3)) (-p)
  have hsrc : φ.source = {p}ᶜ := by
    have : φ = stereographic' 3 (-(-p)) := rfl
    rw [this, stereographic'_source, neg_neg]
  have ht : φ.target = univ := stereographic'_target _
  have hpφ : p ∉ φ.source := by simp [hsrc]
  have hTc : Continuous φ.symm := continuousOn_univ.1 (ht ▸ φ.continuousOn_symm)
  have hcore : IsClosed K := (isCompact_range (hf.continuous.comp (by fun_prop))).isClosed
  refine ⟨φ.symm ⁻¹' Kᶜ,
    hcore.isOpen_compl.preimage hTc, Chartwise.spheresBoundBalls_preimage_chart ht
      (by rw [compl_compl, ← hfK]
          exact isPreconnected_range (hf.continuous.comp (by fun_prop)))
      (not_not.2 hpK) hpφ, fun r hr => ?_⟩
  obtain ⟨hS, hSs, hSr, hnn, hpos⟩ := Chartwise.exists_tubeExterior_function hf hfs hfd hr
  have hSc := hSs.continuous
  -- the exterior as that of a topological tube
  obtain ⟨τ, hτ, hτK, hext⟩ := exists_isTube_radius hf hr
  rw [hfK] at hτK
  rw [← hnn] at hext
  have hKneg : ∀ y ∈ K, ¬ 0 ≤ hS y := fun y hy h0 => by
    rw [← hfK] at hy
    obtain ⟨z, rfl⟩ := hy
    exact (hnn.subset h0) (mem_image_of_mem _ ⟨mem_univ _, mem_ball_self hr⟩)
  have hTsrc : ∀ x, φ.symm x ∈ φ.source := fun x => φ.map_target (ht ▸ mem_univ x)
  have hinS : ∀ y, 0 ≤ hS y → y ∈ φ.source := fun y hy => by
    rw [hsrc]
    exact fun hyp : y = p => hKneg y (hyp ▸ hpK) hy
  have himage : φ '' {y | 0 ≤ hS y} = {x | 0 ≤ (hS ∘ φ.symm) x} := by
    ext x
    refine ⟨?_, fun hx => ⟨φ.symm x, hx, φ.right_inv (ht ▸ mem_univ x)⟩⟩
    rintro ⟨y, hy, rfl⟩
    simpa [φ.left_inv (hinS y hy)] using hy
  have hnnc : IsCompact {y | 0 ≤ hS y} := (isClosed_le continuous_const hSc).isCompact
  have hside : Chartwise.IsCompactSide (hS ∘ φ.symm) := by
    have hφ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target := contMDiffOn_chart_symm
    refine ⟨hSs.comp (contMDiffOn_univ.1 (ht ▸ hφ')), fun x hx => ?_, ?_⟩
    · exact mfderiv_comp_ne_zero (e := φ.symm) hφ' contMDiffOn_chart
        (show x ∈ φ.target from ht ▸ mem_univ x) EventuallyEq.rfl
        ((hSs _).mdifferentiableAt (by simp)) (hSr _ hx)
    · exact himage ▸ hnnc.image_of_continuousOn (φ.continuousOn.mono hinS)
  let Θ : {x | 0 ≤ (hS ∘ φ.symm) x} ≃ₜ {y | 0 ≤ hS y} :=
    { toFun := fun x => ⟨φ.symm x, x.2⟩
      invFun := fun y => ⟨φ y, show 0 ≤ hS (φ.symm (φ y)) by
        rw [φ.left_inv (hinS _ y.2)]; exact y.2⟩
      left_inv := fun x => Subtype.ext (φ.right_inv (ht ▸ mem_univ _))
      right_inv := fun y => Subtype.ext (φ.left_inv (hinS _ y.2))
      continuous_toFun := (hTc.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (φ.continuousOn.comp_continuous continuous_subtype_val
        fun y => hinS _ y.2).subtype_mk _ }
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have := hτ.pathConnectedSpace_knotExterior
  have hconn : IsConnected {y | 0 ≤ hS y} := hext ▸ isConnected_iff_connectedSpace.2 inferInstance
  -- the open exterior is the union of the exteriors of the thicker tubes
  have hposconn : IsConnected {y | 0 < hS y} := by
    set E : ℝ → Set SphereThree := fun a => (f '' (univ ×ˢ ball 0 a))ᶜ
    have hE : ∀ a, 0 < a → IsPreconnected (E a) := fun a ha => by
      obtain ⟨τ', hτ', -, heq⟩ := exists_isTube_radius hf ha
      have := hτ'.pathConnectedSpace_knotExterior
      show IsPreconnected (f '' (univ ×ˢ ball 0 a))ᶜ
      rw [← heq]
      exact isPreconnected_iff_preconnectedSpace.2 inferInstance
    set w₀ := f (1, ((3 * r : ℝ) : ℂ))
    have hw₀ : ∀ a ≤ 3 * r, w₀ ∈ E a := by
      rintro a ha ⟨q, ⟨-, hq⟩, he⟩
      rw [hf.injective he, mem_ball_zero_iff, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at hq
      linarith
    have heq : {y | 0 < hS y} = ⋃ a ∈ Ioc r (3 * r), E a := by
      rw [hpos]
      ext y
      simp only [mem_iUnion, exists_prop]
      refine ⟨fun hy => ?_, ?_⟩
      · by_cases hyf : y ∈ range f
        · obtain ⟨q, rfl⟩ := hyf
          have hq : r < ‖q.2‖ := not_le.1 fun hq =>
            hy (mem_image_of_mem _ ⟨mem_univ _, mem_closedBall_zero_iff.2 hq⟩)
          refine ⟨min (3 * r) ‖q.2‖, ⟨lt_min (by linarith) hq, min_le_left _ _⟩, ?_⟩
          rintro ⟨q', ⟨-, hq'⟩, he⟩
          rw [hf.injective he, mem_ball_zero_iff] at hq'
          exact (hq'.trans_le (min_le_right _ _)).false
        · exact ⟨3 * r, ⟨by linarith, le_rfl⟩, fun hy' => hyf (image_subset_range _ _ hy')⟩
      · rintro ⟨a, ⟨ha, -⟩, hy⟩ hy'
        exact hy (image_mono (prod_mono subset_rfl (closedBall_subset_ball ha)) hy')
    rw [heq]
    refine ⟨⟨w₀, mem_biUnion (x := 3 * r) ⟨by linarith, le_rfl⟩ (hw₀ _ le_rfl)⟩, ?_⟩
    rw [biUnion_eq_iUnion]
    exact isPreconnected_iUnion ⟨w₀, mem_iInter.2 fun a => hw₀ _ a.2.2⟩
      fun a => hE _ (hr.trans a.2.1)
  obtain ⟨ρ, hρ, -⟩ := hτ.exists_exteriorRetraction
  refine ⟨hS ∘ φ.symm, hside, ?_, ?_, fun x hx hxK => hKneg _ hxK hx, ?_, ?_, ?_⟩
  · exact himage ▸ hconn.image _ (φ.continuousOn.mono hinS)
  · have : φ '' {y | 0 < hS y} = {x | 0 < (hS ∘ φ.symm) x} := by
      ext x
      refine ⟨?_, fun hx => ⟨φ.symm x, hx, φ.right_inv (ht ▸ mem_univ x)⟩⟩
      rintro ⟨y, hy, rfl⟩
      simpa [φ.left_inv (hinS y (le_of_lt hy))] using hy
    exact this ▸ hposconn.image _ (φ.continuousOn.mono fun y hy => hinS y (le_of_lt hy))
  · refine Chartwise.spheresBoundBalls_preimage_chart (O := {y | 0 < hS y}) ht ?_ ?_ hpφ
    · rw [hpos, compl_compl]
      exact (isPreconnected_univ.prod (convex_closedBall _ _).isPreconnected).image _
        hf.continuous.continuousOn
    · exact fun hp => hKneg p hpK (le_of_lt hp)
  · let toSide : C({y | 0 ≤ hS y}, {x | 0 ≤ (hS ∘ φ.symm) x}) := ⟨Θ.symm, Θ.symm.continuous⟩
    let toExt : C(knotExterior τ, {y | 0 ≤ hS y}) :=
      ⟨Homeomorph.setCongr hext, (Homeomorph.setCongr hext).continuous⟩
    let ι : C(φ.symm ⁻¹' Kᶜ, ↥(tubeCore τ)ᶜ) :=
      ⟨fun x => ⟨φ.symm x, hτK.symm ▸ x.2⟩, (hTc.comp continuous_subtype_val).subtype_mk _⟩
    refine ⟨toSide.comp (toExt.comp (ρ.comp ι)), fun a ha => ?_⟩
    have h1 : ρ (ι a) = ⟨φ.symm a, hext ▸ ha⟩ :=
      (congrArg ρ (Subtype.ext rfl : ι a = knotExteriorToCompl τ ⟨φ.symm a, hext ▸ ha⟩)).trans
        (hρ _)
    show φ ((ρ (ι a)) : SphereThree) = a
    rw [h1]
    exact φ.right_inv (ht ▸ mem_univ _)
  · refine ⟨Θ.trans (Homeomorph.setCongr hnn), fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · show φ.symm x ∈ f '' (univ ×ˢ sphere 0 r)
      obtain ⟨q, ⟨-, hq⟩, hqx⟩ : φ.symm x ∈ f '' (univ ×ˢ closedBall 0 r) :=
        not_not.1 fun h' => (show 0 < hS (φ.symm x) from hpos.superset h').ne' hx
      refine ⟨q, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hq).antisymm
        (not_lt.1 fun hlt => ?_))⟩, hqx⟩
      exact hnn.subset (show 0 ≤ hS (φ.symm x) from hx.ge)
        ⟨q, ⟨mem_univ _, mem_ball_zero_iff.2 hlt⟩, hqx⟩
    · refine le_antisymm (not_lt.1 fun h' => ?_) x.2
      exact hpos.subset h' (image_mono (prod_mono subset_rfl sphere_subset_closedBall) hx)

end Chartwise

/-- Seen from a point of the knot, the exteriors of the concentric tubes about a smooth knot are
compact sides in an open set of space in which spheres bound balls and which retracts to them. -/
theorem IsSmoothKnot.exists_compactSide_exterior {K : Set SphereThree} (hK : IsSmoothKnot K) :
    ∃ (f : Circle × ℂ → SphereThree) (O : Set (EuclideanSpace ℝ (Fin 3))),
      IsOpenEmbedding f ∧ (range fun z => f (z, 0)) = K ∧ IsOpen O ∧
      Chartwise.SpheresBoundBalls O ∧
      ∀ r : ℝ, 0 < r → ∃ h : EuclideanSpace ℝ (Fin 3) → ℝ, Chartwise.IsCompactSide h ∧
        IsConnected {x | 0 ≤ h x} ∧ IsConnected {x | 0 < h x} ∧ {x | 0 ≤ h x} ⊆ O ∧
        Chartwise.SpheresBoundBalls {x | 0 < h x} ∧
        (∃ ρ : C(O, {x | 0 ≤ h x}), ∀ a : O, 0 ≤ h a → (ρ a : EuclideanSpace ℝ (Fin 3)) = a) ∧
        Nonempty ({x | 0 ≤ h x} ≃ₜ ↥(f '' (univ ×ˢ ball (0 : ℂ) r))ᶜ) := by
  obtain ⟨e, L, hL, hLK⟩ := hK.exists_link_image
  obtain ⟨f, hf, hfs, hfd, hfK⟩ := Knot.exists_isSmoothTube ⟨L, hL⟩
  replace hfK : (range fun z => f (z, 0)) = e '' K := hfK.trans hLK
  obtain ⟨O, hO, hOb, hext⟩ := Chartwise.exists_tubeExterior_sides hf hfs hfd
  refine ⟨e.symm ∘ f, O, e.symm.isOpenEmbedding.comp hf, ?_, hO, hOb, fun r hr => ?_⟩
  · show range (e.symm ∘ fun z => f (z, 0)) = K
    rw [range_comp, hfK, ← image_comp, e.symm_comp_self, image_id]
  · obtain ⟨h, hh, hc, hc', hsub, hb, hρ, Θ, -⟩ := hext r hr
    refine ⟨h, hh, hc, hc', hsub, hb, hρ,
      ⟨Θ.trans ((e.symm.image _).trans (Homeomorph.setCongr ?_))⟩⟩
    rw [image_comp, e.symm.image_compl]

end Canon

end
