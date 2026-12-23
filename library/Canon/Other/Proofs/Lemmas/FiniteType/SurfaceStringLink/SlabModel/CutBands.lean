import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.ArcBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.RimPlane
import Canon.Other.Proofs.Lemmas.Manifold.TransitionSign
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods

/-!
# The bands of a circle cut

A circle cut of segments in an oriented surface gives a half plane with bands: the disc is the
half plane, with the given points moved to their places, and every arc outside it becomes a thin
band with straight short feet. The half plane and the middles of the bands hold all the segments.

## Main results

* `Canon.exists_bandSurface_of_circleCut`
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Manifold ContDiff Topology

namespace Canon

/-- A curve crossing the line at height one, along which the distance from the centre of a rim
plane increases, crosses upwards, and one along which it decreases downwards. -/
private theorem deriv_im_of_deriv_norm_sq {K : ℂ → ℂ} {R : ℝ} (hK : Differentiable ℝ K)
    (hle : ∀ z, ‖K z‖ ≤ R ↔ z.im ≤ 1) (hlt : ∀ z, ‖K z‖ < R ↔ z.im < 1) {γ : ℝ → ℂ} {t a : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (ht : γ t = ⟨a, 1⟩) :
    (0 < deriv (fun s => ‖K (γ s)‖ ^ 2) t → 0 < deriv (fun s => (γ s).im) t) ∧
      (deriv (fun s => ‖K (γ s)‖ ^ 2) t < 0 → deriv (fun s => (γ s).im) t < 0) := by
  set Φ : ℂ → ℝ := fun z => ‖K z‖ ^ 2
  have heq : ∀ z : ℂ, z.im = 1 → ‖K z‖ = R := fun z hz =>
    le_antisymm ((hle z).2 hz.le) (le_of_not_gt fun h => ((hlt z).1 h).ne hz)
  have hR : 0 ≤ R := heq ⟨a, 1⟩ rfl ▸ norm_nonneg _
  have hΦ : HasFDerivAt Φ (fderiv ℝ Φ ⟨a, 1⟩) ⟨a, 1⟩ := (hK.norm_sq ℝ _).hasFDerivAt
  set L := fderiv ℝ Φ ⟨a, 1⟩
  have e0 : (⟨a, 1⟩ : ℂ) = (a : ℂ) + I := by simp [Complex.ext_iff]
  -- along the line it is constant
  have h1 : L 1 = 0 := by
    have hΦ' : HasFDerivAt Φ L ((a : ℂ) + I) := by rw [← e0]; exact hΦ
    have hs : HasDerivAt (fun s : ℝ => (s : ℂ) + I) 1 a := by
      simpa using (ofRealCLM.hasDerivAt (x := a)).add_const I
    have hh : HasDerivAt (fun s : ℝ => Φ ((s : ℂ) + I)) (L 1) a :=
      hΦ'.comp_hasDerivAt (f := fun s : ℝ => (s : ℂ) + I) a hs
    exact hh.unique ((hasDerivAt_const a (R ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp only [Φ, heq ((s : ℂ) + I) (by simp)]))
  -- and below it no larger
  have hI : 0 ≤ L I := by
    have hu : HasDerivAt (fun u : ℝ => (a : ℂ) + (u : ℂ) * I) I 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).ofReal_comp.mul_const I).const_add (a : ℂ)
    have hΦ' : HasFDerivAt Φ L ((a : ℂ) + ((1 : ℝ) : ℂ) * I) := by
      rw [ofReal_one, one_mul, ← e0]; exact hΦ
    have hh : HasDerivAt (fun u : ℝ => Φ ((a : ℂ) + (u : ℂ) * I)) (L I) 1 :=
      hΦ'.comp_hasDerivAt (f := fun u : ℝ => (a : ℂ) + (u : ℂ) * I) 1 hu
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (s := Iio (1 : ℝ)) self_notMem_Iio).1
      hh.hasDerivWithinAt) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [slope_def_field]
    refine div_nonneg_of_nonpos ?_ (sub_nonpos.2 (le_of_lt hu))
    simp only [Φ, sub_nonpos]
    rw [heq ((a : ℂ) + ((1 : ℝ) : ℂ) * I) (by simp)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hle _).2 (by simpa using (le_of_lt hu))) 2
  have hv : HasDerivAt (fun s => (γ s).im) (deriv γ t).im t :=
    imCLM.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have hd : HasDerivAt (fun s => Φ (γ s)) (L (deriv γ t)) t :=
    (ht ▸ hΦ : HasFDerivAt Φ L (γ t)).comp_hasDerivAt t hγ.hasDerivAt
  have e : L (deriv γ t) = (deriv γ t).im * L I := by
    conv_lhs => rw [show deriv γ t = (deriv γ t).re • (1 : ℂ) + (deriv γ t).im • I by
      simp [real_smul, re_add_im]]
    rw [map_add, map_smul, map_smul, h1, smul_zero, zero_add, smul_eq_mul]
  rw [hd.deriv, hv.deriv, e]
  exact ⟨fun h => pos_of_mul_pos_left h hI, fun h => by nlinarith⟩

variable {H : Type*} [TopologicalSpace H] {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

/-- Finitely many points of the lower half of a plane in a surface are carried to given others by
an isotopy inside that half. -/
private theorem exists_isotopy_apply_eq {D : ℂ → X} (hD : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ D)
    (hDi : Injective D) {n : ℕ} {p p' : Fin n → X} (hp : Injective p) (hp' : Injective p')
    (hpU : ∀ i, p i ∈ D '' {z | z.im < 1 / 2}) (hpU' : ∀ i, p' i ∈ D '' {z | z.im < 1 / 2}) :
    ∃ g, IsIsotopicToIdIn (𝓡 2) (D '' {z | z.im < 1 / 2}) g ∧ ∀ i, g (p i) = p' i := by
  classical
  suffices h : ∀ s : Finset (Fin n), ∃ g, IsIsotopicToIdIn (𝓡 2) (D '' {z | z.im < 1 / 2}) g ∧
      ∀ i ∈ s, g (p i) = p' i by
    obtain ⟨g, hg, hs⟩ := h Finset.univ
    exact ⟨g, hg, fun i => hs i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨id, IsIsotopicToIdIn.id, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨g, hg, hgs⟩ := ih
    set Z : Set X := p' '' s
    set h : ℂ → ℂ := fun z => ⟨z.re, 1 / 2 - Real.exp (-z.im)⟩ with hh
    have hhc : Continuous h := equivRealProdCLM.symm.continuous.comp
      (continuous_re.prodMk (continuous_const.sub (Real.continuous_exp.comp continuous_im.neg)))
    have hhi : Injective h := fun z w e => by
      simp only [hh, Complex.ext_iff, sub_right_inj, Real.exp_eq_exp, neg_inj] at e
      exact Complex.ext e.1 e.2
    have himg : D '' {z | z.im < 1 / 2} \ Z = (D ∘ h) '' ((D ∘ h) ⁻¹' Z)ᶜ := by
      ext y
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hyZ⟩
        have e : h ⟨q.re, -Real.log (1 / 2 - q.im)⟩ = q := Complex.ext rfl (by
          simp only [hh, neg_neg, Real.exp_log (sub_pos.2 hq)]; ring)
        exact ⟨⟨q.re, -Real.log (1 / 2 - q.im)⟩, (by show D (h _) ∉ Z; rwa [e]),
          show D (h _) = D q by rw [e]⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨h z, by simp [hh, Real.exp_pos], rfl⟩, hz⟩
    have hU : IsOpen (D '' {z | z.im < 1 / 2} \ Z) :=
      (hD.isOpenMap _ (isOpen_lt continuous_im continuous_const)).sdiff
        (s.finite_toSet.image p').isClosed
    have hconn : IsPreconnected (D '' {z | z.im < 1 / 2} \ Z) := by
      rw [himg]
      exact (((s.finite_toSet.image p').preimage (hDi.comp hhi).injOn).countable
        |>.isPathConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])
        ).isConnected.isPreconnected.image _ (hD.contMDiff.continuous.comp hhc).continuousOn
    have hx : g (p j) ∈ D '' {z | z.im < 1 / 2} \ Z := ⟨hg.mapsTo (hpU j), fun ⟨i, hi, he⟩ =>
      hj (hp (hg.bijective.1 ((hgs i hi).trans he)) ▸ hi)⟩
    obtain ⟨g', hg', hgj⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) hU hconn hx
      (y := p' j) ⟨hpU' j, fun ⟨i, hi, he⟩ => hj (hp' he ▸ hi)⟩
    refine ⟨g' ∘ g, (hg'.mono sdiff_subset).comp hg, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | his
    · exact hgj
    · rw [comp_apply, hgs i his]
      exact hg'.apply_of_notMem fun h' => h'.2 ⟨i, his, rfl⟩

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- A band with its direction turned round is one with the ends exchanged. -/
private theorem band_flip {band : ℂ → X}
    (hb : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ band bandStrip) (hi : InjOn band bandStrip)
    (hd : ∀ z ∈ bandStrip, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) band z)) :
    (∀ z ∈ bandStrip, 1 - z ∈ bandStrip) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => band (1 - z)) bandStrip ∧
      InjOn (fun z => band (1 - z)) bandStrip ∧
      ∀ z ∈ bandStrip, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z => band (1 - z)) z) := by
  have hm : ∀ z ∈ bandStrip, 1 - z ∈ bandStrip := fun z hz =>
    ⟨⟨by simp only [sub_re, one_re]; linarith [hz.1.2],
      by simp only [sub_re, one_re]; linarith [hz.1.1]⟩,
      ⟨by simp only [sub_im, one_im]; linarith [hz.2.2],
      by simp only [sub_im, one_im]; linarith [hz.2.1]⟩⟩
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ => 1 - z :=
    (contDiff_const.sub contDiff_id).contMDiff
  have ho : IsOpen bandStrip := isOpen_Ioo.reProdIm isOpen_Ioo
  refine ⟨hm, hb.comp hs.contMDiffOn hm,
    hi.comp (sub_right_injective (b := (1 : ℂ))).injOn hm, fun z hz => ?_⟩
  rw [show (fun z => band (1 - z)) = band ∘ fun z => 1 - z from rfl,
    mfderiv_comp z ((hb.contMDiffAt (ho.mem_nhds (hm z hz))).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  refine (hd _ (hm z hz)).comp (show Injective (fderiv ℝ (fun w : ℂ => 1 - w) z) from ?_)
  rw [show fderiv ℝ (fun w : ℂ => 1 - w) z = -ContinuousLinearMap.id ℝ ℂ from
    ((hasFDerivAt_id z).const_sub 1).fderiv]
  exact neg_injective

/-- A circle cut in an oriented surface gives a half plane with disjoint bands that holds its
segments. -/
theorem exists_bandSurface_of_circleCut [IsManifold I' ∞ S] (oX : ManifoldOrientation (𝓡 2) X)
    {ι : X → S} (hι : IsLocalDiffeomorph (𝓡 2) I' ∞ ι) (hιi : Injective ι)
    (hιint : range ι ⊆ I'.interior S) {n : ℕ} {p : Fin n → X} (hp : Injective p)
    {x : Fin n → S} (hx : ∀ i, ι (p i) = x i) {G : Set (ChartSegment X)} {P : Set X}
    (hpP : range p ⊆ P) (C : CircleCut G P) :
    ∃ B : BandSurface I' x, ι '' ChartSegment.carriers G ⊆ B.core ∧
      Pairwise fun q q' => Disjoint (B.band q '' bandStrip) (B.band q' '' bandStrip) := by
  classical
  obtain ⟨K, hK, hKi, hKle, hKlt, hKrange⟩ := exists_rimPlane C.base_ne_zero
  set D : ℂ → X := C.plane ∘ K with hDdef
  have hD : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ D := fun z =>
    (hK z).comp (K := 𝓡 2) (P := X) (C.isLocalDiffeomorph _)
  have hDi : Injective D := C.injective_plane.comp hKi
  set F := C.plane '' closedBall 0 ‖C.base‖
  have hF : IsClosed F :=
    ((isCompact_closedBall _ _).image C.isLocalDiffeomorph.contMDiff.continuous).isClosed
  have hDF : D '' {z | z.im ≤ 1} ⊆ F := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨K z, mem_closedBall_zero_iff.2 ((hKle z).2 hz), rfl⟩
  have hball : C.plane '' ball 0 ‖C.base‖ ⊆ D '' {z | z.im < 1} := by
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_ball_zero_iff] at hv
    obtain ⟨z, rfl⟩ := hKrange
      ⟨mem_closedBall_zero_iff.2 hv.le, fun h => hv.ne (congrArg norm h)⟩
    exact ⟨z, (hKlt z).1 hv, rfl⟩
  -- the ends of the arcs
  have hpt : ∀ q b, C.plane (C.endPoint q b) ∈ ChartSegment.carriers G := fun q b => by
    rw [C.plane_endPoint]
    exact ChartSegment.carrier_subset_carriers (C.segment_mem q) ⟨_, C.endTime_mem q b, rfl⟩
  have hend : ∀ q b, ∃ a : ℝ, K ⟨a, 1⟩ = C.endPoint q b := fun q b => by
    obtain ⟨z, hz⟩ := hKrange
      ⟨mem_closedBall_zero_iff.2 (C.norm_endPoint q b).le,
        fun h => C.base_notMem ((h : C.endPoint q b = C.base) ▸ hpt q b)⟩
    have h1 : z.im = 1 := le_antisymm ((hKle z).1 (hz ▸ (C.norm_endPoint q b).le))
      (le_of_not_gt fun h => ((hKlt z).2 h).ne (hz ▸ C.norm_endPoint q b))
    exact ⟨z.re, by rw [← h1]; exact hz⟩
  choose a ha using hend
  have hainj : Injective fun r : Fin C.numArcs × Bool => a r.1 r.2 := fun r r' h => by
    refine C.endPoint_injective ?_
    show C.endPoint r.1 r.2 = C.endPoint r'.1 r'.2
    rw [← ha, ← ha, show a r.1 r.2 = a r'.1 r'.2 from h]
  -- the charts along the arcs
  set A : Fin C.numArcs → ℂ → ℝ × ℝ := fun q z => (C.segment q).start + z.re • (C.segment q).dir +
    z.im • (-(C.segment q).dir.2, (C.segment q).dir.1) with hA
  set c : Fin C.numArcs → ℂ → X := fun q => (C.segment q).chart ∘ A q with hcdef
  have hAinj : ∀ q, Injective (A q) ∧ IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ (A q) := fun q => by
    set d := (C.segment q).dir
    have hd0 : 0 < d.1 ^ 2 + d.2 ^ 2 := by
      rcases ne_or_eq d.1 0 with h | h
      · positivity
      · have : d.2 ≠ 0 := fun h' => (C.segment q).dir_ne_zero (Prod.ext h h')
        positivity
    set L : ℂ →L[ℝ] ℝ × ℝ := reCLM.smulRight d + imCLM.smulRight (-d.2, d.1)
    have hLi : Injective L := (injective_iff_map_eq_zero L).2 fun z hz => by
      simp [L, Prod.ext_iff] at hz
      obtain ⟨h1, h2⟩ := hz
      refine Complex.ext ?_ ?_
      · have : z.re * (d.1 ^ 2 + d.2 ^ 2) = 0 := by linear_combination d.1 * h1 + d.2 * h2
        simpa [hd0.ne'] using this
      · have : z.im * (d.1 ^ 2 + d.2 ^ 2) = 0 := by linear_combination d.1 * h2 - d.2 * h1
        simpa [hd0.ne'] using this
    have e : A q = fun z => (C.segment q).start + L z := funext fun z => by
      simp [hA, L, d, add_assoc]
    have hbij : Bijective L := ⟨hLi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hLi⟩
    rw [e]
    refine ⟨fun z z' h => hLi (add_left_cancel h), isLocalDiffeomorph_of_bijective_mfderiv
      (contDiff_const.add L.contDiff).contMDiff fun z => ?_⟩
    rw [mfderiv_eq_fderiv, (L.hasFDerivAt.const_add _).fderiv]
    exact hbij
  have hc : ∀ q, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (c q) := fun q z =>
    ((hAinj q).2 z).comp (K := 𝓡 2) (P := X) ((C.segment q).isLocalDiffeomorph _)
  have hci : ∀ q, Injective (c q) := fun q => (C.segment q).injective_chart.comp (hAinj q).1
  have hcp : ∀ q (t : ℝ), c q t = (C.segment q).point t := fun q t => by
    simp [hcdef, hA, ChartSegment.point, Prod.mk_zero_zero]
  have hD0 : ∀ q b, D ⟨a q b, 1⟩ = c q (C.endTime q b : ℝ) := fun q b => by
    rw [hcp, ← C.plane_endPoint]
    exact congrArg C.plane (ha q b)
  have hder : ∀ q, 0 < deriv (fun t : ℝ => (invFun D (c q t)).im) (C.endTime q false) ∧
      deriv (fun t : ℝ => (invFun D (c q t)).im) (C.endTime q true) < 0 := fun q => by
    have key : ∀ b, DifferentiableAt ℝ (fun t : ℝ => invFun D (c q t)) (C.endTime q b) ∧
        invFun D (c q (C.endTime q b : ℝ)) = ⟨a q b, 1⟩ ∧
        deriv (fun s => ‖K (invFun D (c q (s : ℝ)))‖ ^ 2) (C.endTime q b) =
          deriv (fun t => ‖invFun C.plane ((C.segment q).point t)‖ ^ 2) (C.endTime q b) :=
      fun b => by
      have hmem : c q (C.endTime q b : ℝ) ∈ range D := ⟨_, hD0 q b⟩
      refine ⟨?_, by rw [← hD0, leftInverse_invFun hDi _], Filter.EventuallyEq.deriv_eq ?_⟩
      · have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (invFun D ∘ fun t : ℝ => c q t) (C.endTime q b) :=
          ((contMDiffOn_invFun_of_isLocalDiffeomorph hD hDi).contMDiffAt
            (hD.isOpen_range.mem_nhds hmem)).comp (f := fun t : ℝ => c q t) _
              (((hc q).contMDiff.comp ofRealCLM.contDiff.contMDiff) _)
        exact h1.contDiffAt.differentiableAt (by simp)
      · filter_upwards [((hc q).contMDiff.continuous.comp continuous_ofReal).continuousAt.eventually
          (hD.isOpen_range.eventually_mem hmem)] with s hs
        have e : C.plane (K (invFun D (c q s))) = c q s := invFun_eq hs
        rw [← hcp, ← e, leftInverse_invFun C.injective_plane _, e]
    have hKd : Differentiable ℝ K := (hK.contMDiff.contDiff).differentiable (by simp)
    obtain ⟨k0, k1, k2⟩ := key false
    obtain ⟨l0, l1, l2⟩ := key true
    exact ⟨(deriv_im_of_deriv_norm_sq hKd hKle hKlt k0 k1).1 (by rw [k2]; exact C.deriv_start q),
      (deriv_im_of_deriv_norm_sq hKd hKle hKlt l0 l1).2 (by rw [l2]; exact C.deriv_end q)⟩
  obtain ⟨V, hV, hVd⟩ := exists_pairwise_disjoint_open
    (K := fun q => (C.segment q).point '' Icc (C.endTime q false) (C.endTime q true))
    (fun q => isCompact_Icc.image (C.segment q).contMDiff_point.continuous) C.arcs_disjoint
  have hband : ∀ q, ∃ w₀ > 0, ∀ w ∈ Ioc 0 w₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ band : ℂ → X,
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ band bandStrip ∧ InjOn band bandStrip ∧
      (∀ z ∈ bandStrip, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) band z)) ∧
      (∀ z ∈ bandStrip, z.re < 1 / 4 → band z = D ⟨a q false - w * z.im, 1 + η * z.re⟩) ∧
      (∀ z ∈ bandStrip, 3 / 4 < z.re →
        band z = D ⟨a q true + w * z.im, 1 + η * (1 - z.re)⟩) ∧
      (∀ z ∈ bandStrip, z.re ∈ Ioo (0 : ℝ) 1 → band z ∉ D '' {q | q.im ≤ 1}) ∧
      MapsTo band bandStrip (V q) ∧
      (fun t : ℝ => c q t) '' Icc (C.endTime q false) (C.endTime q true) ⊆
        band '' (bandStrip ∩ {z | |z.im| < 1 / 2}) := fun q => by
    obtain ⟨ε, -, hε⟩ := exists_sign_det_transition oX (hc q) hD hDi
    exact exists_arcBand hD hDi (hc q) (hci q) hε hF hDF (hV q).1 (C.endTime_lt q) (hD0 q false)
      (hD0 q true) (hder q).1 (hder q).2
      (fun t ht => by rw [hcp]; exact C.outside q t ht)
      (fun t ht => (hV q).2 ⟨t, ht, (hcp q t).symm⟩)
  choose w₀ hw₀ hband using hband
  obtain ⟨w, hw, hww, hsep⟩ : ∃ w : ℝ, 0 < w ∧ (∀ q, w ≤ w₀ q) ∧
      Pairwise fun r r' : Fin C.numArcs × Bool => 2 * w < |a r.1 r.2 - a r'.1 r'.2| := by
    have h1 : ∀ᶠ w in 𝓝 (0 : ℝ), (∀ q, w ≤ w₀ q) ∧ ∀ r r' : Fin C.numArcs × Bool, r ≠ r' →
        2 * w < |a r.1 r.2 - a r'.1 r'.2| := by
      refine (eventually_all.2 fun q => eventually_le_nhds (hw₀ q)).and
        (eventually_all.2 fun r => eventually_all.2 fun r' => ?_)
      by_cases h : r = r'
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · have hpos : 0 < |a r.1 r.2 - a r'.1 r'.2| := abs_pos.2 (sub_ne_zero.2 fun e => h (hainj e))
        filter_upwards [eventually_lt_nhds (half_pos hpos)] with w hw _
        linarith
    obtain ⟨w, ⟨h2, h3⟩, hw⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨w, hw, h2, fun r r' h => h3 r r' h⟩
  -- the places of the points
  have hzex : ∀ i, ∃ z : ℂ, z.im < 1 ∧ D z = p i := fun i => hball (C.subset_ball (hpP ⟨i, rfl⟩))
  choose z hz1 hzp using hzex
  have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ ∀ i, η < 2 * (1 - (z i).im) :=
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and (eventually_all.2 fun i =>
      (eventually_lt_nhds (by linarith [hz1 i])).filter_mono nhdsWithin_le_nhds)
  obtain ⟨η, hbandη, hη, hzη⟩ :=
    ((eventually_all.2 fun q => hband q w ⟨hw, hww q⟩).and h2).exists
  choose band hbs hbi hbd hb₀ hb₁ hbdisc hbV hbcov using hbandη
  -- the plane
  set Aη : ℂ → ℂ := fun z => ⟨z.re, 1 + η * (z.im - 1)⟩ with hAη
  have hAs : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Aη := by
    refine isLocalDiffeomorph_of_bijective_mfderiv (equivRealProdCLM.symm.contDiff.comp
      (reCLM.contDiff.prodMk (contDiff_const.add (contDiff_const.mul
        (imCLM.contDiff.sub contDiff_const))))).contMDiff fun v => ?_
    have h : HasFDerivAt Aη ((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
        (reCLM.prod (η • imCLM))) v :=
      equivRealProdCLM.symm.hasFDerivAt.comp v (reCLM.hasFDerivAt.prodMk
        (((imCLM.hasFDerivAt (x := v)).sub_const 1).const_mul η |>.const_add 1))
    rw [mfderiv_eq_fderiv, h.fderiv]
    have hinj : Injective ((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
        (reCLM.prod (η • imCLM))) := equivRealProdCLM.symm.injective.comp fun u u' e => by
      simp [Prod.ext_iff, hη.ne'] at e
      exact Complex.ext e.1 e.2
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := ((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
        (reCLM.prod (η • imCLM))).toLinearMap)).1 hinj⟩
  have hAi : Injective Aη := fun u u' e => by
    simp [hAη, Complex.ext_iff, hη.ne'] at e
    exact Complex.ext e.1 e.2
  set D₀ : ℂ → X := D ∘ Aη with hD₀
  have hD₀l : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ D₀ := fun v =>
    (hAs v).comp (K := 𝓡 2) (P := X) (hD _)
  have hD₀i : Injective D₀ := hDi.comp hAi
  obtain ⟨g, hg, hgp⟩ := exists_isotopy_apply_eq hD₀l hD₀i
    (p := fun i : Fin n => D₀ ((i : ℂ) + 1)) (p' := p)
    (fun i j h => Fin.ext (by
      have := hD₀i h
      exact_mod_cast add_right_cancel this)) hp
    (fun i => ⟨_, by simp, rfl⟩) (fun i => ⟨⟨(z i).re, 1 + ((z i).im - 1) / η⟩, by
      simp only [mem_ofPred_eq]
      have : ((z i).im - 1) / η < -(1 / 2) := by
        rw [div_lt_iff₀ hη]; linarith [hzη i]
      linarith, by
      rw [← hzp i]
      refine congrArg D (Complex.ext rfl ?_)
      simp only [hAη]
      field_simp
      ring⟩)
  obtain ⟨φ, hφ⟩ := hg.exists_diffeomorph
  set E : ℂ → X := g ∘ D₀ with hE
  have hEl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ E := fun v => by
    rw [hE, ← hφ]
    exact (hD₀l v).comp (K := 𝓡 2) (P := X) (φ.isLocalDiffeomorph _)
  have hEi : Injective E := hg.bijective.1.comp hD₀i
  have hfix : ∀ v : ℂ, 1 / 2 ≤ v.im → E v = D ⟨v.re, 1 + η * (v.im - 1)⟩ := fun v hv =>
    hg.apply_of_notMem fun ⟨v', hv', e⟩ => absurd (hD₀i e ▸ hv' : v.im < 1 / 2) (not_lt.2 hv)
  -- the lower half planes are not moved as sets
  have hlow : ∀ (T : Set ℂ), {v : ℂ | v.im < 1 / 2} ⊆ T → E '' T = D '' (Aη '' T) := fun T hT => by
    rw [← image_comp, ← hD₀, hE, image_comp]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨y, hy, rfl⟩
      by_cases h : y ∈ D₀ '' {v | v.im < 1 / 2}
      · exact image_mono hT (hg.mapsTo h)
      · rwa [hg.apply_of_notMem h]
    · obtain ⟨y', rfl⟩ := hg.bijective.2 y
      by_cases h : y' ∈ D₀ '' {v | v.im < 1 / 2}
      · exact mem_image_of_mem g (image_mono hT h)
      · exact mem_image_of_mem g (by rwa [hg.apply_of_notMem h] at hy)
  have hAlow : Aη '' {v | v.im < 1} = {v | v.im < 1} ∧ Aη '' {v | v.im ≤ 1} = {v | v.im ≤ 1} := by
    have hsur : ∀ v, Aη ⟨v.re, 1 + (v.im - 1) / η⟩ = v := fun v => by
      refine Complex.ext rfl ?_
      simp only [hAη]
      field_simp
      ring
    constructor
    all_goals
      refine Subset.antisymm (image_subset_iff.2 fun v (hv : _) => ?_) fun v hv =>
        ⟨⟨v.re, 1 + (v.im - 1) / η⟩, ?_, hsur v⟩
    · show 1 + η * (v.im - 1) < 1
      nlinarith [show v.im < 1 from hv]
    · show 1 + (v.im - 1) / η < 1
      linarith [div_neg_of_neg_of_pos (sub_neg.2 (show v.im < 1 from hv)) hη]
    · show 1 + η * (v.im - 1) ≤ 1
      nlinarith [show v.im ≤ 1 from hv]
    · show 1 + (v.im - 1) / η ≤ 1
      linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (show v.im ≤ 1 from hv)) hη.le]
  -- each band runs from left to right
  set fl : Fin C.numArcs → Bool := fun q => decide (a q true < a q false) with hfl
  set bd : Fin C.numArcs → ℂ → X := fun q => if fl q then fun v => band q (1 - v) else band q
    with hbdef
  set foot : Fin C.numArcs → Bool → ℝ := fun q b => a q (xor (fl q) b) with hfoot
  have hbd' : ∀ q, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (bd q) bandStrip ∧ InjOn (bd q) bandStrip ∧
      (∀ v ∈ bandStrip, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (bd q) v)) ∧
      (∀ v ∈ bandStrip, v.re < 1 / 4 → bd q v = E ⟨foot q false - w * v.im, 1 + v.re⟩) ∧
      (∀ v ∈ bandStrip, 3 / 4 < v.re → bd q v = E ⟨foot q true + w * v.im, 2 - v.re⟩) ∧
      (∀ v ∈ bandStrip, v.re ∈ Ioo (0 : ℝ) 1 → bd q v ∉ E '' {u | u.im ≤ 1}) ∧
      bd q '' bandStrip ⊆ V q ∧
      (fun t : ℝ => c q t) '' Icc (C.endTime q false) (C.endTime q true) ⊆
        bd q '' (bandStrip ∩ {v | |v.im| < 1 / 2}) := fun q => by
    have hE1 : E '' {u : ℂ | u.im ≤ 1} = D '' {u | u.im ≤ 1} := by
      rw [hlow {u | u.im ≤ 1} fun v (hv : v.im < 1 / 2) => show v.im ≤ 1 by linarith, hAlow.2]
    obtain ⟨hm, hs', hi', hd'⟩ := band_flip (hbs q) (hbi q) (hbd q)
    cases hq : fl q
    · have e : bd q = band q := by simp [hbdef, hq]
      rw [e, hE1]
      simp only [hfoot, hq, Bool.false_xor]
      refine ⟨hbs q, hbi q, hbd q, fun v hv h => ?_, fun v hv h => ?_, hbdisc q,
        image_subset_iff.2 (hbV q), hbcov q⟩
      · rw [hb₀ q v hv h, hfix _ (by show 1 / 2 ≤ 1 + v.re; linarith [hv.1.1])]
        exact congrArg D (Complex.ext rfl (by simp))
      · rw [hb₁ q v hv h, hfix _ (by show 1 / 2 ≤ 2 - v.re; linarith [hv.1.2])]
        exact congrArg D (Complex.ext rfl (by dsimp only; ring))
    · have e : bd q = fun v => band q (1 - v) := by simp [hbdef, hq]
      rw [e, hE1]
      simp only [hfoot, hq, Bool.true_xor, Bool.not_false, Bool.not_true]
      refine ⟨hs', hi', hd', fun v hv h => ?_, fun v hv h => ?_,
        fun v hv h => hbdisc q _ (hm v hv)
          ⟨by simp only [sub_re, one_re]; linarith [h.2],
            by simp only [sub_re, one_re]; linarith [h.1]⟩,
        image_subset_iff.2 fun v hv => hbV q (hm v hv), ?_⟩
      · rw [hb₁ q _ (hm v hv) (by simp only [sub_re, one_re]; linarith),
          hfix _ (by show 1 / 2 ≤ 1 + v.re; linarith [hv.1.1])]
        exact congrArg D (Complex.ext (by simp [sub_eq_add_neg]) (by simp))
      · rw [hb₀ q _ (hm v hv) (by simp only [sub_re, one_re]; linarith),
          hfix _ (by show 1 / 2 ≤ 2 - v.re; linarith [hv.1.2])]
        exact congrArg D (Complex.ext (by simp) (by simp; left; ring))
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨v, ⟨hv, hvi⟩, e⟩ := hbcov q ⟨t, ht, rfl⟩
        exact ⟨1 - v, ⟨hm v hv, by simpa using hvi⟩, by simpa using e⟩
  have hfsep : Pairwise fun r r' : Fin C.numArcs × Bool =>
      2 * w < |foot r.1 r.2 - foot r'.1 r'.2| := fun r r' hne =>
    hsep (i := (r.1, xor (fl r.1) r.2)) (j := (r'.1, xor (fl r'.1) r'.2)) fun e => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [e1] at e2
      exact hne (Prod.ext e1 (Bool.xor_right_inj.1 e2))
  refine ⟨{
    numBands := C.numArcs
    disc := ι ∘ E
    band := fun q => ι ∘ bd q
    foot := foot
    width := w
    disc_smooth := hι.contMDiff.comp hEl.contMDiff
    disc_injective := hιi.comp hEi
    disc_differential := fun v => by
      unfold differential
      rw [mfderiv_comp v (hι.mdifferentiable (by simp) _) (hEl.mdifferentiable (by simp) _)]
      exact (hι.mfderivToContinuousLinearEquiv (by simp) (E v)).injective.comp
        (hEl.mfderivToContinuousLinearEquiv (by simp) v).injective
    disc_interior := fun v => hιint ⟨_, rfl⟩
    disc_point := fun i => by
      show ι (E ((i : ℂ) + 1)) = x i
      rw [hE, comp_apply, hgp i, hx]
    width_pos := hw
    foot_lt := fun q => by
      have hne : a q false ≠ a q true := fun e => by
        simpa using congrArg Prod.snd (hainj (a₁ := (q, false)) (a₂ := (q, true)) e)
      cases hq : fl q <;> simp only [hfl, decide_eq_false_iff_not, decide_eq_true_eq] at hq
      · simp [hfoot, hfl, hq, lt_of_le_of_ne (not_lt.1 hq) hne]
      · simp [hfoot, hfl, hq]
    foot_separated := hfsep
    band_smooth := fun q => hι.contMDiff.comp_contMDiffOn (hbd' q).1
    band_injOn := fun q => hιi.comp_injOn (hbd' q).2.1
    band_differential := fun q v hv => by
      unfold differential
      rw [mfderiv_comp v (hι.mdifferentiable (by simp) _)
        (((hbd' q).1.contMDiffAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hv)).mdifferentiableAt
          (by simp))]
      exact (hι.mfderivToContinuousLinearEquiv (by simp) (bd q v)).injective.comp
        ((hbd' q).2.2.1 v hv)
    band_interior := fun q v _ => hιint ⟨_, rfl⟩
    band_start := fun q v hv h => congrArg ι ((hbd' q).2.2.2.1 v hv h)
    band_end := fun q v hv h => congrArg ι ((hbd' q).2.2.2.2.1 v hv h)
    band_disc := fun q v hv h u hu e =>
      (hbd' q).2.2.2.2.2.1 v hv h ⟨u, hu, (hιi e).symm⟩ }, ?_, fun q q' hne => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rcases C.covers hy with h | h
    · obtain ⟨u, hu, e⟩ :=
        (hlow {v | v.im < 1} fun v (hv : v.im < 1 / 2) => show v.im < 1 by linarith).symm ▸
          hAlow.1.symm ▸ hball h
      exact .inl ⟨u, hu, congrArg ι e⟩
    · obtain ⟨q, t, ht, rfl⟩ := mem_iUnion.1 h
      obtain ⟨v, hv, e⟩ := (hbd' q).2.2.2.2.2.2.2 ⟨t, ht, hcp q t⟩
      exact .inr (mem_iUnion.2 ⟨q, v, hv, congrArg ι e⟩)
  · simp only [image_comp]
    exact (hVd hne).mono (hbd' q).2.2.2.2.2.2.1 (hbd' q').2.2.2.2.2.2.1 |>.image
      hιi.injOn (subset_univ _) (subset_univ _)

end Canon
