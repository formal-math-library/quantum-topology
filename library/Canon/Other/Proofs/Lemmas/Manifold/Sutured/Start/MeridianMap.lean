import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.AdaptedTube
import Canon.Other.Proofs.Lemmas.Manifold.CompactCutoff
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Canon.Other.Proofs.Lemmas.TQFT.Surface.MorseExistence

/-!
# The meridian map of a Seifert surface

Off the knot the three-sphere has a smooth map to the punctured plane which is the disc coordinate
near the core of an adapted tube and takes positive real values exactly on the surface,
transversally. Its argument is the circle map dual to the surface.

## Main results

* `Canon.SeifertSurface.exists_meridianMap`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.SeifertSurface

open SphereThree

private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

private abbrev cylinder : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) :=
  (𝓡 1).prod 𝓘(ℝ, ℂ)

variable {K : Knot} (F : SeifertSurface K.1) {τ : Circle × ℂ → Space} {G : Space → ℝ}
  {μ : ℂ → ℝ}

/-- The meridian map in space: it is `-1` off a compact set. -/
private theorem exists_meridianMap_space (hτ : IsOpenEmbedding τ)
    (hl : IsLocalDiffeomorph cylinder (𝓡 3) ∞ τ) (hK : range (fun z => τ (z, 0)) = K.1.image)
    (hcar : ∀ z w, τ (z, w) ∈ F.carrier ↔ w.im = 0 ∧ 0 ≤ w.re) (hG : ContDiff ℝ ∞ G)
    (hGd : ∀ x ∈ F.carrier, fderiv ℝ G x ≠ 0)
    (hGc : ∀ x ∈ F.carrier \ K.1.image, ∀ᶠ y in 𝓝 x, y ∈ F.carrier ↔ G y = 0)
    (hμ : ContDiff ℝ ∞ μ) (hμ0 : ∀ w, 0 < μ w) (hGτ : ∀ z w, G (τ (z, w)) = μ w * w.im) :
    ∃ (Φ : Space → ℂ) (C : Set Space), ContDiff ℝ ∞ Φ ∧ IsCompact C ∧ (∀ x ∉ C, Φ x = -1) ∧
      (∀ z w, ‖w‖ ≤ 2 → Φ (τ (z, w)) = w) ∧ (∀ x ∈ F.carrier, (Φ x).im = 0) ∧
      (∀ x ∉ K.1.image, (Φ x).im = 0 →
        (x ∈ F.carrier → 0 < (Φ x).re) ∧ (x ∉ F.carrier → (Φ x).re < 0)) ∧
      ∀ x ∈ F.carrier \ K.1.image, fderiv ℝ (fun y => (Φ y).im) x ≠ 0 := by
  -- the cut-off of the tube
  let ρ : ℂ → ℝ := fun w => Real.smoothTransition (7 - ‖w‖ ^ 2)
  have hρs : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hρ0 : ∀ w : ℂ, 3 ≤ ‖w‖ → ρ w = 0 := fun w hw =>
    Real.smoothTransition.zero_of_nonpos (by nlinarith)
  have hρ1 : ∀ w : ℂ, ‖w‖ ≤ 2 → ρ w = 1 := fun w hw =>
    Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w])
  set D : Set (Circle × ℂ) := univ ×ˢ closedBall 0 3
  have hD : IsCompact D := isCompact_univ.prod (isCompact_closedBall _ _)
  have hsupp : ∀ p ∉ D, ρ p.2 = 0 := fun p hp => hρ0 _ (le_of_lt (by simpa [D] using hp))
  let a : Space → ℝ := extend τ (fun p => ρ p.2) (fun _ => (0 : ℝ))
  let P : Space → ℂ := extend τ (fun p => ρ p.2 • p.2) (fun _ => (0 : ℂ))
  have ha : ContDiff ℝ ∞ a := (contMDiff_extend_zero hτ hl
    (hρs.contMDiff.comp contMDiff_snd) hD hsupp).contDiff
  have hP : ContDiff ℝ ∞ P := (contMDiff_extend_zero hτ hl
    ((hρs.smul contDiff_id).contMDiff.comp contMDiff_snd) hD
    fun p hp => by simp [hsupp p hp]).contDiff
  have haτ : ∀ p, a (τ p) = ρ p.2 := fun p => hτ.injective.extend_apply _ _ p
  have hPτ : ∀ p, P (τ p) = ρ p.2 • p.2 := fun p => hτ.injective.extend_apply _ _ p
  have hout : ∀ x ∉ τ '' D, a x = 0 ∧ P x = 0 := fun x hx => by
    by_cases h : x ∈ range τ
    · obtain ⟨p, rfl⟩ := h
      simp [haτ, hPτ, hsupp p fun hp => hx ⟨p, hp, rfl⟩]
    · exact ⟨extend_apply' _ _ _ h, extend_apply' _ _ _ h⟩
  -- the cut-off of the surface off the tube
  set A : Set Space := F.carrier \ τ '' (univ ×ˢ ball 0 2)
  have hAK : ∀ x ∈ A, x ∈ F.carrier \ K.1.image := fun x hx => ⟨hx.1, fun h => hx.2 <| by
    rw [← hK] at h
    obtain ⟨z, rfl⟩ := h
    exact ⟨(z, 0), ⟨trivial, mem_ball_self two_pos⟩, rfl⟩⟩
  set O : Set Space := interior {y | (y ∈ F.carrier ↔ G y = 0) ∧ fderiv ℝ G y ≠ 0} \
    τ '' (univ ×ˢ (closedBall 0 3 ∩ {w | w.re ≤ 0}))
  have hO : IsOpen O := isOpen_interior.sdiff <| ((isCompact_univ.prod
    ((isCompact_closedBall (0 : ℂ) 3).inter_right
      (isClosed_le Complex.continuous_re continuous_const))).image hτ.continuous).isClosed
  have hAO : A ⊆ O := fun x hx => by
    refine ⟨mem_interior_iff_mem_nhds.2 ((hGc x (hAK x hx)).and
      ((hG.continuous_fderiv (by simp)).continuousAt.eventually_ne (hGd x hx.1))), ?_⟩
    rintro ⟨⟨z, w⟩, ⟨-, -, hw⟩, rfl⟩
    obtain ⟨him, hre⟩ := (hcar z w).1 hx.1
    obtain rfl : w = 0 := Complex.ext (le_antisymm hw hre) him
    exact hx.2 ⟨(z, 0), ⟨trivial, mem_ball_self two_pos⟩, rfl⟩
  have hA : IsCompact A :=
    F.isCompact.diff (hτ.isOpenMap _ (isOpen_univ.prod isOpen_ball))
  obtain ⟨b', N', hb', hN', hAN', hbN', hb'O, hb'I⟩ :
      ∃ (b' : Space → ℝ) (N' : Set Space), ContDiff ℝ ∞ b' ∧ IsOpen N' ∧ A ⊆ N' ∧
        (∀ x ∈ N', b' x = 1) ∧ (tsupport b' ⊆ O ∧ HasCompactSupport b') ∧
          ∀ x, b' x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨R, hR⟩ := hA.isBounded.subset_ball 0
    obtain ⟨c, M, hc, hM, hAM, hcM, hcO, hcI⟩ :=
      exists_cutoff_of_isCompact (E := Space) hA (hO.inter isOpen_ball) (subset_inter hAO hR)
    exact ⟨c, M, hc.contDiff, hM, hAM, hcM, ⟨hcO.trans inter_subset_left,
      (isCompact_closedBall (0 : Space) R).of_isClosed_subset (isClosed_tsupport _)
        (hcO.trans (inter_subset_right.trans ball_subset_closedBall))⟩, hcI⟩
  let Φ : Space → ℂ := fun x =>
    P x + (1 - a x) • (b' x • (1 + (G x : ℂ) * Complex.I) + (1 - b' x) • (-1 : ℂ))
  have him : ∀ x, (Φ x).im = (P x).im + (1 - a x) * (b' x * G x) := fun x => by simp [Φ]
  have hre : ∀ x, (Φ x).re = (P x).re + (1 - a x) * (2 * b' x - 1) := fun x => by
    simp [Φ]; ring
  have himτ : ∀ z w, (Φ (τ (z, w))).im =
      (ρ w + (1 - ρ w) * (b' (τ (z, w)) * μ w)) * w.im := fun z w => by
    rw [him, hPτ, haτ, hGτ, Complex.smul_im, smul_eq_mul]
    ring
  have hρI : ∀ w, ρ w ∈ Icc (0 : ℝ) 1 := fun w =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hΦs : ContDiff ℝ ∞ Φ := hP.add ((contDiff_const.sub ha).smul
    ((hb'.smul (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp hG).mul contDiff_const))).add
      ((contDiff_const.sub hb').smul contDiff_const)))
  refine ⟨Φ, τ '' D ∪ tsupport b', hΦs, (hD.image hτ.continuous).union hb'O.2, fun x hx => ?_,
    fun z w hw => ?_, fun x hx => ?_, fun x hxK hx0 => ?_, fun x hx => ?_⟩
  · simp only [mem_union, not_or] at hx
    simp [Φ, hout x hx.1, image_eq_zero_of_notMem_tsupport hx.2]
  · simp [Φ, hPτ, haτ, hρ1 w hw]
  · by_cases h : x ∈ range τ
    · obtain ⟨⟨z, w⟩, rfl⟩ := h
      rw [himτ, ((hcar z w).1 hx).1, mul_zero]
    · obtain ⟨h1, h2⟩ := hout x fun h' => h (image_subset_range _ _ h')
      rw [him, h1, h2]
      by_cases hb0 : b' x = 0
      · simp [hb0]
      · simp [((interior_subset (hb'O.1 (subset_tsupport _ hb0)).1).1).1 hx]
  · -- off the link the map is real only where it is a multiple of one or of minus one
    have hone : x ∈ F.carrier → x ∉ τ '' (univ ×ˢ ball 0 2) → b' x = 1 := fun h h' =>
      hbN' x (hAN' ⟨h, h'⟩)
    have hbO : b' x ≠ 0 → x ∈ O := fun h => hb'O.1 (subset_tsupport _ h)
    by_cases h : x ∈ τ '' D
    · obtain ⟨⟨z, w⟩, ⟨-, hw3⟩, rfl⟩ := h
      have hw0 : w ≠ 0 := fun e => hxK (hK ▸ ⟨z, by rw [e]⟩)
      obtain ⟨hρ₀, hρ₁⟩ := hρI w
      have hb'' := (hb'I (τ (z, w))).1
      have hk : 0 ≤ (1 - ρ w) * (b' (τ (z, w)) * μ w) :=
        mul_nonneg (by linarith) (mul_nonneg hb'' (hμ0 w).le)
      rw [himτ, mul_eq_zero] at hx0
      rw [hre, hPτ, haτ, Complex.smul_re, smul_eq_mul]
      rcases hx0 with hk0 | him0
      · have hρz : ρ w = 0 := by linarith
        have hbz : b' (τ (z, w)) = 0 := by simpa [hρz, (hμ0 w).ne'] using hk0
        refine ⟨fun hc => ?_, fun _ => by simp [hρz, hbz]⟩
        have hw2 : ¬‖w‖ < 2 := fun h => by simp [hρ1 w h.le] at hρz
        have := hone hc fun ⟨q, ⟨_, hq⟩, e⟩ => hw2 <| by
          rw [hτ.injective e] at hq
          simpa using hq
        linarith
      constructor <;> intro hc
      · have hre0 : 0 < w.re := ((hcar z w).1 hc).2.lt_of_ne' fun e => hw0 (Complex.ext e him0)
        rcases lt_or_ge ‖w‖ 2 with h2 | h2
        · simp [hρ1 w h2.le, hre0]
        · rw [hone hc fun ⟨q, ⟨_, hq⟩, e⟩ => by
            rw [hτ.injective e] at hq
            simp at hq
            linarith]
          rcases hρ₀.eq_or_lt with e | e
          · simp [← e]
          · nlinarith [mul_pos e hre0]
      · have hre0 : w.re < 0 := not_le.1 fun h => hc ((hcar z w).2 ⟨him0, h⟩)
        have hbz : b' (τ (z, w)) = 0 := by_contra fun h =>
          (hbO h).2 ⟨(z, w), ⟨trivial, hw3, hre0.le⟩, rfl⟩
        rw [hbz]
        rcases hρ₀.eq_or_lt with e | e
        · simp [← e]
        · nlinarith [mul_neg_of_pos_of_neg e hre0]
    · obtain ⟨h1, h2⟩ := hout x h
      have hx2 : x ∉ τ '' (univ ×ˢ ball 0 2) := fun h' => h <| image_mono
        (prod_mono_right
          (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))))
        h'
      rw [him, h1, h2] at hx0
      rw [hre, h1, h2]
      refine ⟨fun hc => by simp [hone hc hx2], fun hc => ?_⟩
      have hbz : b' x = 0 := by_contra fun hne => by
        have hG0 : G x = 0 := by simpa [hne] using hx0
        exact hc (((interior_subset (hbO hne).1).1).2 hG0)
      simp [hbz]
  · by_cases h : x ∈ range τ
    · -- along the imaginary direction of the disc
      obtain ⟨⟨z, w⟩, rfl⟩ := h
      have hw := ((hcar z w).1 hx.1).1
      let c : ℝ → Space := fun t => τ (z, w + (t : ℂ) * Complex.I)
      have hc : ContDiff ℝ ∞ c := (hl.contMDiff.comp (contMDiff_const.prodMk
        (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff)).contDiff
      intro h0
      have hd : HasDerivAt (fun t => (Φ (c t)).im) 0 0 := by
        have hΦi : HasFDerivAt (fun y => (Φ y).im) (0 : Space →L[ℝ] ℝ) (c 0) := by
          have e : c 0 = τ (z, w) := by simp [c]
          rw [e, ← h0]
          exact ((Complex.imCLM.contDiff.comp hΦs).differentiable (by simp) _).hasFDerivAt
        have := hΦi.comp_hasDerivAt (0 : ℝ) ((hc.differentiable (by simp) 0).hasDerivAt)
        exact this
      let k : ℝ → ℝ := fun t => ρ (w + (t : ℂ) * Complex.I) +
        (1 - ρ (w + (t : ℂ) * Complex.I)) * (b' (c t) * μ (w + (t : ℂ) * Complex.I))
      have hks : ContDiff ℝ ∞ k := by
        have h1 : ContDiff ℝ ∞ fun t : ℝ => w + (t : ℂ) * Complex.I :=
          contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
        exact (hρs.comp h1).add ((contDiff_const.sub (hρs.comp h1)).mul
          ((hb'.comp hc).mul (hμ.comp h1)))
      have hk : HasDerivAt (fun t => k t * t) (k 0) 0 := by
        simpa using ((hks.differentiable (by simp) 0).hasDerivAt).fun_mul (hasDerivAt_id (0 : ℝ))
      have hkt : (fun t => (Φ (c t)).im) = fun t => k t * t := funext fun t => by
        show (Φ (τ _)).im = _
        rw [himτ]
        simp [k, c, hw]
      rw [hkt] at hd
      have hk0 : k 0 = 0 := hk.unique hd
      have hρ2 := hρI w
      rcases lt_or_ge ‖w‖ 2 with h2 | h2
      · simp [k, c, hρ1 w h2.le] at hk0
      · have hb1 : b' (τ (z, w)) = 1 := hbN' _ (hAN' ⟨hx.1, fun ⟨q, ⟨_, hq⟩, e⟩ => by
          rw [hτ.injective e] at hq
          simp at hq
          linarith⟩)
        simp [k, c, hb1] at hk0
        rcases hρ2.1.eq_or_lt with e | e
        · simp [← e, (hμ0 w).ne'] at hk0
        · nlinarith [mul_nonneg (sub_nonneg.2 hρ2.2) (hμ0 w).le]
    · have hx2 : x ∈ A := ⟨hx.1, fun h' => h (image_subset_range _ _ h')⟩
      have hev : (fun y => (Φ y).im) =ᶠ[𝓝 x] G := by
        filter_upwards [hN'.mem_nhds (hAN' hx2),
          (hD.image hτ.continuous).isClosed.isOpen_compl.mem_nhds
            fun h' => h (image_subset_range _ _ h')] with y hy hy'
        simp [him, hout y hy', hbN' y hy]
      rw [hev.fderiv_eq]
      exact hGd x hx.1

/-- Off the knot the sphere has a smooth map to the punctured plane which is the disc coordinate
near the core of an adapted tube and is a positive real exactly on the surface, transversally. -/
theorem exists_meridianMap (hτ : IsOpenEmbedding τ)
    (hl : IsLocalDiffeomorph cylinder (𝓡 3) ∞ τ) (hK : range (fun z => τ (z, 0)) = K.1.image)
    (hcar : ∀ z w, τ (z, w) ∈ F.carrier ↔ w.im = 0 ∧ 0 ≤ w.re) (hG : ContDiff ℝ ∞ G)
    (hGd : ∀ x ∈ F.carrier, fderiv ℝ G x ≠ 0)
    (hGc : ∀ x ∈ F.carrier \ K.1.image, ∀ᶠ y in 𝓝 x, y ∈ F.carrier ↔ G y = 0)
    (hμ : ContDiff ℝ ∞ μ) (hμ0 : ∀ w, 0 < μ w) (hGτ : ∀ z w, G (τ (z, w)) = μ w * w.im) :
    ∃ Φ : SphereThree → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ ∧
      (∀ z w, ‖w‖ ≤ 2 → Φ (toSphereThree (τ (z, w))) = w) ∧
      (∀ q ∉ K.1.sphereImage, Φ q ≠ 0) ∧
      (∀ q ∉ K.1.sphereImage,
        ((Φ q).im = 0 ∧ 0 < (Φ q).re ↔ q ∈ toSphereThree '' F.carrier)) ∧
      ∀ q ∈ toSphereThree '' (F.carrier \ K.1.image),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (Φ y).im) q ≠ 0 := by
  obtain ⟨φ, C, hφ, hC, hφC, hφτ, hφ0, hφK, hφd⟩ :=
    F.exists_meridianMap_space hτ hl hK hcar hG hGd hGc hμ hμ0 hGτ
  classical
  let Φ : SphereThree → ℂ := fun q => if q = northPole then -1 else φ (ofSphereThree q)
  have hΦι : ∀ x, Φ (toSphereThree x) = φ x := fun x => by
    simp [Φ, toSphereThree_ne_northPole, ofSphereThree_toSphereThree]
  have hΦs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ := fun q => by
    by_cases hq : q = northPole
    · refine (contMDiffAt_const (c := (-1 : ℂ))).congr_of_eventuallyEq ?_
      subst hq
      filter_upwards [(hC.image continuous_toSphereThree).isClosed.isOpen_compl.mem_nhds
        fun ⟨x, _, hx⟩ => toSphereThree_ne_northPole x hx] with y hy
      by_cases hy' : y = northPole
      · simp [Φ, hy']
      · simp only [Φ, if_neg hy']
        exact hφC _ fun h => hy ⟨_, h, toSphereThree_ofSphereThree hy'⟩
    · refine (hφ.contMDiff.contMDiffAt.comp q (contMDiffOn_ofSphereThree.contMDiffAt
        (isOpen_compl_singleton.mem_nhds hq))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hq] with y hy
      simp [Φ, show y ≠ northPole from hy]
  have hcases : ∀ q ∉ K.1.sphereImage, ((Φ q).im = 0 →
      (q ∈ toSphereThree '' F.carrier ∧ 0 < (Φ q).re) ∨
        (q ∉ toSphereThree '' F.carrier ∧ (Φ q).re < 0)) ∧
      (q ∈ toSphereThree '' F.carrier → (Φ q).im = 0) := by
    intro q hq
    by_cases hp : q = northPole
    · subst hp
      have hn : northPole ∉ toSphereThree '' F.carrier := fun ⟨x, _, hx⟩ =>
        toSphereThree_ne_northPole x hx
      exact ⟨fun _ => .inr ⟨hn, by simp [Φ]⟩, fun h => absurd h hn⟩
    obtain ⟨x, rfl⟩ : q ∈ range toSphereThree := range_toSphereThree ▸ hp
    rw [hΦι, toSphereThree_injective.mem_set_image]
    refine ⟨fun h0 => ?_, hφ0 x⟩
    obtain ⟨h1, h2⟩ := hφK x (fun h => hq ⟨x, h, rfl⟩) h0
    exact (em (x ∈ F.carrier)).imp (fun h => ⟨h, h1 h⟩) fun h => ⟨h, h2 h⟩
  refine ⟨Φ, hΦs, fun z w hw => by rw [hΦι, hφτ z w hw], fun q hq h0 => ?_,
    fun q hq => ⟨fun h => ?_, fun h => ⟨(hcases q hq).2 h, ?_⟩⟩, ?_⟩
  · rcases (hcases q hq).1 (by rw [h0]; rfl) with h | h <;> simp [h0] at h
  · exact ((hcases q hq).1 h.1).elim And.left fun h' => absurd h'.2 h.2.not_gt
  · exact ((hcases q hq).1 ((hcases q hq).2 h)).elim And.right fun h' => absurd h h'.1
  · rintro _ ⟨x, hx, rfl⟩ h0
    refine hφd x hx ?_
    have hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (Φ y).im) (toSphereThree x) :=
      ((Complex.imCLM.contDiff (n := ∞)).contMDiff.comp hΦs).mdifferentiableAt (by simp)
    have h := mfderiv_comp x hm (contMDiff_toSphereThree.mdifferentiableAt (by simp))
    rw [show (fun y => (Φ y).im) ∘ toSphereThree = fun y => (φ y).im from
      funext fun y => congrArg Complex.im (hΦι y), mfderiv_eq_fderiv, h0,
      ContinuousLinearMap.zero_comp] at h
    exact h

end Canon.SeifertSurface

end
