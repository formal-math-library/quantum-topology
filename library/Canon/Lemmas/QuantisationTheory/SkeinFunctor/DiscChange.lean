/-
Any two pairs of discs of a glueing differ by a motion along the glueing map.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.FamilyChange
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.GlueingMotion

/-!
# Changes of the discs of a glueing

The discs are shrunk by radial motions of the plane, and germs of two pairs at the centres differ
by germs whose differentials correspond by conjugation up to a positive factor.  Interpolating
these germs keeps that property, so isotopy extension for germs gives a motion along the glueing
map which carries one pair, on the closed discs of radius `2`, to the other.

## Main results

* `FarTopology.ConformalBlocks.Skein.exists_motion_scale`: shrinking.
* `FarTopology.ConformalBlocks.Skein.exists_motion_germ`: matching near the centres.
* `FarTopology.ConformalBlocks.Skein.exists_glueingMotion`: the motion between two pairs.
* `FarTopology.ConformalBlocks.Skein.IsGlueingMotion.isGlueingDiscs`: motions move discs of a
  glueing to discs of it.
* `FarTopology.ConformalBlocks.Skein.exists_isotopy_isGlueingDiscs`: **the discs of a glueing are
  unique up to isotopy through discs of the glueing.**
-/

open BordismB BordismB.MarkedSurface Filter Function Manifold Metric Set
open scoped ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

/-- The plane of the charts of a surface. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

variable {S : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {P Q P' Q' : ℂ → S.surface.carrier}

/-- A germ at the origin and its linear interpolations with the identity, multiplied by factors:
their differentials at the origin. -/
theorem hasFDerivAt_interpolate {φ : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} (hφ : HasFDerivAt φ L 0)
    (k s : ℝ) :
    HasFDerivAt (fun y => k • (y + s • (φ y - y)))
      (k • (ContinuousLinearMap.id ℝ ℂ + s • (L - ContinuousLinearMap.id ℝ ℂ))) 0 :=
  ((hasFDerivAt_id (0 : ℂ)).add ((hφ.sub (hasFDerivAt_id (0 : ℂ))).const_smul s)).const_smul k

/-- **Shrinking**: a motion which carries the discs of radius `2` of one pair to smaller ones. -/
theorem exists_motion_scale (hD : IsGlueingDiscs c P Q) {r : ℝ} (hr : 0 < r) :
    ∃ H, IsGlueingMotion c H ∧ ∀ z ∈ closedBall (0 : ℂ) 2,
      H 1 (P z) = P (r • z) ∧ H 1 (Q z) = Q (r • z) := by
  set k : ℝ → ℝ := fun s => 1 + s * (r - 1) with hk
  have hkpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < k s := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h
    · simp [k]
    · have := mul_pos h hr
      simp only [k]
      nlinarith [hs.2]
  let f : ℝ → ℂ → ℂ := fun s y => k s • y
  have hd : ∀ s y, HasFDerivAt (f s) (k s • ContinuousLinearMap.id ℝ ℂ) y := fun s y =>
    (hasFDerivAt_id y).const_smul (k s)
  obtain ⟨Θ, τ, hΘ, -, -, -, -, hτ1, hτI, hnear⟩ :=
    Manifold.exists_supportedFamily_extending_keeping (K := closedBall (0 : ℂ) 2) (W := univ)
      (O := univ) (V := ∅) (f := f) (isCompact_closedBall 0 2) isOpen_univ (subset_univ _)
      ((((contDiff_const.add (contDiff_fst.mul contDiff_const)).smul contDiff_snd)).contDiffOn)
      (fun y _ => by simp [f, k]) isOpen_univ isOpen_empty (fun _ y hy => hy.1.elim)
      (fun s hs _ _ _ _ h => smul_right_injective ℂ (hkpos s hs).ne' h)
      (fun s hs y _ => by
        rw [(hd s y).fderiv]
        exact ⟨fun u v h => smul_right_injective ℂ (hkpos s hs).ne' h,
          fun w => ⟨(k s)⁻¹ • w, smul_inv_smul₀ (hkpos s hs).ne' w⟩⟩)
      (fun _ _ y _ => Or.inl (mem_univ _))
  have hz : ∀ z ∈ closedBall (0 : ℂ) 2, ∀ t, Θ t z = k (τ t) • z := fun z hz =>
    hnear.self_of_nhdsSet z hz
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 2 := mem_closedBall_self (by norm_num)
  have hfd : ∀ t, fderiv ℝ (Θ t) 0 = k (τ t) • ContinuousLinearMap.id ℝ ℂ := fun t => by
    have e : Θ t =ᶠ[𝓝 (0 : ℂ)] f (τ t) :=
      (hnear.filter_mono (nhds_le_nhdsSet h0)).mono fun y hy => hy t
    rw [e.fderiv_eq, (hd _ _).fderiv]
  obtain ⟨H, hH, happ⟩ := exists_glueingMotion_of_plane hD hΘ hΘ
    (fun t => by rw [hz 0 h0 t, smul_zero]) (fun t => by rw [hz 0 h0 t, smul_zero])
    (fun t => ⟨k (τ t), hkpos _ (hτI t), by rw [hfd]; simp⟩)
    (fun t => ⟨1, one_pos, fun z => by
      rw [hfd]
      simp [Complex.real_smul]⟩)
  refine ⟨H, hH, fun z hz2 => ?_⟩
  rw [(happ 1 z).1, (happ 1 z).2, hz z hz2, hτ1]
  simp [k]

/-- Two families of positive factors between corresponding interpolations. -/
theorem bijective_interpolate {L : ℂ →L[ℝ] ℂ} {a : ℝ} (ha : 0 < a) (hL : L 1 = a • (1 : ℂ))
    (hdet : 0 < L.det) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Bijective
      ((ContinuousLinearMap.id ℝ ℂ + s • (L - ContinuousLinearMap.id ℝ ℂ) : ℂ →L[ℝ] ℂ)) := by
  have hd : 0 < (L Complex.I).im := by
    have e : L.det = a * (L Complex.I).im := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, hL]
    rw [e] at hdet
    exact pos_of_mul_pos_right hdet ha.le
  set b := (L Complex.I).re with hb
  set d := (L Complex.I).im with hd'
  set T : ℂ →L[ℝ] ℂ :=
    ContinuousLinearMap.id ℝ ℂ + s • (L - ContinuousLinearMap.id ℝ ℂ) with hT
  have he : ∀ z : ℂ, (T z).re = (1 - s + s * a) * z.re + s * b * z.im ∧
      (T z).im = (1 - s + s * d) * z.im := fun z => by
    have hLz : L z = z.re • L 1 + z.im • L Complex.I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      simp [Complex.real_smul, Complex.re_add_im]
    constructor <;> simp [hT, hLz, hL, b, d] <;> ring
  have pos : ∀ x : ℝ, 0 < x → 0 < 1 - s + s * x := fun x hx => by
    rcases hs.1.eq_or_lt with rfl | h
    · simp
    · nlinarith [mul_pos h hx, hs.2]
  have hinj : Injective T := fun z w h => by
    have hi : z.im = w.im := mul_left_cancel₀ (pos d hd).ne'
      (((he z).2.symm.trans (congrArg Complex.im h)).trans (he w).2)
    refine Complex.ext (mul_left_cancel₀ (pos a ha).ne' ?_) hi
    have hr := ((he z).1.symm.trans (congrArg Complex.re h)).trans (he w).1
    rw [hi] at hr
    linarith
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := T.toLinearMap)).1 hinj⟩

/-- **Germs**: a motion which carries one pair of discs to another near the centres. -/
theorem exists_motion_germ (hD : IsGlueingDiscs c P Q) (hD' : IsGlueingDiscs c P' Q') :
    ∃ H, IsGlueingMotion c H ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), H 1 (P z) = P' z ∧ H 1 (Q z) = Q' z := by
  have hD₀ := hD
  obtain ⟨hP, hQ, -, hc⟩ := hD
  obtain ⟨hP', hQ', -, hc'⟩ := hD'
  -- the changes of coordinates at the two centres
  have key : ∀ (x : S.points) (R R' : ℂ → S.surface.carrier), IsMarkedDisc S x R →
      IsMarkedDisc S x R' → ∃ (φ : ℂ → ℂ) (W : Set ℂ), IsOpen W ∧ (0 : ℂ) ∈ W ∧
        ContDiffOn ℝ ∞ φ W ∧ φ 0 = 0 ∧ (∀ᶠ z in 𝓝 0, R (φ z) = R' z) ∧
        (∀ z, discPush R' z = discPush R (fderiv ℝ φ 0 z)) ∧ 0 < (fderiv ℝ φ 0).det := by
    intro x R R' hR hR'
    have h0 : (0 : ℂ) ∈ R' ⁻¹' range R := ⟨0, hR.1.trans hR'.1.symm⟩
    have ho : IsOpen (R' ⁻¹' range R) := hR.isOpenEmbedding.isOpen_range.preimage hR'.continuous
    let φ : ℂ → ℂ := fun z => invFunOn R univ (R' z)
    have hφs : ∀ z ∈ R' ⁻¹' range R, ContDiffAt ℝ ∞ φ z := fun z ⟨w, hw⟩ => by
      have h := Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hR.2.2.1.injOn (mem_univ w)
        (hR.2.1 w)
      rw [hw] at h
      exact (h.contMDiffAt.comp z (hR'.2.1 z).contMDiffAt).contDiffAt
    have hid : ∀ z ∈ R' ⁻¹' range R, R (φ z) = R' z := fun z ⟨w, hw⟩ =>
      invFunOn_eq ⟨w, mem_univ w, hw⟩
    have hφ0 : φ 0 = 0 := hR.2.2.1 ((hid 0 h0).trans (hR'.1.trans hR.1.symm))
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), R (φ z) = R' z := (ho.mem_nhds h0 |> mem_of_superset) hid
    have hd := (hφs 0 h0).differentiableAt (by simp)
    refine ⟨φ, _, ho, h0, fun z hz => (hφs z hz).contDiffWithinAt, hφ0, hev, fun z => ?_, ?_⟩
    · have e : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) R' (0 : ℂ) = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (R ∘ φ) (0 : ℂ) :=
        (EventuallyEq.mfderiv_eq (hev.mono fun w hw => hw)).symm
      have e2 := mfderiv_comp_apply (0 : ℂ) ((hR.2.1 (φ 0)).mdifferentiableAt (by simp))
        hd.mdifferentiableAt z
      rw [hφ0, mfderiv_eq_fderiv] at e2
      exact (congrArg (fun T => T z) e).trans e2
    · refine det_fderiv_pos_of_preservesAt (Orientation.PreservesAt.of_comp_left
        (g := R) (o'' := S.surface.orientation) ?_ ?_ ((hR.2.1 _).mdifferentiableAt (by simp))
          hd.mdifferentiableAt)
      · rw [hφ0]
        exact hR.2.2.2.1
      · exact hR'.2.2.2.1.congr_of_eventuallyEq (hev.mono fun w hw => hw.symm)
  obtain ⟨φ, W, hW, h0W, hφ, hφ0, hφe, hφd, hφdet⟩ := key p P P' hP hP'
  obtain ⟨ψ, W', hW', h0W', hψ, hψ0, hψe, hψd, -⟩ := key q Q Q' hQ hQ'
  set L := fderiv ℝ φ 0 with hL
  set N := fderiv ℝ ψ 0 with hN
  have hbij : ∀ (R : ℂ → S.surface.carrier) (x : S.points), IsMarkedDisc S x R →
      Bijective (discPush R) := fun R x hR => by
    have e := (hR.2.1 0).mfderivToContinuousLinearEquiv_coe (by simp)
    have hb := ((hR.2.1 0).mfderivToContinuousLinearEquiv (by simp)).bijective
    rw [← ContinuousLinearEquiv.coe_coe, e] at hb
    exact hb
  -- the first change keeps the positive axis
  obtain ⟨a, ha, hL1⟩ : ∃ a : ℝ, 0 < a ∧ L 1 = a • (1 : ℂ) := by
    obtain ⟨h₁, e₁⟩ : ∃ h : discPush P 1 ≠ 0,
        rayOfNeZero ℝ (M := E₂) (discPush P 1) h = S.ray p := hP.2.2.2.2.1
    obtain ⟨h₂, e₂⟩ : ∃ h : discPush P' 1 ≠ 0,
        rayOfNeZero ℝ (M := E₂) (discPush P' 1) h = S.ray p := hP'.2.2.2.2.1
    obtain ⟨a, ha, e⟩ := ((ray_eq_iff h₂ h₁).1 (e₂.trans e₁.symm)).exists_pos_right h₂ h₁
    rw [hφd, ← map_smul] at e
    exact ⟨a, ha, (hbij P p hP).1 e⟩
  -- the two differentials correspond by conjugation
  have hray : ∀ z, SameRay ℝ (N (starRingEnd ℂ z)) (starRingEnd ℂ (L z)) := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    have hLz : L z ≠ 0 := fun h =>
      hz ((hbij P' p hP').1 (by rw [hφd z, h, map_zero, map_zero]))
    have h₁ : discPush P' z ≠ 0 := fun h =>
      hz ((hbij P' p hP').1 (h.trans (map_zero _).symm))
    have h₂ : discPush Q' (starRingEnd ℂ z) ≠ 0 := fun h =>
      hz ((map_eq_zero _).1 ((hbij Q' q hQ').1 (h.trans (map_zero _).symm)))
    have h₃ : discPush P (L z) ≠ 0 := fun h => hLz ((hbij P p hP).1 (h.trans (map_zero _).symm))
    have h₄ : discPush Q (starRingEnd ℂ (L z)) ≠ 0 := fun h =>
      hLz ((map_eq_zero _).1 ((hbij Q q hQ).1 (h.trans (map_zero _).symm)))
    have e : rayOfNeZero ℝ (M := E₂) (discPush Q' (starRingEnd ℂ z)) h₂ =
        rayOfNeZero ℝ (M := E₂) (discPush Q (starRingEnd ℂ (L z))) h₄ :=
      ((hc' z h₁ h₂).symm.trans (congrArg c ((ray_eq_iff h₁ h₃).2 (by rw [hφd z])))).trans
        (hc (L z) h₃ h₄)
    have e' := (ray_eq_iff h₂ h₄).1 e
    rw [hψd] at e'
    exact (hbij Q q hQ).1.sameRay_map_iff.1 e'
  -- one factor serves all vectors
  have hLb : Bijective L := by
    simpa using bijective_interpolate ha hL1 hφdet (s := 1) ⟨zero_le_one, le_rfl⟩
  have hne : ∀ z, z ≠ 0 → N (starRingEnd ℂ z) ≠ 0 ∧ starRingEnd ℂ (L z) ≠ 0 := fun z hz => by
    refine ⟨fun h => hz ((map_eq_zero _).1 ((hbij Q' q hQ').1
        (((hψd _).trans ((congrArg (discPush Q) h).trans (map_zero _))).trans (map_zero _).symm))),
      fun h => hz (hLb.1 (((map_eq_zero _).1 h).trans (map_zero _).symm))⟩
  have hfac : ∀ z, z ≠ 0 → ∃ l : ℝ, 0 < l ∧ N (starRingEnd ℂ z) = l • starRingEnd ℂ (L z) :=
    fun z hz => (hray z).exists_pos_right (hne z hz).1 (hne z hz).2
  obtain ⟨l, hl, hl1⟩ := hfac 1 one_ne_zero
  obtain ⟨l', -, hlI⟩ := hfac Complex.I Complex.I_ne_zero
  obtain ⟨l'', -, hl2⟩ := hfac (1 + Complex.I) (by
    intro h; simpa using congrArg Complex.re h)
  have hll : l' = l := by
    rw [map_add, map_add, hl1, hlI, map_add, map_add, smul_add] at hl2
    have hind : ∀ x y : ℝ, x • starRingEnd ℂ (L 1) + y • starRingEnd ℂ (L Complex.I) = 0 →
        x = 0 ∧ y = 0 := by
      intro x y h
      have h' : starRingEnd ℂ (L (x • 1 + y • Complex.I)) = 0 := by
        rw [map_add, map_smul, map_smul, map_add]
        simpa [Complex.real_smul] using h
      have h'' := hLb.1 (((map_eq_zero _).1 h').trans (map_zero L).symm)
      exact ⟨by simpa using congrArg Complex.re h'', by simpa using congrArg Complex.im h''⟩
    obtain ⟨h₁, h₂⟩ := hind (l - l'') (l' - l'') (by
      rw [sub_smul, sub_smul]
      linear_combination (norm := module) hl2)
    linarith
  have hNL : ∀ z, N (starRingEnd ℂ z) = l • starRingEnd ℂ (L z) := by
    have hext : N.toLinearMap.comp Complex.conjAe.toLinearMap =
        l • Complex.conjAe.toLinearMap.comp L.toLinearMap :=
      Complex.basisOneI.ext fun i => by
        rw [hll] at hlI
        fin_cases i
        · simpa using hl1
        · simpa using hlI
    exact fun z => LinearMap.congr_fun hext z
  -- the interpolations
  set k : ℝ → ℝ := fun s => 1 + s * (l - 1) with hk
  have hkpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < k s := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h
    · simp [k]
    · have := mul_pos h hl
      simp only [k]
      nlinarith [hs.2]
  let f : ℝ → ℂ → ℂ := fun s y => (1 : ℝ) • (y + s • (φ y - y))
  let g : ℝ → ℂ → ℂ := fun s y => k s • (y + s • (l⁻¹ • ψ y - y))
  have hdf := hasFDerivAt_interpolate
    ((hφ.contDiffAt (hW.mem_nhds h0W)).differentiableAt (by simp)).hasFDerivAt
  have hdg := hasFDerivAt_interpolate
    (((hψ.contDiffAt (hW'.mem_nhds h0W')).differentiableAt (by simp)).hasFDerivAt.const_smul l⁻¹)
  have hcorr : ∀ s z, (k s • (ContinuousLinearMap.id ℝ ℂ +
      s • (l⁻¹ • N - ContinuousLinearMap.id ℝ ℂ))) (starRingEnd ℂ z) =
        k s • starRingEnd ℂ ((ContinuousLinearMap.id ℝ ℂ +
          s • (L - ContinuousLinearMap.id ℝ ℂ)) z) := fun s z => by
    have h1 : (l⁻¹ • N) (starRingEnd ℂ z) = starRingEnd ℂ (L z) := by
      rw [smul_apply, hNL, inv_smul_smul₀ hl.ne']
    simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply] at h1 ⊢
    rw [h1]
    simp [Complex.real_smul]
  have hcts : ∀ (χ : ℂ → ℂ) (V : Set ℂ), ContDiffOn ℝ ∞ χ V →
      ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => a.2 + a.1 • (χ a.2 - a.2)) (univ ×ˢ V) := fun χ V hχ =>
    contDiff_snd.contDiffOn.add (contDiff_fst.contDiffOn.smul
      ((hχ.comp contDiff_snd.contDiffOn fun a ha => ha.2).sub contDiff_snd.contDiffOn))
  obtain ⟨Θ, τ, hΘ, -, -, hτc, hτ0, hτ1, hτI, hnear⟩ :=
    Manifold.exists_supportedFamily_extending_keeping (K := {0}) (W := W) (O := univ) (V := ∅)
      (f := f) isCompact_singleton hW (by simpa using h0W)
      ((hcts φ W hφ).const_smul (1 : ℝ))
      (fun y _ => by simp [f]) isOpen_univ isOpen_empty (fun _ y hy => hy.1.elim)
      (fun _ _ => Set.injOn_singleton _ _)
      (fun s hs y hy => by
        rw [mem_singleton_iff.1 hy, (hdf 1 s).fderiv, one_smul]
        exact bijective_interpolate ha hL1 hφdet hs)
      (fun _ _ y _ => Or.inl (mem_univ _))
  rw [nhdsSet_singleton] at hnear
  obtain ⟨Ξ, σ, hΞ, -, -, hσc, hσ0, hσ1, hσI, hnear'⟩ :=
    Manifold.exists_supportedFamily_extending_keeping (K := {0}) (W := W') (O := univ) (V := ∅)
      (f := fun s => g (τ s)) isCompact_singleton hW' (by simpa using h0W')
      ((((contDiff_const.add ((hτc.comp contDiff_fst).mul contDiff_const)).contDiffOn).smul
        ((hcts (fun y => l⁻¹ • ψ y) W' (hψ.const_smul l⁻¹)).comp
          ((hτc.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun a ha => ⟨trivial, ha.2⟩)))
      (fun y _ => by simp [g, k, hτ0]) isOpen_univ isOpen_empty (fun _ y hy => hy.1.elim)
      (fun _ _ => Set.injOn_singleton _ _)
      (fun s hs y hy => by
        rw [mem_singleton_iff.1 hy,
          show fderiv ℝ (g (τ s)) 0 = _ from (hdg (k (τ s)) (τ s)).fderiv]
        have hb := bijective_interpolate ha hL1 hφdet (hτI s)
        have hk0 := (hkpos _ (hτI s)).ne'
        refine ⟨fun u v h => ?_, fun w => ?_⟩
        · obtain ⟨u, rfl⟩ := (starRingEnd ℂ).surjective u
          obtain ⟨v, rfl⟩ := (starRingEnd ℂ).surjective v
          rw [hcorr, hcorr] at h
          exact congrArg _ (hb.1 ((starRingEnd ℂ).injective (smul_right_injective ℂ hk0 h)))
        · obtain ⟨z, hz⟩ := hb.2 (starRingEnd ℂ ((k (τ s))⁻¹ • w))
          exact ⟨starRingEnd ℂ z, by
            rw [hcorr, hz, Complex.conj_conj, smul_inv_smul₀ hk0]⟩)
      (fun _ _ y _ => Or.inl (mem_univ _))
  rw [nhdsSet_singleton] at hnear'
  have e₁ : ∀ t, fderiv ℝ (Θ (σ t)) 0 =
      ContinuousLinearMap.id ℝ ℂ + τ (σ t) • (L - ContinuousLinearMap.id ℝ ℂ) := fun t => by
    have e : Θ (σ t) =ᶠ[𝓝 (0 : ℂ)] f (τ (σ t)) := hnear.mono fun y hy => hy (σ t)
    rw [e.fderiv_eq, (hdf 1 _).fderiv, one_smul]
  have e₂ : ∀ t, fderiv ℝ (Ξ t) 0 = k (τ (σ t)) • (ContinuousLinearMap.id ℝ ℂ +
      τ (σ t) • (l⁻¹ • N - ContinuousLinearMap.id ℝ ℂ)) := fun t => by
    have e : Ξ t =ᶠ[𝓝 (0 : ℂ)] g (τ (σ t)) := hnear'.mono fun y hy => hy t
    rw [e.fderiv_eq]
    exact (hdg _ _).fderiv
  obtain ⟨H, hH, happ⟩ := exists_glueingMotion_of_plane hD₀ (hΘ.reparam hσc hσ0) hΞ
    (fun t => by simpa [f, hφ0] using hnear.self_of_nhds (σ t))
    (fun t => by simpa [g, hψ0] using hnear'.self_of_nhds t)
    (fun t => ⟨1 + τ (σ t) * (a - 1), by
        rcases (hτI (σ t)).1.eq_or_lt with h | h
        · simp [← h]
        · nlinarith [(hτI (σ t)).2, mul_pos h ha], by
      rw [show (fun x => Θ (σ t) x) = Θ (σ t) from rfl, e₁]
      simp [hL1, Complex.real_smul]⟩)
    (fun t => ⟨k (τ (σ t)), hkpos _ (hτI _), fun z => by
      rw [show (fun x => Θ (σ t) x) = Θ (σ t) from rfl, e₁, e₂, hcorr]⟩)
  refine ⟨H, hH, ?_⟩
  filter_upwards [hnear, hnear', hφe, hψe] with z h₁ h₂ h₃ h₄
  rw [(happ 1 z).1, (happ 1 z).2, h₁, h₂, hσ1, hτ1, ← h₃, ← h₄]
  simp only [f, g, k, one_smul, one_mul, add_sub_cancel, smul_inv_smul₀ hl.ne', true_and]

/-- **Two pairs of discs of a glueing differ by a motion along the glueing map** on the closed
discs of radius `2`. -/
theorem exists_glueingMotion (hD : IsGlueingDiscs c P Q) (hD' : IsGlueingDiscs c P' Q') :
    ∃ H, IsGlueingMotion c H ∧ ∀ z ∈ closedBall (0 : ℂ) 2,
      H 1 (P z) = P' z ∧ H 1 (Q z) = Q' z := by
  obtain ⟨B, hB, hBe⟩ := exists_motion_germ hD hD'
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hBe
  set r := ρ / 3 with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨A, hA, hAe⟩ := exists_motion_scale hD hr0
  obtain ⟨A', hA', hAe'⟩ := exists_motion_scale hD' hr0
  obtain ⟨A'', hA'', hinv⟩ := hA'.exists_symm
  refine ⟨_, hA''.comp (hB.comp hA), fun z hz => ?_⟩
  have hzr : r • z ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
    have := mem_closedBall_zero_iff.1 hz
    nlinarith
  obtain ⟨e₁, e₂⟩ := hball _ hzr
  constructor
  · rw [(hAe z hz).1, e₁, ← (hAe' z hz).1, (hinv 1 _).1]
  · rw [(hAe z hz).2, e₂, ← (hAe' z hz).2, (hinv 1 _).1]

/-- The stages of a motion carry discs of the glueing to discs of the glueing. -/
theorem IsGlueingMotion.isGlueingDiscs {H : ℝ → S.surface.carrier → S.surface.carrier}
    (hH : IsGlueingMotion c H) (hD : IsGlueingDiscs c P Q) (t : ℝ) :
    IsGlueingDiscs c (H t ∘ P) (H t ∘ Q) := by
  obtain ⟨hP, hQ, hd, hc⟩ := hD
  obtain ⟨H', hH', hinv⟩ := hH.exists_inverse
  let ψ : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier := fun s =>
    { toFun := H s
      invFun := H' s
      left_inv := fun x => (hinv s x).1
      right_inv := fun x => (hinv s x).2
      contMDiff_toFun := hH.contMDiff_stage s
      contMDiff_invFun := hH'.comp (contMDiff_const.prodMk contMDiff_id) }
  have hi : Injective (H t) := (ψ t).toEquiv.injective
  have hfix : ∀ x : S.points, H t x = x := fun x => by
    by_cases hp : x = p
    · rw [hp]; exact hH.apply_left t
    by_cases hq : x = q
    · rw [hq]; exact hH.apply_right t
    exact (hH.eventually_fix x hp hq).self_of_nhds t
  have hor := Manifold.Orientation.preserves_of_diffeomorph_family S.surface.orientation ψ
    hH.contMDiff (Diffeomorph.ext hH.zero) t
  have hdisc : ∀ (x : S.points) (R : ℂ → S.surface.carrier), IsMarkedDisc S x R →
      (∀ (v : E₂) (hv : v ≠ 0), rayOfNeZero ℝ (M := E₂) v hv = S.ray x →
        SameRay ℝ (pushAt (H t) x v) v ∧ pushAt (H t) x v ≠ 0) →
      IsMarkedDisc S x (H t ∘ R) ∧
        ∀ z, discPush (H t ∘ R) z = pushAt (H t) x (discPush R z) := fun x R hR hkeep => by
    have hRd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) R 0 := (hR.2.1 0).mdifferentiableAt (by simp)
    have hHd : MDifferentiableAt (𝓡 2) (𝓡 2) (H t) (R 0) :=
      (hH.contMDiff_stage t).mdifferentiableAt (by simp)
    have hpush : ∀ z, discPush (H t ∘ R) z = pushAt (H t) x (discPush R z) := fun z => by
      have e := mfderiv_comp_apply (0 : ℂ) hHd hRd z
      rw [hR.1] at e
      exact e
    refine ⟨⟨(congrArg (H t) hR.1).trans (hfix x),
      fun z => IsLocalDiffeomorphAt.comp _ _ (hR.2.1 z) ((ψ t).isLocalDiffeomorph _),
      hi.comp hR.2.2.1, (hor (R 0)).comp hR.2.2.2.1 hHd hRd, ?_, ?_⟩, hpush⟩
    · obtain ⟨hv, hray⟩ : ∃ h : discPush R 1 ≠ 0,
          rayOfNeZero ℝ (M := E₂) (discPush R 1) h = S.ray x := hR.2.2.2.2.1
      obtain ⟨hsame, hne⟩ := hkeep _ hv hray
      have hv' : discPush (H t ∘ R) 1 ≠ 0 := by rw [hpush]; exact hne
      refine ⟨hv', ((ray_eq_iff hv' hv).2 ?_).trans hray⟩
      rw [hpush]
      exact hsame
    · rintro y ⟨z, hz⟩
      exact hR.2.2.2.2.2 y ⟨z, hi (hz.trans (hfix y).symm)⟩
  have hne : ∀ (x : S.surface.carrier), H t x = x → ∀ v : E₂, v ≠ 0 → pushAt (H t) x v ≠ 0 :=
    fun x hx v hv h0 => hv (by
      have e := IsGlueingMotion.pushAt_leftInverse (hH.contMDiff_stage t)
        (hH'.comp (contMDiff_const.prodMk contMDiff_id)) hx (fun y => (hinv t y).1) v
      rw [h0, map_zero] at e
      exact e.symm)
  obtain ⟨hP', ep⟩ := hdisc p P hP fun v hv e =>
    ⟨hH.sameRay_left t v hv e, hne _ (hH.apply_left t) v hv⟩
  obtain ⟨hQ', eq⟩ := hdisc q Q hQ fun w hw e => by
    obtain ⟨hv, hray⟩ : ∃ h : discPush P 1 ≠ 0,
        rayOfNeZero ℝ (M := E₂) (discPush P 1) h = S.ray p := hP.2.2.2.2.1
    have e1 : rayOfNeZero ℝ (M := E₂) (discPush Q (starRingEnd ℂ 1))
        (by rw [map_one]; exact hQ.2.2.2.2.1.1) = rayOfNeZero ℝ (M := E₂) w hw := by
      refine Eq.trans ?_ e.symm
      simp only [map_one]
      exact hQ.2.2.2.2.1.2
    obtain ⟨hv₁, hw₁, e'⟩ := hH.map_glueing t _ w hv hw ((hc 1 hv _).trans e1)
    refine ⟨(ray_eq_iff hw₁ hw).1 (e'.symm.trans ?_), hw₁⟩
    rw [(ray_eq_iff hv₁ hv).2 (hH.sameRay_left t _ hv hray)]
    exact (hc 1 hv _).trans e1
  refine ⟨hP', hQ', ?_, fun z h₁ h₂ => ?_⟩
  · rw [range_comp, range_comp]
    exact (disjoint_image_iff hi).2 hd
  · have g₁ : discPush P z ≠ 0 := fun h => h₁ (by
      show discPush (H t ∘ P) z = 0
      rw [ep, h, map_zero])
    have g₂ : discPush Q (starRingEnd ℂ z) ≠ 0 := fun h => h₂ (by
      show discPush (H t ∘ Q) (starRingEnd ℂ z) = 0
      rw [eq, h, map_zero])
    obtain ⟨f₁, f₂, e⟩ := hH.map_glueing t _ _ g₁ g₂ (hc z g₁ g₂)
    refine ((congrArg c ((ray_eq_iff h₁ f₁).2 ?_)).trans e).trans ((ray_eq_iff f₂ h₂).2 ?_)
    · show SameRay ℝ (discPush (H t ∘ P) z) _
      rw [ep]
    · show SameRay ℝ _ (discPush (H t ∘ Q) (starRingEnd ℂ z))
      rw [eq]

/-- **The discs of a glueing are unique up to isotopy**: a smooth family of diffeomorphisms which
starts at the identity and fixes the marked points moves one pair through pairs of discs of the
same glueing until, on the closed discs of radius `2`, it is the other pair. -/
theorem exists_isotopy_isGlueingDiscs (hD : IsGlueingDiscs c P Q)
    (hD' : IsGlueingDiscs c P' Q') :
    ∃ H : ℝ → S.surface.carrier → S.surface.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (uncurry H) ∧ (∀ x, H 0 x = x) ∧
      (∀ t, Bijective (H t)) ∧ (∀ t (x : S.points), H t x = x) ∧
      (∀ t, IsGlueingDiscs c (H t ∘ P) (H t ∘ Q)) ∧
      ∀ z ∈ closedBall (0 : ℂ) 2, H 1 (P z) = P' z ∧ H 1 (Q z) = Q' z := by
  obtain ⟨H, hH, hz⟩ := exists_glueingMotion hD hD'
  obtain ⟨H', -, hinv⟩ := hH.exists_inverse
  refine ⟨H, hH.contMDiff, hH.zero,
    fun t => bijective_iff_has_inverse.2 ⟨H' t, fun x => (hinv t x).1, fun x => (hinv t x).2⟩,
    fun t x => ?_, fun t => hH.isGlueingDiscs hD t, hz⟩
  by_cases hp : x = p
  · rw [hp]; exact hH.apply_left t
  by_cases hq : x = q
  · rw [hq]; exact hH.apply_right t
  exact (hH.eventually_fix x hp hq).self_of_nhds t

end FarTopology.ConformalBlocks.Skein

end
