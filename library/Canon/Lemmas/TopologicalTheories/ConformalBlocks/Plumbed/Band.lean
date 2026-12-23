/-
The coordinate on the band of a plumbing along band data.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.BandData

/-!
# The coordinate on the band

For a time `s` and the logarithm `ℓ` of the parameter, the band of the glued surface is mapped
onto the annulus: off the seam by radial maps after the diffeomorphisms which linearise the two
coordinates, and on the seam by the directions at `p`.  On the outer collars this is `ξ` and
`exp ℓ / η`, and across the seam it is linear in polar coordinates, so it is smooth.

## Main definitions

* `FarTopology.ConformalBlocks.BandData.bandCoord`: the coordinate.

## Main results

* `FarTopology.ConformalBlocks.BandData.contMDiffAt_bandCoord`: it is smooth in all variables.
-/

noncomputable section

open BordismB BordismB.MarkedSurface Set Filter Metric Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FarTopology.ConformalBlocks

/-- A radial map with the profile of the band is smooth in the scale, the parameter and the
point, off the origin. -/
theorem contDiffAt_radialMap_logModulus {κ : ℝ} (hκ : 0 < κ) {a : ℝ × ℝ × ℂ} (hl : 0 < a.1)
    (hz : a.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun b : ℝ × ℝ × ℂ => radialMap (logModulus κ b.1 b.2.1) b.2.2) a := by
  have h3 : ContDiffAt ℝ ∞ (fun b : ℝ × ℝ × ℂ => b.2.2) a := contDiffAt_snd.comp a contDiffAt_snd
  have hn := h3.norm ℝ hz
  have hk := (contDiffAt_logModulus hκ (a := (a.1, a.2.1, ‖a.2.2‖)) hl).comp a
    (contDiffAt_fst.prodMk ((contDiffAt_fst.comp a contDiffAt_snd).prodMk hn))
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp a
    (hk.exp.mul (hn.inv (norm_ne_zero_iff.2 hz)))).mul h3

/-- The same on the second side of the band. -/
theorem contDiffAt_radialMap_logModulus_neg {κ : ℝ} (hκ : 0 < κ) {a : ℝ × ℝ × ℂ} (hl : 0 < a.1)
    (hz : a.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun b : ℝ × ℝ × ℂ =>
      radialMap (fun ρ => logModulus κ b.1 b.2.1 (-ρ / b.1)) b.2.2) a := by
  have h3 : ContDiffAt ℝ ∞ (fun b : ℝ × ℝ × ℂ => b.2.2) a := contDiffAt_snd.comp a contDiffAt_snd
  have hn := h3.norm ℝ hz
  have hk := (contDiffAt_logModulus hκ (a := (a.1, a.2.1, -‖a.2.2‖ / a.1)) hl).comp a
    (contDiffAt_fst.prodMk ((contDiffAt_fst.comp a contDiffAt_snd).prodMk
      (hn.neg.div contDiffAt_fst hl.ne')))
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp a
    (hk.exp.mul (hn.inv (norm_ne_zero_iff.2 hz)))).mul h3

/-- A map which moves each point by at most half of its modulus and is the identity from a radius
`r` on keeps the discs of radius at least `r`. -/
theorem norm_lt_iff_of_eq_self {N : ℂ → ℂ} (hN : Function.Injective N) {r δ : ℝ}
    (hid : ∀ z, r ≤ ‖z‖ → N z = z) (hr : r ≤ δ) (z : ℂ) : ‖N z‖ < δ ↔ ‖z‖ < δ := by
  constructor
  · intro h
    by_contra hz
    rw [hid z (hr.trans (not_lt.1 hz))] at h
    exact hz h
  · intro h
    by_contra hz
    have he := hN (hid (N z) (hr.trans (not_lt.1 hz)))
    rw [he] at hz
    exact hz h

/-- The modulus of the point with polar coordinates `(r, θ)` is `|r|`. -/
theorem norm_plane_polar (r θ : ℝ) : ‖MarkedSurface.polar r θ‖ = |r| := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  congr 1
  simp [MarkedSurface.polar, mul_pow, ← mul_add]

/-- A radial map on a positive multiple of a vector. -/
theorem radialMap_smul (k : ℝ → ℝ) {v : ℂ} {r : ℝ} (hr : 0 < r) :
    radialMap k ((r : ℂ) * v) = (Real.exp (k (r * ‖v‖)) * ‖v‖⁻¹ : ℝ) * v := by
  rw [radialMap, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_inv]
  have h : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  push_cast
  field_simp

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

namespace BandData

variable {G : S.Glueing p q g S'} {c : ℝ → PointedCurve S m} (D : BandData G c)

/-- The coordinate at the side of `p`. -/
def leftCoord (a : ℝ × ℝ) (x : S.surface.carrier) : ℂ :=
  radialMap (logModulus D.κ (frameScale (c a.1) p q D.P D.Q) a.2)
    (D.Np a.1 ((c a.1).coord (Sum.inl p) x))

/-- The coordinate at the side of `q`. -/
def rightCoord (a : ℝ × ℝ) (x : S.surface.carrier) : ℂ :=
  conj (radialMap (fun ρ => logModulus D.κ (frameScale (c a.1) p q D.P D.Q) a.2
      (-ρ / frameScale (c a.1) p q D.P D.Q))
    (D.Nq a.1 ((c a.1).coord (Sum.inl q) x)))

/-- The coordinate near the seam in polar coordinates. -/
def seamModel (a b : ℝ × ℝ) : ℂ :=
  (Real.exp (a.2 / 2 + b.1 * ‖(c a.1).frameDifferential (Sum.inl p) D.P (polar 1 b.2)‖) *
      ‖(c a.1).frameDifferential (Sum.inl p) D.P (polar 1 b.2)‖⁻¹ : ℝ) *
    (c a.1).frameDifferential (Sum.inl p) D.P (polar 1 b.2)

open Classical in
/-- **The coordinate on the band** at the time `a.1` and the logarithm `a.2` of the parameter. -/
def bandCoord (a : ℝ × ℝ) : S'.surface.carrier → ℂ :=
  Function.extend G.seam
    (fun u => (Real.exp (a.2 / 2) *
        ‖coordinateDifferential ((c a.1).coord (Sum.inl p)) p u.someVector‖⁻¹ : ℝ) *
      coordinateDifferential ((c a.1).coord (Sum.inl p)) p u.someVector)
    fun y => if G.collapse y ∈ D.Vp then D.leftCoord a (G.collapse y)
      else D.rightCoord a (G.collapse y)

/-- Off the seam over the set at `p`. -/
theorem bandCoord_of_mem_Vp (a : ℝ × ℝ) {y : S'.surface.carrier} (hy : y ∉ range G.seam)
    (h : G.collapse y ∈ D.Vp) : D.bandCoord a y = D.leftCoord a (G.collapse y) := by
  rw [bandCoord, Function.extend_apply' _ _ _ hy, if_pos h]

/-- Off the seam over the set at `q`. -/
theorem bandCoord_of_mem_Vq (a : ℝ × ℝ) {y : S'.surface.carrier} (hy : y ∉ range G.seam)
    (h : G.collapse y ∈ D.Vq) : D.bandCoord a y = D.rightCoord a (G.collapse y) := by
  rw [bandCoord, Function.extend_apply' _ _ _ hy,
    if_neg (Set.disjoint_right.1 D.disjoint_sets h)]

/-- The point `p` is in its set. -/
theorem left_mem_Vp {s : ℝ} (hs : s ∈ D.times) : (p : S.surface.carrier) ∈ D.Vp :=
  ((D.discp.mem_coordPreimage_iff hs Subset.rfl _).1
    (left_mem s (mem_ball_self D.discp.radius_pos))).1

/-- The coordinate at `p` does not vanish off the seam. -/
theorem coord_left_ne_zero {s : ℝ} (hs : s ∈ D.times) {y : S'.surface.carrier}
    (hy : y ∉ range G.seam) (h : G.collapse y ∈ D.Vp) :
    (c s).coord (Sum.inl p) (G.collapse y) ≠ 0 := fun h0 =>
  hy ((G.mem_range_seam_iff y).2
    (((c s).eq_point_of_coord_eq_zero (D.discp.subset_domain s hs h) h0).trans
      ((c s).point_inl p)))

/-- The coordinate at `q` does not vanish on the image of the collapse. -/
theorem coord_right_ne_zero {s : ℝ} (hs : s ∈ D.times) {y : S'.surface.carrier}
    (h : G.collapse y ∈ D.Vq) : (c s).coord (Sum.inl q) (G.collapse y) ≠ 0 := fun h0 =>
  G.collapse_ne_right y
    (((c s).eq_point_of_coord_eq_zero (D.discq.subset_domain s hs h) h0).trans
      ((c s).point_inl q))

/-- The diffeomorphisms at `p` fix the origin only. -/
theorem Np_ne_zero {s : ℝ} (hs : s ∈ D.times) {z : ℂ} (hz : z ≠ 0) : D.Np s z ≠ 0 := fun h => by
  have := (D.specp s hs).2.2.1 z
  rw [h, zero_sub, norm_neg] at this
  linarith [norm_pos_iff.2 hz]

/-- The diffeomorphisms at `q` fix the origin only. -/
theorem Nq_ne_zero {s : ℝ} (hs : s ∈ D.times) {z : ℂ} (hz : z ≠ 0) : D.Nq s z ≠ 0 := fun h => by
  have := (D.specq s hs).2.2.1 z
  rw [h, zero_sub, norm_neg] at this
  linarith [norm_pos_iff.2 hz]

/-- The differential in the frame at `p` does not vanish on the unit vectors. -/
theorem frameDifferential_ne_zero {s : ℝ} (hs : s ∈ D.times) (θ : ℝ) :
    (c s).frameDifferential (Sum.inl p) D.P (polar 1 θ) ≠ 0 := fun h0 => by
  have hb : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) D.P 0) := by
    rw [show (mfderiv (𝓡 2) (𝓡 2) D.P 0 : _ → _) = D.A from funext fun v => (D.A_eq v).symm]
    exact D.A.bijective
  exact polar_one_ne_zero θ
    (((c s).bijective_frameDifferential D.contMDiff_P hb
      (D.discp.subset_domain s hs (D.P_zero ▸ D.left_mem_Vp hs))).1 (h0.trans (map_zero _).symm))

/-- **Across the seam the coordinate is linear in polar coordinates.** -/
theorem bandCoord_polar {s : ℝ} (hs : s ∈ D.times) (ℓ : ℝ) {r : ℝ} (hr : |r| < D.width)
    (θ : ℝ) : D.bandCoord (s, ℓ) (D.Ψ (r, θ)) = D.seamModel (s, ℓ) (r, θ) := by
  have hne := D.frameDifferential_ne_zero hs θ
  rcases lt_trichotomy r 0 with h | rfl | h
  · obtain ⟨-, hw⟩ := abs_lt.1 hr
    have hc : G.collapse (D.Ψ (r, θ)) = D.Q (polar (-r) (-θ)) :=
      D.collapse_neg r θ (by linarith [(abs_lt.1 hr).1]) h
    have hn : ‖polar (-r) (-θ)‖ < D.width := by
      rw [norm_plane_polar, abs_neg]
      exact hr
    obtain ⟨hV, hR, hsmall, hN⟩ := (D.specq s hs).2.2.2.2 _ hn
    have hoff : D.Ψ (r, θ) ∉ range G.seam := fun hy => by
      have h' := (G.mem_range_seam_iff _).1 hy
      rw [hc] at h'
      exact Set.disjoint_right.1 D.disjoint_sets hV (h' ▸ D.left_mem_Vp hs)
    rw [D.bandCoord_of_mem_Vq _ hoff (hc ▸ hV), rightCoord, hc, hN, polar_eq_smul, map_smul,
      D.conj_eq s hs θ, Complex.real_smul]
    rw [polar_eq_smul, map_smul, norm_smul, D.conj_eq s hs θ, norm_mul, Complex.norm_real,
      Complex.norm_conj, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg
        (D.scale_pos s hs).le] at hsmall
    set lam := frameScale (c s) p q D.P D.Q
    set v := (c s).frameDifferential (Sum.inl p) D.P (polar 1 θ)
    have hlam : 0 < lam := D.scale_pos s hs
    have hρ : -(-r * (lam * ‖v‖)) / lam = r * ‖v‖ := by field_simp
    rw [← mul_assoc, ← Complex.ofReal_mul, radialMap_smul _ (mul_pos (neg_pos.2 h) hlam),
      Complex.norm_conj, map_mul, Complex.conj_ofReal, Complex.conj_conj, mul_assoc, hρ,
      logModulus_of_abs_le D.κ_pos, seamModel]
    rw [abs_mul, abs_norm, abs_of_neg h]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_right 1 lam) D.κ_pos.le, norm_nonneg v]
  · have hu : D.Ψ (0, θ) = G.seam (Module.Ray.map D.A (planeRay θ)) := D.Ψ_zero θ
    rw [hu, bandCoord, G.injective_seam.extend_apply]
    have hray : SameRay ℝ (Module.Ray.map D.A (planeRay θ)).someVector (D.A (polar 1 θ)) :=
      (ray_eq_iff (Module.Ray.someVector_ne_zero _)
        (D.A.map_ne_zero_iff.2 (polar_one_ne_zero θ))).1
        ((Module.Ray.someVector_ray _).trans (Module.Ray.map_apply _ _ _))
    obtain ⟨e, he, hev⟩ := hray.exists_pos_left
      (Module.Ray.someVector_ne_zero _) (D.A.map_ne_zero_iff.2 (polar_one_ne_zero θ))
    have hp : D.P 0 = (p : S.surface.carrier) := D.P_zero
    rw [seamModel, (c s).frameDifferential_apply D.contMDiff_P hp
      (D.discp.subset_domain s hs (D.left_mem_Vp hs)), ← D.A_eq, ← hev, map_smul,
      norm_smul, Real.norm_of_nonneg he.le, Complex.real_smul]
    push_cast
    simp only [zero_mul, add_zero, mul_inv]
    have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he.ne'
    field_simp
  · obtain ⟨-, hw⟩ := abs_lt.1 hr
    have hc : G.collapse (D.Ψ (r, θ)) = D.P (polar r θ) := D.collapse_pos r θ h hw
    have hn : ‖polar r θ‖ < D.width := by rw [norm_plane_polar]; exact hr
    obtain ⟨hV, hR, hsmall, hN⟩ := (D.specp s hs).2.2.2.2 _ hn
    have hoff : D.Ψ (r, θ) ∉ range G.seam := fun hy => by
      have h' := (G.mem_range_seam_iff _).1 hy
      rw [hc] at h'
      have h0 : (c s).coord (Sum.inl p) (D.P (polar r θ)) = 0 := by
        rw [h', ← (c s).point_inl p]
        exact ((c s).insertion.2 (Sum.inl p)).2.2
      rw [h0] at hN
      have hN0 : D.Np s 0 = 0 := by simpa using (D.specp s hs).2.2.1 0
      rw [hN0, polar_eq_smul, map_smul, eq_comm, smul_eq_zero] at hN
      exact hN.elim h.ne' hne
    rw [D.bandCoord_of_mem_Vp _ hoff (hc ▸ hV), leftCoord, hc, hN, polar_eq_smul, map_smul,
      Complex.real_smul, radialMap_smul _ h, logModulus_of_abs_le D.κ_pos, seamModel]
    rw [polar_eq_smul, map_smul, norm_smul, Real.norm_eq_abs] at hsmall
    rwa [abs_mul, abs_norm]

/-- The scale varies smoothly. -/
theorem contDiffOn_frameScale :
    ContDiffOn ℝ ∞ (fun s => frameScale (c s) p q D.P D.Q) D.times := by
  intro s hs
  refine ContDiffAt.contDiffWithinAt ?_
  have hP : D.P 0 ∈ D.Vp := D.P_zero ▸ D.left_mem_Vp hs
  have hQ : D.Q 0 ∈ D.Vq := by
    rw [D.Q_zero]
    exact ((D.discq.mem_coordPreimage_iff hs Subset.rfl _).1
      (right_mem s (mem_ball_self D.discq.radius_pos))).1
  have hne := D.scale_pos s hs
  have hu := ((D.discp.contDiffOn_frameDifferential D.contMDiff_P hP).contDiffAt
    (D.discp.isOpen_times.mem_nhds hs)).clm_apply (contDiffAt_const (c := MarkedSurface.polar 1 0))
  have hw := ((D.discq.contDiffOn_frameDifferential D.contMDiff_Q hQ).contDiffAt
    (D.discp.isOpen_times.mem_nhds hs)).clm_apply (contDiffAt_const (c := MarkedSurface.polar 1 0))
  have hp0 : ‖(c s).frameDifferential (Sum.inl p) D.P (polar 1 0)‖ ≠ 0 := fun h => by
    rw [frameScale, h, div_zero] at hne
    exact lt_irrefl _ hne
  have hq0 : ‖(c s).frameDifferential (Sum.inl q) D.Q (polar 1 0)‖ ≠ 0 := fun h => by
    rw [frameScale, h, zero_div] at hne
    exact lt_irrefl _ hne
  exact (hw.norm ℝ (norm_ne_zero_iff.1 hq0)).div (hu.norm ℝ (norm_ne_zero_iff.1 hp0)) hp0

/-- The model of the seam is smooth. -/
theorem contDiffAt_seamModel {a b : ℝ × ℝ} (ha : a.1 ∈ D.times) :
    ContDiffAt ℝ ∞ (fun x : (ℝ × ℝ) × (ℝ × ℝ) => D.seamModel x.1 x.2) (a, b) := by
  have hP : D.P 0 ∈ D.Vp := D.P_zero ▸ D.left_mem_Vp ha
  have hL := ((D.discp.contDiffOn_frameDifferential D.contMDiff_P hP).contDiffAt
    (D.discp.isOpen_times.mem_nhds ha)).comp (a, b) (contDiffAt_fst.comp _ contDiffAt_fst)
  have hpol : ContDiffAt ℝ ∞ (fun x : (ℝ × ℝ) × (ℝ × ℝ) => MarkedSurface.polar 1 x.2.2) (a, b) :=
    (contDiff_piLp 2).2 (fun i => by
      fin_cases i <;> simp [MarkedSurface.polar] <;> fun_prop) |>.contDiffAt
  have hv := hL.clm_apply hpol
  have hn := hv.norm ℝ (D.frameDifferential_ne_zero ha b.2)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _
    ((((contDiffAt_snd.comp _ contDiffAt_fst).div_const 2).add
      ((contDiffAt_fst.comp _ contDiffAt_snd).mul hn)).exp.mul
      (hn.inv (norm_ne_zero_iff.2 (D.frameDifferential_ne_zero ha b.2))))).mul hv

/-- A point of the band off the seam lies over one of the sets. -/
theorem mem_Vp_or_Vq {s : ℝ} (hs : s ∈ D.times) {y : S'.surface.carrier} (hy : y ∈ D.band s) :
    G.collapse y ∈ D.Vp ∧ ‖(c s).coord (Sum.inl p) (G.collapse y)‖ < D.δ ∨
      G.collapse y ∈ D.Vq ∧ ‖(c s).coord (Sum.inl q) (G.collapse y)‖ < D.δ := by
  have hsub : ball (0 : ℂ) D.δ ⊆ ball 0 D.radius := ball_subset_ball D.δ_lt.le
  exact hy.imp
    (fun h => ⟨((D.discp.mem_coordPreimage_iff hs hsub _).1 h).1, mem_ball_zero_iff.1 h.2⟩)
    fun h => ⟨((D.discq.mem_coordPreimage_iff hs hsub _).1 h).1, mem_ball_zero_iff.1 h.2⟩

/-- Each point of the seam has the polar coordinates of a direction. -/
theorem exists_eq_polar_zero {y : S'.surface.carrier} (hy : y ∈ range G.seam) :
    ∃ θ, y = D.Ψ (0, θ) := by
  obtain ⟨u, rfl⟩ := hy
  obtain ⟨θ, hθ⟩ := exists_planeRay_eq (Module.Ray.map D.A.symm u)
  refine ⟨θ, (congrArg G.seam ?_).trans (D.Ψ_zero θ).symm⟩
  rw [hθ]
  exact ((Module.Ray.map D.A).apply_symm_apply u).symm

/-- Near a point of the seam the coordinate is the model after the inverse of the polar map. -/
theorem eventually_bandCoord_eq {a : ℝ × ℝ} (ha : a.1 ∈ D.times) (θ : ℝ) :
    ∀ᶠ b : (ℝ × ℝ) × S'.surface.carrier in 𝓝 (a, D.Ψ (0, θ)),
      D.bandCoord b.1 b.2 =
        D.seamModel b.1 ((D.isLocalDiffeomorphAt θ).localInverse b.2) := by
  have h := D.isLocalDiffeomorphAt θ
  have h0 : h.localInverse (D.Ψ (0, θ)) = (0, θ) :=
    h.localInverse_left_inv h.localInverse_mem_target
  have hsmall : ∀ᶠ y in 𝓝 (D.Ψ (0, θ)), |(h.localInverse y).1| < D.width :=
    (h.localInverse_contMDiffAt.continuousAt.fst.abs.eventually_lt continuousAt_const)
      (by simpa [h0] using D.width_pos)
  filter_upwards [prod_mem_nhds
    ((D.discp.isOpen_times.preimage continuous_fst).mem_nhds
      (show a ∈ Prod.fst ⁻¹' D.times from ha))
    (hsmall.and h.localInverse_eventuallyEq_right)] with b hb
  have he : D.Ψ (h.localInverse b.2) = b.2 := hb.2.2
  conv_lhs => rw [← he]
  exact D.bandCoord_polar hb.1 b.1.2 hb.2.1 _

/-- The coordinate at `p` is smooth in all variables off the seam. -/
theorem contMDiffAt_leftCoord {a : ℝ × ℝ} (ha : a.1 ∈ D.times) {y : S'.surface.carrier}
    (hy : y ∉ range G.seam) (h : G.collapse y ∈ D.Vp) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun b : (ℝ × ℝ) × S'.surface.carrier => D.leftCoord b.1 (G.collapse b.2)) (a, y) := by
  have hO : D.times ×ˢ D.Vp ∈ 𝓝 (a.1, G.collapse y) :=
    (D.discp.isOpen_times.prod D.discp.isOpen_set).mem_nhds ⟨ha, h⟩
  have hξ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun b : (ℝ × ℝ) × S'.surface.carrier => (c b.1.1).coord (Sum.inl p) (G.collapse b.2))
      (a, y) :=
    (D.discp.contMDiffOn.contMDiffAt hO).comp
      (f := fun b : (ℝ × ℝ) × S'.surface.carrier => (b.1.1, G.collapse b.2)) (a, y)
      (((contDiff_fst.contMDiff.comp contMDiff_fst).contMDiffAt).prodMk
        ((G.contMDiffAt_collapse hy).comp (a, y) contMDiffAt_snd))
  have hξ0 := D.coord_left_ne_zero ha hy h
  let F : (ℝ × ℝ) × ℂ → ℂ := fun b => radialMap
    (logModulus D.κ (frameScale (c b.1.1) p q D.P D.Q) b.1.2) (D.Np b.1.1 b.2)
  let z : (ℝ × ℝ) × ℂ := (a, (c a.1).coord (Sum.inl p) (G.collapse y))
  have hN : ContDiffAt ℝ ∞ (fun b : (ℝ × ℝ) × ℂ => D.Np b.1.1 b.2) z :=
    (D.contDiffOn_Np.contDiffAt
      ((D.discp.isOpen_times.prod isOpen_univ).mem_nhds ⟨ha, trivial⟩)).comp
      (f := fun b : (ℝ × ℝ) × ℂ => (b.1.1, b.2)) z
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have hl : ContDiffAt ℝ ∞ (fun b : (ℝ × ℝ) × ℂ => frameScale (c b.1.1) p q D.P D.Q) z :=
    (D.contDiffOn_frameScale.contDiffAt (D.discp.isOpen_times.mem_nhds ha)).comp
      (f := fun b : (ℝ × ℝ) × ℂ => b.1.1) z (contDiffAt_fst.comp _ contDiffAt_fst)
  have h3 : ContDiffAt ℝ ∞ (fun b : (ℝ × ℝ) × ℂ =>
      (frameScale (c b.1.1) p q D.P D.Q, b.1.2, D.Np b.1.1 b.2)) z :=
    hl.prodMk ((contDiffAt_snd.comp _ contDiffAt_fst).prodMk hN)
  have hr := (contDiffAt_radialMap_logModulus D.κ_pos
    (a := (frameScale (c a.1) p q D.P D.Q, a.2, D.Np a.1 z.2))
    (D.scale_pos _ ha) (D.Np_ne_zero ha hξ0)).comp
      (f := fun b : (ℝ × ℝ) × ℂ =>
        (frameScale (c b.1.1) p q D.P D.Q, b.1.2, D.Np b.1.1 b.2)) z h3
  have hF : ContDiffAt ℝ ∞ F z :=
    hr
  exact hF.comp_contMDiffAt (f := fun b : (ℝ × ℝ) × S'.surface.carrier =>
    (b.1, (c b.1.1).coord (Sum.inl p) (G.collapse b.2))) (contMDiffAt_fst.prodMk_space hξ)

/-- The coordinate at `q` is smooth in all variables off the seam. -/
theorem contMDiffAt_rightCoord {a : ℝ × ℝ} (ha : a.1 ∈ D.times) {y : S'.surface.carrier}
    (hy : y ∉ range G.seam) (h : G.collapse y ∈ D.Vq) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun b : (ℝ × ℝ) × S'.surface.carrier => D.rightCoord b.1 (G.collapse b.2)) (a, y) := by
  have hO : D.times ×ˢ D.Vq ∈ 𝓝 (a.1, G.collapse y) :=
    (D.discq.isOpen_times.prod D.discq.isOpen_set).mem_nhds ⟨ha, h⟩
  have hη : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun b : (ℝ × ℝ) × S'.surface.carrier => (c b.1.1).coord (Sum.inl q) (G.collapse b.2))
      (a, y) :=
    (D.discq.contMDiffOn.contMDiffAt hO).comp
      (f := fun b : (ℝ × ℝ) × S'.surface.carrier => (b.1.1, G.collapse b.2)) (a, y)
      (((contDiff_fst.contMDiff.comp contMDiff_fst).contMDiffAt).prodMk
        ((G.contMDiffAt_collapse hy).comp (a, y) contMDiffAt_snd))
  have hη0 := D.coord_right_ne_zero ha h
  let F : (ℝ × ℝ) × ℂ → ℂ := fun b => conj (radialMap
    (fun ρ => logModulus D.κ (frameScale (c b.1.1) p q D.P D.Q) b.1.2
      (-ρ / frameScale (c b.1.1) p q D.P D.Q)) (D.Nq b.1.1 b.2))
  let z : (ℝ × ℝ) × ℂ := (a, (c a.1).coord (Sum.inl q) (G.collapse y))
  have hN : ContDiffAt ℝ ∞ (fun b : (ℝ × ℝ) × ℂ => D.Nq b.1.1 b.2) z :=
    (D.contDiffOn_Nq.contDiffAt
      ((D.discp.isOpen_times.prod isOpen_univ).mem_nhds ⟨ha, trivial⟩)).comp
      (f := fun b : (ℝ × ℝ) × ℂ => (b.1.1, b.2)) z
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have hl : ContDiffAt ℝ ∞ (fun b : (ℝ × ℝ) × ℂ => frameScale (c b.1.1) p q D.P D.Q) z :=
    (D.contDiffOn_frameScale.contDiffAt (D.discp.isOpen_times.mem_nhds ha)).comp
      (f := fun b : (ℝ × ℝ) × ℂ => b.1.1) z (contDiffAt_fst.comp _ contDiffAt_fst)
  have h3 : ContDiffAt ℝ ∞ (fun b : (ℝ × ℝ) × ℂ =>
      (frameScale (c b.1.1) p q D.P D.Q, b.1.2, D.Nq b.1.1 b.2)) z :=
    hl.prodMk ((contDiffAt_snd.comp _ contDiffAt_fst).prodMk hN)
  have hr := (contDiffAt_radialMap_logModulus_neg D.κ_pos
    (a := (frameScale (c a.1) p q D.P D.Q, a.2, D.Nq a.1 z.2))
    (D.scale_pos _ ha) (D.Nq_ne_zero ha hη0)).comp
      (f := fun b : (ℝ × ℝ) × ℂ =>
        (frameScale (c b.1.1) p q D.P D.Q, b.1.2, D.Nq b.1.1 b.2)) z h3
  have hF : ContDiffAt ℝ ∞ F z :=
    Complex.conjCLE.contDiff.contDiffAt.comp _ hr
  exact hF.comp_contMDiffAt (f := fun b : (ℝ × ℝ) × S'.surface.carrier =>
    (b.1, (c b.1.1).coord (Sum.inl q) (G.collapse b.2))) (contMDiffAt_fst.prodMk_space hη)

/-- **The coordinate on the band is smooth** in time, parameter and point. -/
theorem contMDiffAt_bandCoord {a : ℝ × ℝ} (ha : a.1 ∈ D.times) {y : S'.surface.carrier}
    (hy : y ∈ D.band a.1) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun b : (ℝ × ℝ) × S'.surface.carrier => D.bandCoord b.1 b.2) (a, y) := by
  by_cases hseam : y ∈ range G.seam
  · obtain ⟨θ, rfl⟩ := D.exists_eq_polar_zero hseam
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (D.eventually_bandCoord_eq ha θ)
    exact (D.contDiffAt_seamModel ha).comp_contMDiffAt
      (f := fun b : (ℝ × ℝ) × S'.surface.carrier =>
      (b.1, (D.isLocalDiffeomorphAt θ).localInverse b.2))
      (contMDiffAt_fst.prodMk_space
        ((D.isLocalDiffeomorphAt θ).localInverse_contMDiffAt.comp (a, D.Ψ (0, θ)) contMDiffAt_snd))
  have hc := (G.contMDiffAt_collapse hseam).continuousAt
  have hoff : ∀ᶠ b : (ℝ × ℝ) × S'.surface.carrier in 𝓝 (a, y), b.2 ∉ range G.seam :=
    (continuous_snd.tendsto (a, y)).eventually (G.isClosed_range_seam.isOpen_compl.mem_nhds hseam)
  rcases D.mem_Vp_or_Vq ha hy with ⟨h, -⟩ | ⟨h, -⟩
  · refine (D.contMDiffAt_leftCoord ha hseam h).congr_of_eventuallyEq ?_
    filter_upwards [hoff, continuousAt_snd.preimage_mem_nhds
      (hc.preimage_mem_nhds (D.discp.isOpen_set.mem_nhds h))] with b hb hb'
    exact D.bandCoord_of_mem_Vp _ hb hb'
  · refine (D.contMDiffAt_rightCoord ha hseam h).congr_of_eventuallyEq ?_
    filter_upwards [hoff, continuousAt_snd.preimage_mem_nhds
      (hc.preimage_mem_nhds (D.discq.isOpen_set.mem_nhds h))] with b hb hb'
    exact D.bandCoord_of_mem_Vq _ hb hb'

/-- The coordinate of each time and parameter is smooth on its band. -/
theorem contMDiffAt_bandCoord_slice {a : ℝ × ℝ} (ha : a.1 ∈ D.times) {y : S'.surface.carrier}
    (hy : y ∈ D.band a.1) : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (D.bandCoord a) y :=
  (D.contMDiffAt_bandCoord ha hy).comp y (contMDiffAt_const.prodMk contMDiffAt_id)

/-- On the outer collar at `p` the coordinate is that of the curve. -/
theorem bandCoord_left_collar {a : ℝ × ℝ} (ha : a.1 ∈ D.times) {y : S'.surface.carrier}
    (hy : G.collapse y ∈
      (c a.1).coordPreimage (Sum.inl p) (ball 0 D.δ \ closedBall 0 (D.δ / 2))) :
    D.bandCoord a y = (c a.1).coord (Sum.inl p) (G.collapse y) := by
  have hV := ((D.discp.mem_coordPreimage_iff ha
    (sdiff_subset.trans (ball_subset_ball D.δ_lt.le)) _).1 hy).1
  have hn : D.δ / 2 < ‖(c a.1).coord (Sum.inl p) (G.collapse y)‖ :=
    not_le.1 fun h => hy.2.2 (mem_closedBall_zero_iff.2 h)
  have hoff : y ∉ range G.seam := fun h => by
    rw [(G.mem_range_seam_iff y).1 h, ← (c a.1).point_inl p,
      show (c a.1).coord (Sum.inl p) ((c a.1).insertion.point (Sum.inl p)) = 0 from
        ((c a.1).insertion.2 (Sum.inl p)).2.2, norm_zero] at hn
    linarith [D.δ_pos]
  have h2 : 2 * D.κ ≤ ‖(c a.1).coord (Sum.inl p) (G.collapse y)‖ := by linarith [D.four_κ_le]
  have h0 : 0 < ‖(c a.1).coord (Sum.inl p) (G.collapse y)‖ := by linarith [D.κ_pos]
  rw [D.bandCoord_of_mem_Vp a hoff hV, leftCoord, (D.specp _ ha).2.2.2.1 _ h2, radialMap,
    logModulus_of_two_mul_le D.κ_pos h2, Real.exp_log h0, mul_inv_cancel₀ h0.ne',
    Complex.ofReal_one, one_mul]

/-- On the outer collar at `q` the coordinate is the parameter over that of the curve. -/
theorem bandCoord_right_collar {a : ℝ × ℝ} (ha : a.1 ∈ D.times) {y : S'.surface.carrier}
    (hy : G.collapse y ∈
      (c a.1).coordPreimage (Sum.inl q) (ball 0 D.δ \ closedBall 0 (D.δ / 2))) :
    D.bandCoord a y = (Real.exp a.2 : ℂ) / (c a.1).coord (Sum.inl q) (G.collapse y) := by
  have hV := ((D.discq.mem_coordPreimage_iff ha
    (sdiff_subset.trans (ball_subset_ball D.δ_lt.le)) _).1 hy).1
  set η := (c a.1).coord (Sum.inl q) (G.collapse y)
  have hn : D.δ / 2 < ‖η‖ := not_le.1 fun h => hy.2.2 (mem_closedBall_zero_iff.2 h)
  have hoff : y ∉ range G.seam := fun h =>
    Set.disjoint_right.1 D.disjoint_sets hV ((G.mem_range_seam_iff y).1 h ▸ D.left_mem_Vp ha)
  have hlam := D.scale_pos _ ha
  have h2 : 2 * D.κ ≤ ‖η‖ := by linarith [D.four_κ_le]
  have h0 : 0 < ‖η‖ := by linarith [D.κ_pos]
  have h3 : -‖η‖ / frameScale (c a.1) p q D.P D.Q ≤ -(2 * D.κ) := by
    rw [div_le_iff₀ hlam]
    nlinarith [D.four_κ_scale_le _ ha]
  rw [D.bandCoord_of_mem_Vq a hoff hV, rightCoord, (D.specq _ ha).2.2.2.1 _ h2, radialMap,
    map_mul, Complex.conj_ofReal, logModulus_of_le_neg D.κ_pos h3, neg_div, Real.log_neg_eq_log,
    Real.log_div h0.ne' hlam.ne', show a.2 - Real.log (frameScale (c a.1) p q D.P D.Q) -
      (Real.log ‖η‖ - Real.log (frameScale (c a.1) p q D.P D.Q)) = a.2 - Real.log ‖η‖ by ring,
    Real.exp_sub, Real.exp_log h0, eq_div_iff (norm_pos_iff.1 h0), mul_assoc,
    Complex.conj_mul']
  have hc : (‖η‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  push_cast
  field_simp

/-- The real part of a small perturbation times the conjugate is positive. -/
theorem re_mul_conj_pos {z w : ℂ} (hz : z ≠ 0) (h : ‖w - z‖ ≤ ‖z‖ / 2) :
    0 < (w * conj z).re := by
  have h1 : |((w - z) * conj z).re| ≤ ‖z‖ / 2 * ‖z‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    gcongr
  have h2 : (w * conj z).re = ((w - z) * conj z).re + ‖z‖ ^ 2 := by
    rw [sub_mul, Complex.sub_re, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  rw [h2]
  nlinarith [(abs_le.1 h1).1, norm_pos_iff.2 hz]

/-- Over the disc at `p` the argument stays near that of the coordinate. -/
theorem bandCoord_mul_conj_mem {a : ℝ × ℝ} (ha : a.1 ∈ D.times) {y : S'.surface.carrier}
    (hy : y ∉ range G.seam)
    (h : G.collapse y ∈ (c a.1).coordPreimage (Sum.inl p) (ball 0 D.δ)) :
    D.bandCoord a y * conj ((c a.1).coord (Sum.inl p) (G.collapse y)) ∈ Complex.slitPlane := by
  have hV := ((D.discp.mem_coordPreimage_iff ha (ball_subset_ball D.δ_lt.le) _).1 h).1
  have h0 := D.coord_left_ne_zero ha hy hV
  have hN := (D.specp _ ha).2.2.1 ((c a.1).coord (Sum.inl p) (G.collapse y))
  refine Or.inl ?_
  rw [D.bandCoord_of_mem_Vp a hy hV, leftCoord, radialMap, mul_assoc, Complex.re_ofReal_mul]
  exact mul_pos (mul_pos (Real.exp_pos _) (inv_pos.2 (norm_pos_iff.2 (D.Np_ne_zero ha h0))))
    (re_mul_conj_pos h0 hN)

/-- Over the disc at `q` the argument stays near that of the inverse of the coordinate. -/
theorem bandCoord_mul_mem {a : ℝ × ℝ} (ha : a.1 ∈ D.times) {y : S'.surface.carrier}
    (hy : y ∉ range G.seam)
    (h : G.collapse y ∈ (c a.1).coordPreimage (Sum.inl q) (ball 0 D.δ)) :
    D.bandCoord a y * (c a.1).coord (Sum.inl q) (G.collapse y) ∈ Complex.slitPlane := by
  have hV := ((D.discq.mem_coordPreimage_iff ha (ball_subset_ball D.δ_lt.le) _).1 h).1
  have h0 := D.coord_right_ne_zero ha hV
  have hN := (D.specq _ ha).2.2.1 ((c a.1).coord (Sum.inl q) (G.collapse y))
  refine Or.inl ?_
  rw [D.bandCoord_of_mem_Vq a hy hV, rightCoord, radialMap, map_mul, Complex.conj_ofReal,
    mul_assoc, Complex.re_ofReal_mul]
  refine mul_pos (mul_pos (Real.exp_pos _) (inv_pos.2 (norm_pos_iff.2 (D.Nq_ne_zero ha h0)))) ?_
  have e : conj (D.Nq a.1 ((c a.1).coord (Sum.inl q) (G.collapse y))) *
      (c a.1).coord (Sum.inl q) (G.collapse y) =
        conj (D.Nq a.1 ((c a.1).coord (Sum.inl q) (G.collapse y)) *
          conj ((c a.1).coord (Sum.inl q) (G.collapse y))) := by
    rw [map_mul, Complex.conj_conj]
  rw [e, Complex.conj_re]
  exact re_mul_conj_pos h0 hN

/-- The differential of the coordinate at `p` is bijective. -/
theorem bijective_coordinateDifferential_left {s : ℝ} (hs : s ∈ D.times) :
    Function.Bijective (coordinateDifferential ((c s).coord (Sum.inl p)) (p : S.surface.carrier)) :=
  bijective_coordinateDifferential_of_preservesAt
    ((c s).preservesAt_coord (D.discp.subset_domain s hs (D.left_mem_Vp hs)))

/-- On the seam the argument is that of the direction at `p`. -/
theorem bandCoord_seam_mul_conj_mem {a : ℝ × ℝ} (ha : a.1 ∈ D.times)
    (v : TangentSpace (𝓡 2) (p : S.surface.carrier)) (hv : v ≠ 0) :
    D.bandCoord a (G.seam (rayOfNeZero ℝ v hv)) *
      conj (coordinateDifferential ((c a.1).coord (Sum.inl p)) p v) ∈ Complex.slitPlane := by
  set u := rayOfNeZero ℝ v hv
  obtain ⟨e, he, hev⟩ := ((ray_eq_iff u.someVector_ne_zero hv).1
    u.someVector_ray).exists_pos_left u.someVector_ne_zero hv
  rw [bandCoord, G.injective_seam.extend_apply, ← hev, map_smul, Complex.real_smul, map_mul,
    Complex.conj_ofReal]
  set z := coordinateDifferential ((c a.1).coord (Sum.inl p)) p u.someVector with hz
  have hz0 : z ≠ 0 := fun h0 => u.someVector_ne_zero
    ((D.bijective_coordinateDifferential_left ha).1 (h0.trans (map_zero _).symm))
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  refine Or.inl ?_
  rw [mul_assoc, mul_left_comm z, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]
  positivity

/-- **Off the seam the coordinate preserves the orientation.** -/
theorem preservesAt_bandCoord_off {a : ℝ × ℝ} (ha : a.1 ∈ D.times)
    (hℓ : a.2 ≤ logParameterBound D.κ (frameScale (c a.1) p q D.P D.Q)) {y : S'.surface.carrier}
    (hy : y ∈ D.band a.1) (hseam : y ∉ range G.seam) :
    S'.surface.orientation.PreservesAt planeOrientation (D.bandCoord a) y := by
  have hcd : MDifferentiableAt (𝓡 2) (𝓡 2) G.collapse y :=
    (G.contMDiffAt_collapse hseam).mdifferentiableAt (by simp)
  have hoff := G.isClosed_range_seam.isOpen_compl.mem_nhds hseam
  have hcc := (G.contMDiffAt_collapse hseam).continuousAt
  set lam := frameScale (c a.1) p q D.P D.Q
  have hlam : 0 < lam := D.scale_pos _ ha
  have hk : ∀ ρ, HasDerivAt (logModulus D.κ lam a.2) (deriv (logModulus D.κ lam a.2) ρ) ρ :=
    fun ρ => (differentiableAt_of_deriv_ne_zero
      (deriv_logModulus_pos D.κ_pos hℓ ρ).ne').hasDerivAt
  rcases D.mem_Vp_or_Vq ha hy with ⟨hV, -⟩ | ⟨hV, -⟩
  · set ξ := (c a.1).coord (Sum.inl p) (G.collapse y) with hξdef
    have hdom := D.discp.subset_domain _ ha hV
    have hξ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) ((c a.1).coord (Sum.inl p)) (G.collapse y) :=
      (((c a.1).contMDiffOn_coord _).contMDiffAt
        (((c a.1).insertion.coord _).open_source.mem_nhds hdom)).mdifferentiableAt (by simp)
    have hpre := ((c a.1).preservesAt_coord hdom).comp (G.preservesAt_collapse y hseam) hξ hcd
    have hN0 : D.Np a.1 ξ ≠ 0 := D.Np_ne_zero ha (D.coord_left_ne_zero ha hseam hV)
    have hNd : HasFDerivAt (D.Np a.1) (fderiv ℝ (D.Np a.1) ξ) ξ :=
      (((D.contDiffOn_Np.contDiffAt ((D.discp.isOpen_times.prod isOpen_univ).mem_nhds
        (show (a.1, ξ) ∈ D.times ×ˢ univ from ⟨ha, trivial⟩))).differentiableAt (by simp)).comp ξ
          ((differentiableAt_const a.1).prodMk differentiableAt_id)).hasFDerivAt
    obtain ⟨T, hT, hdet⟩ := det_fderiv_radialMap hN0 (hk ‖D.Np a.1 ξ‖)
    have hcomp := hT.comp ξ hNd
    have hpos : 0 < (T.comp (fderiv ℝ (D.Np a.1) ξ)).det := by
      show 0 < LinearMap.det (T.toLinearMap.comp (fderiv ℝ (D.Np a.1) ξ).toLinearMap)
      rw [LinearMap.det_comp]
      refine mul_pos (?_ : 0 < T.det) ((D.specp _ ha).2.1 ξ)
      rw [hdet]
      have := deriv_logModulus_pos D.κ_pos hℓ ‖D.Np a.1 ξ‖
      have := norm_pos_iff.2 hN0
      positivity
    refine ((preservesAt_plane_of_det_pos hcomp hpos).comp
      (f := (c a.1).coord (Sum.inl p) ∘ G.collapse)
      hpre hcomp.differentiableAt.mdifferentiableAt (hξ.comp y hcd)).congr_of_eventuallyEq ?_
    filter_upwards [hoff, hcc.preimage_mem_nhds (D.discp.isOpen_set.mem_nhds hV)] with z hz hz'
    exact (D.bandCoord_of_mem_Vp a hz hz').symm
  · set η := (c a.1).coord (Sum.inl q) (G.collapse y) with hηdef
    have hdom := D.discq.subset_domain _ ha hV
    have hη : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) ((c a.1).coord (Sum.inl q)) (G.collapse y) :=
      (((c a.1).contMDiffOn_coord _).contMDiffAt
        (((c a.1).insertion.coord _).open_source.mem_nhds hdom)).mdifferentiableAt (by simp)
    have hpre := ((c a.1).preservesAt_coord hdom).comp (G.preservesAt_collapse y hseam) hη hcd
    have hN0 : D.Nq a.1 η ≠ 0 := D.Nq_ne_zero ha (D.coord_right_ne_zero ha hV)
    have hNd : HasFDerivAt (D.Nq a.1) (fderiv ℝ (D.Nq a.1) η) η :=
      (((D.contDiffOn_Nq.contDiffAt ((D.discp.isOpen_times.prod isOpen_univ).mem_nhds
        (show (a.1, η) ∈ D.times ×ˢ univ from ⟨ha, trivial⟩))).differentiableAt (by simp)).comp η
          ((differentiableAt_const a.1).prodMk differentiableAt_id)).hasFDerivAt
    have hk' : HasDerivAt (fun ρ => logModulus D.κ lam a.2 (-ρ / lam))
        (deriv (logModulus D.κ lam a.2) (-‖D.Nq a.1 η‖ / lam) * (-1 / lam)) ‖D.Nq a.1 η‖ :=
      (hk _).comp ‖D.Nq a.1 η‖ ((hasDerivAt_neg _).div_const lam)
    obtain ⟨T, hT, hdet⟩ := det_fderiv_radialMap hN0 hk'
    have hcomp := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp _ hT).comp η hNd
    have hpos : 0 < (((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp T).comp
        (fderiv ℝ (D.Nq a.1) η)).det := by
      show 0 < LinearMap.det (((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp T).toLinearMap.comp
        (fderiv ℝ (D.Nq a.1) η).toLinearMap)
      rw [LinearMap.det_comp]
      refine mul_pos (?_ : 0 < ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp T).det)
        ((D.specq _ ha).2.1 η)
      rw [det_conjCLE_comp, hdet, mul_div_assoc', mul_neg_one, neg_div, neg_mul, neg_div, neg_neg]
      have := deriv_logModulus_pos D.κ_pos hℓ (-‖D.Nq a.1 η‖ / lam)
      have := norm_pos_iff.2 hN0
      positivity
    refine ((preservesAt_plane_of_det_pos hcomp hpos).comp
      (f := (c a.1).coord (Sum.inl q) ∘ G.collapse)
      hpre hcomp.differentiableAt.mdifferentiableAt (hη.comp y hcd)).congr_of_eventuallyEq ?_
    filter_upwards [hoff, hcc.preimage_mem_nhds (D.discq.isOpen_set.mem_nhds hV)] with z hz hz'
    exact (D.bandCoord_of_mem_Vq a hz hz').symm

/-- The model of the seam has injective differential on the seam. -/
theorem injective_fderiv_seamModel {a : ℝ × ℝ} (ha : a.1 ∈ D.times) (θ : ℝ) :
    Function.Injective (fderiv ℝ (D.seamModel a) (0, θ)) := by
  set L := (c a.1).frameDifferential (Sum.inl p) D.P
  set f : ℝ × ℝ → ℝ := fun b => Real.exp (a.2 / 2 + b.1 * ‖L (MarkedSurface.polar 1 b.2)‖) *
    ‖L (MarkedSurface.polar 1 b.2)‖⁻¹ with hf
  set v := L (MarkedSurface.polar 1 θ) with hvdef
  have hv : v ≠ 0 := D.frameDifferential_ne_zero ha θ
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hpol : ∀ φ : ℝ, MarkedSurface.polar 1 φ = Real.cos φ • MarkedSurface.polar 1 0 +
      Real.sin φ • MarkedSurface.polar 1 (Real.pi / 2) := fun φ => by
    ext i
    fin_cases i <;> simp [MarkedSurface.polar]
  have hvd : HasFDerivAt (fun b : ℝ × ℝ => L (MarkedSurface.polar 1 b.2))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-Real.sin θ • L (MarkedSurface.polar 1 0) +
        Real.cos θ • L (MarkedSurface.polar 1 (Real.pi / 2)))) (0, θ) := by
    have h1 := ((Real.hasDerivAt_cos θ).smul_const (L (MarkedSurface.polar 1 0))).add
      ((Real.hasDerivAt_sin θ).smul_const (L (MarkedSurface.polar 1 (Real.pi / 2))))
    have h2 : (fun φ => L (MarkedSurface.polar 1 φ)) = fun φ =>
        Real.cos φ • L (MarkedSurface.polar 1 0) +
          Real.sin φ • L (MarkedSurface.polar 1 (Real.pi / 2)) := funext fun φ => by
      rw [hpol φ, map_add, map_smul, map_smul]
    replace h1 := h1.congr_of_eventuallyEq (Eventually.of_forall (congrFun h2))
    have h3 := HasFDerivAt.comp (g := fun φ => L (MarkedSurface.polar 1 φ))
      (f := Prod.snd) ((0 : ℝ), θ) h1.hasFDerivAt hasFDerivAt_snd
    exact h3.congr_fderiv (by ext <;> simp)
  have hfd : DifferentiableAt ℝ f (0, θ) := by
    have hn' : DifferentiableAt ℝ (fun b : ℝ × ℝ => ‖L (MarkedSurface.polar 1 b.2)‖) (0, θ) :=
      hvd.differentiableAt.norm ℝ hv
    exact (((differentiableAt_fst.mul hn').const_add (a.2 / 2)).exp).mul
      (hn'.inv hn.ne')
  have hr : HasDerivAt (fun r : ℝ => f (r, θ)) (Real.exp (a.2 / 2)) 0 := by
    refine ((((hasDerivAt_id' (0 : ℝ)).mul_const ‖v‖).const_add (a.2 / 2)).exp.mul_const
      ‖v‖⁻¹).congr_deriv ?_
    rw [zero_mul, add_zero]
    field_simp
  have hline := hfd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (show HasDerivAt (fun r : ℝ => (r, θ)) (1, 0) 0 from
      (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ _))
  have hr' : fderiv ℝ f (0, θ) (1, 0) = Real.exp (a.2 / 2) := hline.unique hr
  have hprod := hfd.hasFDerivAt.smul hvd
  have e : D.seamModel a = fun b => f b • L (MarkedSurface.polar 1 b.2) :=
    funext fun b => (Complex.real_smul ..).symm
  rw [e, show fderiv ℝ (fun b => f b • L (MarkedSurface.polar 1 b.2)) (0, θ) = _ from hprod.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun ⟨x, z⟩ hxz => ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', ← hvdef] at hxz
  have hf0 : f (0, θ) ≠ 0 := by rw [hf]; positivity
  have hb : Function.Bijective L := by
    refine (c a.1).bijective_frameDifferential D.contMDiff_P ?_
      (D.discp.subset_domain _ ha (D.P_zero ▸ D.left_mem_Vp ha))
    rw [show (mfderiv (𝓡 2) (𝓡 2) D.P 0 : _ → _) = D.A from funext fun v => (D.A_eq v).symm]
    exact D.A.bijective
  set α := fderiv ℝ f (0, θ) (x, z)
  set β := f (0, θ) * z
  have hsum : L (α • MarkedSurface.polar 1 θ + β • ((-Real.sin θ) • MarkedSurface.polar 1 0 +
      Real.cos θ • MarkedSurface.polar 1 (Real.pi / 2))) = 0 := by
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, ← hvdef, mul_smul, add_comm]
    exact hxz
  have h0 := hb.1 (hsum.trans (map_zero L).symm)
  have c0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h0
  have c1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h0
  simp [MarkedSurface.polar] at c0 c1
  have hα : α = 0 := by
    linear_combination Real.cos θ * c0 + Real.sin θ * c1 - α * Real.sin_sq_add_cos_sq θ
  have hβ : β = 0 := by
    linear_combination -Real.sin θ * c0 + Real.cos θ * c1 - β * Real.sin_sq_add_cos_sq θ
  obtain rfl : z = 0 := (mul_eq_zero.1 hβ).resolve_left hf0
  have hx : x * Real.exp (a.2 / 2) = 0 := by
    rw [← hr', ← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    exact hα
  simp [(mul_eq_zero.1 hx).resolve_right (Real.exp_pos _).ne']

/-- **The coordinate preserves the orientation on the band.** -/
theorem preservesAt_bandCoord {a : ℝ × ℝ} (ha : a.1 ∈ D.times)
    (hℓ : a.2 ≤ logParameterBound D.κ (frameScale (c a.1) p q D.P D.Q)) {y : S'.surface.carrier}
    (hy : y ∈ D.band a.1) :
    S'.surface.orientation.PreservesAt planeOrientation (D.bandCoord a) y := by
  by_cases hseam : y ∈ range G.seam
  swap
  · exact D.preservesAt_bandCoord_off ha hℓ hy hseam
  have hW := D.contMDiffAt_bandCoord_slice ha hy
  have hopen : IsOpen (D.band a.1) := by
    have h := D.isOpen_band.preimage (Continuous.prodMk_right a.1 (Y := S'.surface.carrier))
    rwa [show Prod.mk a.1 ⁻¹' {b : ℝ × S'.surface.carrier | b.1 ∈ D.times ∧ b.2 ∈ D.band b.1} =
      D.band a.1 from Set.ext fun z => ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩] at h
  refine Orientation.preservesAt_of_mem_closure (hW.of_le (by simp)) ?_ ?_
  · obtain ⟨θ, rfl⟩ := D.exists_eq_polar_zero hseam
    have hev : D.bandCoord a ∘ D.Ψ =ᶠ[𝓝 (0, θ)] D.seamModel a := by
      filter_upwards [continuous_fst.abs.continuousAt.eventually_lt continuousAt_const
        (show |((0 : ℝ), θ).1| < D.width by simpa using D.width_pos)] with b hb
      exact D.bandCoord_polar ha a.2 hb b.2
    have hΨ := D.isLocalDiffeomorphAt θ
    have hcomp := mfderiv_comp ((0 : ℝ), θ) (hW.mdifferentiableAt (by simp))
      (hΨ.contMDiffAt.mdifferentiableAt (by simp))
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv] at hcomp
    have hbΨ : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) D.Ψ (0, θ)) :=
      (hΨ.mfderivToContinuousLinearEquiv (by simp)).bijective
    have hbE : Function.Bijective (fderiv ℝ (D.seamModel a) (0, θ)) :=
      ⟨D.injective_fderiv_seamModel ha θ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ (D.seamModel a) ((0 : ℝ), θ)).toLinearMap)
          (by simp [Complex.finrank_real_complex])).1 (D.injective_fderiv_seamModel ha θ)⟩
    rw [show (fderiv ℝ (D.seamModel a) (0, θ) : _ → _) =
      mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (D.bandCoord a) (D.Ψ (0, θ)) ∘
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) D.Ψ (0, θ) from funext fun v => by
          rw [hcomp]; rfl] at hbE
    exact (Function.Bijective.of_comp_iff _ hbΨ).1 hbE
  · refine closure_mono (fun z hz => D.preservesAt_bandCoord_off ha hℓ hz.1 hz.2)
      (hopen.inter_closure ⟨hy, G.dense_compl_range_seam y⟩)

/-- The moduli on the band come from one increasing profile. -/
theorem exists_radius {a : ℝ × ℝ} (ha : a.1 ∈ D.times) {y : S'.surface.carrier}
    (hy : y ∈ D.band a.1) :
    ∃ ρ ∈ Ioo (-(D.δ / frameScale (c a.1) p q D.P D.Q)) D.δ,
      ‖D.bandCoord a y‖ =
          Real.exp (logModulus D.κ (frameScale (c a.1) p q D.P D.Q) a.2 ρ) ∧
        (ρ = 0 ∧ y ∈ range G.seam ∨
        y ∉ range G.seam ∧ G.collapse y ∈ D.Vp ∧
          0 < ρ ∧ ρ = ‖D.Np a.1 ((c a.1).coord (Sum.inl p) (G.collapse y))‖ ∨
        y ∉ range G.seam ∧ G.collapse y ∈ D.Vq ∧
          ρ < 0 ∧ ρ = -‖D.Nq a.1 ((c a.1).coord (Sum.inl q) (G.collapse y))‖ /
            frameScale (c a.1) p q D.P D.Q) := by
  have hlam := D.scale_pos _ ha
  have hδ := D.δ_pos
  by_cases hseam : y ∈ range G.seam
  · refine ⟨0, ⟨neg_lt_zero.2 (div_pos hδ hlam), hδ⟩, ?_, Or.inl ⟨rfl, hseam⟩⟩
    obtain ⟨u, rfl⟩ := hseam
    have hn : 0 < ‖coordinateDifferential ((c a.1).coord (Sum.inl p)) p u.someVector‖ :=
      norm_pos_iff.2 fun h0 => u.someVector_ne_zero
        ((D.bijective_coordinateDifferential_left ha).1 (h0.trans (map_zero _).symm))
    rw [bandCoord, G.injective_seam.extend_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hn.ne', mul_one,
      logModulus_of_abs_le D.κ_pos (by simpa using D.κ_pos.le), add_zero]
  rcases D.mem_Vp_or_Vq ha hy with ⟨hV, hlt⟩ | ⟨hV, hlt⟩
  · obtain ⟨hb, -, -, hid, -⟩ := D.specp _ ha
    have h0 := D.Np_ne_zero ha (D.coord_left_ne_zero ha hseam hV)
    have hρ := (norm_lt_iff_of_eq_self hb.1 hid (by linarith [D.four_κ_le, D.κ_pos]) _).2 hlt
    exact ⟨_, ⟨(neg_lt_zero.2 (div_pos hδ hlam)).trans (norm_pos_iff.2 h0), hρ⟩,
      by rw [D.bandCoord_of_mem_Vp a hseam hV, leftCoord, norm_radialMap _ h0],
      Or.inr (Or.inl ⟨hseam, hV, norm_pos_iff.2 h0, rfl⟩)⟩
  · obtain ⟨hb, -, -, hid, -⟩ := D.specq _ ha
    have h0 := D.Nq_ne_zero ha (D.coord_right_ne_zero ha hV)
    have hρ := (norm_lt_iff_of_eq_self hb.1 hid (by linarith [D.four_κ_le, D.κ_pos]) _).2 hlt
    have hneg : -‖D.Nq a.1 ((c a.1).coord (Sum.inl q) (G.collapse y))‖ /
        frameScale (c a.1) p q D.P D.Q < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.2 (norm_pos_iff.2 h0)) hlam
    exact ⟨_, ⟨by rw [← neg_div]; exact div_lt_div_of_pos_right (neg_lt_neg hρ) hlam,
      hneg.trans hδ⟩,
      by rw [D.bandCoord_of_mem_Vq a hseam hV, rightCoord, Complex.norm_conj, norm_radialMap _ h0],
      Or.inr (Or.inr ⟨hseam, hV, hneg, rfl⟩)⟩

/-- The coordinate is injective on the band. -/
theorem injOn_bandCoord {a : ℝ × ℝ} (ha : a.1 ∈ D.times)
    (hℓ : a.2 ≤ logParameterBound D.κ (frameScale (c a.1) p q D.P D.Q)) :
    InjOn (D.bandCoord a) (D.band a.1) := by
  intro y hy y' hy' he
  obtain ⟨ρ, -, hn, hcase⟩ := D.exists_radius ha hy
  obtain ⟨ρ', -, hn', hcase'⟩ := D.exists_radius ha hy'
  obtain rfl : ρ = ρ' := (strictMono_logModulus D.κ_pos hℓ).injective
    (Real.exp_injective (hn.symm.trans ((congrArg norm he).trans hn')))
  rcases hcase with ⟨hρ, hs⟩ | ⟨hs, hV, hρ, hρe⟩ | ⟨hs, hV, hρ, hρe⟩ <;>
    rcases hcase' with ⟨hρ', hs'⟩ | ⟨hs', hV', hρ', hρe'⟩ | ⟨hs', hV', hρ', hρe'⟩ <;>
    try (exfalso; linarith)
  · obtain ⟨u, rfl⟩ := hs
    obtain ⟨u', rfl⟩ := hs'
    rw [bandCoord, G.injective_seam.extend_apply, G.injective_seam.extend_apply] at he
    refine congrArg G.seam ?_
    set φ := coordinateDifferential ((c a.1).coord (Sum.inl p)) (p : S.surface.carrier)
    have hφ : Function.Bijective φ := D.bijective_coordinateDifferential_left ha
    have hpos : ∀ w : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)),
        0 < Real.exp (a.2 / 2) * ‖φ w.someVector‖⁻¹ := fun w =>
      mul_pos (Real.exp_pos _) (inv_pos.2 (norm_pos_iff.2 fun h0 =>
        w.someVector_ne_zero (hφ.1 (h0.trans (map_zero _).symm))))
    rw [← Complex.real_smul, ← Complex.real_smul, ← map_smul, ← map_smul] at he
    rw [← u.someVector_ray, ← u'.someVector_ray]
    refine (ray_eq_iff u.someVector_ne_zero u'.someVector_ne_zero).2 ?_
    have h₁ := SameRay.sameRay_pos_smul_right (R := ℝ) u.someVector (hpos u)
    have h₂ := SameRay.sameRay_pos_smul_left (R := ℝ) u'.someVector (hpos u')
    rw [← hφ.1 he] at h₂
    exact h₁.trans h₂ fun h => absurd h (smul_ne_zero (hpos u).ne' u.someVector_ne_zero)
  · refine G.bijOn_collapse.injOn hs hs' ?_
    rw [D.bandCoord_of_mem_Vp a hs hV, D.bandCoord_of_mem_Vp a hs' hV', leftCoord, leftCoord,
      radialMap, radialMap, ← hρe, ← hρe'] at he
    have h1 := (D.specp _ ha).1.1 (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (mul_pos (Real.exp_pos _) (inv_pos.2 hρ)).ne') he)
    rw [← (c a.1).coordInv_coord (D.discp.subset_domain _ ha hV),
      ← (c a.1).coordInv_coord (D.discp.subset_domain _ ha hV'), h1]
  · refine G.bijOn_collapse.injOn hs hs' ?_
    have hlam := D.scale_pos _ ha
    have hη : ∀ {z : S'.surface.carrier},
        ρ = -‖D.Nq a.1 ((c a.1).coord (Sum.inl q) (G.collapse z))‖ /
          frameScale (c a.1) p q D.P D.Q →
        ‖D.Nq a.1 ((c a.1).coord (Sum.inl q) (G.collapse z))‖ =
          -ρ * frameScale (c a.1) p q D.P D.Q := fun h => by
      rw [h, neg_div, neg_neg, div_mul_cancel₀ _ hlam.ne']
    rw [D.bandCoord_of_mem_Vq a hs hV, D.bandCoord_of_mem_Vq a hs' hV', rightCoord, rightCoord,
      radialMap, radialMap, hη hρe, hη hρe'] at he
    have h1 := (D.specq _ ha).1.1 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2
      (mul_pos (Real.exp_pos _) (inv_pos.2 (mul_pos (neg_pos.2 hρ) hlam))).ne')
        ((starRingEnd ℂ).injective he))
    rw [← (c a.1).coordInv_coord (D.discq.subset_domain _ ha hV),
      ← (c a.1).coordInv_coord (D.discq.subset_domain _ ha hV'), h1]

/-- **The coordinate maps the band onto the annulus.** -/
theorem bijOn_bandCoord {a : ℝ × ℝ} (ha : a.1 ∈ D.times)
    (hℓ : a.2 ≤ logParameterBound D.κ (frameScale (c a.1) p q D.P D.Q)) :
    BijOn (D.bandCoord a) (D.band a.1) {z | Real.exp a.2 / D.δ < ‖z‖ ∧ ‖z‖ < D.δ} := by
  set lam := frameScale (c a.1) p q D.P D.Q
  have hlam : 0 < lam := D.scale_pos _ ha
  have hδ := D.δ_pos
  have hκ := D.κ_pos
  have hbij := bijOn_logModulus (δ := D.δ) hκ hlam hℓ (by linarith [D.four_κ_le])
    (by nlinarith [D.four_κ_scale_le _ ha, hlam])
  have hlow : Real.exp a.2 / D.δ = Real.exp (a.2 - Real.log D.δ) := by
    rw [Real.exp_sub, Real.exp_log hδ]
  refine ⟨fun y hy => ?_, D.injOn_bandCoord ha hℓ, fun z hz => ?_⟩
  · obtain ⟨ρ, hρ, hn, -⟩ := D.exists_radius ha hy
    obtain ⟨h1, h2⟩ := hbij.mapsTo hρ
    refine ⟨?_, ?_⟩ <;> rw [hn]
    · rw [hlow]
      exact Real.exp_lt_exp.2 h1
    · conv_rhs => rw [← Real.exp_log hδ]
      exact Real.exp_lt_exp.2 h2
  have hz0 : 0 < ‖z‖ := (div_pos (Real.exp_pos _) hδ).trans hz.1
  obtain ⟨ρ, hρ, hρz⟩ := hbij.surjOn (show Real.log ‖z‖ ∈ Ioo _ _ from
    ⟨by rw [Real.lt_log_iff_exp_lt hz0, ← hlow]; exact hz.1, Real.log_lt_log hz0 hz.2⟩)
  have hexp : Real.exp (logModulus D.κ lam a.2 ρ) = ‖z‖ := by rw [hρz, Real.exp_log hz0]
  have hzc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz0.ne'
  rcases lt_trichotomy ρ 0 with h | rfl | h
  · obtain ⟨hb, -, hmv, hid, -⟩ := D.specq _ ha
    obtain ⟨η, hη⟩ := hb.2 (((-ρ * lam / ‖z‖ : ℝ) : ℂ) * conj z)
    have hn : ‖D.Nq a.1 η‖ = -ρ * lam := by
      rw [hη, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_of_nonneg
        (div_nonneg (mul_nonneg (neg_nonneg.2 h.le) hlam.le) hz0.le), div_mul_cancel₀ _ hz0.ne']
    have hlt : ‖η‖ < D.δ := by
      refine (norm_lt_iff_of_eq_self hb.1 hid (by linarith [D.four_κ_le]) η).1 ?_
      rw [hn, ← lt_div_iff₀ hlam]
      linarith [hρ.1]
    have hη0 : η ≠ 0 := by
      rintro rfl
      rw [show D.Nq a.1 0 = 0 by simpa using hmv 0, norm_zero] at hn
      nlinarith
    have hball : η ∈ ball (0 : ℂ) D.radius := mem_ball_zero_iff.2 (hlt.trans D.δ_lt)
    have hV := D.discq.mapsTo _ ha hball
    have hco := D.discq.coord_coordInv ha hball
    have hmem : (c a.1).coordInv (Sum.inl q) η ∈
        ({(p : S.surface.carrier), (q : S.surface.carrier)} : Set _)ᶜ := by
      rintro (e | e)
      · exact Set.disjoint_right.1 D.disjoint_sets hV (e.symm ▸ D.left_mem_Vp ha)
      · refine hη0 (hco.symm.trans ?_)
        rw [e, ← (c a.1).point_inl q]
        exact ((c a.1).insertion.2 (Sum.inl q)).2.2
    obtain ⟨y, hy, hye⟩ := G.bijOn_collapse.surjOn hmem
    refine ⟨y, Or.inr ⟨hye ▸ D.discq.subset_domain _ ha hV, ?_⟩, ?_⟩
    · show (c a.1).coord (Sum.inl q) (G.collapse y) ∈ ball (0 : ℂ) D.δ
      rwa [hye, hco, mem_ball_zero_iff]
    rw [D.bandCoord_of_mem_Vq a hy (hye ▸ hV), rightCoord, hye, hco, radialMap, hn,
      show -(-ρ * lam) / lam = ρ by field_simp, hexp, hη, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_conj]
    have hρ' : ((ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne
    have hl' : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam.ne'
    push_cast
    field_simp
  · obtain ⟨w, hw⟩ := (D.bijective_coordinateDifferential_left ha).2 z
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [map_zero] at hw
      simp [← hw] at hz0
    obtain ⟨e, he, hev⟩ := ((ray_eq_iff (rayOfNeZero ℝ w hw0).someVector_ne_zero hw0).1
      (rayOfNeZero ℝ w hw0).someVector_ray).exists_pos_left
      (rayOfNeZero ℝ w hw0).someVector_ne_zero hw0
    refine ⟨G.seam (rayOfNeZero ℝ w hw0), Or.inl ?_, ?_⟩
    · rw [G.collapse_seam]
      exact left_mem _ (mem_ball_self hδ)
    rw [logModulus_of_abs_le hκ (by simpa using hκ.le), add_zero] at hexp
    rw [← hev, map_smul] at hw
    rw [bandCoord, G.injective_seam.extend_apply, hexp, ← hw, norm_smul,
      Real.norm_of_nonneg he.le, Complex.real_smul]
    have hw' : (‖coordinateDifferential ((c a.1).coord (Sum.inl p)) p
        (rayOfNeZero ℝ w hw0).someVector‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h0 => by simp [← hw, h0] at hz0)
    push_cast
    field_simp
  · obtain ⟨hb, -, hmv, hid, -⟩ := D.specp _ ha
    obtain ⟨ξ, hξ⟩ := hb.2 (((ρ / ‖z‖ : ℝ) : ℂ) * z)
    have hn : ‖D.Np a.1 ξ‖ = ρ := by
      rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hz0.ne']
    have hlt : ‖ξ‖ < D.δ := by
      refine (norm_lt_iff_of_eq_self hb.1 hid (by linarith [D.four_κ_le]) ξ).1 ?_
      rw [hn]
      exact hρ.2
    have hξ0 : ξ ≠ 0 := by
      rintro rfl
      rw [show D.Np a.1 0 = 0 by simpa using hmv 0, norm_zero] at hn
      linarith
    have hball : ξ ∈ ball (0 : ℂ) D.radius := mem_ball_zero_iff.2 (hlt.trans D.δ_lt)
    have hV := D.discp.mapsTo _ ha hball
    have hco := D.discp.coord_coordInv ha hball
    have hmem : (c a.1).coordInv (Sum.inl p) ξ ∈
        ({(p : S.surface.carrier), (q : S.surface.carrier)} : Set _)ᶜ := by
      rintro (e | e)
      · refine hξ0 (hco.symm.trans ?_)
        rw [e, ← (c a.1).point_inl p]
        exact ((c a.1).insertion.2 (Sum.inl p)).2.2
      · refine Set.disjoint_left.1 D.disjoint_sets hV ?_
        rw [e]
        exact ((D.discq.mem_coordPreimage_iff ha Subset.rfl _).1
          (right_mem _ (mem_ball_self D.discq.radius_pos))).1
    obtain ⟨y, hy, hye⟩ := G.bijOn_collapse.surjOn hmem
    refine ⟨y, Or.inl ⟨hye ▸ D.discp.subset_domain _ ha hV, ?_⟩, ?_⟩
    · show (c a.1).coord (Sum.inl p) (G.collapse y) ∈ ball (0 : ℂ) D.δ
      rwa [hye, hco, mem_ball_zero_iff]
    rw [D.bandCoord_of_mem_Vp a hy (hye ▸ hV), leftCoord, hye, hco, radialMap, hn, hexp, hξ]
    have hρ' : ((ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne'
    push_cast
    field_simp

end BandData

end FarTopology.ConformalBlocks

end
