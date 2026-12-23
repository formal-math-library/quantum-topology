/-
Clifford tori capped twice by one disc, as framed spheres.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink
import Canon.Lemmas.Manifold.HalfSpaceSphereModel
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Manifold.ImmersedSurface

/-!
# Folded Clifford spheres

In `ℂ × ℂ` the torus `|p| = |q| = 1` surgered along the circle `p = -1` with two parallel copies
of the disc `p = -1, |q| ≤ 1` is the image of the round sphere under an explicit map, folded the
more the closer the copies are.  A map which reads the torus by one local diffeomorphism and the
disc by another turns it into a framed immersed sphere.

## Main definitions

* `SimplyConnectedFour.foldPlane`: the fold, as a map of four-space.
* `SimplyConnectedFour.foldCore`: the folded sphere.
* `SimplyConnectedFour.capGlue`: the two local diffeomorphisms as one map.

## Main results

* `SimplyConnectedFour.eventually_foldCore_mem`: the folded spheres tend to the capped torus.
* `SimplyConnectedFour.eventually_exists_foldedSphere`: the framed immersed spheres.
-/

open Set Function Filter Topology Metric Manifold
open Manifold.HalfSpace.SphereModel (coord contMDiff_coord bijective_mfderiv_coord)
open scoped Manifold ContDiff Real

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Height and radius kept, the plane part stretched to the disc. -/
def foldCoord (t : ℝ) (y : EuclideanSpace ℝ (Fin 4)) : (ℝ × ℝ) × ℂ :=
  ((y 0, y 3), ((√(1 + t - y 3 ^ 2))⁻¹ : ℝ) * ⟨y 1, y 2⟩)

/-- The fold: height becomes the angle of the first factor. -/
def foldPlane (t : ℝ) (y : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ :=
  (polar (π * (1 - t)) (foldCoord t y).1, (foldCoord t y).2)

/-- The folded sphere. -/
def foldCore (t : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℂ × ℂ :=
  foldPlane t (coord (x, 0))

/-- The torus together with the disc which caps its circle at `-1`. -/
def cappedTorus : Set (ℂ × ℂ) :=
  sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 ∪ {(-1 : ℂ)} ×ˢ closedBall (0 : ℂ) 1

theorem isCompact_cappedTorus : IsCompact cappedTorus :=
  ((isCompact_sphere _ _).prod (isCompact_sphere _ _)).union
    (isCompact_singleton.prod (isCompact_closedBall _ _))

variable {t : ℝ}

/-- The folded sphere in coordinates. -/
theorem foldCore_apply (t : ℝ) (x : S2) :
    foldCore t x = (Complex.exp ((π * (1 - t) * (x : EuclideanSpace ℝ (Fin 3)) 2 : ℝ) * Complex.I),
      (((√(1 + t - (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2))⁻¹ : ℝ) : ℂ) *
        (⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ)) := by
  simp [foldCore, foldPlane, foldCoord, polar, coord,
    Manifold.HalfSpace.SphereModel.ambientCoord]

/-- The plane part of a point of the sphere. -/
theorem normSq_add_sq (x : S2) :
    Complex.normSq ⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩ +
      (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 3))
  rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
  rw [Complex.normSq_apply]
  linarith [h]

/-- The height of a point of the sphere. -/
theorem sq_height_le (x : S2) : (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 ≤ 1 := by
  linarith [normSq_add_sq x, Complex.normSq_nonneg
    ⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩]

/-- The folded sphere is embedded. -/
theorem injective_foldCore (ht : 0 < t) (ht' : t < 1) : Injective (foldCore t) := fun x y h => by
  rw [foldCore_apply, foldCore_apply, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have hn' := congrArg Complex.im hn
  simp at hn'
  set a := (x : EuclideanSpace ℝ (Fin 3)) 2 with hadef
  set b := (y : EuclideanSpace ℝ (Fin 3)) 2 with hbdef
  have ha := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_height_le x] : a * a ≤ 1)
  have hb := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_height_le y] : b * b ≤ 1)
  have hn0 : n = 0 := by
    have hlt : |(1 - t) * (a - b)| < 2 := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - t)]
      nlinarith [abs_sub a b, abs_nonneg (a - b)]
    have e : (n : ℝ) * 2 = (1 - t) * (a - b) := by
      refine mul_left_cancel₀ Real.pi_ne_zero ?_
      linarith
    rw [← e, abs_mul, abs_two] at hlt
    have : |(n : ℝ)| < 1 := by linarith
    rw [← Int.cast_abs] at this
    have h' : |n| < 1 := by exact_mod_cast this
    rw [abs_lt] at h'
    omega
  have hab : a = b := by
    subst hn0
    have : π * (1 - t) * (a - b) = 0 := by push_cast at hn'; linarith
    have := (mul_eq_zero.1 this).resolve_left
      (mul_ne_zero Real.pi_ne_zero (by linarith : 1 - t ≠ 0))
    linarith
  rw [← hab] at h2
  have hs : ((√(1 + t - a ^ 2))⁻¹ : ℝ) ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.2 (by linarith [sq_height_le x]))
  have h3 := Complex.ext_iff.1 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs) h2)
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [h3.1, h3.2, hab]

/-- The fold is a local diffeomorphism where it is defined. -/
theorem isLocalDiffeomorphAt_foldPlane (ht : t < 1) {y : EuclideanSpace ℝ (Fin 4)}
    (hy0 : y 0 ≠ 0) (hy : y 3 ^ 2 < 1 + t) :
    IsLocalDiffeomorphAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ (foldPlane t) y := by
  have hpos : ∀ᶠ w : EuclideanSpace ℝ (Fin 4) in 𝓝 y, 0 < 1 + t - w 3 ^ 2 :=
    ((continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.pow 2)
      ).continuousAt).eventually_const_lt (show 0 < 1 + t - y 3 ^ 2 by linarith)
  let inv : (ℝ × ℝ) × ℂ → EuclideanSpace ℝ (Fin 4) := fun z =>
    WithLp.toLp 2 ![z.1.1, √(1 + t - z.1.2 ^ 2) * z.2.re, √(1 + t - z.1.2 ^ 2) * z.2.im, z.1.2]
  have hcd : ∀ w : EuclideanSpace ℝ (Fin 4), 0 < 1 + t - w 3 ^ 2 →
      ContDiffAt ℝ ∞ (foldCoord t) w := fun w hw => by
    have hp : ∀ i, ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 4) => v i) w := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
    refine ((hp 0).prodMk (hp 3)).prodMk (ContDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp
      w ((((contDiffAt_const.sub ((hp 3).pow 2)).sqrt hw.ne').inv
        (Real.sqrt_ne_zero'.2 hw)))) ?_)
    exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp w ((hp 1).prodMk (hp 2))
  have hinv : ∀ᶠ w in 𝓝 y, inv (foldCoord t w) = w := hpos.mono fun w hw => by
    have hs := Real.sqrt_ne_zero'.2 hw
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [inv, foldCoord, hs]
  have hinvd : DifferentiableAt ℝ inv (foldCoord t y) := by
    have hs : DifferentiableAt ℝ (fun z : (ℝ × ℝ) × ℂ => √(1 + t - z.1.2 ^ 2)) (foldCoord t y) :=
      ((differentiableAt_const _).sub ((differentiableAt_fst.snd).pow 2)).sqrt
        (show 1 + t - y 3 ^ 2 ≠ 0 by linarith)
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    · exact differentiableAt_fst.fst
    · exact hs.mul (Complex.reCLM.differentiableAt.comp _ differentiableAt_snd)
    · exact hs.mul (Complex.imCLM.differentiableAt.comp _ differentiableAt_snd)
    · exact differentiableAt_fst.snd
  have hd := ((hcd y hpos.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
  have hinj : Injective (fderiv ℝ (foldCoord t) y) := by
    have hid := ((hinvd.hasFDerivAt.comp y hd).congr_of_eventuallyEq
      (hinv.mono fun w hw => hw.symm)).unique (hasFDerivAt_id y)
    intro v w e
    have hv := congrArg (fun L : _ →L[ℝ] EuclideanSpace ℝ (Fin 4) => L v) hid
    have hw := congrArg (fun L : _ →L[ℝ] EuclideanSpace ℝ (Fin 4) => L w) hid
    exact hv.symm.trans ((congrArg (fderiv ℝ inv (foldCoord t y)) e).trans hw)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = Module.finrank ℝ ((ℝ × ℝ) × ℂ) := by
    simp [Complex.finrank_real_complex]
  have h1 : IsLocalDiffeomorphAt (𝓡 4) 𝓘(ℝ, (ℝ × ℝ) × ℂ) ∞ (foldCoord t) y :=
    isLocalDiffeomorphAt_of_hasFDerivAt_bijective (hpos.mono hcd) hd
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
        (f := (fderiv ℝ (foldCoord t) y).toLinearMap)).1 hinj⟩
  have hc : π * (1 - t) ≠ 0 := mul_ne_zero Real.pi_ne_zero (by linarith)
  have hp2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (polar (π * (1 - t))) (y 0, y 3) :=
    isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Eventually.of_forall fun _ => (contDiff_polar _).contDiffAt) (hasFDerivAt_polar _ _)
      (bijective_polarFDeriv hc hy0)
  have hq := hp2.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph (foldCoord t y).2)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, ← modelWithCornersSelf_prod,
    chartedSpaceSelf_prod] at hq
  exact IsLocalDiffeomorphAt.comp (g := Prod.map (polar (π * (1 - t))) id) _ _ h1 hq

/-- **The folded spheres tend to the capped torus.** -/
theorem eventually_foldCore_mem {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hL : cappedTorus ⊆ U) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, foldCore t x ∈ U := by
  obtain ⟨δ, hδ, hδU⟩ := isCompact_cappedTorus.exists_thickening_subset_open hU hL
  have hlim : Tendsto (fun t : ℝ => π * (√t + t)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ => π * (√t + t) := by fun_prop
    exact ((hc.tendsto' 0 0 (by simp))).mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually (Iio_mem_nhds hδ), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with t htδ (ht : 0 < t) ht1 x
  refine hδU (mem_thickening_iff.2 ?_)
  rw [foldCore_apply]
  set a := (x : EuclideanSpace ℝ (Fin 3)) 2
  set u : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩
  set p := Complex.exp ((π * (1 - t) * a : ℝ) * Complex.I) with hp
  set q : ℂ := ((√(1 + t - a ^ 2))⁻¹ : ℝ) * u with hq
  have hsq : ‖u‖ ^ 2 + a ^ 2 = 1 := by rw [Complex.sq_norm]; exact normSq_add_sq x
  set w := 1 - a ^ 2 with hw
  have hw0 : 0 ≤ w := by linarith [sq_height_le x]
  have hs : 0 < 1 + t - a ^ 2 := by linarith
  have hq2 : ‖q‖ ^ 2 = w / (t + w) := by
    rw [hq, norm_mul, Complex.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt hs.le, show ‖u‖ ^ 2 = w by linarith, show 1 + t - a ^ 2 = t + w by linarith]
    ring
  have hqle : ‖q‖ ≤ 1 := by
    have : ‖q‖ ^ 2 ≤ 1 := by rw [hq2, div_le_one (by linarith)]; linarith
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 this
  rcases le_or_gt √t w with hwt | hwt
  · -- near the torus
    have hne : q ≠ 0 := fun h => by
      rw [h, norm_zero] at hq2
      have : 0 < w := (Real.sqrt_pos.2 ht).trans_le hwt
      have : 0 < w / (t + w) := by positivity
      linarith
    refine ⟨(p, (‖q‖⁻¹ : ℝ) • q), Or.inl
      ⟨mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _), by simp [hne]⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm,
      show q - (‖q‖⁻¹ : ℝ) • q = (1 - ‖q‖⁻¹) • q by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, ← abs_norm q, ← abs_mul, abs_norm, sub_mul, one_mul,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
    have h1 : 1 - ‖q‖ ≤ √t := by
      have h2 : 1 - ‖q‖ ^ 2 = t / (t + w) := by
        rw [hq2]; field_simp; ring
      have h3 : t / (t + w) ≤ √t := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [Real.sq_sqrt ht.le, Real.sqrt_nonneg t]
      nlinarith [norm_nonneg q]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    nlinarith [Real.two_le_pi, Real.sqrt_nonneg t, htδ]
  · -- near the cap
    refine ⟨(-1, q), Or.inr ⟨rfl, by simpa using hqle⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, hp]
    have key : ∀ α : ℝ, ‖Complex.exp ((α : ℂ) * Complex.I) - (-1)‖ ≤ |α - π| ∧
        ‖Complex.exp ((α : ℂ) * Complex.I) - (-1)‖ ≤ |α + π| := fun α => by
      constructor
      · have e : Complex.exp ((α : ℂ) * Complex.I) =
            -Complex.exp (Complex.I * ((α - π : ℝ) : ℂ)) := by
          rw [show Complex.I * ((α - π : ℝ) : ℂ) = (α : ℂ) * Complex.I - π * Complex.I by
            push_cast; ring, Complex.exp_sub, Complex.exp_pi_mul_I]
          ring
        rw [e, show -Complex.exp (Complex.I * ((α - π : ℝ) : ℂ)) - -1 =
          -(Complex.exp (Complex.I * ((α - π : ℝ) : ℂ)) - 1) by ring, norm_neg]
        exact Real.norm_exp_I_mul_ofReal_sub_one_le
      · have e : Complex.exp ((α : ℂ) * Complex.I) =
            -Complex.exp (Complex.I * ((α + π : ℝ) : ℂ)) := by
          rw [show Complex.I * ((α + π : ℝ) : ℂ) = (α : ℂ) * Complex.I + π * Complex.I by
            push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
          ring
        rw [e, show -Complex.exp (Complex.I * ((α + π : ℝ) : ℂ)) - -1 =
          -(Complex.exp (Complex.I * ((α + π : ℝ) : ℂ)) - 1) by ring, norm_neg]
        exact Real.norm_exp_I_mul_ofReal_sub_one_le
    have ha2 : a ^ 2 ≤ 1 := sq_height_le x
    have hsmall : ∀ b : ℝ, 0 ≤ b → b ^ 2 = a ^ 2 → |π * (1 - t) * b - π| ≤ π * (√t + t) := by
      intro b hb hb2
      have hb1 : b ≤ 1 := (sq_le_one_iff₀ hb).1 (by linarith)
      have hb3 : 1 - b ≤ w := by nlinarith
      have h4 : 0 ≤ 1 - (1 - t) * b ∧ 1 - (1 - t) * b ≤ √t + t :=
        ⟨by nlinarith [mul_nonneg ht.le hb], by nlinarith [mul_le_mul_of_nonneg_left hb1 ht.le]⟩
      rw [show π * (1 - t) * b - π = -(π * (1 - (1 - t) * b)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg Real.pi_nonneg h4.1)]
      exact mul_le_mul_of_nonneg_left h4.2 Real.pi_nonneg
    refine lt_of_le_of_lt ?_ htδ
    rcases le_total 0 a with ha | ha
    · exact (key _).1.trans (hsmall a ha rfl)
    · refine (key _).2.trans (le_of_eq_of_le ?_ (hsmall (-a) (by linarith) (by ring)))
      rw [← abs_neg (π * (1 - t) * a + π)]
      ring_nf

section Glue

variable {M : Type*} {ρ : ℝ} {K e : ℂ × ℂ → M}

/-- `K` over the disc of radius `ρ` of the second factor, `e` outside. -/
def capGlue (ρ : ℝ) (K e : ℂ × ℂ → M) (z : ℂ × ℂ) : M :=
  if ‖z.2‖ < ρ then K z else e z

/-- On the overlap the map is either. -/
theorem capGlue_of_eqOn {W : Set (ℂ × ℂ)} (h : EqOn K e W) {z : ℂ × ℂ} (hz : z ∈ W) :
    capGlue ρ K e z = e z := by
  unfold capGlue
  split_ifs
  exacts [h hz, rfl]

variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- The glued map is a local diffeomorphism near the capped torus. -/
theorem isLocalDiffeomorphAt_capGlue (hρ : ρ < 1) {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    (hWE : EqOn K e W) (hWm : ∀ q : ℂ, ‖q‖ = ρ → ((-1 : ℂ), q) ∈ W)
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e)
    (hK : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ K) {z : ℂ × ℂ} (hz : z ∈ cappedTorus) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (capGlue ρ K e) z := by
  rcases lt_trichotomy ‖z.2‖ ρ with h | h | h
  · exact isLocalDiffeomorphAt_congr_of_eventuallyEq (hK z) (((continuous_snd.norm.continuousAt
      ).eventually_lt_const h).mono fun w hw => (if_pos hw).symm)
  · rcases hz with ⟨-, h1⟩ | ⟨h0, h1⟩
    · rw [mem_sphere_zero_iff_norm] at h1
      linarith
    · obtain ⟨z₁, z₂⟩ := z
      obtain rfl : z₁ = -1 := h0
      exact isLocalDiffeomorphAt_congr_of_eventuallyEq (he _) (eventually_of_mem
        (hW.mem_nhds (hWm z₂ h))
        fun w hw => (capGlue_of_eqOn hWE hw).symm)
  · exact isLocalDiffeomorphAt_congr_of_eventuallyEq (he z) (((continuous_snd.norm.continuousAt
      ).eventually_const_lt h).mono fun w hw => (if_neg (not_lt.2 hw.le)).symm)

variable [T2Space M] [IsManifold (𝓡∂ 4) ∞ M]

omit [T2Space M] in
/-- **Framed spheres.**  A map which is a local diffeomorphism on the capped torus carries the
folded spheres whose images have only transverse double points to framed immersed spheres near its
image. -/
theorem eventually_exists_foldedSphere {Γ : ℂ × ℂ → M}
    (hd : ∀ z ∈ cappedTorus, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Γ z)
    (hint : ∀ m : M, (𝓡∂ 4).IsInteriorPoint m) {U : Set M} (hU : IsOpen U)
    (hΓU : MapsTo Γ cappedTorus U) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), HasTransverseDoublePointsOn (𝓡 2) (fun x => Γ (foldCore t x)) univ →
      ∃ g : FramedImmersedSphere M,
        g.core = (fun x => Γ (foldCore t x)) ∧ range g.toFun ⊆ U := by
  have hcont : ∀ z ∈ cappedTorus, ContinuousAt Γ z := fun z hz =>
    (hd z hz).contMDiffAt.continuousAt
  set D : Set (ℂ × ℂ) := {z | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Γ z}
  have hD : IsOpen D := isOpen_iff_mem_nhds.2 fun z ⟨φ, hzφ, hφ⟩ =>
    mem_of_superset (φ.open_source.mem_nhds hzφ) fun w hw => ⟨φ, hw, hφ⟩
  set V := interior (D ∩ Γ ⁻¹' U)
  have hLV : cappedTorus ⊆ V := fun z hz => mem_interior_iff_mem_nhds.2
    (inter_mem (hD.mem_nhds (hd z hz)) ((hcont z hz).preimage_mem_nhds (hU.mem_nhds (hΓU hz))))
  filter_upwards [eventually_foldCore_mem isOpen_interior hLV, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with t ht (ht0 : 0 < t) (ht1 : t < 1) hdp
  set G : S2 × EuclideanSpace ℝ (Fin 2) → M := fun p => Γ (foldPlane t (coord p))
  have hc0 : ∀ x : S2, coord (x, (0 : EuclideanSpace ℝ (Fin 2))) 0 ≠ 0 ∧
      coord (x, (0 : EuclideanSpace ℝ (Fin 2))) 3 ^ 2 < 1 + t := fun x => by
    simp only [coord, Manifold.HalfSpace.SphereModel.ambientCoord]
    refine ⟨by simp, ?_⟩
    simp
    linarith [sq_height_le x]
  have hmem : ∀ x : S2, foldCore t x ∈ D ∧ Γ (foldCore t x) ∈ U := fun x =>
    (interior_subset (ht x) :)
  have hGd : ∀ x : S2, IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ G (x, 0) := fun x =>
    IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞)
        (by simp) BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun p => contMDiff_coord p) (bijective_mfderiv_coord (x, 0)))
      (IsLocalDiffeomorphAt.comp _ _
        (isLocalDiffeomorphAt_foldPlane ht1 (hc0 x).1 (hc0 x).2) (hmem x).1)
  obtain ⟨u, w, -, hwo, hu, hw0, huw⟩ := generalized_tube_lemma (isCompact_univ (X := S2))
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin 2))))
    (isOpen_interior (s := {p | IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ G p} ∩
      G ⁻¹' U))
    (by
      rintro ⟨x, v⟩ ⟨-, rfl : v = 0⟩
      refine mem_interior_iff_mem_nhds.2 (inter_mem ?_ ?_)
      · obtain ⟨φ, hx, hφ⟩ := hGd x
        exact mem_of_superset (φ.open_source.mem_nhds hx) fun p hp => ⟨φ, hp, hφ⟩
      · exact (hGd x).contMDiffAt.continuousAt.preimage_mem_nhds (hU.mem_nhds (hmem x).2))
  obtain ⟨r, hr, hrw⟩ := Metric.mem_nhds_iff.1 (hwo.mem_nhds (hw0 rfl))
  let τ : S2 × EuclideanSpace ℝ (Fin 2) → S2 × EuclideanSpace ℝ (Fin 2) :=
    Prod.map id (HandleCalculus.Wall.squash r)
  have hτ : ∀ p, IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ G (τ p) ∧ G (τ p) ∈ U :=
    fun p => (interior_subset (huw (mk_mem_prod (hu (mem_univ p.1)) (hrw (mem_ball_zero_iff.2
      (HandleCalculus.Wall.norm_squash_lt hr p.2))))) :)
  have hl : ∀ p, IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ (G ∘ τ) p := fun p =>
    IsLocalDiffeomorphAt.comp _ _ (((Diffeomorph.refl (𝓡 2) S2 ∞).isLocalDiffeomorph p.1).prodMap
      (HandleCalculus.Wall.isLocalDiffeomorph_squash hr p.2)) (hτ p).1
  have hcore : (fun x => (G ∘ τ) (x, 0)) = fun x => Γ (foldCore t x) := funext fun x => by
    show G (x, HandleCalculus.Wall.squash r 0) = _
    rw [HandleCalculus.Wall.squash_zero]
    rfl
  refine ⟨⟨G ∘ τ, fun p => (hl p).contMDiffAt,
    fun p => ((hl p).mfderivToContinuousLinearEquiv (by simp)).bijective, fun p => hint _,
    hcore ▸ hdp⟩, hcore, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (hτ p).2

end Glue

end SimplyConnectedFour
