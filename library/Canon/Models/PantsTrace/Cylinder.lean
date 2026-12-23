import Canon.Models.PantsTrace.Header
import Canon.Models.PantsTrace.Cylinder.Radius

open Set Function Metric Topology Manifold PlaneCircles
open scoped Manifold ContDiff

noncomputable section

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "HM" => ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)
local notation "t₀" => (Subtype.mk 0 (Iff.mpr left_mem_Icc zero_le_one) : Icc (0 : ℝ) 1)
local notation "t₁" => (Subtype.mk 1 (Iff.mpr right_mem_Icc zero_le_one) : Icc (0 : ℝ) 1)

namespace PantsTrace

/-- The four corners `S(S⁰ × S⁰)` of the top edge, in `Σ₁`. -/
def cylCorners : Set (sigmaCircles 1) := sMap '' (univ ×ˢ sphere 0 1)

/-- `Σ₁ × I` minus the four corners at `t = 1`: where the cylinder is a smooth immersion. -/
def cylSmoothSet : Set (sigmaCircles 1 × Icc (0 : ℝ) 1) := {z | z.2 = t₁ → z.1 ∉ cylCorners}

/-- The corners form a closed set (a compact image). -/
theorem isClosed_cylCorners : IsClosed cylCorners :=
  ((isCompact_univ.prod (isCompact_sphere 0 1)).image contMDiff_sMap.continuous).isClosed

/-- The smoothness set is open. -/
theorem isOpen_cylSmoothSet : IsOpen cylSmoothSet := by
  have : cylSmoothSet = (cylCorners ×ˢ {t₁})ᶜ := by
    ext z
    simp only [cylSmoothSet, mem_ofPred_eq, mem_compl_iff, mem_prod, mem_singleton_iff]
    tauto
  rw [this]
  exact (isClosed_cylCorners.prod isClosed_singleton).isOpen_compl

section Atlas

variable [ChartedSpace HM Pants] [IsManifold (𝓑 1) ∞ Pants]

omit [IsManifold (𝓑 1) ∞ Pants] in
/-- The inclusion `Pants → ℝ²` is differentiable, by the bridge. -/
theorem mdifferentiableAt_val (hB : PantsBridge) (p : Pants) :
    MDifferentiableAt (𝓑 1) 𝓘(ℝ, E2) (Subtype.val : Pants → E2) p := by
  have h := (hB.1 (𝓑 1) (id : Pants → Pants) univ p).1 contMDiffWithinAt_id
  exact (contMDiffWithinAt_univ.1 h).mdifferentiableAt (by decide)

def pantsCylOfPlanar (hB : PantsBridge) (g : sigmaCircles 1 × Icc (0 : ℝ) 1 → E2)
    (hmem : ∀ z, g z ∈ pantsSet) (hcont : Continuous g) (hinj : Injective g)
    (hsm : ContMDiffOn (𝓑 1) 𝓘(ℝ, E2) ∞ g cylSmoothSet)
    (hder : ∀ z ∈ cylSmoothSet, Injective (mfderiv (𝓑 1) 𝓘(ℝ, E2) g z))
    (h0 : ∀ x, g (x, t₀) = inclInAmb x.1) (h1 : ∀ x, g (x, t₁) = cylTopAmb x.1)
    (hr : range g = cylRange) : PantsCyl where
  cyl z := ⟨g z, hmem z⟩
  continuous_cyl := hcont.subtype_mk hmem
  injective_cyl _ _ h := hinj (congrArg Subtype.val h)
  contMDiffOn_cyl z hz := (hB.1 (𝓑 1) _ _ z).2 (hsm z hz)
  mfderiv_cyl z hz := by
    have hcyl : MDifferentiableAt (𝓑 1) (𝓑 1) (fun z => (⟨g z, hmem z⟩ : Pants)) z := by
      have hs : ContMDiffWithinAt (𝓑 1) (𝓑 1) ∞ (fun z => (⟨g z, hmem z⟩ : Pants))
          cylSmoothSet z := (hB.1 (𝓑 1) _ _ z).2 (hsm z hz)
      exact (hs.contMDiffAt (isOpen_cylSmoothSet.mem_nhds hz)).mdifferentiableAt (by decide)
    have hc := mfderiv_comp z (mdifferentiableAt_val hB _) hcyl
    have hg := hder z hz
    have e : (Subtype.val ∘ fun z => (⟨g z, hmem z⟩ : Pants)) = g := rfl
    rw [← e, hc, ContinuousLinearMap.coe_comp] at hg
    exact hg.of_comp
  cyl_zero x := by
    have hm : inclInAmb x.1 ∈ pantsSet := h0 x ▸ hmem _
    exact Subtype.ext ((h0 x).trans (toPants_val hm).symm)
  cyl_one x := by
    have hm : cylTopAmb x.1 ∈ pantsSet := h1 x ▸ hmem _
    exact Subtype.ext ((h1 x).trans (toPants_val hm).symm)
  range_cyl := hr

end Atlas

/-- The point `r (cos φ, sin φ)`. -/
def polarPt (r φ : ℝ) : E2 := pt (r * Real.cos φ) (r * Real.sin φ)

/-- The norm of `polarPt r φ` is `r` for `r ≥ 0`. -/
theorem norm_polarPt {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) : ‖polarPt r φ‖ = r := by
  have h : ‖polarPt r φ‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_coords]
    simp only [polarPt, pt_zero, pt_one]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ
  exact (sq_eq_sq₀ (norm_nonneg _) hr).1 h

/-- Polar coordinates are unique: equal radii, angles equal modulo `2π`. -/
theorem polarPt_inj {r r' φ φ' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : polarPt r φ = polarPt r' φ') : r = r' ∧ ∃ k : ℤ, φ' = φ + k * (2 * Real.pi) := by
  have hrr : r = r' := by
    rw [← norm_polarPt hr.le φ, ← norm_polarPt hr'.le φ', h]
  subst hrr
  have h0 := congrArg (fun w : E2 => w 0) h
  have h1 := congrArg (fun w : E2 => w 1) h
  simp only [polarPt, pt_zero, pt_one] at h0 h1
  have hc : Real.cos φ = Real.cos φ' := mul_left_cancel₀ hr.ne' h0
  have hs : Real.sin φ = Real.sin φ' := mul_left_cancel₀ hr.ne' h1
  have hcos : Real.cos (φ' - φ) = 1 := by
    rw [Real.cos_sub, ← hc, ← hs]; linear_combination Real.sin_sq_add_cos_sq φ
  obtain ⟨k, hk⟩ := Real.cos_eq_one_iff _ |>.1 hcos
  exact ⟨rfl, k, by linarith⟩

/-- A map with `f (x + 2π) = f x + c` shifts by `k c` under `x ↦ x + 2π k`. -/
theorem shift_int {f : ℝ → ℝ} {c : ℝ} (hf : ∀ x, f (x + 2 * Real.pi) = f x + c) (x : ℝ)
    (k : ℤ) : f (x + k * (2 * Real.pi)) = f x + k * c := by
  induction k using Int.induction_on with
  | zero => simp only [Int.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    have := hf (x + n * (2 * Real.pi))
    push_cast at ih ⊢
    rw [show x + (n + 1) * (2 * Real.pi) = x + n * (2 * Real.pi) + 2 * Real.pi by ring, this,
      ih]
    ring
  | pred n ih =>
    have := hf (x + (-(n : ℝ) - 1) * (2 * Real.pi))
    push_cast at ih ⊢
    rw [show x + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = x + -(n : ℝ) * (2 * Real.pi) by
      ring, ih] at this
    linarith

/-- The polar data of the cylinder: the angle `Φ θ t` of the point over `(3, 0) + e^{iθ}` at
time `t`, and the radial profile `ρ φ t`, with the radius `radF (ρ φ t) t`. -/
structure PolarData where
  /-- The angle. -/
  Φ : ℝ → ℝ → ℝ
  /-- The radial profile. -/
  ρ : ℝ → ℝ → ℝ
  Φ_periodic : ∀ θ t, Φ (θ + 2 * Real.pi) t = Φ θ t + 2 * Real.pi
  Φ_strictMono : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun θ => Φ θ t
  Φ_continuous : ∀ t ∈ Icc (0 : ℝ) 1, Continuous fun θ => Φ θ t
  ρ_periodic : ∀ φ t, ρ (φ + 2 * Real.pi) t = ρ φ t
  ρ_antitoneOn : ∀ φ, AntitoneOn (ρ φ) (Icc 0 1)
  ρ_continuousOn : ∀ φ, ContinuousOn (ρ φ) (Icc 0 1)
  ρ_lt : ∀ φ, ∀ t ∈ Icc (0 : ℝ) 1, ρ φ t < R
  ρ_pos : ∀ φ, ∀ t ∈ Icc (0 : ℝ) 1, 0 < ρ φ t

namespace PolarData

variable (P : PolarData)

/-- The radius at angle `φ` and time `t`. -/
def rad (φ t : ℝ) : ℝ := radF (P.ρ φ t) t

/-- The cylinder in the angle `θ` of `Σ₁` and the time `t`. -/
def cylθ (θ t : ℝ) : E2 := polarPt (P.rad (P.Φ θ t) t) (P.Φ θ t)

/-- The radial profile is `2π`-periodic for every integer multiple. -/
theorem ρ_shift (φ t : ℝ) (k : ℤ) : P.ρ (φ + k * (2 * Real.pi)) t = P.ρ φ t := by
  have := shift_int (f := fun φ => P.ρ φ t) (c := 0)
    (fun φ => (P.ρ_periodic φ t).trans (add_zero _).symm) φ k
  rw [mul_zero, add_zero] at this
  exact this

/-- The radius is positive. -/
theorem rad_pos (φ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < P.rad φ t := by
  have h1 := P.ρ_pos φ t ht
  have hR : (0 : ℝ) < R := by norm_num [R]
  simp only [rad, radF]
  rcases ht.2.lt_or_eq with h | h
  · nlinarith [ht.1]
  · subst h; linarith

/-- The radius is strictly antitone in `t`. -/
theorem rad_strictAntiOn (φ : ℝ) : StrictAntiOn (P.rad φ) (Icc 0 1) :=
  radF_strictAntiOn (P.ρ_antitoneOn φ) (P.ρ_lt φ)

/-- The cylinder is injective on `[0, 2π) × [0, 1]`. -/
theorem cylθ_injOn {θ θ' t t' : ℝ} (hθ : θ ∈ Ico 0 (2 * Real.pi))
    (hθ' : θ' ∈ Ico 0 (2 * Real.pi)) (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : P.cylθ θ t = P.cylθ θ' t') : θ = θ' ∧ t = t' := by
  obtain ⟨hr, k, hk⟩ := polarPt_inj (P.rad_pos _ ht) (P.rad_pos _ ht') h
  have hρ : P.rad (P.Φ θ' t') t' = P.rad (P.Φ θ t) t' := by
    simp only [rad]; rw [hk, P.ρ_shift]
  have htt : t = t' := (P.rad_strictAntiOn (P.Φ θ t)).injOn ht ht' (hr.trans hρ)
  subst htt
  have hsh := shift_int (f := fun θ => P.Φ θ t) (P.Φ_periodic · t) θ k
  beta_reduce at hsh
  have hθθ : θ' = θ + k * (2 * Real.pi) := (P.Φ_strictMono t ht).injective (hk.trans hsh.symm)
  have hpi := Real.pi_pos
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hθ.1, hθ'.2]
    have h2 : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [hθ.2, hθ'.1]
    have h3 : (k : ℝ) < 1 := by nlinarith
    have h4 : (-1 : ℝ) < k := by nlinarith
    have h5 : k < 1 := by exact_mod_cast h3
    have h6 : -1 < k := by exact_mod_cast h4
    omega
  subst hk0
  exact ⟨by simp only [Int.cast_zero, zero_mul, add_zero] at hθθ; exact hθθ.symm, rfl⟩

/-- For each time, every direction is reached once over `[0, 2π)`. -/
theorem exists_Φ_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (φ : ℝ) :
    ∃ θ ∈ Ico 0 (2 * Real.pi), ∃ k : ℤ, P.Φ θ t = φ + k * (2 * Real.pi) := by
  have hp : 0 < 2 * Real.pi := by positivity
  set φ' := toIcoMod hp (P.Φ 0 t) φ
  have hmem := toIcoMod_mem_Ico hp (P.Φ 0 t) φ
  have hΦ2 : P.Φ (2 * Real.pi) t = P.Φ 0 t + 2 * Real.pi := by
    simpa only [zero_add] using P.Φ_periodic 0 t
  obtain ⟨θ, hθ, hθe⟩ := intermediate_value_Icc hp.le (P.Φ_continuous t ht).continuousOn
    ⟨hmem.1, by rw [hΦ2]; exact hmem.2.le⟩
  refine ⟨θ, ⟨hθ.1, lt_of_le_of_ne hθ.2 ?_⟩, -(toIcoDiv hp (P.Φ 0 t) φ), ?_⟩
  · rintro rfl; beta_reduce at hθe; rw [hΦ2] at hθe; linarith [hmem.2]
  · beta_reduce at hθe; rw [hθe, toIcoMod]; push_cast; rw [zsmul_eq_mul]; ring

/-- Along each direction `φ`, the cylinder sweeps the radii `[ρ φ 1, R]` exactly. -/
theorem exists_cylθ_eq {φ r : ℝ} (hr : r ∈ Icc (P.ρ φ 1) R) :
    ∃ θ ∈ Ico 0 (2 * Real.pi), ∃ t ∈ Icc (0 : ℝ) 1, P.cylθ θ t = polarPt r φ := by
  rw [← radF_image (P.ρ_antitoneOn φ) (P.ρ_lt φ) (P.ρ_continuousOn φ)] at hr
  obtain ⟨t, ht, hrt⟩ := hr
  obtain ⟨θ, hθ, k, hk⟩ := P.exists_Φ_eq ht φ
  refine ⟨θ, hθ, t, ht, ?_⟩
  have hρ : P.rad (P.Φ θ t) t = r := by
    simp only [rad]; rw [hk, P.ρ_shift, ← hrt]
  simp only [cylθ, polarPt]
  rw [hρ, hk, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- At `t = 0` the cylinder is the incoming end, once `Φ θ 0 = θ - π/2`. -/
theorem cylθ_zero (hΦ0 : ∀ θ, P.Φ θ 0 = θ - Real.pi / 2) (θ : ℝ) :
    P.cylθ θ 0 = inclInAmb (circPt θ) := by
  simp only [cylθ, rad, radF, hΦ0, polarPt, inclInAmb, circPt, pt_zero, pt_one,
    Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  congr 1 <;> ring_nf

/-- At `t = 1` the cylinder is the top edge, given the polar form of the top edge. -/
theorem cylθ_one (hΦ1 : ∀ θ, P.Φ θ 1 = ψK θ) (hρ1 : ∀ φ, P.ρ φ 1 = ρK φ)
    (hTop : ∀ θ, polarPt (ρK (ψK θ)) (ψK θ) = cylTopAmb (circPt θ)) (θ : ℝ) :
    P.cylθ θ 1 = cylTopAmb (circPt θ) := by
  rw [← hTop θ]
  simp only [cylθ, rad, radF, hΦ1, hρ1, sub_self, zero_mul, zero_add, one_mul]

/-- The sweep is within `[ρ φ 1, R]` along the direction `φ = Φ θ t`. -/
theorem rad_mem {θ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.rad (P.Φ θ t) t ∈ Icc (P.ρ (P.Φ θ t) 1) R := by
  rw [← radF_image (P.ρ_antitoneOn _) (P.ρ_lt _) (P.ρ_continuousOn _)]
  exact ⟨t, ht, rfl⟩

end PolarData

/-- Polar data from an angle `Φ` with the smoothed radial profile `ρS`. -/
def PolarData.ofAngle (Φ : ℝ → ℝ → ℝ)
    (hper : ∀ θ t, Φ (θ + 2 * Real.pi) t = Φ θ t + 2 * Real.pi)
    (hmono : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun θ => Φ θ t)
    (hcont : ∀ t ∈ Icc (0 : ℝ) 1, Continuous fun θ => Φ θ t) : PolarData where
  Φ := Φ
  ρ := ρS
  Φ_periodic := hper
  Φ_strictMono := hmono
  Φ_continuous := hcont
  ρ_periodic := ρS_periodic
  ρ_antitoneOn := ρS_antitoneOn
  ρ_continuousOn φ := (ρS_continuous φ).continuousOn
  ρ_lt _ _ ht := ρS_lt_R ht
  ρ_pos _ _ ht := ρS_pos ht

/-- The angle `θ ∈ [0, 2π)` of `q` about `(3, 0)`. -/
def θOf (q : E2) : ℝ := toIcoMod Real.two_pi_pos 0 (Complex.arg ⟨q 0 - 3, q 1⟩)

/-- `θOf q` lies in `[0, 2π)`. -/
theorem θOf_mem (q : E2) : θOf q ∈ Ico 0 (2 * Real.pi) := by
  have := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg ⟨q 0 - 3, q 1⟩)
  rwa [zero_add] at this

/-- On the circle about `(3, 0)`, `q = (3, 0) + e^{i θOf q}`. -/
theorem circPt_θOf {q : E2} (hq : (q 0 - 3) ^ 2 + q 1 ^ 2 = 1) : circPt (θOf q) = q := by
  set z : ℂ := ⟨q 0 - 3, q 1⟩ with hzdef
  have hn : ‖z‖ = 1 := by
    have h2 : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      show (q 0 - 3) * (q 0 - 3) + q 1 * q 1 = 1
      linear_combination hq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (h2.trans (one_pow 2).symm)
  have hz : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hc := Complex.cos_arg hz
  have hs := Complex.sin_arg z
  rw [hn, div_one] at hc hs
  have e : θOf q = Complex.arg z - toIcoDiv Real.two_pi_pos 0 (Complex.arg z) * (2 * Real.pi) := by
    rw [θOf, toIcoMod, zsmul_eq_mul]
  refine ext2 ?_ ?_
  · rw [circPt, pt_zero, e, Real.cos_sub_int_mul_two_pi, hc]
    show 3 + (q 0 - 3) = q 0
    ring
  · rw [circPt, pt_one, e, Real.sin_sub_int_mul_two_pi, hs]

/-- Two angles of `[0, 2π)` that differ by a multiple of `2π` are equal. -/
theorem eq_of_Ico_of_eq_add {θ θ' : ℝ} (hθ : θ ∈ Ico 0 (2 * Real.pi))
    (hθ' : θ' ∈ Ico 0 (2 * Real.pi)) {k : ℤ} (h : θ' = θ + k * (2 * Real.pi)) : θ = θ' := by
  have hpi := Real.pi_pos
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hθ.1, hθ'.2]
    have h2 : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [hθ.2, hθ'.1]
    have h3 : (k : ℝ) < 1 := by nlinarith
    have h4 : (-1 : ℝ) < k := by nlinarith
    have h5 : k < 1 := by exact_mod_cast h3
    have h6 : -1 < k := by exact_mod_cast h4
    omega
  subst hk0
  rw [h, Int.cast_zero, zero_mul, add_zero]

/-- `θ ↦ (3, 0) + e^{iθ}` is injective on `[0, 2π)`. -/
theorem circPt_injOn {θ θ' : ℝ} (hθ : θ ∈ Ico 0 (2 * Real.pi))
    (hθ' : θ' ∈ Ico 0 (2 * Real.pi)) (h : circPt θ = circPt θ') : θ = θ' := by
  have h0 := congrArg (fun w : E2 => w 0) h
  have h1 := congrArg (fun w : E2 => w 1) h
  simp only [circPt, pt_zero, pt_one] at h0 h1
  have hp : polarPt 1 θ = polarPt 1 θ' := by
    refine ext2 ?_ ?_
    · simp only [polarPt, pt_zero]; linarith
    · simp only [polarPt, pt_one]; rw [h1]
  obtain ⟨-, k, hk⟩ := polarPt_inj one_pos one_pos hp
  exact eq_of_Ico_of_eq_add hθ hθ' hk

/-- The point `(3, 0) + e^{iθ}` lies on `Σ₁`. -/
theorem circPt_mem (θ : ℝ) : circPt θ ∈ circlesSet 1 := by
  refine mem_circlesSet_iff.2 ⟨1, le_rfl, le_rfl, ?_⟩
  simp only [circPt, pt_zero, pt_one, Nat.cast_one, mul_one]
  linear_combination Real.sin_sq_add_cos_sq θ

/-- `θOf` inverts `circPt` on `[0, 2π)`. -/
theorem θOf_circPt {θ : ℝ} (hθ : θ ∈ Ico 0 (2 * Real.pi)) : θOf (circPt θ) = θ :=
  circPt_injOn (θOf_mem _) hθ (circPt_θOf (circ1 ⟨circPt θ, circPt_mem θ⟩))

namespace PolarData

variable (P : PolarData)

/-- The planar cylinder on `Σ₁ × I`. -/
def cylS1 (z : sigmaCircles 1 × Icc (0 : ℝ) 1) : E2 := P.cylθ (θOf z.1.1) z.2.1

/-- The planar cylinder is injective. -/
theorem cylS1_injective : Injective P.cylS1 := by
  intro z z' h
  obtain ⟨h1, h2⟩ := P.cylθ_injOn (θOf_mem _) (θOf_mem _) z.2.2 z'.2.2 h
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext h2)
  rw [← circPt_θOf (circ1 z.1), ← circPt_θOf (circ1 z'.1), h1]

/-- At `t = 0` the planar cylinder is the incoming end. -/
theorem cylS1_zero (hΦ0 : ∀ θ, P.Φ θ 0 = θ - Real.pi / 2) (x : sigmaCircles 1) :
    P.cylS1 (x, t₀) = inclInAmb x.1 := by
  simp only [cylS1]
  rw [P.cylθ_zero hΦ0, circPt_θOf (circ1 x)]

/-- At `t = 1` the planar cylinder is the top edge. -/
theorem cylS1_one (hΦ1 : ∀ θ, P.Φ θ 1 = ψK θ) (hρ1 : ∀ φ, P.ρ φ 1 = ρK φ)
    (hTop : ∀ θ, polarPt (ρK (ψK θ)) (ψK θ) = cylTopAmb (circPt θ)) (x : sigmaCircles 1) :
    P.cylS1 (x, t₁) = cylTopAmb x.1 := by
  simp only [cylS1]
  rw [P.cylθ_one hΦ1 hρ1 hTop, circPt_θOf (circ1 x)]

/-- The range of the planar cylinder: `{r e^{iφ} | ρK φ ≤ r ≤ R}`. -/
theorem range_cylS1 (hρ1 : ∀ φ, P.ρ φ 1 = ρK φ) :
    range P.cylS1 = {w | ∃ r φ, w = polarPt r φ ∧ ρK φ ≤ r ∧ r ≤ R} := by
  apply Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    have := P.rad_mem (θ := θOf z.1.1) z.2.2
    rw [hρ1] at this
    exact ⟨_, _, rfl, this.1, this.2⟩
  · rintro w ⟨r, φ, rfl, h1, h2⟩
    obtain ⟨θ, hθ, t, ht, he⟩ := P.exists_cylθ_eq (φ := φ) (r := r) ⟨by rw [hρ1]; exact h1, h2⟩
    refine ⟨(⟨circPt θ, circPt_mem θ⟩, ⟨t, ht⟩), ?_⟩
    simp only [cylS1]
    rw [θOf_circPt hθ]
    exact he

end PolarData

section Assembly

variable [ChartedSpace HM Pants] [IsManifold (𝓑 1) ∞ Pants]

/-- The cylinder from polar data: injectivity, the two ends and the range are proved here; the
caller supplies the polar form of the top edge (`hTop`), the polar form of `cylRange` (`hK`),
continuity, and smoothness and immersion off the corners. -/
def pantsCylOfPolar (hB : PantsBridge) (P : PolarData)
    (hΦ0 : ∀ θ, P.Φ θ 0 = θ - Real.pi / 2) (hΦ1 : ∀ θ, P.Φ θ 1 = ψK θ)
    (hρ1 : ∀ φ, P.ρ φ 1 = ρK φ)
    (hTop : ∀ θ, polarPt (ρK (ψK θ)) (ψK θ) = cylTopAmb (circPt θ))
    (hK : cylRange = {w | ∃ r φ, w = polarPt r φ ∧ ρK φ ≤ r ∧ r ≤ R})
    (hcont : Continuous P.cylS1)
    (hsm : ContMDiffOn (𝓑 1) 𝓘(ℝ, E2) ∞ P.cylS1 cylSmoothSet)
    (hder : ∀ z ∈ cylSmoothSet, Injective (mfderiv (𝓑 1) 𝓘(ℝ, E2) P.cylS1 z)) : PantsCyl :=
  have hr : range P.cylS1 = cylRange := (P.range_cylS1 hρ1).trans hK.symm
  pantsCylOfPlanar hB P.cylS1 (fun z => (hr.subset ⟨z, rfl⟩).1) hcont P.cylS1_injective hsm
    hder (P.cylS1_zero hΦ0) (P.cylS1_one hΦ1 hρ1 hTop) hr

end Assembly

end PantsTrace
