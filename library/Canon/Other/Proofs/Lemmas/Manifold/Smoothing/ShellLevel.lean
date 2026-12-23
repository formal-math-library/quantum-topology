import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndLevel
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Handle
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Shell
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Levels across a shell

A map of the cylindrical shell onto an open set of a smooth 3-manifold that is regular away from
the middle has, on the image, a smooth function with regular zeros which is the radius less three
halves away from the middle and has the sign of that difference near both ends of the radii.

## Main definitions

* `Canon.Smoothing.IsShellLevel`: such functions;
* `Canon.Smoothing.shellZeros`, `Canon.Smoothing.shellInverse`.

## Main results

* `Canon.Smoothing.exists_isShellLevel`: they exist.
-/

noncomputable section

open Set Filter MeasureTheory Metric Topology Function
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] {e : E3 → N} {H : N → ℝ}

/-- A smooth function on the image of the shell with regular zeros that is the radius less three
halves where the first coordinate has absolute value at least some number below two, and is
negative near the inner end and positive near the outer one. -/
structure IsShellLevel (e : E3 → N) (H : N → ℝ) : Prop where
  smooth : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H (e '' shellCylinder)
  regular : ∀ y ∈ e '' shellCylinder, H y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y ≠ 0
  slab : ∃ τ : ℝ, 1 ≤ τ ∧ τ < 2 ∧
    ∀ x ∈ shellCylinder, τ ≤ |x 0| → H (e x) = cylinderRadius x - 3 / 2
  ends : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ shellCylinder,
    (cylinderRadius x ≤ 1 + δ → H (e x) < 0) ∧ (2 - δ ≤ cylinderRadius x → 0 < H (e x))

/-- The zeros of a function on the image of the shell. -/
def shellZeros (e : E3 → N) (H : N → ℝ) : Set N := {y ∈ e '' shellCylinder | H y = 0}

/-- The inverse of a map on the shell, meaningful on the image of the shell. -/
def shellInverse (e : E3 → N) : N → E3 := invFunOn e shellCylinder

section Embedding

variable (he : IsOpenEmbedding (shellCylinder.domRestrict e))
include he

omit [ChartedSpace E3 N] in
theorem injOn_shell : InjOn e shellCylinder :=
  injOn_iff_injective.2 he.injective

omit [ChartedSpace E3 N] in
theorem isOpen_image_shell {A : Set E3} (hA : IsOpen A) : IsOpen (e '' (A ∩ shellCylinder)) := by
  have := he.isOpenMap _ (hA.preimage continuous_subtype_val)
  rwa [show shellCylinder.domRestrict e '' (Subtype.val ⁻¹' A) = e '' (A ∩ shellCylinder) by
    ext y
    exact ⟨fun ⟨x, hx, hy⟩ => ⟨x, ⟨hx, x.2⟩, hy⟩, fun ⟨x, ⟨hx, hxs⟩, hy⟩ =>
      ⟨⟨x, hxs⟩, hx, hy⟩⟩] at this

omit [ChartedSpace E3 N] in
theorem isOpen_range_shell : IsOpen (e '' shellCylinder) := by
  simpa using isOpen_image_shell he isOpen_univ

omit [ChartedSpace E3 N] in
theorem continuousOn_shell : ContinuousOn e shellCylinder :=
  continuousOn_iff_continuous_domRestrict.2 he.continuous

omit [ChartedSpace E3 N] in
theorem shellInverse_apply {x : E3} (hx : x ∈ shellCylinder) : shellInverse e (e x) = x :=
  (injOn_shell he).leftInvOn_invFunOn hx

omit [TopologicalSpace N] [ChartedSpace E3 N] he in
theorem shellInverse_mem {y : N} (hy : y ∈ e '' shellCylinder) :
    shellInverse e y ∈ shellCylinder ∧ e (shellInverse e y) = y :=
  ⟨invFunOn_mem hy, invFunOn_eq hy⟩

omit [ChartedSpace E3 N] in
theorem continuousAt_shellInverse {x : E3} (hx : x ∈ shellCylinder) :
    ContinuousAt (shellInverse e) (e x) := by
  rw [show e x = shellCylinder.domRestrict e ⟨x, hx⟩ from rfl, ← he.continuousAt_iff]
  exact continuous_subtype_val.continuousAt.congr
    (Eventually.of_forall fun z => (shellInverse_apply he z.2).symm)

omit [ChartedSpace E3 N] in
theorem continuousOn_shellInverse : ContinuousOn (shellInverse e) (e '' shellCylinder) := by
  rintro _ ⟨x, hx, rfl⟩
  exact (continuousAt_shellInverse he hx).continuousWithinAt

omit [ChartedSpace E3 N] in
/-- The image of a compact part of the shell is compact. -/
theorem isCompact_image_shell {K : Set E3} (hK : IsCompact K) (hKs : K ⊆ shellCylinder) :
    IsCompact (e '' K) :=
  hK.image_of_continuousOn ((continuousOn_shell he).mono hKs)

variable (hreg : ∀ x ∈ shellCylinder, 1 ≤ |x 0| → x ∈ regularSet e)
include hreg

/-- Near a regular point of the shell the inverse is smooth. -/
theorem contMDiffAt_shellInverse {x : E3} (hx : x ∈ shellCylinder) (hx1 : 1 ≤ |x 0|) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, E3) ∞ (shellInverse e) (e x) :=
  (hreg x hx hx1).contMDiffAt_comp_iff_o.1 (contMDiffAt_id.congr_of_eventuallyEq
    (eventuallyEq_of_mem (isOpen_shellCylinder.mem_nhds hx) fun _ hz => shellInverse_apply he hz))

omit he in
/-- The differential of a function which is the radius less three halves near a regular point is
not zero there. -/
theorem mfderiv_ne_zero_of_eventuallyEq {x : E3} (hx : x ∈ shellCylinder) (hx1 : 1 ≤ |x 0|)
    (hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) H (e x))
    (heq : H ∘ e =ᶠ[𝓝 x] fun z => cylinderRadius z - 3 / 2) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H (e x) ≠ 0 := by
  intro h0
  have hpos := pos_of_mem_shellCylinder hx
  have hcomp : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (H ∘ e) x
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H (e x)).comp (mfderiv (𝓡 3) (𝓡 3) e x)) :=
    hd.hasMFDerivAt.comp x
      ((hreg x hx hx1).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [h0] at hcomp
  have hzero : fderiv ℝ (fun z => cylinderRadius z - 3 / 2) x = 0 := by
    rw [← heq.fderiv_eq, ← mfderiv_eq_fderiv, hcomp.mfderiv]
    ext v
    rfl
  -- along the radius the function grows
  set v : E3 := (cylinderRadius x)⁻¹ • !₂[0, x 1, x 2]
  have hline : ∀ᶠ s : ℝ in 𝓝 0, cylinderRadius (x + s • v) - 3 / 2 =
      cylinderRadius x + s - 3 / 2 := by
    filter_upwards [lt_mem_nhds (show -cylinderRadius x < (0 : ℝ) by linarith)] with s hs
    have h1 : (x + s • v) 1 = (1 + s / cylinderRadius x) * x 1 := by simp [v]; ring
    have h2 : (x + s • v) 2 = (1 + s / cylinderRadius x) * x 2 := by simp [v]; ring
    have h3 : 0 ≤ 1 + s / cylinderRadius x := by
      rw [one_add_div hpos.ne']
      exact div_nonneg (by linarith) hpos.le
    rw [cylinderRadius, h1, h2, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq h3]
    show (1 + s / cylinderRadius x) * cylinderRadius x - _ = _
    rw [add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
  have hF : HasFDerivAt (fun z => cylinderRadius z - 3 / 2)
      (fderiv ℝ (fun z => cylinderRadius z - 3 / 2) x) x :=
    (((contDiffAt_cylinderRadius hpos).differentiableAt (by simp)).sub_const _).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 : HasDerivAt (fun s : ℝ => cylinderRadius (x + s • v) - 3 / 2) 0 0 := by
    have := hF.comp_hasDerivAt_of_eq 0 hl (by simp)
    rwa [hzero] at this
  exact zero_ne_one ((h1.congr_of_eventuallyEq (hline.mono fun s hs => hs.symm)).unique
    (((hasDerivAt_id (0 : ℝ)).const_add (cylinderRadius x)).sub_const (3 / 2)))

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SecondCountableTopology N]

/-- The image of the shell has a shell level. -/
theorem exists_isShellLevel : ∃ H, IsShellLevel e H := by
  classical
  set U := e '' shellCylinder
  let U' : TopologicalSpace.Opens N := ⟨U, isOpen_range_shell he⟩
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E3 N
  have : LocallyCompactSpace U' := U'.isOpen.locallyCompactSpace
  let R : N → ℝ := fun y => cylinderRadius (shellInverse e y) - 3 / 2
  have hRc : Continuous fun y : U' => R y :=
    ((continuous_cylinderRadius.comp_continuousOn (continuousOn_shellInverse he)).sub
      continuousOn_const).comp_continuous continuous_subtype_val fun y => y.2
  obtain ⟨g₀, hg₀, -⟩ := hRc.exists_contMDiff_approx (𝓡 3) (⊤ : ℕ∞)
    (continuous_const (y := (1 / 20 : ℝ))) fun _ => by norm_num
  let g : N → ℝ := fun y => if hy : y ∈ U then g₀ ⟨y, hy⟩ else 0
  have hg : ∀ y ∈ U, |g y - R y| < 1 / 20 := fun y hy => by
    have := hg₀ ⟨y, hy⟩
    rw [Real.dist_eq] at this
    simpa [g, hy] using this
  have hgs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g U := fun y hy => by
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine (contMDiffAt_subtype_iff (U := U') (x := ⟨y, hy⟩)).1 ?_
    exact g₀.contMDiff.contMDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z => dif_pos z.2)
  -- the cutoff in the first coordinate
  let θ : ℝ → ℝ := fun t => Real.smoothTransition ((t ^ 2 - 3 / 2) / (1 / 2))
  have hθ : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  let χ : N → ℝ := fun y => θ (shellInverse e y 0)
  have hχ1 : ∀ y, χ y ≤ 1 := fun y => Real.smoothTransition.le_one _
  have hχ0 : ∀ y, 0 ≤ χ y := fun y => Real.smoothTransition.nonneg _
  have hθ0 : ∀ t : ℝ, t ^ 2 ≤ 3 / 2 → θ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by norm_num))
  have hθ1 : ∀ t : ℝ, 2 ≤ t ^ 2 → θ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 (by linarith))
  have hlow : ∀ y ∈ U, |shellInverse e y 0| < 6 / 5 → χ =ᶠ[𝓝 y] fun _ => 0 := fun y hy hy0 => by
    have hc : ContinuousAt (fun z => shellInverse e z 0) y := by
      obtain ⟨x, hx, rfl⟩ := hy
      exact (PiLp.continuous_apply 2 _ 0).continuousAt.comp (continuousAt_shellInverse he hx)
    filter_upwards [(continuous_abs.continuousAt.comp hc).eventually (gt_mem_nhds hy0)] with z hz
    simp only [comp_apply] at hz
    exact hθ0 _ (by nlinarith [sq_abs (shellInverse e z 0), abs_nonneg (shellInverse e z 0), hz])
  have hsm : ∀ y ∈ U, 1 ≤ |shellInverse e y 0| →
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ y ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ R y := fun y hy hy1 => by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [shellInverse_apply he hx] at hy1
    have hi := contMDiffAt_shellInverse he hreg hx hy1
    have h0 : ContDiff ℝ ∞ fun z : E3 => z 0 := by fun_prop
    refine ⟨hθ.contMDiff.contMDiffAt.comp _ (h0.contMDiff.contMDiffAt.comp _ hi), ?_⟩
    refine ContMDiffAt.comp (g := fun z : E3 => cylinderRadius z - 3 / 2) _ ?_ hi
    rw [shellInverse_apply he hx]
    exact ((contDiffAt_cylinderRadius (pos_of_mem_shellCylinder hx)).sub
      contDiffAt_const).contMDiffAt
  have hχs : ∀ y ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ y := fun y hy => by
    rcases lt_or_ge |shellInverse e y 0| (6 / 5) with h | h
    · exact contMDiffAt_const.congr_of_eventuallyEq (hlow y hy h)
    · exact (hsm y hy (le_trans (by norm_num) h)).1
  let A : N → ℝ := fun y => χ y * R y + (1 - χ y) * g y
  have hAs : ∀ y ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ A y := fun y hy => by
    have hg' := hgs.contMDiffAt (U'.isOpen.mem_nhds hy)
    rcases lt_or_ge |shellInverse e y 0| (6 / 5) with h | h
    · refine hg'.congr_of_eventuallyEq ((hlow y hy h).mono fun z hz => ?_)
      simp [A, hz]
    · exact (((hχs y hy).mul (hsm y hy (le_trans (by norm_num) h)).2)).add
        ((contMDiffAt_const.sub (hχs y hy)).mul hg')
  -- a regular value of the quotient shifts the function to one with regular zeros
  set V : Set N := U ∩ {y | χ y < 1}
  have hχc : ContinuousOn χ U := fun y hy => (hχs y hy).continuousAt.continuousWithinAt
  have hV : IsOpen V := hχc.isOpen_inter_preimage U'.isOpen isOpen_Iio
  let G : N → ℝ := fun y => A y / (1 - χ y)
  have hGs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G V := fun y hy =>
    ((hAs y hy.1).div₀ (contMDiffAt_const.sub (hχs y hy.1))
      (sub_pos.2 hy.2).ne').contMDiffWithinAt
  obtain ⟨c, hc, hcreg⟩ : ∃ c ∈ Ioo (-(1 / 20) : ℝ) (1 / 20),
      c ∉ G '' {y ∈ V | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y = 0} := by
    refine not_subset.1 fun hsub => ?_
    have := measure_mono_null hsub (volume_image_critical_manifold_eq_zero hV hGs)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  let H : N → ℝ := fun y => A y - c * (1 - χ y)
  have hHs : ∀ y ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ H y := fun y hy =>
    (hAs y hy).sub (contMDiffAt_const.mul (contMDiffAt_const.sub (hχs y hy)))
  have hHR : ∀ y ∈ U, |H y - R y| < 1 / 10 := fun y hy => by
    have heq : H y - R y = (1 - χ y) * (g y - R y - c) := by simp only [H, A]; ring
    obtain ⟨h1, h2⟩ := abs_lt.1 (hg y hy)
    rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.2 (hχ1 y))]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hχ0 y])) ?_
    rw [abs_lt]
    constructor <;> linarith [hc.1, hc.2]
  refine ⟨H, fun y hy => (hHs y hy).contMDiffWithinAt, ?_, ⟨3 / 2, by norm_num, by norm_num, ?_⟩,
    1 / 4, by norm_num, fun x hx => ?_⟩
  · intro y hy hy0 hd
    rcases (hχ1 y).lt_or_eq with h | h
    · refine hcreg ⟨y, ⟨⟨hy, h⟩, ?_⟩, ?_⟩
      · -- where the cutoff is below one, the function is a multiple of the shifted quotient
        have hne : 1 - χ y ≠ 0 := (sub_pos.2 h).ne'
        have hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G y :=
          (hGs.contMDiffAt (hV.mem_nhds ⟨hy, h⟩)).mdifferentiableAt (by simp)
        have hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => 1 - χ z) y :=
          (contMDiffAt_const.sub (hχs y hy)).mdifferentiableAt (by simp)
        have heq : H =ᶠ[𝓝 y] fun z => (1 - χ z) * (G z - c) := by
          filter_upwards [hV.mem_nhds ⟨hy, h⟩] with z hz
          have : 1 - χ z ≠ 0 := (sub_pos.2 hz.2).ne'
          simp only [H, G]
          field_simp
        have hGc : G y - c = 0 := by
          have := heq.eq_of_nhds
          rw [hy0] at this
          exact (mul_eq_zero.1 this.symm).resolve_left hne
        rw [heq.mfderiv_eq] at hd
        obtain ⟨LG, hLG⟩ : ∃ L : E3 →L[ℝ] ℝ, HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) G y L :=
          ⟨_, hG.hasMFDerivAt⟩
        obtain ⟨Lu, hLu⟩ : ∃ L : E3 →L[ℝ] ℝ,
            HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => 1 - χ z) y L := ⟨_, hu.hasMFDerivAt⟩
        have hmul : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (1 - χ z) * (G z - c)) y
            ((1 - χ y) • LG) := by
          refine (hLu.mul (hLG.sub (hasMFDerivAt_const c y))).congr_mfderiv ?_
          ext v
          show (1 - χ y) * (LG v - 0) + (G y - c) * Lu v = (1 - χ y) * LG v
          rw [sub_zero, hGc, zero_mul, add_zero]
        rw [hLG.mfderiv]
        ext v
        exact (mul_eq_zero.1 ((DFunLike.congr_fun hmul.mfderiv v).symm.trans
          (DFunLike.congr_fun hd v))).resolve_left hne
      · have hne : 1 - χ y ≠ 0 := (sub_pos.2 h).ne'
        show A y / (1 - χ y) = c
        rw [div_eq_iff hne]
        exact sub_eq_zero.1 hy0
    · -- where the cutoff is one, it is stationary
      have hy6 : 6 / 5 ≤ |shellInverse e y 0| := not_lt.1 fun h' =>
        zero_ne_one ((hlow y hy h').eq_of_nhds.symm.trans h)
      have hy1 : 1 ≤ |shellInverse e y 0| := le_trans (by norm_num) hy6
      obtain ⟨x, hx, rfl⟩ := id hy
      rw [shellInverse_apply he hx] at hy1 hy6
      have hmax : IsLocalMax θ (x 0) := Eventually.of_forall fun t => by
        rw [show θ (x 0) = 1 by rw [← h]; simp [χ, shellInverse_apply he hx]]
        exact Real.smoothTransition.le_one _
      have hdχ : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) χ (e x) = 0 := by
        have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => shellInverse e z 0) (e x) _ :=
          (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0).contDiff.contMDiff.contMDiffAt.comp _
            (contMDiffAt_shellInverse he hreg hx hy1)).mdifferentiableAt (n := ∞)
            (by simp)).hasMFDerivAt
        have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ (shellInverse e (e x) 0) 0 := by
          rw [shellInverse_apply he hx, hasMFDerivAt_iff_hasFDerivAt]
          have := (hθ.differentiable (by simp) (x 0)).hasDerivAt
          rw [hmax.deriv_eq_zero] at this
          exact this.hasFDerivAt.congr_fderiv (by ext; simp; rfl)
        rw [show χ = θ ∘ fun z => shellInverse e z 0 from rfl, (h2.comp (e x) h1).mfderiv]
        exact ContinuousLinearMap.zero_comp _
      have hR := ((hsm (e x) hy (by rwa [shellInverse_apply he hx])).2).mdifferentiableAt
        (n := ∞) (by simp)
      have hg' := (hgs.contMDiffAt (U'.isOpen.mem_nhds hy)).mdifferentiableAt (n := ∞) (by simp)
      have hχd := (hχs _ hy).mdifferentiableAt (n := ∞) (by simp)
      have hd' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H (e x) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) R (e x) := by
        obtain ⟨LR, hLR⟩ : ∃ L : E3 →L[ℝ] ℝ, HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) R (e x) L :=
          ⟨_, hR.hasMFDerivAt⟩
        obtain ⟨Lg, hLg⟩ : ∃ L : E3 →L[ℝ] ℝ, HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) g (e x) L :=
          ⟨_, hg'.hasMFDerivAt⟩
        have hLχ : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) χ (e x) (0 : E3 →L[ℝ] ℝ) :=
          hdχ ▸ hχd.hasMFDerivAt
        have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) H (e x) LR := by
          refine (((hLχ.mul hLR).add (((hasMFDerivAt_const (1 : ℝ) (e x)).sub hLχ).mul hLg)).sub
            ((hasMFDerivAt_const c (e x)).mul
              ((hasMFDerivAt_const (1 : ℝ) (e x)).sub hLχ))).congr_mfderiv ?_
          ext v
          show (χ (e x) * LR v + R (e x) * 0 + ((1 - χ (e x)) * Lg v + g (e x) * (0 - 0))) -
            (c * (0 - 0) + (1 - χ (e x)) * 0) = LR v
          rw [h]
          ring
        rw [h1.mfderiv, hLR.mfderiv]
      refine mfderiv_ne_zero_of_eventuallyEq hreg hx hy1 hR
        (eventuallyEq_of_mem (isOpen_shellCylinder.mem_nhds hx) fun z hz => ?_) (hd' ▸ hd)
      show cylinderRadius (shellInverse e (e z)) - 3 / 2 = _
      rw [shellInverse_apply he hz]
  · intro x hx hx0
    have : χ (e x) = 1 := hθ1 _ (by
      rw [shellInverse_apply he hx]
      nlinarith [sq_abs (x 0), hx0])
    simp [H, A, this, R, shellInverse_apply he hx]
  · have hab := abs_lt.1 (hHR (e x) (mem_image_of_mem e hx))
    simp only [R, shellInverse_apply he hx] at hab
    exact ⟨fun h => by linarith, fun h => by linarith⟩

end Embedding

end Canon.Smoothing
