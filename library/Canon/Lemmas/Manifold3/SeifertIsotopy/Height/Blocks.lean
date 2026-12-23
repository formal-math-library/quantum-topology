/-
The height on a manifold with Seifert blocks.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.Action
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Saddle
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The height on a manifold with Seifert blocks

A manifold with Seifert blocks carries a smooth function which near the cores of the three solid
tori is `-6 + ‖w‖²`, `6 - ‖w‖²`, `6 - ‖w‖²` and whose other critical points are two saddles over
the pants: the minimum circle is the first core, the maximum circles the other two.

## Main definitions

* `Manifold3.SeifertBlocks.height`

## Main results

* `Manifold3.SeifertBlocks.height_pants`, `height_torus`: the values.
* `Manifold3.SeifertBlocks.contMDiff_height`
* `Manifold3.SeifertBlocks.exists_mfderiv_height_eq_zero_iff`: the critical points.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ}

/-- The height on the cores. -/
def coreValue (i : Fin 3) : ℝ :=
  ![-6, 6, 6] i

/-- The sign of the height across the cores. -/
def coreSign (i : Fin 3) : ℝ :=
  ![1, -1, -1] i

/-- The height with parameter `ε`. -/
def height (ε : ℝ) (x : M) : ℝ :=
  open Classical in
  if h : ∃ φ, ∃ z ∈ domain, B.pants (φ, z) = x then
    Sweep.pantsHeight ε (h.choose, h.choose_spec.choose)
  else if ∃ t, B.torus 0 (t, 0) = x then -6 else 6

/-- The height on the pants times the circle. -/
theorem height_pants (ε φ : ℝ) {z : ℂ} (hz : z ∈ domain) :
    B.height ε (B.pants (φ, z)) = Sweep.pantsHeight ε (φ, z) := by
  have h : ∃ φ', ∃ z' ∈ domain, B.pants (φ', z') = B.pants (φ, z) := ⟨φ, z, hz, rfl⟩
  rw [height, dif_pos h]
  obtain ⟨hz', he⟩ := h.choose_spec.choose_spec
  obtain ⟨hzz, k, hk⟩ := (B.pants_eq_iff _ _ _ _ hz' hz).1 he
  rw [Sweep.pantsHeight, Sweep.pantsHeight, hzz,
    show h.choose = φ + k * (2 * Real.pi) by linarith, Real.cos_add_int_mul_two_pi]

/-- The height on a core. -/
theorem height_core (ε : ℝ) (i : Fin 3) (t : ℝ) :
    B.height ε (B.torus i (t, 0)) = coreValue i := by
  rw [height, dif_neg fun ⟨φ, z, hz, he⟩ => B.torus_zero_ne i t φ z hz he.symm]
  by_cases h : i = 0
  · subst h
    rw [if_pos ⟨t, rfl⟩]
    simp [coreValue]
  · rw [if_neg]
    · fin_cases i <;> simp_all [coreValue]
    · rintro ⟨s, hs⟩
      exact h ((B.torus_eq_iff _ _ _ _ _ _).1 hs).1.symm

/-- Deep in the solid tori the circles of the pants are near the ends. -/
theorem ring_norm_sq (i : Fin 3) (u χ : ℝ) :
    ‖ring i u χ - ![0, 0, Sweep.hole] i‖ ^ 2 =
      ![outerRadius u ^ 2, innerRadius u ^ 2, innerRadius u ^ 2] i := by
  fin_cases i <;> simp [ring, Sweep.hole, Complex.norm_exp]

/-- On the tubes of radius squared `1/31` the height is exact. -/
theorem height_torus (ε : ℝ) (i : Fin 3) (t : ℝ) {w : ℂ} (hw : ‖w‖ ^ 2 ≤ 1 / 31) :
    B.height ε (B.torus i (t, w)) = coreValue i + coreSign i * ‖w‖ ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [B.height_core]
  obtain ⟨u, θ, rfl⟩ : ∃ u θ : ℝ, w = Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) :=
    ⟨(Complex.log w).re, (Complex.log w).im, by rw [Complex.re_add_im, Complex.exp_log hw0]⟩
  have hn : ‖Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)‖ = Real.exp u := by
    simp [Complex.norm_exp]
  rw [hn] at hw ⊢
  set χ := (β i : ℝ) * θ + (b i : ℝ) * t
  rw [B.torus_exp, B.height_pants ε _ (ring_mem_domain _ _ _), Sweep.pantsHeight]
  set s := Real.exp u ^ 2 with hs
  have hs0 : 0 < s := pow_pos (Real.exp_pos u) 2
  have hρ : innerRadius u ^ 2 = s / (8 * (1 + s)) := by
    rw [innerRadius, div_pow, mul_pow, Real.sq_sqrt (by positivity), ← hs]
    field_simp
    ring
  have hR : outerRadius u ^ 2 = 16 * (1 + s) / (1 + 7 * s) := by
    rw [outerRadius, mul_pow, Real.sq_sqrt (by positivity), ← hs]
    ring
  have hsq := ring_norm_sq i u χ
  have hcut : ∀ z : ℂ, ‖z‖ ^ 2 ≤ 1 / 256 ∨ ‖z - Sweep.hole‖ ^ 2 ≤ 1 / 256 ∨ 49 / 4 ≤ ‖z‖ ^ 2 →
      Sweep.saddleCut z = 0 := fun z hz => Sweep.saddleCut_of_le (not_lt.1 fun hlt => by
    obtain ⟨h0, h1, h3⟩ := Sweep.middle_of_near_saddle (z := z)
      (by nlinarith [norm_nonneg (z - Sweep.saddle)])
    rcases hz with h | h | h <;> nlinarith [norm_nonneg z])
  fin_cases i
  · have hsq' : ‖ring 0 u χ‖ ^ 2 = 16 * (1 + s) / (1 + 7 * s) := by simpa [hR] using hsq
    have hfar : 49 / 4 ≤ ‖ring 0 u χ‖ ^ 2 := by
      rw [hsq', le_div_iff₀ (by linarith)]; linarith
    have hone : 7 * (16 * (1 + s) / (1 + 7 * s)) - 16 = 96 / (1 + 7 * s) := by
      field_simp; ring
    show Sweep.planeHeight (ring 0 u χ) + ε * Sweep.saddleCut (ring 0 u χ) * _ = _
    rw [hcut _ (Or.inr (Or.inr hfar)), Sweep.planeHeight_of_far hfar, hsq', Sweep.outerEnd, hone]
    simp [coreValue, coreSign]
    field_simp
    ring
  · have hsq' : ‖ring 1 u χ‖ ^ 2 = s / (8 * (1 + s)) := by simpa [hρ] using hsq
    have hnear : ‖ring 1 u χ‖ ^ 2 ≤ 1 / 256 := by
      rw [hsq', div_le_iff₀ (by linarith)]; linarith
    show Sweep.planeHeight (ring 1 u χ) + ε * Sweep.saddleCut (ring 1 u χ) * _ = _
    rw [hcut _ (Or.inl hnear), Sweep.planeHeight_of_near_zero hnear, hsq', Sweep.innerEnd]
    simp [coreValue, coreSign]
    field_simp
    ring
  · have hsq' : ‖ring 2 u χ - Sweep.hole‖ ^ 2 = s / (8 * (1 + s)) := by simpa [hρ] using hsq
    have hnear : ‖ring 2 u χ - Sweep.hole‖ ^ 2 ≤ 1 / 256 := by
      rw [hsq', div_le_iff₀ (by linarith)]; linarith
    show Sweep.planeHeight (ring 2 u χ) + ε * Sweep.saddleCut (ring 2 u χ) * _ = _
    rw [hcut _ (Or.inr (Or.inl hnear)), Sweep.planeHeight_of_near_hole hnear, hsq',
      Sweep.innerEnd]
    simp [coreValue, coreSign]
    field_simp
    ring

/-- The pants are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_pants {p : ℝ × ℂ} (hp : p.2 ∈ domain) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ B.pants p := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ domain) := isOpen_univ.prod isOpen_domain
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.eventually_of_mem (hopen.mem_nhds ⟨mem_univ _, hp⟩) fun q hq =>
      B.contMDiffOn_pants.contMDiffAt (hopen.mem_nhds hq))
    (SurgeryData.bijective_mfderiv_of_preservesAt (B.preservesAt_pants _ ⟨mem_univ _, hp⟩))

omit [IsManifold (𝓡 3) ∞ M] in
/-- A function whose composite with a local diffeomorphism is smooth is smooth. -/
theorem contMDiffAt_of_comp {f : ℝ × ℂ → M} {g : M → ℝ} {p : ℝ × ℂ}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f p)
    (hg : ContDiffAt ℝ ∞ (g ∘ f) p) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ g (f p) := by
  have hinv : hf.localInverse (f p) = p := hf.localInverse_left_inv hf.localInverse_mem_target
  have h := ContMDiffAt.comp (f p) (g := g ∘ f) (f := hf.localInverse) (by
    rw [hinv]; exact hg.contMDiffAt) hf.localInverse_contMDiffAt
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse_eventuallyEq_right] with y hy
  exact (congrArg g hy).symm

/-- Near a point of the pants the height is read in the pants. -/
theorem height_comp_pants_eventuallyEq (ε : ℝ) {p : ℝ × ℂ} (hp : p.2 ∈ domain) :
    B.height ε ∘ B.pants =ᶠ[𝓝 p] Sweep.pantsHeight ε := by
  filter_upwards [(isOpen_domain.preimage continuous_snd).mem_nhds hp] with q hq
  exact B.height_pants ε q.1 hq

/-- Near a core the height is read in the solid torus. -/
theorem height_comp_torus_eventuallyEq (ε : ℝ) (i : Fin 3) (t : ℝ) :
    B.height ε ∘ B.torus i =ᶠ[𝓝 (t, 0)] fun q => coreValue i + coreSign i * ‖q.2‖ ^ 2 := by
  filter_upwards [((isOpen_lt ((continuous_norm.comp continuous_snd).pow 2)
    continuous_const).mem_nhds (show ‖((t, 0) : ℝ × ℂ).2‖ ^ 2 < 1 / 31 by simp))]
    with q (hq : ‖q.2‖ ^ 2 < 1 / 31)
  exact B.height_torus ε i q.1 hq.le

/-- **The height is smooth.** -/
theorem contMDiff_height (ε : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (B.height ε) := by
  intro x
  rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
  · exact contMDiffAt_of_comp (B.isLocalDiffeomorphAt_pants (p := (φ, z)) hz)
      ((Sweep.contDiffAt_pantsHeight ε (p := (φ, z)) hz).congr_of_eventuallyEq
        (B.height_comp_pants_eventuallyEq ε hz))
  · refine contMDiffAt_of_comp (B.isLocalDiffeomorph_torus i (t, 0))
      (ContDiffAt.congr_of_eventuallyEq ?_ (B.height_comp_torus_eventuallyEq ε i t))
    exact contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_snd.norm_sq ℝ))

omit [IsManifold (𝓡 3) ∞ M] in
/-- A differential vanishes exactly when that of the composite with a local diffeomorphism does. -/
theorem mfderiv_eq_zero_iff_fderiv_comp {f : ℝ × ℂ → M} {g : M → ℝ} {p : ℝ × ℂ}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f p)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (f p)) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (f p) = 0 ↔ fderiv ℝ (g ∘ f) p = 0 := by
  rw [← mfderiv_eq_fderiv, mfderiv_comp p hg (hf.mdifferentiableAt (by simp))]
  have hs : Surjective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p) := by
    rw [← hf.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (hf.mfderivToContinuousLinearEquiv (by simp)).surjective
  constructor
  · intro h
    rw [h]
    exact ContinuousLinearMap.zero_comp _
  · intro h
    ext v
    obtain ⟨w, rfl⟩ := hs v
    exact congrArg (fun L => L w) h

/-- **The critical points of the height**: for a small positive parameter they are the three cores
and the two points over the saddle with fibre coordinate `0` and `π`. -/
theorem exists_mfderiv_height_eq_zero_iff :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ x : M,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) x = 0 ↔
        (∃ i t, B.torus i (t, 0) = x) ∨
          x = B.pants (0, Sweep.saddle) ∨ x = B.pants (Real.pi, Sweep.saddle) := by
  obtain ⟨ε₀, hε₀, hcrit⟩ := Sweep.exists_fderiv_pantsHeight_eq_zero_iff
  refine ⟨ε₀, hε₀, fun ε hε hε' x => ?_⟩
  have hd : ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) y := fun y =>
    (B.contMDiff_height ε y).mdifferentiableAt (by simp)
  have hsad : Sweep.saddle ∈ domain := Sweep.mem_domain_of_near_saddle (by norm_num)
  rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
  · rw [mfderiv_eq_zero_iff_fderiv_comp (B.isLocalDiffeomorphAt_pants (p := (φ, z)) hz) (hd _),
      (B.height_comp_pants_eventuallyEq ε (p := (φ, z)) hz).fderiv_eq,
      hcrit ε hε hε' (φ, z) hz]
    constructor
    · rintro ⟨rfl, hsin⟩
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hsin
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact Or.inr (Or.inl ((B.pants_eq_iff _ _ _ _ hz hsad).2
          ⟨rfl, k, by push_cast at hn; linarith⟩))
      · exact Or.inr (Or.inr ((B.pants_eq_iff _ _ _ _ hz hsad).2
          ⟨rfl, k, by push_cast at hn; linarith⟩))
    · rintro (⟨i, t, h⟩ | h | h)
      · exact absurd h (B.torus_zero_ne i t φ z hz)
      all_goals
        obtain ⟨rfl, k, hk⟩ := (B.pants_eq_iff _ _ _ _ hz hsad).1 h
        refine ⟨rfl, Real.sin_eq_zero_iff.2 ?_⟩
      · exact ⟨2 * k, by push_cast; linarith⟩
      · exact ⟨2 * k + 1, by push_cast; linarith⟩
  · refine iff_of_true ?_ (Or.inl ⟨i, t, rfl⟩)
    rw [mfderiv_eq_zero_iff_fderiv_comp (B.isLocalDiffeomorph_torus i (t, 0)) (hd _),
      (B.height_comp_torus_eventuallyEq ε i t).fderiv_eq]
    refine (HasFDerivAt.fderiv ?_)
    refine (((hasFDerivAt_snd (p := ((t, 0) : ℝ × ℂ))).norm_sq.const_mul
      (coreSign i)).const_add (coreValue i)).congr_fderiv ?_
    ext v <;> simp

end Manifold3.SeifertBlocks
