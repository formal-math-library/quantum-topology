/-
The lift of one band about a circle read in another band about the same circle.
-/
import Canon.Lemmas.Manifold.CircleBandGerm
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.Manifold.SupportedExtension
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Two bands about one circle

Let `c` and `e` be injective local diffeomorphisms of the cylinder into a manifold, such that `c`
carries the core into the core of `e`.  Near the core `c` is `e` after a map of the cylinder with
a lift `(A, b)` to the strip, of degree one or minus one along the core and changing sides or not.
By the extension of germs `c` is straightened by a diffeomorphism of the cylinder with compact
support.

## Main results

* `Manifold.exists_band_lift`: the lift.
* `Manifold.exists_band_straighten`: the straightening.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Manifold

private abbrev Icyl := ModelWithCorners.prod (𝓡 1) 𝓘(ℝ, ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S]
  {c e : Circle × ℝ → S}

/-- The covering of the cylinder by the plane. -/
private def cover (p : ℝ × ℝ) : Circle × ℝ := (Circle.exp p.1, p.2)

private theorem contMDiff_cover : ContMDiff 𝓘(ℝ, ℝ × ℝ) Icyl ∞ cover :=
  (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff

private theorem injective_mfderiv_cover (p : ℝ × ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) Icyl cover p) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (fun q : ℝ × ℝ => Circle.exp q.1) p
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) :=
    (SmoothCover.mdifferentiableAt_circleExp p.1).hasMFDerivAt.comp p
      hasFDerivAt_fst.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => q.2) p
      (ContinuousLinearMap.snd ℝ ℝ ℝ) := hasFDerivAt_snd.hasMFDerivAt
  rw [show cover = fun q : ℝ × ℝ => (Circle.exp q.1, q.2) from rfl, (h1.prodMk h2).mfderiv]
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  obtain ⟨hx, hy⟩ := Prod.ext_iff.1 h
  exact Prod.ext ((SmoothCover.mfderiv_circleExp_bijective p.1).1 hx) hy

/-- **The lift of a band in another one.**  If `c` carries the core into the core of `e`, then
near the core `c` is `e` after the map of the cylinder covered by `(A, b)`; along the core `A` has
degree `m = ±1`, and across it `b` has non-zero derivative. -/
theorem exists_band_lift (hc : IsLocalDiffeomorph Icyl J ∞ c) (hinj : Injective c)
    (he : IsLocalDiffeomorph Icyl J ∞ e) (heinj : Injective e)
    (h0 : ∀ z, ∃ z', c (z, 0) = e (z', 0)) :
    ∃ (A b : ℝ × ℝ → ℝ) (a : ℝ) (m : ℤ), 0 < a ∧ (m = 1 ∨ m = -1) ∧
      ContDiffOn ℝ ∞ A {p | |p.2| < a} ∧ ContDiffOn ℝ ∞ b {p | |p.2| < a} ∧
      (∀ (θ t : ℝ) (k : ℤ), |t| < a →
        A (θ + k * (2 * Real.pi), t) = A (θ, t) + m * (k * (2 * Real.pi))) ∧
      (∀ (θ t : ℝ) (k : ℤ), |t| < a → b (θ + k * (2 * Real.pi), t) = b (θ, t)) ∧
      (∀ θ, b (θ, 0) = 0) ∧ (∀ θ, 0 < m * fderiv ℝ A (θ, 0) (1, 0)) ∧
      (∀ θ, fderiv ℝ b (θ, 0) (0, 1) ≠ 0) ∧
      ∀ θ t : ℝ, |t| < a → c (Circle.exp θ, t) = e (Circle.exp (A (θ, t)), b (θ, t)) := by
  have hcs : ContMDiff Icyl J ∞ c := hc.contMDiff
  set C : ℝ × ℝ → S := c ∘ cover with hC
  have hCs : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ C := hcs.comp contMDiff_cover
  set g : S → Circle × ℝ := invFun e with hg
  set O : Set S := range e
  have hOo : IsOpen O := he.isOpen_range
  have hgs : ContMDiffOn J Icyl ∞ g O :=
    contMDiffOn_invFun_of_isOpenEmbedding
      (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap he.contMDiff.continuous heinj he.isOpenMap)
      he.contMDiff fun p => ((he p).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hge : ∀ q, g (e q) = q := leftInverse_invFun heinj
  have heg : ∀ x ∈ O, e (g x) = x := fun x hx => invFun_eq hx
  have hC0 : ∀ θ, C (θ, 0) ∈ O := fun θ => by
    obtain ⟨z', hz'⟩ := h0 (Circle.exp θ)
    exact ⟨(z', 0), hz'.symm⟩
  have hper : ∀ (θ t : ℝ) (k : ℤ), C (θ + k * (2 * Real.pi), t) = C (θ, t) := fun θ t k => by
    simp [hC, cover, Circle.exp_add]
  set O' : Set (ℝ × ℝ) := C ⁻¹' O
  have hO'o : IsOpen O' := hOo.preimage hCs.continuous
  set w : ℝ × ℝ → ℂ := fun p => ((g (C p)).1 : ℂ) with hw
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hws : ContDiffOn ℝ ∞ w O' :=
    ((contMDiff_coe_sphere.comp contMDiff_fst).comp_contMDiffOn
      (hgs.comp hCs.contMDiffOn fun p hp => hp)).contDiffOn
  have hwper : ∀ (θ t : ℝ) (k : ℤ), w (θ + k * (2 * Real.pi), t) = w (θ, t) := fun θ t k => by
    simp [hw, hper]
  -- the angle on the core and its variation off it
  have hcore : ∀ z, c (z, 0) ∈ O := fun z => by
    obtain ⟨z', hz'⟩ := h0 z
    exact ⟨(z', 0), hz'.symm⟩
  set φ : C(Circle, Circle) := ⟨fun z => (g (c (z, 0))).1,
    (continuous_fst.comp_continuousOn hgs.continuousOn).comp_continuous
      (hcs.continuous.comp (continuous_id.prodMk continuous_const)) hcore⟩ with hφ
  obtain ⟨D, hD⟩ := Circle.exists_lift φ
  set ρ : ℝ × ℝ → ℂ := fun p => w p * (starRingEnd ℂ) (w (p.1, 0)) with hρ
  have hρs : ContDiffOn ℝ ∞ ρ O' :=
    hws.mul (Complex.conjCLE.contDiff.comp_contDiffOn
      (hws.comp (contDiff_fst.prodMk contDiff_const).contDiffOn fun p _ => hC0 p.1))
  obtain ⟨a, ha, haO⟩ := Circle.exists_strip_mem (O := O' ∩ ρ ⁻¹' Complex.slitPlane)
    (hρs.continuousOn.isOpen_inter_preimage hO'o Complex.isOpen_slitPlane)
    (fun θ => ⟨hC0 θ, by
      show w (θ, 0) * (starRingEnd ℂ) (w (θ, 0)) ∈ Complex.slitPlane
      rw [Complex.mul_conj, Complex.ofReal_mem_slitPlane]
      exact Complex.normSq_pos.2 (Circle.coe_ne_zero _)⟩)
    (fun θ t k h => by
      refine ⟨?_, ?_⟩
      · show C _ ∈ O
        rw [hper]; exact h.1
      · simpa [hρ, hwper] using h.2)
  set A : ℝ × ℝ → ℝ := fun p => D p.1 + Complex.arg (ρ p) with hA
  set b : ℝ × ℝ → ℝ := fun p => (g (C p)).2 with hb
  have hDs : ContDiff ℝ ∞ D := by
    refine Circle.contDiff_of_lift (f := φ) ?_ D.continuous hD
    exact (contMDiff_fst.comp_contMDiffOn hgs).comp_contMDiff
      (hcs.comp (contMDiff_id.prodMk contMDiff_const)) hcore
  have hAs : ContDiffOn ℝ ∞ A {p | |p.2| < a} := fun p hp => by
    have hp' := haO p.1 p.2 (le_of_lt hp)
    exact (((hDs.comp contDiff_fst).contDiffAt).add ((Manifold.contDiffAt_arg hp'.2).comp p
      (hρs.contDiffAt (hO'o.mem_nhds hp'.1)))).contDiffWithinAt
  have hbs : ContDiffOn ℝ ∞ b {p | |p.2| < a} := fun p hp =>
    ((contMDiff_snd.comp_contMDiffOn
      (hgs.comp hCs.contMDiffOn fun p hp => hp)).contDiffOn.contDiffAt
        (hO'o.mem_nhds (haO p.1 p.2 (le_of_lt hp)).1)).contDiffWithinAt
  -- the lift reads the band in the coordinates of the standard one
  have hexp : ∀ θ t : ℝ, |t| < a → g (C (θ, t)) = (Circle.exp (A (θ, t)), b (θ, t)) := by
    intro θ t ht
    refine Prod.ext (Circle.ext ?_) rfl
    show w (θ, t) = (Circle.exp (D θ + Complex.arg (ρ (θ, t))) : ℂ)
    have hn : ‖ρ (θ, t)‖ = 1 := by simp [hρ, hw, Circle.norm_coe]
    have harg : (Circle.exp (Complex.arg (ρ (θ, t))) : ℂ) = ρ (θ, t) := by
      rw [Circle.coe_exp]
      simpa [hn] using Complex.norm_mul_exp_arg_mul_I (ρ (θ, t))
    rw [Circle.exp_add, Circle.coe_mul, harg, hD θ]
    show w (θ, t) = w (θ, 0) * (w (θ, t) * (starRingEnd ℂ) (w (θ, 0)))
    rw [mul_comm (w (θ, t)), ← mul_assoc, Complex.mul_conj,
      show Complex.normSq (w (θ, 0)) = 1 from Circle.normSq_coe _, Complex.ofReal_one, one_mul]
  have hb0 : ∀ θ, b (θ, 0) = 0 := fun θ => by
    obtain ⟨z', hz'⟩ := h0 (Circle.exp θ)
    show (g (c (Circle.exp θ, 0))).2 = 0
    rw [hz', hge]
  have hA0 : ∀ θ, A (θ, 0) = D θ := fun θ => by
    have h1 : ρ (θ, 0) = (Complex.normSq (w (θ, 0)) : ℂ) := Complex.mul_conj _
    simp [hA, h1, Complex.arg_ofReal_of_nonneg (Complex.normSq_nonneg _)]
  -- the degree of the core
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun θ => D (θ + 2 * Real.pi)) (G := D)
    (D.continuous.comp (continuous_id.add continuous_const)) D.continuous fun θ => by
      rw [hD, hD, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hmk : ∀ (k : ℤ) θ, D (θ + k * (2 * Real.pi)) = D θ + m * (k * (2 * Real.pi)) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro θ
      have := hm (θ + (i : ℤ) * (2 * Real.pi))
      rw [ih θ] at this
      push_cast at this ⊢
      rw [show θ + ((i : ℝ) + 1) * (2 * Real.pi) = θ + (i : ℝ) * (2 * Real.pi) + 2 * Real.pi
        by ring, this]
      ring
    | pred i ih =>
      intro θ
      have := hm (θ + ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
      push_cast at this ih ⊢
      rw [show θ + (-(i : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = θ + -(i : ℝ) * (2 * Real.pi)
        by ring, ih θ] at this
      linarith
  -- the differential along the core
  have hnz : ∀ θ, fderiv ℝ b (θ, 0) (0, 1) ≠ 0 ∧ deriv D θ ≠ 0 := by
    intro θ
    have hS : IsOpen {p : ℝ × ℝ | |p.2| < a} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    have hmem : {p : ℝ × ℝ | |p.2| < a} ∈ 𝓝 (θ, (0 : ℝ)) := hS.mem_nhds (by simpa using ha)
    have hAd := (hAs.differentiableOn (by simp)).differentiableAt hmem
    have hbd := (hbs.differentiableOn (by simp)).differentiableAt hmem
    set F : ℝ × ℝ → ℝ × ℝ := fun p => (A p, b p) with hF
    have hFd : DifferentiableAt ℝ F (θ, 0) := hAd.prodMk hbd
    have hev : C =ᶠ[𝓝 (θ, (0 : ℝ))] e ∘ (cover ∘ F) := by
      filter_upwards [hmem] with p hp
      show C p = e (cover (F p))
      conv_lhs => rw [← heg _ (haO p.1 p.2 (le_of_lt hp)).1, hexp p.1 p.2 hp]
      rfl
    have hinjC : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J C (θ, 0)) := by
      rw [hC, mfderiv_comp (θ, (0 : ℝ)) ((hcs _).mdifferentiableAt (by simp))
        ((contMDiff_cover _).mdifferentiableAt (by simp))]
      exact ((hc _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
        (injective_mfderiv_cover _)
    have hFinj : Injective (fderiv ℝ F (θ, 0)) := by
      have hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) Icyl (cover ∘ F) (θ, 0) :=
        ((contMDiff_cover _).mdifferentiableAt (by simp)).comp _ hFd.mdifferentiableAt
      rw [hev.mfderiv_eq, mfderiv_comp (θ, (0 : ℝ))
        ((he.contMDiff _).mdifferentiableAt (by simp)) hG,
        mfderiv_comp (θ, (0 : ℝ)) ((contMDiff_cover _).mdifferentiableAt (by simp))
          hFd.mdifferentiableAt, mfderiv_eq_fderiv] at hinjC
      intro x y hxy
      exact hinjC (congrArg (fun v => mfderiv Icyl J e _
        (mfderiv 𝓘(ℝ, ℝ × ℝ) Icyl cover (F (θ, 0)) v)) hxy)
    have hA1 : fderiv ℝ A (θ, 0) (1, 0) = deriv D θ := by
      have h := Circle.hasDerivAt_fst_slice (f := A) (p := (θ, 0)) hAd
      simp only [hA0] at h
      exact h.deriv.symm
    have hb1 : fderiv ℝ b (θ, 0) (1, 0) = 0 := by
      have h := Circle.hasDerivAt_fst_slice (f := b) (p := (θ, 0)) hbd
      simp only [hb0] at h
      exact h.unique (hasDerivAt_const θ 0)
    have hFv : ∀ v, fderiv ℝ F (θ, 0) v = (fderiv ℝ A (θ, 0) v, fderiv ℝ b (θ, 0) v) := fun v => by
      rw [hF, hAd.fderiv_prodMk hbd]
      rfl
    have hD0 : deriv D θ ≠ 0 := fun h => by
      have h0 : fderiv ℝ F (θ, 0) (1, 0) = fderiv ℝ F (θ, 0) 0 := by
        rw [hFv, hA1, hb1, h, map_zero]; rfl
      simpa using congrArg Prod.fst (hFinj h0)
    refine ⟨fun h => ?_, hD0⟩
    have h0 : fderiv ℝ F (θ, 0) (fderiv ℝ A (θ, 0) (0, 1) • (1, 0) -
        deriv D θ • (0, 1)) = fderiv ℝ F (θ, 0) 0 := by
      rw [hFv, map_zero]
      simp only [map_sub, map_smul, hA1, hb1, h, smul_eq_mul]
      ext <;> simp [mul_comm]
    exact hD0 (by simpa using congrArg Prod.snd (hFinj h0))
  have hinjD : ∀ θ θ', Circle.exp (D θ) = Circle.exp (D θ') → Circle.exp θ = Circle.exp θ' := by
    intro θ θ' h
    have h1 : ∀ s, c (Circle.exp s, 0) = e (Circle.exp (D s), 0) := fun s => by
      have h' := hexp s 0 (by simpa using ha)
      rw [hA0, hb0] at h'
      rw [← h']
      exact (heg _ (hC0 s)).symm
    exact (Prod.ext_iff.1 (hinj ((h1 θ).trans (by rw [h, ← h1])))).1
  have hsign : (m : ℝ) = 1 ∧ (∀ θ, 0 < deriv D θ) ∨ (m : ℝ) = -1 ∧ ∀ θ, deriv D θ < 0 := by
    have hwrap : ∀ v : ℝ, Circle.exp v = Circle.exp (D 0) →
        ∀ s ∈ Ioo 0 (2 * Real.pi), D s ≠ v := fun v hv s hs h => by
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hinjD s 0 (by rw [h, hv]))
      rw [zero_add] at hn
      have h1 : (0 : ℝ) < n := by
        by_contra hle
        push Not at hle
        nlinarith [hs.1]
      have h2 : (n : ℝ) < 1 := by
        by_contra hge
        push Not at hge
        nlinarith [hs.2]
      have h1' : 0 < n := by exact_mod_cast h1
      have h2' : n < 1 := by exact_mod_cast h2
      omega
    have hmπ : D (2 * Real.pi) = D 0 + m * (2 * Real.pi) := by simpa using hm 0
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (m := 0) convex_univ
      (fun x _ => (hDs.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
      (fun x _ => (hnz x).2) with h | h
    · right
      refine ⟨?_, fun θ => h θ (mem_univ θ)⟩
      have hlt : D (2 * Real.pi) < D 0 := (strictAnti_of_deriv_neg fun θ => h θ (mem_univ θ)) hpi
      have hm0 : m < 0 := by
        have : (m : ℝ) < 0 := by nlinarith
        exact_mod_cast this
      by_contra hne
      have hm2 : (m : ℝ) ≤ -2 := by
        have : m ≤ -2 := by
          by_contra h2
          push Not at h2
          exact hne (by rw [show m = -1 by omega]; norm_num)
        exact_mod_cast this
      obtain ⟨s, hs, hsv⟩ := intermediate_value_Ioo' hpi.le D.continuous.continuousOn
        (show D 0 - 2 * Real.pi ∈ Ioo (D (2 * Real.pi)) (D 0) from ⟨by nlinarith, by linarith⟩)
      exact hwrap _ (by rw [Circle.exp_sub, Circle.exp_two_pi, div_one]) s hs hsv
    · left
      refine ⟨?_, fun θ => h θ (mem_univ θ)⟩
      have hlt : D 0 < D (2 * Real.pi) := (strictMono_of_deriv_pos fun θ => h θ (mem_univ θ)) hpi
      have hm0 : 0 < m := by
        have : (0 : ℝ) < m := by nlinarith
        exact_mod_cast this
      by_contra hne
      have hm2 : (2 : ℝ) ≤ m := by
        have : 2 ≤ m := by
          by_contra h2
          push Not at h2
          exact hne (by rw [show m = 1 by omega]; norm_num)
        exact_mod_cast this
      obtain ⟨s, hs, hsv⟩ := intermediate_value_Ioo hpi.le D.continuous.continuousOn
        (show D 0 + 2 * Real.pi ∈ Ioo (D 0) (D (2 * Real.pi)) from ⟨by linarith, by nlinarith⟩)
      exact hwrap _ (by rw [Circle.exp_add, Circle.exp_two_pi, mul_one]) s hs
        hsv
  refine ⟨A, b, a, m, ha, ?_, hAs, hbs, fun θ t k _ => ?_, fun θ t k _ => by simp [hb, hper],
    hb0, fun θ => ?_, fun θ => (hnz θ).1, fun θ t ht => ?_⟩
  · rcases hsign with ⟨h, -⟩ | ⟨h, -⟩
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  · simp only [hA, hρ, hwper, hmk]
    ring
  · have hS : IsOpen {p : ℝ × ℝ | |p.2| < a} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    have h := Circle.hasDerivAt_fst_slice (f := A) (p := (θ, 0))
      ((hAs.differentiableOn (by simp)).differentiableAt (hS.mem_nhds (by simpa using ha)))
    simp only [hA0] at h
    rw [← h.deriv]
    rcases hsign with ⟨hm', hd⟩ | ⟨hm', hd⟩ <;> rw [hm'] <;> nlinarith [hd θ]
  · rw [← hexp θ t ht, heg _ (haO θ t ht.le).1]
    rfl

/-- **Straightening of a band.**  If `c` carries the core into the core of `e`, a diffeomorphism
of the cylinder with compact support, which keeps the upper side, makes `c` near the core equal
to `e` with, possibly, the circle inverted and the sides exchanged. -/
theorem exists_band_straighten (hc : IsLocalDiffeomorph Icyl J ∞ c) (hinj : Injective c)
    (he : IsLocalDiffeomorph Icyl J ∞ e) (heinj : Injective e)
    (h0 : ∀ z, ∃ z', c (z, 0) = e (z', 0)) :
    ∃ (Γ : (Circle × ℝ) ≃ₘ^∞⟮Icyl, Icyl⟯ (Circle × ℝ)) (κ : Circle → Circle) (s ε R : ℝ),
      (κ = id ∨ κ = fun z => z⁻¹) ∧ (s = 1 ∨ s = -1) ∧ 0 < ε ∧
      (∀ q, R ≤ |q.2| → Γ q = q) ∧ (∀ q, 0 < q.2 ↔ 0 < (Γ q).2) ∧
      ∀ z t, |t| < ε → c (Γ (z, t)) = e (κ z, s * t) := by
  obtain ⟨A, b, a, m, ha, hm, hAs, hbs, hAper, hbper, hb0, hAd, hbd, hcA⟩ :=
    exists_band_lift hc hinj he heinj h0
  have hS : IsOpen {p : ℝ × ℝ | |p.2| < a} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hmem : ∀ θ : ℝ, {p : ℝ × ℝ | |p.2| < a} ∈ 𝓝 (θ, (0 : ℝ)) := fun θ =>
    hS.mem_nhds (by simpa using ha)
  have hm2 : (m : ℝ) * m = 1 := by rcases hm with rfl | rfl <;> norm_num
  have hcont : Continuous fun θ : ℝ => fderiv ℝ b (θ, 0) (0, 1) :=
    ((hbs.continuousOn_fderiv_of_isOpen hS (by simp)).clm_apply continuousOn_const).comp_continuous
      (continuous_id.prodMk continuous_const) fun θ => by simpa using ha
  obtain ⟨s, hs, hbs'⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ θ, 0 < s * fderiv ℝ b (θ, 0) (0, 1) := by
    rcases lt_or_gt_of_ne (hbd 0).symm with h | h
    · refine ⟨1, Or.inl rfl, fun θ => ?_⟩
      by_contra hle
      obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := θ) (b := 0) hcont.continuousOn
        (show (0 : ℝ) ∈ uIcc _ _ from mem_uIcc.2 (Or.inl ⟨by linarith [not_lt.1 hle], h.le⟩))
      exact hbd x hx
    · refine ⟨-1, Or.inr rfl, fun θ => ?_⟩
      by_contra hle
      obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := θ) (b := 0) hcont.continuousOn
        (show (0 : ℝ) ∈ uIcc _ _ from mem_uIcc.2 (Or.inr ⟨h.le, by linarith [not_lt.1 hle]⟩))
      exact hbd x hx
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((m : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hL' : ∀ p : ℝ × ℝ, L p = (m * p.1, p.2) := fun p => by simp [hL]
  have hLS : MapsTo L {p : ℝ × ℝ | |p.2| < a} {p | |p.2| < a} := fun p hp => by simpa [hL'] using hp
  have hflip : ∀ (θ t : ℝ) (k : ℤ), ((m : ℝ) * (θ + k * (2 * Real.pi)), t) =
      (m * θ + ((m * k : ℤ) : ℝ) * (2 * Real.pi), t) := fun θ t k => by push_cast; ring_nf
  obtain ⟨Γ, ε, R, hε, hΓ, hΓR⟩ := Circle.exists_diffeomorph_cylinder_germ
    (A := A ∘ L) (b := fun p => s * b (L p)) ha (hAs.comp L.contDiff.contDiffOn hLS)
    (contDiffOn_const.mul (hbs.comp L.contDiff.contDiffOn hLS))
    (fun θ t k ht => by
      simp only [comp_apply, hL', hflip, hAper _ _ _ ht]
      push_cast
      linear_combination ((k : ℝ) * (2 * Real.pi)) * hm2)
    (fun θ t k ht => by simp only [hL', hflip, hbper _ _ _ ht])
    (fun θ => by simp [hL', hb0])
    (fun θ => by
      have hθ : L (θ, 0) = ((m : ℝ) * θ, 0) := hL' _
      rw [fderiv_comp _ ((hAs.differentiableOn (by simp)).differentiableAt
        (by rw [hθ]; exact hmem _)) L.differentiableAt, L.fderiv]
      show 0 < fderiv ℝ A (L (θ, 0)) (L (1, 0))
      rw [hθ, show L (1, 0) = (m : ℝ) • ((1, 0) : ℝ × ℝ) by simp [hL'], map_smul]
      exact hAd _)
    (fun θ => by
      have hθ : L (θ, 0) = ((m : ℝ) * θ, 0) := hL' _
      have hd := (hbs.differentiableOn (by simp)).differentiableAt (hmem ((m : ℝ) * θ))
      rw [← hθ] at hd
      have hd' : HasFDerivAt (fun p => s * b (L p))
          (s • (fderiv ℝ b (L (θ, 0))).comp L) (θ, 0) :=
        (hd.hasFDerivAt.comp _ L.hasFDerivAt).const_mul s
      rw [hd'.fderiv]
      show 0 < s * fderiv ℝ b (L (θ, 0)) (L (0, 1))
      rw [hθ, show L (0, 1) = ((0, 1) : ℝ × ℝ) by simp [hL']]
      exact hbs' _)
  -- the inversion of the circle
  obtain ⟨κ, hκ', hκ, hκκ⟩ : ∃ κ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      ((κ : Circle → Circle) = id ∨ (κ : Circle → Circle) = fun z => z⁻¹) ∧
      (∀ θ, κ (Circle.exp θ) = Circle.exp (m * θ)) ∧ ∀ z, κ (κ z) = z := by
    rcases hm with rfl | rfl
    · exact ⟨Diffeomorph.refl _ _ _, Or.inl rfl, fun θ => by simp, fun z => rfl⟩
    · refine ⟨{ toEquiv := Equiv.inv Circle
                contMDiff_toFun := contMDiff_inv _ _
                contMDiff_invFun := contMDiff_inv _ _ }, Or.inr rfl, fun θ => ?_, fun z => inv_inv z⟩
      show (Circle.exp θ)⁻¹ = _
      simp [Circle.exp_neg]
  have hgerm : ∀ z t, |t| < min ε a →
      c (κ z, t) = e ((Γ (z, t)).1, s * (Γ (z, t)).2) := by
    intro z t ht
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [hκ, hcA _ t (ht.trans_le (min_le_right _ _)), hΓ θ t (ht.trans_le (min_le_left _ _))]
    simp only [comp_apply, hL']
    rw [← mul_assoc, show s * s = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
  -- the inverse of the extension, conjugated by the inversion
  set K : (Circle × ℝ) ≃ₘ^∞⟮Icyl, Icyl⟯ (Circle × ℝ) :=
    κ.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞) with hK
  have hKq : ∀ q, K q = (κ q.1, q.2) := fun q => rfl
  set Γ' := (K.trans Γ.symm).trans K with hΓ'
  have hΓ'q : ∀ q, Γ' q = K (Γ.symm (K q)) := fun q => rfl
  have hcore : ∀ z, (Γ (z, (0 : ℝ))).2 = 0 := fun z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [hΓ θ 0 (by simpa using hε)]
    simp [hL', hb0]
  have hfix : ∀ q : Circle × ℝ, R ≤ |q.2| → Γ.symm q = q := fun q hq => by
    conv_lhs => rw [← hΓR q hq]
    exact Γ.symm_apply_apply q
  have hsurj : ∀ y : Circle, ∃ z, Γ (z, (0 : ℝ)) = (y, 0) := fun y => by
    obtain ⟨u, rfl⟩ := Circle.exp_surjective y
    obtain ⟨θ, hθ⟩ := Circle.surjective_of_add_int_mul (f := fun θ => (A ∘ L) (θ, 0))
      ((hAs.comp L.contDiff.contDiffOn hLS).continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) fun θ => by simpa using ha)
      (fun θ k => by
        simp only [comp_apply, hL', hflip, hAper _ _ _ (show |(0 : ℝ)| < a by simpa using ha)]
        push_cast
        linear_combination ((k : ℝ) * (2 * Real.pi)) * hm2) u
    refine ⟨Circle.exp θ, ?_⟩
    rw [hΓ θ 0 (by simpa using hε), ← hθ]
    simp [hL', hb0]
  have hcore' : ∀ y, (Γ.symm (y, (0 : ℝ))).2 = 0 := fun y => by
    obtain ⟨z, hz⟩ := hsurj y
    rw [← hz, Γ.symm_apply_apply]
  -- the sides are kept
  have hside : ∀ Φ : (Circle × ℝ) ≃ₘ^∞⟮Icyl, Icyl⟯ (Circle × ℝ),
      (∀ q, R ≤ |q.2| → Φ q = q) → (∀ z, (Φ.symm (z, (0 : ℝ))).2 = 0) →
      ∀ q : Circle × ℝ, 0 < q.2 → 0 < (Φ q).2 := by
    intro Φ hΦ hΦ0 q hq
    by_contra hle
    have hT : Continuous fun t : ℝ => (Φ (q.1, t)).2 :=
      continuous_snd.comp (Φ.continuous.comp (continuous_const.prodMk continuous_id))
    set T := max q.2 R + 1 with hTdef
    have hqT : q.2 ≤ T := by linarith [le_max_left q.2 R]
    have hT' : (Φ (q.1, T)).2 = T := by
      rw [hΦ _ (le_trans (le_trans (le_max_right q.2 R) (by linarith)) (le_abs_self T))]
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hqT hT.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hle, by rw [hT']; linarith⟩)
    have h1 : (Φ.symm (Φ (q.1, t))).2 = 0 := by
      rw [show Φ (q.1, t) = ((Φ (q.1, t)).1, (0 : ℝ)) from Prod.ext rfl ht0]
      exact hΦ0 _
    rw [Φ.symm_apply_apply] at h1
    linarith [ht.1, show t = 0 from h1]
  have hdown : ∀ q : Circle × ℝ, 0 < q.2 ↔ 0 < (Γ.symm q).2 := fun q =>
    ⟨hside Γ.symm hfix hcore q, fun h => by
      simpa using hside Γ hΓR (fun z => hcore' z) _ h⟩
  obtain ⟨ε', hε', hsmall⟩ : ∃ ε' > 0, ∀ (z : Circle) (t : ℝ), |t| < ε' →
      |(Γ.symm (κ z, t)).2| < min ε a := by
    obtain ⟨U, V, -, hV, hU, h0V, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
      (isCompact_singleton (x := (0 : ℝ)))
      ((isOpen_lt continuous_abs continuous_const (g := fun _ => min ε a)).preimage
        (continuous_snd.comp Γ.symm.continuous)) (by
        rintro ⟨z, t⟩ ⟨-, rfl⟩
        show |(Γ.symm (z, (0 : ℝ))).2| < min ε a
        rw [hcore', abs_zero]
        exact lt_min hε ha)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
    exact ⟨δ, hδ, fun z t ht => hUV (mk_mem_prod (hU (mem_univ (κ z)))
      (hball (by simpa using ht)))⟩
  refine ⟨Γ', κ, s, ε', R, hκ', hs, hε', fun q hq => ?_, fun q => ?_, fun z t ht => ?_⟩
  · rw [hΓ'q, hfix _ (by rwa [hKq]), hKq, hKq, hκκ]
  · exact hdown (K q)
  · have h1 := hgerm (Γ.symm (κ z, t)).1 (Γ.symm (κ z, t)).2 (hsmall _ _ ht)
    rw [Prod.mk.eta, Γ.apply_symm_apply] at h1
    exact h1

end Manifold
