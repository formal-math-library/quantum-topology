import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.Arc
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfOpenArcs
import Canon.Other.Proofs.Manifold.Surgery.Gluing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tubes from tubes along the pieces of a link

A link covered by regular arcs, with a tube along each of them, has tubes as soon as the tubes of
the arcs agree where the arcs meet and meet only there. Tubes which are known only near their
cores are brought to the whole plane by a smooth embedding of the plane in a small disc that
fixes the unit disc.

## Main results

* `Canon.exists_discSquash`: the embedding of the plane;
* `Canon.Link.exists_openTubes_of_pieces`: the tubes of the link.
-/

noncomputable section

open Set Filter Function Real
open scoped Topology ContDiff

namespace Canon

/-- An increasing smooth function with values in `(-53/50, 53/50)` fixing `[-1, 1]`. -/
private def squashLine (x : ℝ) : ℝ :=
  x + smoothTransition (50 * (x - 1)) * (1 + 3 / 100 * arctan x - x) -
    smoothTransition (50 * (-x - 1)) * (1 + 3 / 100 * arctan (-x) + x)

private theorem squashLine_neg (x : ℝ) : squashLine (-x) = -squashLine x := by
  simp only [squashLine, neg_neg]
  ring

private theorem squashLine_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    squashLine x = x + smoothTransition (50 * (x - 1)) * (1 + 3 / 100 * arctan x - x) := by
  simp [squashLine, smoothTransition.zero_of_nonpos (show 50 * (-x - 1) ≤ (0 : ℝ) by linarith)]

private theorem arctan_bounds {x : ℝ} (hx : 1 ≤ x) :
    51 / 50 ≤ 1 + 3 / 100 * arctan x ∧ 1 + 3 / 100 * arctan x < 53 / 50 := by
  have h1 := arctan_one ▸ arctan_strictMono.monotone hx
  have h2 := arctan_lt_pi_div_two x
  have := pi_gt_three
  have := pi_lt_d2
  constructor <;> linarith

private theorem contDiff_squashLine : ContDiff ℝ ∞ squashLine := by
  unfold squashLine
  exact ((contDiff_id.add ((smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
      ((contDiff_const.add (contDiff_const.mul contDiff_arctan)).sub contDiff_id))).sub
    ((smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_neg.sub contDiff_const))).mul
      ((contDiff_const.add (contDiff_const.mul (contDiff_arctan.comp contDiff_neg))).add
        contDiff_id)))

private theorem squashLine_lt {x : ℝ} (hx : 0 ≤ x) : squashLine x < 53 / 50 := by
  rw [squashLine_of_nonneg hx]
  rcases le_or_gt x 1 with h | h
  · rw [smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
    linarith
  have hb := arctan_bounds h.le
  rcases le_or_gt (51 / 50) x with h' | h'
  · rw [smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]
    exact hb.2
  · nlinarith [smoothTransition.nonneg (50 * (x - 1)), smoothTransition.le_one (50 * (x - 1))]

private theorem deriv_squashLine_pos (x : ℝ) : 0 < deriv squashLine x := by
  wlog hx : 0 ≤ x generalizing x
  · have := this (-x) (by linarith)
    have e : deriv (fun y => squashLine (-y)) x = -deriv squashLine (-x) :=
      deriv_comp_neg squashLine x
    rw [show (fun y => squashLine (-y)) = fun y => -squashLine y from funext squashLine_neg,
      deriv.fun_neg] at e
    linarith
  set σ : ℝ → ℝ := fun y => smoothTransition (50 * (y - 1))
  have hσ : ContDiff ℝ ∞ σ :=
    smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hd : HasDerivAt (fun y => y + σ y * (1 + 3 / 100 * arctan y - y))
      (1 + (deriv σ x * (1 + 3 / 100 * arctan x - x) +
        σ x * (3 / 100 * (1 / (1 + x ^ 2)) - 1))) x :=
    (hasDerivAt_id x).add (((hσ.differentiable (by simp) x).hasDerivAt).mul
      (((hasDerivAt_arctan x).const_mul _ |>.const_add 1).sub (hasDerivAt_id x)))
  have heq : squashLine =ᶠ[𝓝 x] fun y => y + σ y * (1 + 3 / 100 * arctan y - y) := by
    filter_upwards [eventually_gt_nhds (show -1 < x by linarith)] with y hy
    simp [squashLine, σ, smoothTransition.zero_of_nonpos (show 50 * (-y - 1) ≤ (0 : ℝ) by linarith)]
  rw [heq.deriv_eq, hd.deriv]
  have h0 : 0 < 3 / 100 * (1 / (1 + x ^ 2)) := by positivity
  have h1 : 0 ≤ deriv σ x * (1 + 3 / 100 * arctan x - x) := by
    have hflat : ∀ {c : ℝ}, σ =ᶠ[𝓝 x] (fun _ => c) → deriv σ x = 0 := fun e => by
      rw [e.deriv_eq, deriv_const]
    rcases lt_or_ge x 1 with h | h
    · rw [hflat (c := 0) (by
        filter_upwards [eventually_lt_nhds h] with y hy
        exact smoothTransition.zero_of_nonpos (by linarith)), zero_mul]
    rcases lt_or_ge (51 / 50) x with h' | h'
    · rw [hflat (c := 1) (by
        filter_upwards [eventually_gt_nhds h'] with y hy
        exact smoothTransition.one_of_one_le (by linarith)), zero_mul]
    exact mul_nonneg (Monotone.deriv_nonneg fun a b hab =>
      smoothTransition.monotone (by linarith)) (by linarith [(arctan_bounds h).1])
  rcases eq_or_lt_of_le (smoothTransition.le_one (50 * (x - 1))) with h2 | h2
  · rw [show σ x = 1 from h2]
    linarith
  · nlinarith [smoothTransition.nonneg (50 * (x - 1))]

/-- A smooth embedding of the plane in the disc of radius `3/2` that fixes the unit disc. -/
theorem exists_discSquash : ∃ q : ℂ → ℂ, ContDiff ℝ ∞ q ∧ Injective q ∧
    (∀ z, Bijective (fderiv ℝ q z)) ∧ (∀ z, ‖q z‖ < 3 / 2) ∧ ∀ z, ‖z‖ ≤ 1 → q z = z := by
  have hfix : ∀ x : ℝ, |x| ≤ 1 → squashLine x = x := fun x hx => by
    obtain ⟨h0, h1⟩ := abs_le.1 hx
    simp [squashLine, smoothTransition.zero_of_nonpos (show 50 * (x - 1) ≤ (0 : ℝ) by linarith),
      smoothTransition.zero_of_nonpos (show 50 * (-x - 1) ≤ (0 : ℝ) by linarith)]
  have hlt : ∀ x : ℝ, |squashLine x| < 53 / 50 := fun x => by
    have hmono := (strictMono_of_deriv_pos deriv_squashLine_pos).monotone
    have h0 := hfix 0 (by simp)
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg (h0 ▸ hmono h)]
      exact squashLine_lt h
    · rw [abs_of_nonpos (h0 ▸ hmono h), ← squashLine_neg]
      exact squashLine_lt (neg_nonneg.2 h)
  have hd : ∀ x, HasDerivAt squashLine (deriv squashLine x) x := fun x =>
    (contDiff_squashLine.differentiable (by simp) x).hasDerivAt
  refine ⟨fun z => squashLine z.re + squashLine z.im * Complex.I,
    (Complex.ofRealCLM.contDiff.comp (contDiff_squashLine.comp Complex.reCLM.contDiff)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_squashLine.comp Complex.imCLM.contDiff)).mul
        contDiff_const), fun z w e => ?_, fun z => ?_, fun z => ?_, fun z hz => ?_⟩
  · have h := strictMono_of_deriv_pos deriv_squashLine_pos
    exact Complex.ext (h.injective (by simpa using congrArg Complex.re e))
      (h.injective (by simpa using congrArg Complex.im e))
  · set D := fderiv ℝ (fun z : ℂ => (squashLine z.re : ℂ) + squashLine z.im * Complex.I) z
    have hD : ∀ v : ℂ, D v =
        (deriv squashLine z.re * v.re : ℝ) + (deriv squashLine z.im * v.im : ℝ) * Complex.I :=
      fun v => by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp z
        ((hd z.re).hasFDerivAt.comp z Complex.reCLM.hasFDerivAt)
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp z
        ((hd z.im).hasFDerivAt.comp z Complex.imCLM.hasFDerivAt)
      have h3 := h1.add (h2.mul_const Complex.I)
      simp only [D]
      erw [h3.fderiv]
      simp [mul_comm]
    have hinj : Injective D := (injective_iff_map_eq_zero _).2 fun v hv => by
      rw [hD] at hv
      exact Complex.ext (by simpa [(deriv_squashLine_pos _).ne'] using congrArg Complex.re hv)
        (by simpa [(deriv_squashLine_pos _).ne'] using congrArg Complex.im hv)
    exact ⟨hinj, LinearMap.surjective_of_injective (f := D.toLinearMap) hinj⟩
  · refine (abs_lt_of_sq_lt_sq ?_ (by norm_num)).trans_le' (le_abs_self _)
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    nlinarith [sq_lt_sq' (abs_lt.1 (hlt z.re)).1 (abs_lt.1 (hlt z.re)).2,
      sq_lt_sq' (abs_lt.1 (hlt z.im)).1 (abs_lt.1 (hlt z.im)).2]
  · dsimp only
    rw [hfix _ ((Complex.abs_re_le_norm z).trans hz), hfix _ ((Complex.abs_im_le_norm z).trans hz)]
    exact Complex.re_add_im z

namespace Link

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **Tubes from pieces.** A link covered by regular arcs has tubes that are given tubes along
these arcs, when those agree where the arcs meet and have common points only there. -/
theorem exists_openTubes_of_pieces (L : Link) {α : Type*} (I : α → Set ℝ) (γ : α → ℝ → E3)
    (P : α → ℝ × ℂ → E3) (hI : ∀ a, IsOpen (I a))
    (hsub : ∀ a, γ a '' I a ⊆ L.image) (hcover : L.image ⊆ ⋃ a, γ a '' I a)
    (hcore : ∀ a, ∀ s ∈ I a, P a (s, 0) = γ a s)
    (hne : ∀ a, ∀ s ∈ I a, deriv (γ a) s ≠ 0)
    (hsmooth : ∀ a, ContDiffOn ℝ ∞ (P a) (I a ×ˢ univ))
    (hbij : ∀ a, ∀ p ∈ I a ×ˢ univ, Bijective (fderiv ℝ (P a) p))
    (hagree : ∀ a b, ∀ s ∈ I a, ∀ t ∈ I b, γ a s = γ b t → ∀ e, P a (s, e) = P b (t, e))
    (hmeet : ∀ a b, ∀ s ∈ I a, ∀ t ∈ I b, ∀ e e', P a (s, e) = P b (t, e') →
      γ a s = γ b t ∧ e = e') :
    ∃ τ : Fin L.numComponents → ℝ × ℂ → E3, L.IsOpenTubeFamily τ ∧
      ∀ i u a, ∀ s ∈ I a, L.curve i u = γ a s → ∀ e, τ i (u, e) = P a (s, e) := by
  have hpl : ∀ i u, ∃ a, ∃ s ∈ I a, γ a s = L.curve i u := fun i u => by
    simpa using hcover (mem_iUnion.2 ⟨i, u, rfl⟩)
  choose a s hs e using hpl
  set τ : Fin L.numComponents → ℝ × ℂ → E3 := fun i p => P (a i p.1) (s i p.1, p.2) with hτ
  have spec : ∀ i u b, ∀ v ∈ I b, L.curve i u = γ b v → ∀ z, τ i (u, z) = P b (v, z) :=
    fun i u b v hv h z => hagree _ b _ (hs i u) v hv ((e i u).trans h) z
  have hγ : ∀ b, ContDiffOn ℝ ∞ (γ b) (I b) := fun b =>
    ((hsmooth b).comp (contDiffOn_id.prodMk contDiffOn_const) fun v hv => ⟨hv, trivial⟩).congr
      fun v hv => (hcore b v hv).symm
  -- near each of its parameters a tube is the tube of one piece after a change of parameter
  have loc : ∀ i u, ∃ φ : ℝ → ℝ, ContDiffAt ℝ ∞ φ u ∧ deriv φ u ≠ 0 ∧ φ u ∈ I (a i u) ∧
      ∀ z, τ i =ᶠ[𝓝 (u, z)] fun p => P (a i u) (φ p.1, p.2) := by
    intro i u
    obtain ⟨ψ, J, hJ, hsJ, hJI, hψ, -, hJψ, -⟩ :=
      exists_chart_of_arc (hI _) (hγ (a i u)) (hs i u) (hne _ _ (hs i u))
    set φ : ℝ → ℝ := fun w => (ψ (L.curve i w)).1
    have hu : L.curve i u ∈ ψ.source := e i u ▸ (hJψ _ hsJ).1
    have hφu : φ u = s i u := by simp only [φ, ← e i u, (hJψ _ hsJ).2]
    have hev : ∀ᶠ w in 𝓝 u, φ w ∈ I (a i u) ∧ L.curve i w = γ (a i u) (φ w) := by
      filter_upwards [L.eventually_mem_arc hJ ((hγ _).mono hJI)
        ((image_mono hJI).trans (hsub _)) hsJ (hne _ _ (hs i u)) (e i u).symm]
        with w ⟨v, hv, hw⟩
      simp only [φ, hw, (hJψ v hv).2]
      exact ⟨hJI hv, trivial⟩
    have hφd : ContDiffAt ℝ ∞ φ u := contDiffAt_fst.comp u
      ((hψ.contDiffAt (ψ.open_source.mem_nhds hu)).comp u (L.smooth i).contDiffAt)
    refine ⟨φ, hφd, fun h0 => L.deriv_ne_zero i u ?_, hφu ▸ hs i u, fun z => ?_⟩
    · have hd := (((hγ (a i u)).contDiffAt ((hI _).mem_nhds (hφu ▸ hs i u))).differentiableAt
        (by simp)).hasDerivAt.scomp u (hφd.differentiableAt (by simp)).hasDerivAt
      rw [h0, zero_smul] at hd
      exact (hd.congr_of_eventuallyEq (hev.mono fun w hw => hw.2)).deriv
    · filter_upwards [(continuous_fst.tendsto (u, z)).eventually hev] with p hp
      exact spec i p.1 _ _ hp.1 hp.2 p.2
  refine ⟨τ, ⟨fun i => contDiff_iff_contDiffAt.2 fun p => ?_, fun i u z => ?_, fun i p => ?_,
    fun i j p q h => ?_, fun i u => (hcore _ _ (hs i u)).trans (e i u)⟩, spec⟩
  · obtain ⟨φ, hφ, -, hmem, heq⟩ := loc i p.1
    refine ContDiffAt.congr_of_eventuallyEq ?_ (heq p.2)
    exact ((hsmooth _).contDiffAt (((hI _).prod isOpen_univ).mem_nhds ⟨hmem, trivial⟩)).comp p
      ((hφ.comp p contDiffAt_fst).prodMk contDiffAt_snd)
  · exact spec i (u + 1) _ _ (hs i u) (((L.periodic i) u).trans (e i u).symm) z
  · obtain ⟨φ, hφ, hφ', hmem, heq⟩ := loc i p.1
    rw [(heq p.2).fderiv_eq]
    have hP := ((hsmooth (a i p.1)).contDiffAt (((hI _).prod isOpen_univ).mem_nhds
      (show (φ p.1, p.2) ∈ I (a i p.1) ×ˢ univ from ⟨hmem, trivial⟩))).differentiableAt (by simp)
    have hd := hP.hasFDerivAt.comp p
      (((hφ.differentiableAt (by simp)).hasFDerivAt.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd)
    erw [hd.fderiv]
    refine (hbij _ _ ⟨hmem, trivial⟩).comp ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_,
      fun w => ⟨(w.1 / deriv φ p.1, w.2), ?_⟩⟩
    · simp [Prod.ext_iff, hφ'] at hv
      exact Prod.ext hv.1 hv.2
    · simp [div_mul_cancel₀ _ hφ']
  · obtain ⟨h1, h2⟩ := hmeet _ _ _ (hs i p.1) _ (hs j q.1) _ _ h
    rw [e, e] at h1
    exact ⟨(L.eq_imp i j _ _ h1).1, h2, (L.eq_imp i j _ _ h1).2⟩

end Link

end Canon

end
