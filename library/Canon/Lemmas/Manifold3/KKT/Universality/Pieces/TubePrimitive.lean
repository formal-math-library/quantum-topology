/-
Closed one-forms around a component of a link whose meridian period vanishes.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.ClosedPullback
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Closed one-forms around a component with vanishing meridian period

On a punctured solid torus of a tube a closed one-form lifts to an exact form of the half space of
`(t, log w)`.  If its period on a meridian vanishes, it is a multiple of `dt` plus the differential
of a function, and cutting off the function leaves a form which extends over the core.

## Main definitions and results

* `Knot.Tube.exists_primitive_near_core`: the function.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Knot.Tube

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The coordinates `(t, log w)` of the punctured open solid torus `0 < ‖w‖ < 1`. -/
def logDomain : Set (ℝ × ℂ) := {p | p.2.re < 0}

@[simp] theorem mem_logDomain {p : ℝ × ℂ} : p ∈ logDomain ↔ p.2.re < 0 := Iff.rfl

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- An injective differential from `ℝ × ℂ` to a tangent space is surjective. -/
theorem surjective_of_injective_mfderiv {f : ℝ × ℂ → M} {p : ℝ × ℂ}
    (h : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p)) :
    Surjective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p) := by
  have hdim : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  let A : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) hdim).1 h

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The tube in the coordinates `(t, log w)`: smooth, with bijective differential. -/
theorem contMDiff_logTube (T : Tube L) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun p : ℝ × ℂ => T i (p.1, Complex.exp p.2)) ∧
      ∀ p, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p : ℝ × ℂ => T i (p.1, Complex.exp p.2)) p) := by
  have hT : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact T.contMDiff i
  have he : ∀ p : ℝ × ℂ, HasFDerivAt (fun p : ℝ × ℂ => (p.1, Complex.exp p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (Complex.exp p.2 • ContinuousLinearMap.snd ℝ ℝ ℂ)) p := fun p =>
    hasFDerivAt_fst.prodMk hasFDerivAt_snd.cexp
  have hes : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (fun p : ℝ × ℂ => (p.1, Complex.exp p.2)) :=
    (contDiff_fst.prodMk (Complex.contDiff_exp.comp contDiff_snd)).contMDiff
  refine ⟨hT.comp hes, fun p => ?_⟩
  have hTb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (p.1, Complex.exp p.2)) := by
    have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (p.1, Complex.exp p.2)) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact T.mfderiv_injective i _
    exact ⟨hinj, surjective_of_injective_mfderiv hinj⟩
  rw [show (fun p : ℝ × ℂ => T i (p.1, Complex.exp p.2)) =
    T i ∘ fun p : ℝ × ℂ => (p.1, Complex.exp p.2) from rfl,
    mfderiv_comp p (hT.mdifferentiableAt (by simp)) (hes.mdifferentiableAt (by simp))]
  refine hTb.comp ?_
  rw [mfderiv_eq_fderiv, (he p).fderiv]
  refine ⟨fun a b hab => ?_, fun a => ⟨(a.1, a.2 / Complex.exp p.2), ?_⟩⟩
  · have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    exact Prod.ext h1 (mul_left_cancel₀ (Complex.exp_ne_zero p.2) h2)
  · refine Prod.ext rfl ?_
    show Complex.exp p.2 * (a.2 / Complex.exp p.2) = a.2
    rw [mul_div_cancel₀ _ (Complex.exp_ne_zero _)]

open Classical in
/-- A one-form closed on a punctured solid torus of a tube with vanishing period on a meridian is,
off the differential of a function supported in the solid torus and smooth off the core, exact
near every point of the core with a primitive smooth at the core. -/
theorem exists_primitive_near_core (T : Tube L) (i : Fin n)
    {ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {U : Set M}
    (hTU : ∀ t w, w ≠ 0 → ‖w‖ < 1 → T i (t, w) ∈ U)
    (hν : Manifold.IsSmoothFormOn (𝓡 3) U ν) (hd : ∀ x ∈ U, Manifold.extDeriv (𝓡 3) ν x = 0)
    (hper : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      Manifold.loopIntegral (fun s : ℝ => T i (0, r * Complex.exp (s * Complex.I))) ν = 0) :
    ∃ f : M → ℝ, (∀ y ∉ range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f y) ∧
      (∀ y ∉ T i '' (univ ×ˢ closedBall 0 (1 / 2)), f y = 0) ∧
      ∀ t₀, ∃ (V : Set M) (g : M → ℝ), IsOpen V ∧ L i t₀ ∈ V ∧
        V ⊆ T i '' (univ ×ˢ ball 0 1) ∧ (∀ y ∈ V, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g y) ∧
        ∀ y ∈ V \ range (L i), Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) g) y =
          ν y - Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) f) y := by
  set F : ℝ × ℂ → M := fun p => T i (p.1, Complex.exp p.2) with hFdef
  obtain ⟨hF, hFb⟩ := T.contMDiff_logTube i
  have hT : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact T.contMDiff i
  have hHo : IsOpen logDomain := isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const
  have hHc : Convex ℝ logDomain :=
    convex_halfSpace_lt (Complex.reLm.comp (LinearMap.snd ℝ ℝ ℂ)).isLinear 0
  have hHU : MapsTo F logDomain U := fun p hp => hTU _ _ (Complex.exp_ne_zero _) (by
    rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hp)
  -- the primitive on the half space
  obtain ⟨h, hhon, hhd⟩ := Manifold.exists_primitive_of_convex hHo hHc
    (show ((0, -1) : ℝ × ℂ) ∈ logDomain by simp) (fun p _ => hF p) hHU hν hd
  have hhs : ∀ p ∈ logDomain, ContDiffAt ℝ ∞ h p := fun p hp =>
    hhon.contDiffAt (hHo.mem_nhds hp)
  -- invariance under the periods
  have hshift : ∀ v : ℝ × ℂ, v.2.re = 0 → (∀ p, F (p + v) = F p) →
      ∀ p ∈ logDomain, ∀ q ∈ logDomain, h (p + v) - h p = h (q + v) - h q :=
    fun v hv hFv p hp q hq => Manifold.primitive_add_sub_eq hHo hHc (fun p _ => hF p) hhon hhd
      (fun x hx => by simpa [hv] using hx) (fun x _ => hFv x) hp hq
  set vt : ℝ × ℂ := (2 * Real.pi, 0) with hvt
  set vθ : ℝ × ℂ := (0, 2 * Real.pi * Complex.I) with hvθ
  have hFt : ∀ p, F (p + vt) = F p := fun p => by simp [F, vt, T.periodic]
  have hFθ : ∀ p, F (p + vθ) = F p := fun p => by
    simp [F, vθ, Complex.exp_add, Complex.exp_two_pi_mul_I]
  set p₀ : ℝ × ℂ := (0, -1) with hp₀
  have hp₀m : p₀ ∈ logDomain := by simp [p₀]
  have hθ0 : ∀ p ∈ logDomain, h (p + vθ) = h p := by
    obtain ⟨r, hr0, hr1, hint⟩ := hper
    set a : ℝ → ℝ × ℂ := fun s => (0, (Real.log r : ℂ) + s * Complex.I) with hadef
    have ha : ContDiff ℝ 1 a :=
      contDiff_const.prodMk (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))
    have haH : ∀ s, a s ∈ logDomain := fun s => by simp [a, Real.log_neg hr0 hr1]
    have hcurve : (fun s : ℝ => T i (0, r * Complex.exp (s * Complex.I))) = fun s => F (a s) := by
      funext s
      simp only [F, a, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr0]
    rw [hcurve, Manifold.loopIntegral_eq_sub hHo
      (fun p hp => ((hhs p hp).of_le (by simp)).contDiffWithinAt) hhd
      (fun p _ => hF.mdifferentiableAt (by simp)) ha haH] at hint
    intro p hp
    have h1 := hshift vθ (by simp [vθ]) hFθ p hp (a 0) (haH 0)
    rw [show a 0 + vθ = a (2 * Real.pi) by simp [a, vθ]] at h1
    linarith
  set q : ℝ := h (p₀ + vt) - h p₀ with hq
  let hb : ℝ × ℂ → ℝ := fun p => h p - q / (2 * Real.pi) * p.1
  have hbper : ∀ p ∈ logDomain, ∀ v : ℝ × ℂ, (v = vt ∨ v = vθ) → hb (p + v) = hb p := by
    rintro p hp v (rfl | rfl)
    · have h1 := hshift vt (by simp [vt]) hFt p hp p₀ hp₀m
      simp only [hb, vt, Prod.fst_add]
      field_simp
      rw [← hq] at h1
      linear_combination (2 * Real.pi) * h1
    · simp [hb, hθ0 p hp, vθ]
  have hbint : ∀ (v : ℝ × ℂ), (v = vt ∨ v = vθ) → ∀ (k : ℤ), ∀ p ∈ logDomain,
      hb (p + (k : ℝ) • v) = hb p := by
    intro v hv k
    have hv0 : v.2.re = 0 := by rcases hv with rfl | rfl <;> simp [vt, vθ]
    induction k using Int.induction_on with
    | zero => simp
    | succ j ih =>
      intro p hp
      have hm : p + ((j : ℤ) : ℝ) • v ∈ logDomain := by simpa [hv0] using hp
      rw [← ih p hp, ← hbper _ hm v hv, add_assoc]
      congr 1
      push_cast
      rw [add_smul, one_smul]
    | pred j ih =>
      intro p hp
      have hm : p + ((-(j : ℤ) - 1 : ℤ) : ℝ) • v ∈ logDomain := by simpa [hv0] using hp
      rw [← ih p hp, ← hbper _ hm v hv, add_assoc]
      congr 1
      push_cast
      rw [sub_smul, one_smul, sub_add_cancel]
  have hbF : ∀ p ∈ logDomain, ∀ p' ∈ logDomain, F p = F p' → hb p = hb p' := by
    intro p hp p' hp' he
    obtain ⟨-, hw, k, hk⟩ := T.injective he
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hw
    have hp'' : p' + (m : ℝ) • vθ ∈ logDomain := by simpa [vθ] using hp'
    rw [← hbint vθ (Or.inr rfl) m p' hp', ← hbint vt (Or.inl rfl) k _ hp'']
    congr 1
    refine Prod.ext ?_ ?_
    · simp [vt, vθ]; linarith
    · simp [vt, vθ, Complex.real_smul, hm]
  -- the function
  let χ : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hχ0 : ∀ w : ℂ, 1 / 2 < ‖w‖ → χ w = 0 := fun w hw => χ.zero_of_le_dist (by rw [dist_zero_right]; exact hw.le)
  let f : M → ℝ := fun y =>
    if hy : ∃ p ∈ logDomain, F p = y then χ (Complex.exp hy.choose.2) * hb hy.choose else 0
  have hfF : ∀ p ∈ logDomain, f (F p) = χ (Complex.exp p.2) * hb p := fun p hp => by
    have hy : ∃ p' ∈ logDomain, F p' = F p := ⟨p, hp, rfl⟩
    simp only [f, dif_pos hy]
    rw [hbF _ hy.choose_spec.1 p hp hy.choose_spec.2, (T.injective hy.choose_spec.2).2.1]
  have hrng : ∀ t (w : ℂ), w ≠ 0 → ‖w‖ < 1 → ∃ p ∈ logDomain, F p = T i (t, w) := fun t w hw0 hw1 =>
    ⟨(t, Complex.log w), by simpa [Complex.log_re] using Real.log_neg (norm_pos_iff.2 hw0) hw1,
      by simp [F, Complex.exp_log hw0]⟩
  have hsupp : ∀ y ∉ T i '' (univ ×ˢ closedBall 0 (1 / 2)), f y = 0 := by
    intro y hy
    simp only [f]
    split_ifs with h'
    · obtain ⟨-, he⟩ := h'.choose_spec
      rw [hχ0 _ (lt_of_not_ge fun hle => hy
        ⟨(h'.choose.1, Complex.exp h'.choose.2), ⟨mem_univ _, by simpa using hle⟩, he⟩), zero_mul]
    · rfl
  have hclosed : IsClosed (T i '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2))) := by
    refine IsCompact.isClosed ?_
    have h1 : T i '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2)) =
        T i '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) (1 / 2)) := by
      refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) le_rfl))
      rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      have hper' : Function.Periodic (fun t => T i (t, w)) (2 * Real.pi) := fun t =>
        T.periodic i t w
      obtain ⟨t', ht', he⟩ := hper'.exists_mem_Ico₀ Real.two_pi_pos t
      exact ⟨(t', w), ⟨Ico_subset_Icc_self ht', hw⟩, he.symm⟩
    rw [h1]
    exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image hT.continuous
  have hfs : ∀ y ∉ range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f y := by
    intro y hy
    by_cases hyT : y ∈ T i '' (univ ×ˢ closedBall 0 (1 / 2))
    · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hyT
      have hw0 : w ≠ 0 := by rintro rfl; exact hy ⟨t, (T.core i t).symm⟩
      obtain ⟨p, hp, hpy⟩ := hrng t w hw0
        (lt_of_le_of_lt (by simpa using hw) (by norm_num))
      rw [← hpy]
      refine Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (hF p) (hFb p)
        (f' := fun p => χ (Complex.exp p.2) * hb p) ?_ ?_
      · exact contMDiffAt_iff_contDiffAt.2
          ((χ.contDiff.contDiffAt.comp p (Complex.contDiff_exp.comp contDiff_snd).contDiffAt).mul
            ((hhs p hp).sub (contDiffAt_const.mul contDiffAt_fst)))
      · filter_upwards [hHo.mem_nhds hp] with x hx using hfF x hx
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hclosed.isOpen_compl.mem_nhds hyT] with x hx using hsupp x hx
  refine ⟨f, hfs, hsupp, fun t₀ => ?_⟩
  have hTb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t₀, 0)) := by
    have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t₀, 0)) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact T.mfderiv_injective i _
    exact ⟨hinj, surjective_of_injective_mfderiv hinj⟩
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) (t₀, 0) :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun p => hT p) hTb
  set r : M → ℝ × ℂ := ⇑hloc.localInverse with hr
  have hev : ∀ᶠ y in 𝓝 (T i (t₀, 0)),
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ r y ∧ T i (r y) = y ∧ ‖(r y).2‖ < 1 / 4 := by
    have hc : ContinuousAt r (T i (t₀, 0)) := (hloc.contmdiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)).continuousAt
    have hr0 : r (T i (t₀, 0)) = (t₀, 0) :=
      hloc.localInverse_left_inv hloc.localInverse_mem_target
    filter_upwards [hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source,
      hc.snd.norm.eventually_lt (g := fun _ => (1 / 4 : ℝ)) continuousAt_const
        (by show ‖(r (T i (t₀, 0))).2‖ < 1 / 4; rw [hr0]; norm_num)] with y hy hy'
    exact ⟨hloc.contmdiffOn_localInverse.contMDiffAt (hloc.localInverse_open_source.mem_nhds hy),
      hloc.localInverse_right_inv hy, hy'⟩
  obtain ⟨V, hVP, hVo, hV0⟩ := eventually_nhds_iff.1 hev
  have hgs : ∀ y ∈ V, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun y => q / (2 * Real.pi) * (r y).1) y :=
    fun y hy => by
      have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun y => (r y).1) y :=
        (contDiff_fst.contMDiff.contMDiffAt).comp y (hVP y hy).1
      have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun _ : M => q / (2 * Real.pi)) y := contMDiffAt_const
      exact h2.smul h1
  refine ⟨V, fun y => q / (2 * Real.pi) * (r y).1, hVo, T.core i t₀ ▸ hV0,
    fun y hy => ⟨r y, ⟨mem_univ _, by
      have := (hVP y hy).2.2; simp; linarith⟩, (hVP y hy).2.1⟩, hgs, ?_⟩
  rintro y ⟨hyV, hy⟩
  obtain ⟨-, hTy, hry⟩ := hVP y hyV
  have hw0 : (r y).2 ≠ 0 := fun h0 => hy ⟨(r y).1, by
    rw [← T.core, ← h0, Prod.mk.eta, hTy]⟩
  set p : ℝ × ℂ := ((r y).1, Complex.log (r y).2) with hpdef
  have hp : p ∈ logDomain := by
    simpa [p, Complex.log_re] using Real.log_neg (norm_pos_iff.2 hw0) (by linarith)
  have hpy : F p = y := by simp [F, p, Complex.exp_log hw0, hTy]
  -- the first coordinate of the right inverse along the logarithmic tube
  have hnear : ∀ᶠ x in 𝓝 p, F x ∈ V ∧ x ∈ logDomain ∧ ‖Complex.exp x.2‖ < 1 / 4 := by
    refine (hF.continuous.continuousAt.eventually_mem (hVo.mem_nhds (show F p ∈ V by rw [hpy]; exact hyV))).and
      ((hHo.eventually_mem hp).and ?_)
    exact (Complex.continuous_exp.comp continuous_snd).norm.continuousAt.eventually_lt
      continuousAt_const (by simpa [p, Complex.exp_log hw0] using hry)
  have hfst : ∀ᶠ x in 𝓝 p, (r (F x)).1 = x.1 := by
    have hc : ContinuousAt (fun x : ℝ × ℂ => (r (F x)).1 - x.1) p := by
      have h1 : ContinuousAt r (F p) := hpy ▸ (hVP y hyV).1.continuousAt
      exact ((h1.comp hF.continuous.continuousAt).fst).sub continuousAt_fst
    have h0 : (fun x : ℝ × ℂ => (r (F x)).1 - x.1) p = 0 := by simp [hpy, p]
    filter_upwards [hnear, hc.eventually (Metric.ball_mem_nhds _ Real.two_pi_pos)] with x hx hx'
    rw [Real.dist_eq, show (r (F p)).1 - p.1 = 0 from h0, sub_zero] at hx'
    obtain ⟨-, -, k, hk⟩ := T.injective (s := (r (F x)).1) (w := (r (F x)).2) (t := x.1)
      (w' := Complex.exp x.2) (i := i) (j := i) (by rw [Prod.mk.eta]; exact (hVP _ hx.1).2.1)
    rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hx'
    have hk0 : k = 0 := by
      rw [← Int.abs_lt_one_iff]
      have : |(k : ℝ)| < 1 := by
        by_contra hle
        nlinarith [Real.two_pi_pos, not_lt.1 hle]
      exact_mod_cast this
    rw [hk0] at hk
    simpa [sub_eq_zero] using hk
  suffices key : Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3)
      fun y => q / (2 * Real.pi) * (r y).1) (F p) =
      ν (F p) - Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) f) (F p) by
    rw [hpy] at key; exact key
  have hyV' : F p ∈ V := by rw [hpy]; exact hyV
  have hy' : F p ∉ range (L i) := by rw [hpy]; exact hy
  refine ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨u, hu⟩ := (hFb p).2 (v 0)
  rw [show v = ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F p u] by
      funext j; fin_cases j; exact hu.symm,
    ContinuousAlternatingMap.sub_apply, Manifold.extDeriv_zeroForm_apply (hgs _ hyV'),
    Manifold.extDeriv_zeroForm_apply (hfs _ hy'), ← hhd p hp u]
  have hchain : ∀ {G : M → ℝ} {G' : ℝ × ℂ → ℝ}, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ G (F p) →
      (∀ᶠ x in 𝓝 p, G (F x) = G' x) →
      mfderiv (𝓡 3) 𝓘(ℝ) G (F p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F p u) = fderiv ℝ G' p u := by
    intro G G' hG hGG
    have h1 := mfderiv_comp p (hG.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))
    rw [Filter.EventuallyEq.mfderiv_eq (show G ∘ F =ᶠ[𝓝 p] G' from hGG), mfderiv_eq_fderiv] at h1
    exact (congrArg (fun A : ℝ × ℂ →L[ℝ] ℝ => A u) h1).symm
  rw [hchain (G' := fun x => q / (2 * Real.pi) * x.1) (hgs _ hyV')
      (hfst.mono fun x hx => by rw [hx]),
    hchain (G' := fun x => h x - q / (2 * Real.pi) * x.1) (hfs _ hy')
      (hnear.mono fun x hx => by
        rw [hfF x hx.2.1, χ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hx.2.2.le), one_mul]),
    fderiv_fun_sub ((hhs p hp).differentiableAt (by simp)) (by fun_prop)]
  show _ = fderiv ℝ h p u - (fderiv ℝ h p u - _)
  rw [sub_sub_cancel]
  rfl

end Knot.Tube

end
