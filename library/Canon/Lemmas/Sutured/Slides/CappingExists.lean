/-
Every complete system of circles can be cut and capped.
-/
import Canon.Lemmas.FloerAnalysis.HS.Bands
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Sutured.Slides.Capping
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Existence of cappings

Finitely many disjoint smoothly embedded circles on a second countable Riemann surface can be cut
and capped: the surface without the circles is glued to two discs for each circle, the punctured
discs being the two sides of a band about the circle.

## Main results

* `Sutured.Slides.exists_unitBands`: disjoint bands, infinite in width, about such circles.
* `Sutured.Slides.nonempty_capping`: such circles have a capping.
* `Sutured.Slides.IsCompleteSystem.nonempty_capping`: so does every complete system.
-/

open Set Topology Function Filter Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The rescaling of a strip of width two and period `2π` to the plane with period one. -/
private def toStrip (q : ℝ × ℝ) : ℝ × ℝ :=
  (2 * Real.pi * q.1, 2 / Real.pi * Real.arctan q.2)

private theorem abs_toStrip_snd_lt_one (q : ℝ × ℝ) : |(toStrip q).2| < 1 := by
  have h1 := Real.arctan_lt_pi_div_two q.2
  have h2 := Real.neg_pi_div_two_lt_arctan q.2
  have h : |Real.arctan q.2| < Real.pi / 2 := abs_lt.2 ⟨by linarith, h1⟩
  show |2 / Real.pi * Real.arctan q.2| < 1
  rw [abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos), div_mul_eq_mul_div,
    div_lt_one Real.pi_pos]
  linarith

private theorem isLocalDiffeomorphAt_toStrip (q : ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ toStrip q := by
  have hc : ContDiff ℝ ∞ toStrip :=
    (contDiff_const.mul contDiff_fst).prodMk
      (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd))
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul (2 * Real.pi)).prodMk
    (((Real.hasDerivAt_arctan q.2).comp_hasFDerivAt q hasFDerivAt_snd).const_mul (2 / Real.pi))
  refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Eventually.of_forall fun y => hc.contDiffAt) hd ?_
  have h1 : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h2 : 2 / Real.pi * (1 / (1 + q.2 ^ 2)) ≠ 0 := by positivity
  refine ⟨fun u v h => Prod.ext (mul_left_cancel₀ h1 ?_) (mul_left_cancel₀ h2 ?_), fun w =>
    ⟨(w.1 / (2 * Real.pi), w.2 / (2 / Real.pi * (1 / (1 + q.2 ^ 2)))), ?_⟩⟩
  · simpa using congrArg Prod.fst h
  · simpa [mul_assoc] using congrArg Prod.snd h
  · ext <;> simp <;> field_simp

variable [RiemannSurface X] [SecondCountableTopology X] {n : ℕ} {γ : Fin n → Circle → X}

/-- **Bands.**  Disjoint smoothly embedded circles have disjoint bands parametrised by the plane,
of period one along the circles, which are local diffeomorphisms. -/
theorem exists_unitBands (he : ∀ i, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hdis : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) :
    ∃ B : Fin n → ℝ × ℝ → X,
      (∀ i q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (B i) q) ∧
      (∀ i t s, B i (t + 1, s) = B i (t, s)) ∧
      (∀ i p q, B i p = B i q → p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m) ∧
      (Pairwise fun i l => Disjoint (range (B i)) (range (B l))) ∧
      ∀ i, (range fun t => B i (t, 0)) = range (γ i) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  have : SigmaCompactSpace X := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hcurve := fun i => (he i).comp_circleExp (by simp)
  obtain ⟨G, -, hper, h0, hloc, hinj, hsame⟩ := FloerAnalysis.exists_bands
    (γ := fun i => γ i ∘ Circle.exp) (fun i => (hcurve i).1) (fun i => (hcurve i).2.1)
    (fun i s h => (hcurve i).2.2.1 s (ContinuousLinearMap.ext_ring h))
    (fun i => (hcurve i).2.2.2)
    (fun i j hij => (hdis hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _))
    isClosed_empty fun i => disjoint_empty _
  refine ⟨fun i => G i ∘ toStrip, fun i q =>
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) X (isLocalDiffeomorphAt_toStrip q)
      (hloc i _ (abs_toStrip_snd_lt_one q)).2, fun i t s => ?_, fun i p q h => ?_,
    fun i l hil => ?_, fun i => ?_⟩
  · show G i (2 * Real.pi * (t + 1), _) = G i (2 * Real.pi * t, _)
    rw [mul_add, mul_one]
    exact hper i _ _
  · obtain ⟨h2, k, hk⟩ := hinj i _ _ (abs_toStrip_snd_lt_one p) (abs_toStrip_snd_lt_one q) h
    refine ⟨Real.arctan_injective (mul_left_cancel₀ (by positivity) h2), -k,
      mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_⟩
    have hk' : 2 * Real.pi * p.1 - 2 * Real.pi * q.1 = k * (2 * Real.pi) := hk
    push_cast
    linarith
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, h⟩
    exact hil (hsame i l _ _ (abs_toStrip_snd_lt_one p) (abs_toStrip_snd_lt_one q) h.symm)
  · have hfun : (fun t => (G i ∘ toStrip) (t, 0)) =
        (γ i ∘ Circle.exp) ∘ fun t => 2 * Real.pi * t := funext fun t => by
      simpa [toStrip] using h0 i (2 * Real.pi * t)
    rw [hfun, Surjective.range_comp fun s => ⟨s / (2 * Real.pi), by field_simp⟩,
      Surjective.range_comp fun z : Circle => ⟨Complex.arg (z : ℂ), Circle.exp_arg z⟩]

private theorem capPolar_eq_polar (q : ℝ × ℝ) :
    capPolar q = polar (2 * Real.pi) (q.2, q.1) := rfl

private theorem norm_capPolar {t r : ℝ} (hr : 0 ≤ r) : ‖capPolar (t, r)‖ = r :=
  norm_polar (2 * Real.pi) (p := (r, t)) hr

private theorem capPolar_arg (z : ℂ) : capPolar (Complex.arg z / (2 * Real.pi), ‖z‖) = z := by
  have h : 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by field_simp
  rw [capPolar, h]
  exact Complex.norm_mul_exp_arg_mul_I z

private theorem capPolar_add_int (t r : ℝ) (m : ℤ) : capPolar (t + m, r) = capPolar (t, r) := by
  rw [capPolar, capPolar]
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
  push_cast
  ring

private theorem isLocalDiffeomorphAt_capPolar {q : ℝ × ℝ} (hq : q.2 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ capPolar q := by
  let sw := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (f' := (polarFDeriv (2 * Real.pi) (q.2, q.1)).comp (sw : ℝ × ℝ →L[ℝ] ℝ × ℝ))
    (Eventually.of_forall fun y => ((contDiff_polar _).comp sw.contDiff).contDiffAt)
    ((hasFDerivAt_polar _ _).comp q sw.hasFDerivAt) ?_
  exact (bijective_polarFDeriv (mul_ne_zero two_ne_zero Real.pi_ne_zero) hq).comp sw.bijective

omit [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [SecondCountableTopology X] in
/-- A map of the plane of period one, read in polar coordinates on one side of the axis. -/
private theorem apply_arg_norm {B : ℝ × ℝ → X} (hper : ∀ t s, B (t + 1, s) = B (t, s)) (s : ℝ)
    {t r : ℝ} (hr : 0 < r) :
    B (Complex.arg (capPolar (t, r)) / (2 * Real.pi), s * ‖capPolar (t, r)‖) = B (t, s * r) := by
  have h := capPolar_arg (capPolar (t, r))
  rw [norm_capPolar hr.le] at h ⊢
  obtain ⟨-, m, hm⟩ := (polar_eq_iff (c := 2 * Real.pi)
    (p := (r, Complex.arg (capPolar (t, r)) / (2 * Real.pi))) (q := (r, t)) hr hr).1 h
  have hm' : Complex.arg (capPolar (t, r)) / (2 * Real.pi) = t + m * 1 :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (hm.trans (by ring))
  rw [hm']
  exact Periodic.int_mul (f := fun t' => B (t', s * r)) (fun t' => hper t' (s * r)) m t

omit [RiemannSurface X] [SecondCountableTopology X] in
/-- A band read in polar coordinates on one of its sides is a local diffeomorphism off zero. -/
private theorem isLocalDiffeomorphAt_polarBand {B : ℝ × ℝ → X}
    (hB : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B q)
    (hper : ∀ t s, B (t + 1, s) = B (t, s)) {s : ℝ} (hs : s ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun w => B (Complex.arg w / (2 * Real.pi), s * ‖w‖)) z := by
  set q : ℝ × ℝ := (Complex.arg z / (2 * Real.pi), ‖z‖) with hq
  have hq2 : q.2 ≠ 0 := norm_ne_zero_iff.2 hz
  have hflip : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p => (p.1, s * p.2)) q := by
    let e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs))
    exact e.toDiffeomorph.isLocalDiffeomorph q
  have hcomp : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (fun p => B (p.1, s * p.2)) q :=
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) X hflip (hB _)
  have hc := isLocalDiffeomorphAt_capPolar hq2
  have hev : ∀ᶠ p in 𝓝 q, B (Complex.arg (capPolar p) / (2 * Real.pi), s * ‖capPolar p‖) =
      B (p.1, s * p.2) := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show (0 : ℝ) < q.2 from norm_pos_iff.2 hz)] with p hp
    exact apply_arg_norm hper s hp
  have h := isLocalDiffeomorphAt_of_eventually_comp_eq hc hcomp
    (ψ := fun w => B (Complex.arg w / (2 * Real.pi), s * ‖w‖)) hev
  rwa [hq, capPolar_arg z] at h

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [SecondCountableTopology X] {γ : Fin n → Circle → X}

/-- **Capping.**  Finitely many disjoint smoothly embedded circles can be cut and capped. -/
theorem nonempty_capping (he : ∀ i, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hdis : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) :
    Nonempty (Capping γ) := by
  classical
  obtain ⟨B, hB, hper, hmod, hBdis, hcore⟩ := exists_unitBands he hdis
  obtain rfl | hn := n.eq_zero_or_pos
  · exact ⟨{
      Surface := X
      band := B
      contMDiff_band := finZeroElim
      injective_mfderiv_band := finZeroElim
      periodic_band := hper
      injective_mod_band := hmod
      disjoint_band := hBdis
      range_core := hcore
      incl := id
      cap := fun p => isEmptyElim p
      contMDiffOn_incl := contMDiff_id.contMDiffOn
      injective_mfderiv_incl := fun x _ => by rw [mfderiv_id]; exact fun u v h => h
      injOn_incl := injOn_id _
      contMDiff_cap := fun p => isEmptyElim p
      injective_mfderiv_cap := fun p => isEmptyElim p
      injective_cap := fun p => isEmptyElim p
      disjoint_cap := fun p => isEmptyElim p
      image_incl := by simp [range_eq_empty]
      incl_band := finZeroElim }⟩
  let A : TopologicalSpace.Opens X := ⟨(⋃ i, range (γ i))ᶜ, (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (he i).contMDiff.continuous).isClosed).isOpen_compl⟩
  have hA : ∀ i (q : ℝ × ℝ), q.2 ≠ 0 → B i q ∈ A := fun i q hq h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    rw [← hcore l] at hl
    obtain ⟨t, ht⟩ := hl
    obtain rfl : l = i := by_contra fun hne =>
      disjoint_left.1 (hBdis hne) (ht ▸ mem_range_self _) (mem_range_self q)
    exact hq (hmod l _ _ ht).1.symm
  -- the discs
  let ctr : Fin n × Bool → ℂ := fun k => ((3 * (Fintype.equivFin _ k : ℕ) : ℝ) : ℂ)
  let Ω : TopologicalSpace.Opens ℂ :=
    ⟨⋃ k, ball (ctr k) 1, isOpen_iUnion fun _ => isOpen_ball⟩
  have hball : ∀ k k' (w : ℂ), w ∈ ball (ctr k) 1 → w ∈ ball (ctr k') 1 → k = k' := by
    intro k k' w h h'
    refine (Fintype.equivFin _).injective (Fin.ext ?_)
    have h2 : dist (ctr k) (ctr k') < 2 := by
      linarith [dist_triangle_left (ctr k) (ctr k') w, mem_ball.1 h, mem_ball.1 h']
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h2
    generalize (Fintype.equivFin _ k : ℕ) = a at h2 ⊢
    generalize (Fintype.equivFin _ k' : ℕ) = b at h2 ⊢
    rcases lt_trichotomy a b with hl | hl | hl
    · have h4 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hl
      linarith [h2.1]
    · exact hl
    · have h4 : (b : ℝ) + 1 ≤ a := by exact_mod_cast hl
      linarith [h2.2]
  have hφmem : ∀ k z, OpenPartialHomeomorph.univBall (ctr k) 1 z ∈ ball (ctr k) 1 := fun k z => by
    rw [← OpenPartialHomeomorph.univBall_target (ctr k) one_pos]
    exact OpenPartialHomeomorph.map_source _ (by simp)
  let φ : Fin n × Bool → ℂ → Ω := fun k z =>
    ⟨OpenPartialHomeomorph.univBall (ctr k) 1 z, mem_iUnion.2 ⟨k, hφmem k z⟩⟩
  have hφloc : ∀ k, IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (φ k) := fun k z => by
    refine isLocalDiffeomorphAt_of_comp_left (j := (Subtype.val : Ω → ℂ)) Subtype.val_injective
      (isLocalDiffeomorph_subtype_val Ω _) ?_
    refine ⟨{ toPartialEquiv := (OpenPartialHomeomorph.univBall (ctr k) 1).toPartialEquiv
              open_source := (OpenPartialHomeomorph.univBall (ctr k) 1).open_source
              open_target := (OpenPartialHomeomorph.univBall (ctr k) 1).open_target
              contMDiffOn_toFun :=
                OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
              contMDiffOn_invFun := ?_ }, by simp, fun _ _ => rfl⟩
    refine (OpenPartialHomeomorph.contDiffOn_univBall_symm (r := 1)).contMDiffOn.mono ?_
    exact (OpenPartialHomeomorph.univBall_target (ctr k) one_pos).le
  let idx : Ω → Fin n × Bool := fun w => (mem_iUnion.1 w.2).choose
  let coord : Ω → ℂ := fun w => (OpenPartialHomeomorph.univBall (ctr (idx w)) 1).symm w
  have hidx : ∀ k z, idx (φ k z) = k := fun k z =>
    hball _ _ _ (mem_iUnion.1 (φ k z).2).choose_spec (hφmem k z)
  have hcoord : ∀ k z, coord (φ k z) = z := fun k z => by
    show (OpenPartialHomeomorph.univBall (ctr (idx (φ k z))) 1).symm _ = z
    rw [hidx]
    exact OpenPartialHomeomorph.left_inv _ (by simp)
  have hφsurj : ∀ w, φ (idx w) (coord w) = w := fun w => Subtype.ext
    (OpenPartialHomeomorph.right_inv _
      (by rw [OpenPartialHomeomorph.univBall_target _ one_pos]
          exact (mem_iUnion.1 w.2).choose_spec))
  have hφinj : ∀ {k k' z z'}, φ k z = φ k' z' → k = k' ∧ z = z' := fun {k k' z z'} h =>
    ⟨by rw [← hidx k z, h, hidx], by rw [← hcoord k z, h, hcoord]⟩
  -- the gluing map
  let sgn : Bool → ℝ := fun b => bif b then 1 else -1
  have hsgn : ∀ b, sgn b ≠ 0 := fun b => by cases b <;> simp [sgn]
  let rad : ℂ → ℝ := fun z => if z = 0 then 1 else ‖z‖
  have hrad : ∀ z, rad z ≠ 0 := fun z => by
    simp only [rad]; split_ifs with h
    exacts [one_ne_zero, norm_ne_zero_iff.2 h]
  let σ : Ω → A := fun w =>
    ⟨B (idx w).1 (Complex.arg (coord w) / (2 * Real.pi), sgn (idx w).2 * rad (coord w)),
      hA _ _ (mul_ne_zero (hsgn _) (hrad _))⟩
  have hσφ : ∀ k z, z ≠ 0 → (σ (φ k z) : X) =
      B k.1 (Complex.arg z / (2 * Real.pi), sgn k.2 * ‖z‖) := fun k z hz => by
    simp only [σ, hidx, hcoord, rad, if_neg hz]
  let U : TopologicalSpace.Opens Ω :=
    ⟨(range fun k => φ k 0)ᶜ, (finite_range _).isClosed.isOpen_compl⟩
  have hU : ∀ {k z}, φ k z ∈ U ↔ z ≠ 0 := fun {k z} => by
    refine ⟨fun h hz => h ⟨k, hz ▸ rfl⟩, fun hz ⟨k', hk'⟩ => hz (hφinj hk').2.symm⟩
  have hUexists : ∀ w ∈ U, ∃ k z, z ≠ 0 ∧ φ k z = w := fun w hw =>
    ⟨idx w, coord w, hU.1 (by rw [hφsurj]; exact hw), hφsurj w⟩
  have hσloc : ∀ w ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ σ w := by
    intro w hw
    obtain ⟨k, z, hz, rfl⟩ := hUexists w hw
    refine isLocalDiffeomorphAt_of_comp_right (hφloc k z) ?_
    refine isLocalDiffeomorphAt_of_comp_left (j := (Subtype.val : A → X)) Subtype.val_injective
      (isLocalDiffeomorph_subtype_val A _) ?_
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (isLocalDiffeomorphAt_polarBand (hB k.1) (hper k.1) (hsgn k.2) hz) ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with u hu
    exact (hσφ k u hu).symm
  have hσinj : InjOn σ U := by
    intro w hw w' hw' h
    obtain ⟨k, z, hz, rfl⟩ := hUexists w hw
    obtain ⟨k', z', hz', rfl⟩ := hUexists w' hw'
    have h' := congrArg Subtype.val h
    rw [hσφ k z hz, hσφ k' z' hz'] at h'
    obtain ⟨i, b⟩ := k
    obtain ⟨i', b'⟩ := k'
    obtain rfl : i = i' := by_contra fun hne =>
      disjoint_left.1 (hBdis hne) (mem_range_self _) ⟨_, h'.symm⟩
    obtain ⟨h2, m, hm⟩ := hmod _ _ _ h'
    have hp := norm_pos_iff.2 hz
    have hp' := norm_pos_iff.2 hz'
    obtain rfl : b = b' := by
      cases b <;> cases b' <;> simp only [sgn, cond_true, cond_false] at h2 ⊢ <;> linarith
    have hn : ‖z‖ = ‖z'‖ := mul_left_cancel₀ (hsgn b) h2
    congr 1
    rw [← capPolar_arg z, ← capPolar_arg z']
    simp only at hm
    rw [hm, hn, capPolar_add_int]
  have : Nonempty Ω := ⟨φ (⟨0, hn⟩, true) 0⟩
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ :=
    OpenGluing.exists_of_isLocalDiffeomorphAt (I := 𝓘(ℝ, ℂ)) (n := ∞) U σ hσinj hσloc
  have hband : ∀ i b t r, (hr : 0 < r) →
      σ (φ (i, b) (capPolar (t, r))) = ⟨B i (t, sgn b * r), hA _ _ (mul_ne_zero (hsgn b) hr.ne')⟩ ∧
        φ (i, b) (capPolar (t, r)) ∈ D.U := by
    intro i b t r hr
    have hne : capPolar (t, r) ≠ 0 := fun h0 => hr.ne' (by rw [← norm_capPolar (t := t) hr.le, h0,
      norm_zero])
    refine ⟨Subtype.ext ?_, hDU ▸ hU.2 hne⟩
    rw [hσφ _ _ hne]
    exact apply_arg_norm (hper i) _ hr
  -- the glued surface
  have : T2Space D.Space := D.t2Space fun x y hx hy => by
    rw [hDU] at hx
    obtain ⟨k, hk⟩ := not_not.1 hx
    have hK : IsCompact (B k.1 '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
      (isCompact_Icc.prod isCompact_Icc).image
        (continuous_iff_continuousAt.2 fun q => (hB k.1 q).contMDiffAt.continuousAt)
    refine ⟨φ k '' ball 0 1, Subtype.val ⁻¹' (B k.1 '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))ᶜ,
      (hφloc k).isOpenMap _ isOpen_ball, hK.isClosed.isOpen_compl.preimage continuous_subtype_val,
      ⟨0, mem_ball_self one_pos, hk⟩, ?_, ?_⟩
    · rintro ⟨q, -, hq⟩
      rcases lt_trichotomy q.2 0 with h | h | h
      · refine hy ?_
        show y ∈ (D.V : Set A)
        rw [hDV]
        refine ⟨φ (k.1, false) (capPolar (q.1, -q.2)),
          hDU ▸ (hband _ _ _ _ (neg_pos.2 h)).2, ?_⟩
        rw [(hband k.1 false q.1 _ (neg_pos.2 h)).1]
        exact Subtype.ext (by simpa [sgn] using hq)
      · refine y.2 (mem_iUnion.2 ⟨k.1, ?_⟩)
        rw [← hcore, ← hq]
        exact ⟨q.1, by rw [← h]⟩
      · refine hy ?_
        show y ∈ (D.V : Set A)
        rw [hDV]
        refine ⟨φ (k.1, true) (capPolar (q.1, q.2)), hDU ▸ (hband _ _ _ _ h).2, ?_⟩
        rw [(hband k.1 true q.1 _ h).1]
        exact Subtype.ext (by simpa [sgn] using hq)
    · rintro _ ⟨z, hz, rfl⟩ hzU h
      rw [hDU] at hzU
      rw [hDσ] at h
      refine h ⟨_, ?_, (hσφ k z (hU.1 hzU)).symm⟩
      have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      have h2 := norm_nonneg z
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show -1 ≤ Complex.arg z / (2 * Real.pi)
        rw [le_div_iff₀ Real.two_pi_pos]
        linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
      · show Complex.arg z / (2 * Real.pi) ≤ 1
        rw [div_le_one Real.two_pi_pos]
        linarith [Complex.arg_le_pi z, Real.pi_pos]
      · obtain ⟨i, b⟩ := k
        cases b <;> simp only [sgn, cond_true, cond_false, mem_Icc] <;>
          constructor <;> linarith
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Space := OpenGluing.isManifold hD
  have : SecondCountableTopology D.Space := D.secondCountableTopology
  let incl : X → D.Space := fun x =>
    if h : x ∈ A then D.inr ⟨x, h⟩ else D.inl (φ ((mem_iUnion.1 (not_not.1 h)).choose, true) 0)
  have hincl : ∀ a : A, incl a = D.inr a := fun a => dif_pos a.2
  have hinclloc : ∀ x ∈ A, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ incl x := fun x hx =>
    isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_subtype_val A ⟨x, hx⟩)
      (OpenGluing.isLocalDiffeomorphAt_inr hD _) (Eventually.of_forall hincl)
  have hcaploc : ∀ k z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (D.inl ∘ φ k) z := fun k z =>
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) D.Space (hφloc k z)
      (OpenGluing.isLocalDiffeomorphAt_inl hD _)
  refine ⟨{
    Surface := D.Space
    band := B
    contMDiff_band := fun i q => (hB i q).contMDiffAt
    injective_mfderiv_band := fun i q =>
      ((hB i q).mfderivToContinuousLinearEquiv (by simp)).injective
    periodic_band := hper
    injective_mod_band := hmod
    disjoint_band := hBdis
    range_core := hcore
    incl := incl
    cap := fun k => D.inl ∘ φ k
    contMDiffOn_incl := fun x hx => (hinclloc x hx).contMDiffAt.contMDiffWithinAt
    injective_mfderiv_incl := fun x hx =>
      ((hinclloc x hx).mfderivToContinuousLinearEquiv (by simp)).injective
    injOn_incl := fun x hx x' hx' h => ?_
    contMDiff_cap := fun k z => (hcaploc k z).contMDiffAt
    injective_mfderiv_cap := fun k z =>
      ((hcaploc k z).mfderivToContinuousLinearEquiv (by simp)).injective
    injective_cap := fun k z z' h => (hφinj (D.inl_injective h)).2
    disjoint_cap := fun k k' hne => disjoint_left.2 ?_
    image_incl := ?_
    incl_band := fun i b t r hr => ?_ }⟩
  · rw [hincl ⟨x, hx⟩, hincl ⟨x', hx'⟩] at h
    exact congrArg Subtype.val (D.inr_injective h)
  · rintro _ ⟨z, rfl⟩ ⟨z', h⟩
    exact hne (hφinj (D.inl_injective h)).1.symm
  · refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨x, hx, rfl⟩ ⟨k, hk⟩
      rw [hincl ⟨x, hx⟩] at hk
      have hU0 := (D.inl_eq_inr_iff.1 hk).1
      rw [hDU] at hU0
      exact hU.1 hU0 rfl
    · obtain ⟨w | a, rfl⟩ := D.surjective_proj p
      · have hw : w ∈ U := fun ⟨k, hk⟩ => hp ⟨k, congrArg D.inl hk⟩
        refine ⟨σ w, (σ w).2, ?_⟩
        rw [hincl]
        have h := D.inr_σ (x := w) (hDU ▸ hw)
        rwa [hDσ] at h
      · exact ⟨a, a.2, hincl a⟩
  · have h := D.inr_σ (hband i b t r hr).2
    rw [hDσ, (hband i b t r hr).1, ← hincl] at h
    show incl (B i (t, bif b then r else -r)) = D.inl (φ (i, b) (capPolar (t, r)))
    rw [← h]
    cases b <;> simp [sgn]

/-- A complete system of circles has a capping. -/
theorem IsCompleteSystem.nonempty_capping (hγ : IsCompleteSystem γ) : Nonempty (Capping γ) :=
  Sutured.Slides.nonempty_capping hγ.isSmoothEmbedding hγ.disjoint

end Sutured.Slides

end
