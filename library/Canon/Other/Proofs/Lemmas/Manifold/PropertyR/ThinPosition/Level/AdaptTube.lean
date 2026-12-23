import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Standard
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Adapting a level to a tube

A level of the height that crosses the core of a tube transversely is made, near the core, the
union of the normal discs over its crossing points: a diffeomorphism of the three-sphere slides
the discs along the core by an angle and squeezes them, each ray of a disc going into a ray of the
same direction, so that afterwards the level meets the tube of radius one in meridian discs.

## Main results

* `Canon.ThinPosition.exists_angleSlide`: the slide by a small angle.
* `Canon.ThinPosition.exists_discSqueeze`: the squeeze of the normal discs.
* `Canon.ThinPosition.exists_levelSlide`: the slide that straightens a level near the core.
* `Canon.ThinPosition.exists_adaptedLevel`
-/

noncomputable section

open Set Filter Function Module Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon.ThinPosition

attribute [local instance] finrank_real_complex_fact'

local instance adaptTube_fact_four :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {f : Circle × ℂ → SphereThree}

/-- An increasing lift of degree one gives a bijection of the circle. -/
theorem bijective_mul_exp {D : Circle → ℝ} (hD : Continuous D)
    (hmono : StrictMono fun θ => θ + D (Circle.exp θ)) :
    Bijective fun z => z * Circle.exp (D z) := by
  obtain ⟨C, hC⟩ := (isCompact_range hD).isBounded.exists_norm_le
  have hC' : ∀ θ : ℝ, |D (Circle.exp θ)| ≤ C := fun θ => hC _ (mem_range_self _)
  have hval : ∀ θ, Circle.exp θ * Circle.exp (D (Circle.exp θ)) =
      Circle.exp (θ + D (Circle.exp θ)) := fun θ => (Circle.exp_add _ _).symm
  constructor
  · intro z w h
    obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨_, Circle.exp_arg z⟩
    obtain ⟨b, rfl⟩ : ∃ b, Circle.exp b = w := ⟨_, Circle.exp_arg w⟩
    simp only [hval] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hb : Circle.exp (b + m * (2 * Real.pi)) = Circle.exp b :=
      Circle.exp_eq_exp.2 ⟨m, rfl⟩
    have : a = b + m * (2 * Real.pi) := hmono.injective (show _ = _ by
      show a + D (Circle.exp a) = b + m * (2 * Real.pi) + D (Circle.exp (b + m * (2 * Real.pi)))
      rw [hb, hm]
      ring)
    rw [this, hb]
  · intro z
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    have hc : Continuous fun θ => θ + D (Circle.exp θ) := by fun_prop
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc (show t - C ≤ t + C by
        linarith [(abs_nonneg _).trans (hC' t)]) hc.continuousOn
      (show t ∈ Icc _ _ from ⟨by linarith [(abs_le.1 (hC' (t - C))).2],
        by linarith [(abs_le.1 (hC' (t + C))).1]⟩)
    exact ⟨Circle.exp θ, (hval θ).trans (congrArg Circle.exp hθ)⟩

/-- A bijection of the solid torus with bijective differentials, the identity outside a compact
set, extends by the identity to a diffeomorphism of the three-sphere. -/
theorem exists_diffeomorph_of_tube (hfo : IsOpenEmbedding f)
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) {g : Circle × ℂ → Circle × ℂ}
    (hg : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ g) (hbij : Bijective g)
    (hd : ∀ p, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) g p)) {R : ℝ}
    (hout : ∀ p : Circle × ℂ, R < ‖p.2‖ → g p = p) :
    ∃ Φ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      (∀ p, Φ (f p) = f (g p)) ∧ ∀ x ∉ range f, Φ x = x := by
  have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  obtain ⟨Φ, -, hin, -, hfix⟩ := exists_diffeomorph_extend (I := 𝓡 3)
    (J := (𝓡 1).prod 𝓘(ℝ, ℂ)) (P := ℝ) (g := fun _ => g) hfo hf.contMDiff
    (fun p => bijective_differential (E := EuclideanSpace ℝ (Fin 1) × ℂ)
      (F := EuclideanSpace ℝ (Fin 3)) (hf p) (by simp))
    (hg.comp contMDiff_snd) (fun _ => hbij) (fun _ => hd)
    (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) R)) fun _ p hp =>
      hout p (not_le.1 fun h => hp ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩)
  exact ⟨Φ 0, hin 0, fun x hx => hfix 0 x fun h => hx (image_subset_range _ _ h)⟩

/-- A slide of the normal discs along the core by an angle that keeps their order, as a
diffeomorphism of the three-sphere. -/
theorem exists_angleSlide (hfo : IsOpenEmbedding f)
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) {D : Circle × ℂ → ℝ}
    (hD : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ D) {R : ℝ}
    (hR : ∀ p : Circle × ℂ, R < ‖p.2‖ → D p = 0)
    (hinc : ∀ θ w, 0 < 1 + deriv (fun t => D (Circle.exp t, w)) θ) :
    ∃ Φ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      (∀ z w, Φ (f (z, w)) = f (z * Circle.exp (D (z, w)), w)) ∧ ∀ x ∉ range f, Φ x = x := by
  let g : Circle × ℂ → Circle × ℂ := fun p => (p.1 * Circle.exp (D p), p.2)
  let e : ℝ × ℂ → Circle × ℂ := fun q => (Circle.exp q.1, q.2)
  let Dt : ℝ × ℂ → ℝ := D ∘ e
  let gt : ℝ × ℂ → ℝ × ℂ := fun q => (q.1 + Dt q, q.2)
  have hDt : ContDiff ℝ ∞ Dt := contMDiff_iff_contDiff.1 (hD.comp contMDiff_unrollTube)
  have hg : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ g :=
    (contMDiff_fst.mul (contMDiff_circleExp.comp hD)).prodMk contMDiff_snd
  have hslope : ∀ θ w, HasDerivAt (fun t => Dt (t, w))
      (deriv (fun t => D (Circle.exp t, w)) θ) θ := fun θ w =>
    ((hDt.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) θ).hasDerivAt
  have hbij : Bijective g := by
    have hfib : ∀ w, Bijective fun z => z * Circle.exp (D (z, w)) := fun w =>
      bijective_mul_exp (hD.continuous.comp (by fun_prop)) (strictMono_of_deriv_pos fun θ =>
        lt_of_lt_of_eq (hinc θ w) (((hasDerivAt_id' θ).fun_add (hslope θ w)).deriv).symm)
    refine ⟨fun p q h => ?_, fun p => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      obtain ⟨p₁, p₂⟩ := p
      obtain ⟨q₁, q₂⟩ := q
      obtain rfl : p₂ = q₂ := h₂
      exact Prod.ext ((hfib p₂).1 h₁) rfl
    · obtain ⟨z, hz⟩ := (hfib p.2).2 p.1
      exact ⟨(z, p.2), Prod.ext hz rfl⟩
  have he : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ e q := fun q => by
    have h := (TQFT.isLocalDiffeomorph_circleExp.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) q
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  have hd : ∀ p, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) g p) := by
    rintro ⟨z, w⟩
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
    set q : ℝ × ℂ := (θ, w)
    have hgt : ContDiff ℝ ∞ gt := (contDiff_fst.add hDt).prodMk contDiff_snd
    have hL : HasFDerivAt gt ((ContinuousLinearMap.fst ℝ ℝ ℂ + fderiv ℝ Dt q).prod
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) q :=
      (hasFDerivAt_fst.add (hDt.differentiable (by simp) q).hasFDerivAt).prodMk hasFDerivAt_snd
    have hone : fderiv ℝ Dt q (1, 0) = deriv (fun t => D (Circle.exp t, w)) θ :=
      ((hDt.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt θ
        ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ w))).unique (hslope θ w)
    have hinjL : Injective (fderiv ℝ gt q) := by
      rw [hL.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h2 : v.2 = 0 := by simpa using congrArg Prod.snd hv
      have h1 : v.1 + fderiv ℝ Dt q v = 0 := by simpa using congrArg Prod.fst hv
      have hv' : v = v.1 • ((1, 0) : ℝ × ℂ) := Prod.ext (by simp) (by simp [h2])
      rw [hv', map_smul, hone, smul_eq_mul] at h1
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero] at h1
      have : v.1 * (1 + deriv (fun t => D (Circle.exp t, w)) θ) = 0 := by linear_combination h1
      rw [hv', (mul_eq_zero.1 this).resolve_right (hinc θ w).ne', zero_smul]
    have heq : g ∘ e = e ∘ gt := funext fun q => Prod.ext (Circle.exp_add _ _).symm rfl
    have hb := bijective_differential (E := ℝ × ℂ) (F := EuclideanSpace ℝ (Fin 1) × ℂ)
      (he (gt q)) (by simp)
    have hb' := bijective_differential (E := ℝ × ℂ) (F := EuclideanSpace ℝ (Fin 1) × ℂ)
      (he q) (by simp)
    have hcomp : Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (e ∘ gt) q) := by
      rw [mfderiv_comp q ((he (gt q)).mdifferentiableAt (by simp))
        ((hgt.differentiable (by simp) q).mdifferentiableAt), mfderiv_eq_fderiv]
      exact hb.comp ⟨hinjL,
        LinearMap.surjective_of_injective (f := (fderiv ℝ gt q : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)) hinjL⟩
    rw [← heq, mfderiv_comp q (hg.mdifferentiableAt (by simp))
      ((he q).mdifferentiableAt (by simp))] at hcomp
    exact (Bijective.of_comp_iff _ hb').1 hcomp
  obtain ⟨Φ, hΦ, hfix⟩ := exists_diffeomorph_of_tube hfo hf hg hbij hd (R := R)
    fun p hp => by simp [g, hR p hp]
  exact ⟨Φ, fun z w => hΦ (z, w), hfix⟩

/-- The inverse of a slide of the normal discs along the core is again one. -/
theorem exists_symm_slide (hfo : IsOpenEmbedding f) {A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
    {D : Circle × ℂ → ℝ} (hA : ∀ z w, A (f (z, w)) = f (z * Circle.exp (D (z, w)), w))
    (hAfix : ∀ x ∉ range f, A x = x) :
    ∃ η : Circle × ℂ → Circle, Continuous η ∧
      ∀ p, A.symm (f p) = f (η p, p.2) ∧ η p * Circle.exp (D (η p, p.2)) = p.1 := by
  have hAsymm : ∀ p : Circle × ℂ, ∃ y, A.symm (f p) = f (y, p.2) ∧
      y * Circle.exp (D (y, p.2)) = p.1 := by
    intro p
    by_cases hp : A.symm (f p) ∈ range f
    · obtain ⟨⟨y, v⟩, hy⟩ := hp
      have he := congrArg A hy
      rw [A.apply_symm_apply, hA] at he
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hfo.injective he)
      obtain rfl : v = p.2 := h₂
      exact ⟨y, hy.symm, h₁⟩
    · have he := hAfix _ hp
      rw [A.apply_symm_apply] at he
      exact absurd (he ▸ mem_range_self p) hp
  choose η hη using hAsymm
  have hηc : Continuous η := by
    have hcont : Continuous fun p : Circle × ℂ => (η p, p.2) := by
      rw [hfo.isEmbedding.continuous_iff]
      exact (A.symm.continuous.comp hfo.continuous).congr fun p => (hη p).1
    exact continuous_fst.comp hcont
  exact ⟨η, hηc, hη⟩

/-- The factor of the squeeze of the normal discs. -/
private def squeezeWeight (ρ : ℝ) (w : ℂ) : ℝ :=
  ρ + (1 - ρ) * Real.smoothTransition ((‖w‖ ^ 2 - 1) / 3)

/-- The normal discs are squeezed along their rays, the closed one of radius one to radius `ρ`, by
a diffeomorphism of the three-sphere that is the identity off the tube. -/
theorem exists_discSqueeze (hfo : IsOpenEmbedding f)
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (Φ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (c : ℂ → ℝ), Continuous c ∧ (∀ w, 0 < c w) ∧
      (∀ w, ‖w‖ ≤ 1 → c w = ρ) ∧ (∀ z w, Φ (f (z, w)) = f (z, c w • w)) ∧
      ∀ x ∉ range f, Φ x = x := by
  set c := squeezeWeight ρ
  let k : ℝ → ℝ := fun s => ρ + (1 - ρ) * Real.smoothTransition ((s - 1) / 3)
  have hck : ∀ w, c w = k (‖w‖ ^ 2) := fun w => rfl
  have hk : ContDiff ℝ ∞ k := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hc : ContDiff ℝ ∞ c := hk.comp (contDiff_norm_sq ℝ)
  have hkm : Monotone k := fun s t hst => by
    have := mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone
      (show (s - 1) / 3 ≤ (t - 1) / 3 by linarith)) (sub_nonneg.2 hρ1)
    simp only [k]
    linarith
  have hpos : ∀ w, 0 < c w := fun w => by
    have := mul_nonneg (sub_nonneg.2 hρ1) (Real.smoothTransition.nonneg ((‖w‖ ^ 2 - 1) / 3))
    show 0 < ρ + _
    linarith
  have hone : ∀ w, ‖w‖ ≤ 1 → c w = ρ := fun w hw => by
    show ρ + _ = ρ
    rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg w])]
    ring
  have hout : ∀ w : ℂ, 2 < ‖w‖ → c w = 1 := fun w hw => by
    show ρ + _ = 1
    rw [Real.smoothTransition.one_of_one_le (by nlinarith)]
    ring
  let F : ℂ → ℂ := fun w => c w • w
  have hF : ContDiff ℝ ∞ F := hc.smul contDiff_id
  have hnormF : ∀ w, ‖F w‖ = c w * ‖w‖ := fun w => by
    rw [norm_smul, Real.norm_of_nonneg (hpos w).le]
  have hFinj : Injective F := fun a b h => by
    have hab : c a * ‖a‖ = c b * ‖b‖ := by rw [← hnormF, ← hnormF, h]
    have hnorm : ‖a‖ = ‖b‖ := by
      rcases lt_trichotomy ‖a‖ ‖b‖ with h' | h' | h'
      · exfalso
        have hle : c a ≤ c b := hkm (by nlinarith [norm_nonneg a])
        nlinarith [norm_nonneg a, hpos b]
      · exact h'
      · exfalso
        have hle : c b ≤ c a := hkm (by nlinarith [norm_nonneg b])
        nlinarith [norm_nonneg b, hpos a]
    have hca : c a = c b := by rw [hck, hck, hnorm]
    simp only [F, hca] at h
    exact smul_right_injective ℂ (hpos b).ne' h
  have hFsurj : Surjective F := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · exact ⟨0, smul_zero _⟩
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    obtain ⟨t, ht0, ht1⟩ : ∃ t ∈ Icc (0 : ℝ) (‖v‖ / ρ), k (t ^ 2) * t = ‖v‖ := by
      refine intermediate_value_Icc (by positivity)
        ((hk.continuous.comp (by fun_prop)).mul continuous_id).continuousOn ⟨by simp, ?_⟩
      have hle : ρ ≤ k ((‖v‖ / ρ) ^ 2) := by
        have := mul_nonneg (sub_nonneg.2 hρ1)
          (Real.smoothTransition.nonneg (((‖v‖ / ρ) ^ 2 - 1) / 3))
        show ρ ≤ ρ + _
        linarith
      have h := mul_le_mul_of_nonneg_right hle (show 0 ≤ ‖v‖ / ρ by positivity)
      rwa [mul_div_cancel₀ _ hρ.ne'] at h
    refine ⟨(t / ‖v‖) • v, ?_⟩
    have hn : ‖(t / ‖v‖) • v‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht0.1 hv'.le), div_mul_cancel₀ _ hv'.ne']
    simp only [F, hck, hn, smul_smul]
    rw [← mul_div_assoc, ht1, div_self hv'.ne', one_smul]
  have hFd : ∀ w, Bijective (fderiv ℝ F w) := fun w => by
    have hkd : HasDerivAt k (deriv k (‖w‖ ^ 2)) (‖w‖ ^ 2) :=
      (hk.differentiable (by simp) _).hasDerivAt
    have hcd := hkd.comp_hasFDerivAt w (hasFDerivAt_id w).norm_sq
    have hd : HasFDerivAt F (c w • ContinuousLinearMap.id ℝ ℂ +
        ((deriv k (‖w‖ ^ 2) • (2 • (innerSL ℝ w).comp (ContinuousLinearMap.id ℝ ℂ))).smulRight w))
        w := hcd.smul (hasFDerivAt_id w)
    rw [hd.fderiv]
    refine ⟨?_, LinearMap.surjective_of_injective
      (f := ((c w • ContinuousLinearMap.id ℝ ℂ + _ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) ?_⟩
    all_goals
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 : c w • v + (deriv k (‖w‖ ^ 2) * (2 * ⟪w, v⟫)) • w = 0 := by
        simpa [-Complex.inner] using hv
      have h := congrArg (fun x => ⟪x, v⟫) h1
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left,
        real_inner_self_eq_norm_sq] at h
      have h0 : 0 ≤ deriv k (‖w‖ ^ 2) := hkm.deriv_nonneg
      have hv0 : c w * ‖v‖ ^ 2 ≤ 0 := by
        nlinarith [mul_nonneg h0 (sq_nonneg ⟪w, v⟫)]
      have : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hv0 (hpos w)
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg v])
  let g : Circle × ℂ → Circle × ℂ := fun p => (p.1, F p.2)
  have hg : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ g :=
    contMDiff_fst.prodMk (hF.contMDiff.comp contMDiff_snd)
  obtain ⟨Φ, hΦ, hfix⟩ := exists_diffeomorph_of_tube hfo hf hg
    (Bijective.prodMap bijective_id ⟨hFinj, hFsurj⟩) (fun p => by
      rw [show g = Prod.map id F from rfl,
        mfderiv_prodMap mdifferentiableAt_id ((hF.differentiable (by simp) _).mdifferentiableAt),
        mfderiv_id, mfderiv_eq_fderiv]
      exact Bijective.prodMap bijective_id (hFd p.2)) (R := 2)
    fun p hp => by simp [g, F, hout p.2 hp]
  exact ⟨Φ, c, hc.continuous, hpos, hone, fun z w => hΦ (z, w), hfix⟩

/-- The zeros of a function on the circle with nonzero slope there are finitely many. -/
theorem finite_zeros_circle {F : Circle → ℝ} (hF : Continuous F)
    (hd : ∀ θ : ℝ, F (Circle.exp θ) = 0 → deriv (fun t => F (Circle.exp t)) θ ≠ 0) :
    {z | F z = 0}.Finite := by
  refine (isClosed_singleton.preimage hF).isCompact.finite
    (isDiscrete_iff_forall_mem_exists_isOpen.2 fun z hz => ?_)
  obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
  have hdiff : DifferentiableAt ℝ (fun t => F (Circle.exp t)) θ :=
    differentiableAt_of_deriv_ne_zero (hd θ hz)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hdiff.hasDerivAt.eventually_ne (c := (0 : ℝ)) (hd θ hz)))
  refine ⟨Circle.exp '' ball θ δ,
    TQFT.isLocalDiffeomorph_circleExp.isLocalHomeomorph.isOpenMap _ isOpen_ball,
    eq_singleton_iff_unique_mem.2 ⟨⟨⟨θ, mem_ball_self hδ, rfl⟩, hz⟩, ?_⟩⟩
  rintro _ ⟨⟨t, ht, rfl⟩, ht0⟩
  by_contra hne
  exact hball ht (fun h => hne (congrArg _ h)) ht0

/-- The profile of a window: one within a half, zero from one on. -/
private def windowProfile : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The height on the tube. -/
private def discHeight (f : Circle × ℂ → SphereThree) (p : Circle × ℂ) : ℝ := (f p).1 3

/-- A level that crosses the core transversely is, near the core, carried to the normal discs
over its crossing points by a slide of the normal discs along the core, supported near the core. -/
theorem exists_levelSlide (hfo : IsOpenEmbedding f)
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) {r : ℝ}
    (hcore : ∀ θ, tubeHeight f (θ, 0) = r → deriv (fun t => tubeHeight f (t, 0)) θ ≠ 0) :
    ∃ (A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (D : Circle × ℂ → ℝ) (P : Finset Circle)
      (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1 ∧ ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ D ∧
      (∀ p : Circle × ℂ, 2 * ρ < ‖p.2‖ → D p = 0) ∧
      (∀ θ w, 0 < 1 + deriv (fun t => D (Circle.exp t, w)) θ) ∧
      (∀ z w, A (f (z, w)) = f (z * Circle.exp (D (z, w)), w)) ∧
      (∀ x ∉ range f, A x = x) ∧ (∀ z, z ∈ P ↔ (f (z, 0)).1 3 = r) ∧
      (∀ z, ∀ w : ℂ, ‖w‖ ≤ ρ → ((f (z, w)).1 3 = r ↔ z * Circle.exp (D (z, w)) ∈ P)) ∧
      ∀ z ∈ P, ∃ a ≠ (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ),
        (A.symm (f (z * Circle.exp t, 0))).1 3 = r + a * t := by
  classical
  set h := discHeight f with hh
  have hG := contDiff_tubeHeight hf.contMDiff
  have hhs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ h :=
    ((EuclideanSpace.proj (3 : Fin 4) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contMDiff).comp
      (contMDiff_coe_sphere.comp hf.contMDiff)
  have hfin : {z : Circle | h (z, 0) - r = 0}.Finite :=
    finite_zeros_circle ((hhs.continuous.comp (by fun_prop)).sub continuous_const) fun θ hθ => by
      rw [deriv_sub_const]
      exact hcore θ (sub_eq_zero.1 hθ)
  set P := hfin.toFinset
  have hP : ∀ {z}, z ∈ P ↔ h (z, 0) = r := by simp [P, sub_eq_zero]
  set t₀ : Circle → ℝ := fun z => Complex.arg z
  have ht₀ : ∀ z, Circle.exp (t₀ z) = z := Circle.exp_arg
  set a : Circle → ℝ := fun z => deriv (fun t => tubeHeight f (t, 0)) (t₀ z)
  have ha : ∀ {z}, z ∈ P → a z ≠ 0 := fun {z} hz => hcore _ (by
    show h (Circle.exp (t₀ z), 0) = r
    rw [ht₀]
    exact hP.1 hz)
  -- the profile of the windows
  let B : ℝ → ℝ := windowProfile
  have hB : ContDiff ℝ ∞ B := windowProfile.contDiff
  obtain ⟨C, hC⟩ : ∃ C, ∀ t, |deriv B t| ≤ C :=
    (hB.continuous_deriv (by simp)).bounded_above_of_compact_support
      windowProfile.hasCompactSupport.deriv
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set κ : ℝ := 1 / (4 * (C + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 4 := by
    rw [hκ, div_le_iff₀ (by positivity)]
    linarith
  -- the radius of the windows
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 ∧
      (∀ z ∈ P, ∀ s w, |s| ≤ δ → ‖w‖ ≤ δ →
        |fderiv ℝ (tubeHeight f) (t₀ z + s, w) (1, 0) / a z - 1| ≤ κ) ∧
      ∀ z ∈ P, ∀ z' ∈ P, ∀ s, |s| ≤ 3 * δ → z * Circle.exp s = z' → z = z' := by
    refine ((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds).and
      (((P.finite_toSet.eventually_all).2 fun z hz => ?_).and
        ((P.finite_toSet.eventually_all).2 fun z hz =>
          (P.finite_toSet.eventually_all).2 fun z' _ => ?_))
    · have hcont : Continuous fun q : ℝ × ℂ =>
          |fderiv ℝ (tubeHeight f) (t₀ z + q.1, q.2) (1, 0) / a z - 1| :=
        ((((hG.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply
          continuous_const).div_const _ |>.sub continuous_const).abs
      have h0 : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℂ)),
          |fderiv ℝ (tubeHeight f) (t₀ z + q.1, q.2) (1, 0) / a z - 1| < κ := by
        refine hcont.continuousAt.eventually_lt continuousAt_const ?_
        rw [add_zero, ← (hasDerivAt_tubeHeight_core hf.contMDiff (t₀ z)).deriv, div_self (ha hz),
          sub_self, abs_zero]
        exact hκ0
      obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 h0
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hη)] with δ hδ s w hs hw
      exact (hball (y := (s, w)) (by
        rw [Prod.dist_eq, Real.dist_0_eq_abs, dist_zero_right]
        exact max_lt (hs.trans_lt hδ) (hw.trans_lt hδ))).le
    · by_cases hzz : z = z'
      · exact .of_forall fun δ s _ _ => hzz
      · have h0 : ∀ᶠ s in 𝓝 (0 : ℝ), z * Circle.exp s ≠ z' :=
          (by fun_prop : Continuous fun s : ℝ => z * Circle.exp s).continuousAt.eventually_ne
            (by simpa using hzz)
        obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 h0
        filter_upwards [nhdsWithin_le_nhds
          (eventually_lt_nhds (show (0 : ℝ) < η / 3 by positivity))] with δ hδ s hs e
        exact absurd e (hball (by rw [Real.dist_0_eq_abs]; linarith))
  obtain ⟨δ, ⟨hδ1, hslope, hsep⟩, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  replace hδ : 0 < δ := hδ
  -- the radius of the discs
  let W : Set Circle := ⋃ z ∈ P, (fun s => z * Circle.exp s) '' Ioo (-(δ / 2)) (δ / 2)
  have hW : IsOpen W := isOpen_biUnion fun z _ => by
    rw [show (fun s : ℝ => z * Circle.exp s) = Homeomorph.mulLeft z ∘ Circle.exp from rfl,
      image_comp]
    exact (Homeomorph.mulLeft z).isOpenMap _
      (TQFT.isLocalDiffeomorph_circleExp.isLocalHomeomorph.isOpenMap _ isOpen_Ioo)
  have hoff : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z ∈ Wᶜ, h (z, w) ≠ r :=
    hW.isClosed_compl.isCompact.eventually_forall_of_forall_eventually fun z hz =>
      ((hhs.continuous.comp continuous_swap).continuousAt).eventually_ne fun e =>
        hz (mem_biUnion (hP.2 e) ⟨0, ⟨by linarith, by linarith⟩, by simp⟩)
  have hlip : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ s ∈ Icc (-δ) δ, ∀ z ∈ P,
      |tubeHeight f (t₀ z + s, w) - tubeHeight f (t₀ z + s, 0)| < κ * δ * |a z| := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ =>
      (P.finite_toSet.eventually_all).2 fun z hz => ?_
    refine ContinuousAt.eventually_lt ?_ continuousAt_const
      (by simpa using mul_pos (mul_pos hκ0 hδ) (abs_pos.2 (ha hz)))
    exact ((hG.continuous.comp (by fun_prop)).sub
      (hG.continuous.comp (by fun_prop))).abs.continuousAt
  obtain ⟨ρ₀, hρ₀, hρb⟩ := Metric.eventually_nhds_iff.1 (hoff.and hlip)
  set ρ := min (min (ρ₀ / 3) (δ / 2)) 1
  have hρ : 0 < ρ := lt_min (lt_min (by positivity) (by positivity)) one_pos
  have hρδ : 2 * ρ ≤ δ := by
    linarith [(min_le_left _ _ : ρ ≤ min (ρ₀ / 3) (δ / 2)).trans (min_le_right _ _)]
  have hsmall : ∀ {w : ℂ}, ‖w‖ ≤ 2 * ρ → (∀ z ∈ Wᶜ, h (z, w) ≠ r) ∧ ∀ s ∈ Icc (-δ) δ, ∀ z ∈ P,
      |tubeHeight f (t₀ z + s, w) - tubeHeight f (t₀ z + s, 0)| < κ * δ * |a z| := fun {w} hw => by
    refine hρb ?_
    rw [dist_zero_right]
    linarith [(min_le_left _ _ : ρ ≤ min (ρ₀ / 3) (δ / 2)).trans (min_le_left _ _)]
  -- the angle of the slide
  let β : Circle → Circle → ℝ := fun z y => B (Complex.arg (y / z : Circle) / δ)
  let E : Circle → Circle × ℂ → ℝ := fun z p =>
    (h p - r) / a z - Complex.arg (p.1 / z : Circle)
  let fade : ℂ → ℝ := fun w => B (‖w‖ ^ 2 / (4 * ρ ^ 2))
  let D : Circle × ℂ → ℝ := fun p => fade p.2 * ∑ z ∈ P, β z p.1 * E z p
  have hfade0 : ∀ w : ℂ, 2 * ρ ≤ ‖w‖ → fade w = 0 := fun w hw =>
    windowProfile.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
      show (1 : ℝ) ≤ _
      rw [le_div_iff₀ (by positivity)]
      nlinarith)
  have hfade1 : ∀ w : ℂ, ‖w‖ ≤ ρ → fade w = 1 := fun w hw =>
    windowProfile.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (by positivity)]
      show _ ≤ (1 / 2 : ℝ)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg w])
  have hBle : ∀ t, |B t| ≤ 1 := fun t => by
    rw [abs_of_nonneg windowProfile.nonneg]; exact windowProfile.le_one
  -- in a window one term is left
  have harg : ∀ z s, |s| < 1 → Complex.arg (z * Circle.exp s / z : Circle) = s := fun z s hs => by
    rw [mul_div_cancel_left]
    have := abs_lt.1 hs
    exact Circle.arg_exp (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])
  have hmem : ∀ {z y}, β z y ≠ 0 → ∃ s, |s| < δ ∧ y = z * Circle.exp s := fun {z y} hne => by
    refine ⟨Complex.arg (y / z : Circle), ?_, ?_⟩
    · by_contra hle
      refine hne (windowProfile.zero_of_le_dist ?_)
      rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hδ]
      show (1 : ℝ) ≤ _
      rw [one_le_div hδ]
      exact not_lt.1 hle
    · rw [Circle.exp_arg, mul_div_cancel]
  have hsingle : ∀ z ∈ P, ∀ s, |s| < 3 / 2 * δ → ∀ w, D (z * Circle.exp s, w) =
      fade w * (β z (z * Circle.exp s) * E z (z * Circle.exp s, w)) := fun z hz s hs w => by
    show fade w * ∑ y ∈ P, β y (z * Circle.exp s) * E y (z * Circle.exp s, w) = _
    rw [Finset.sum_eq_single z (fun y hy hne => ?_) (fun h' => absurd hz h')]
    by_contra h'
    obtain ⟨s', hs', e⟩ := hmem (left_ne_zero_of_mul h')
    refine hne ?_
    refine (hsep z hz y hy (s - s') ?_ ?_).symm
    · linarith [abs_sub s s']
    · rw [Circle.exp_sub, ← mul_div_assoc, e, mul_div_cancel_right]
  have hE : ∀ z ∈ P, ∀ s, |s| < 1 → ∀ w, E z (z * Circle.exp s, w) =
      (tubeHeight f (t₀ z + s, w) - r) / a z - s := fun z hz s hs w => by
    show (h (z * Circle.exp s, w) - r) / a z - _ = _
    rw [harg z s hs]
    simp only [tubeHeight, hh, discHeight, Circle.exp_add, ht₀]
  have hEd : ∀ z ∈ P, ∀ s w, HasDerivAt (fun s => (tubeHeight f (t₀ z + s, w) - r) / a z - s)
      (fderiv ℝ (tubeHeight f) (t₀ z + s, w) (1, 0) / a z - 1) s := fun z _ s w => by
    refine ((((hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_id s).const_add (t₀ z)).prodMk (hasDerivAt_const s w))).sub_const r).div_const
        (a z)).sub (hasDerivAt_id' s)
  have hEbound : ∀ z ∈ P, ∀ s, |s| ≤ δ → ∀ w, ‖w‖ ≤ 2 * ρ →
      |E z (z * Circle.exp s, w)| ≤ 2 * κ * δ := fun z hz s hs w hw => by
    rw [hE z hz s (hs.trans_lt hδ1)]
    have h0 : tubeHeight f (t₀ z + 0, 0) = r := by
      show h (Circle.exp (t₀ z + 0), 0) = r
      rw [add_zero, ht₀]
      exact hP.1 hz
    have hmvt := (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hEd z hz s 0).hasDerivWithinAt) (fun s hs => by
        rw [Real.norm_eq_abs]
        exact hslope z hz s 0 (abs_le.2 hs) (by simpa using hδ.le))
      (x := 0) (y := s) ⟨by linarith, hδ.le⟩ (abs_le.1 hs)
    simp only [h0, sub_self, zero_div, sub_zero, Real.norm_eq_abs] at hmvt
    have h2 := (hsmall hw).2 s (abs_le.1 hs) z hz
    have h3 : |(tubeHeight f (t₀ z + s, w) - tubeHeight f (t₀ z + s, 0)) / a z| ≤ κ * δ := by
      rw [abs_div, div_le_iff₀ (abs_pos.2 (ha hz))]
      exact h2.le
    calc |(tubeHeight f (t₀ z + s, w) - r) / a z - s|
        = |((tubeHeight f (t₀ z + s, 0) - r) / a z - s) +
            (tubeHeight f (t₀ z + s, w) - tubeHeight f (t₀ z + s, 0)) / a z| := by
          congr 1; ring
      _ ≤ κ * |s| + κ * δ := (abs_add_le _ _).trans (add_le_add hmvt h3)
      _ ≤ 2 * κ * δ := by nlinarith
  have hβs : ∀ z s, |s| < 1 → β z (z * Circle.exp s) = B (s / δ) := fun z s hs => by
    show B (_ / δ) = _
    rw [harg z s hs]
  -- smoothness
  have hD : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ D := by
    refine ((hB.comp ((contDiff_norm_sq ℝ).div_const _)).contMDiff.comp contMDiff_snd).mul
      (contMDiff_finsetSum fun z _ => fun p => ?_)
    by_cases hp : Complex.arg (p.1 / z : Circle) = Real.pi
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hfar : p.1 ∉ (fun s => z * Circle.exp s) '' Icc (-δ) δ := by
        rintro ⟨s, hs, e⟩
        rw [← e, harg z s ((abs_le.2 hs).trans_lt hδ1)] at hp
        linarith [hs.2, Real.two_le_pi]
      filter_upwards [continuousAt_fst.eventually (((isCompact_Icc.image
        (by fun_prop : Continuous fun s => z * Circle.exp s)).isClosed.isOpen_compl).mem_nhds hfar)]
        with q hq
      by_contra h'
      obtain ⟨s, hs, e⟩ := hmem (left_ne_zero_of_mul h')
      exact hq ⟨s, abs_le.1 hs.le, e.symm⟩
    · have harg' : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞
          (fun q : Circle × ℂ => Complex.arg (q.1 / z : Circle)) p :=
        (TQFT.contMDiffAt_circleArg hp).comp p (f := fun q : Circle × ℂ => q.1 / z)
          (by simp only [div_eq_mul_inv]; exact contMDiffAt_fst.mul contMDiffAt_const)
      exact ((hB.contMDiff _).comp p (harg'.div_const δ)).mul
        (((hhs p).sub contMDiffAt_const |>.div_const (a z)).sub harg')
  have hinc : ∀ θ w, 0 < 1 + deriv (fun t => D (Circle.exp t, w)) θ := by
    intro θ w
    by_cases hw : 2 * ρ < ‖w‖
    · simp [show ∀ t, D (Circle.exp t, w) = 0 from fun t => by simp [D, hfade0 w hw.le]]
    rw [not_lt] at hw
    by_cases hz : ∃ z ∈ P, ∃ s, |s| ≤ δ ∧ Circle.exp θ = z * Circle.exp s
    · obtain ⟨z, hz, s, hs, e⟩ := hz
      have hs1 : |s| < 1 := hs.trans_lt hδ1
      have hev : (fun t => D (Circle.exp t, w)) =ᶠ[𝓝 θ] fun t => fade w *
          (B ((s + (t - θ)) / δ) * ((tubeHeight f (t₀ z + (s + (t - θ)), w) - r) / a z -
            (s + (t - θ)))) := by
        have hc : Continuous fun t : ℝ => |s + (t - θ)| := by fun_prop
        filter_upwards [hc.continuousAt.eventually_lt (continuousAt_const (y := 3 / 2 * δ))
            (by simpa using by linarith), hc.continuousAt.eventually_lt
            (continuousAt_const (y := (1 : ℝ))) (by simpa using hs1)] with t ht ht1
        have he : Circle.exp t = z * Circle.exp (s + (t - θ)) := by
          rw [Circle.exp_add, ← mul_assoc, ← e, ← Circle.exp_add, add_sub_cancel]
        rw [he, hsingle z hz _ ht w, hβs z _ ht1, hE z hz _ ht1]
      have hcl : HasDerivAt (fun t => s + (t - θ)) 1 θ :=
        ((hasDerivAt_id' θ).sub_const θ).const_add s
      have hd1 := (((hB.differentiable (by simp) _).hasDerivAt).comp θ (hcl.div_const δ)).mul
        (((hEd z hz (s + (θ - θ)) w)).comp θ hcl)
      rw [hev.deriv_eq]
      refine lt_of_lt_of_eq ?_ (congrArg (1 + ·) (hd1.const_mul (fade w)).deriv.symm)
      simp only [comp_apply, sub_self, add_zero, mul_one]
      have hb1 := hslope z hz s w hs (hw.trans hρδ)
      have hb2 := hEbound z hz s hs w hw
      rw [hE z hz s hs1] at hb2
      set E0 := (tubeHeight f (t₀ z + s, w) - r) / a z - s
      set E1 := fderiv ℝ (tubeHeight f) (t₀ z + s, w) (1, 0) / a z - 1
      have hCκ : C * κ ≤ 1 / 4 := by
        rw [hκ, mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      have hA : |deriv B (s / δ) * (1 / δ) * E0| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (show 0 < 1 / δ by positivity)]
        calc |deriv B (s / δ)| * (1 / δ) * |E0| ≤ C * (1 / δ) * (2 * κ * δ) := by
              gcongr; exact hC _
          _ = 2 * (C * κ) := by field_simp
          _ ≤ 1 / 2 := by linarith
      have hB' : |B (s / δ) * E1| ≤ 1 / 4 := by
        rw [abs_mul]
        exact (mul_le_mul (hBle _) hb1 (abs_nonneg _) zero_le_one).trans (by linarith)
      have hf1 : |fade w| ≤ 1 := hBle _
      have : |fade w * (deriv B (s / δ) * (1 / δ) * E0 + B (s / δ) * E1)| ≤ 3 / 4 := by
        rw [abs_mul]
        exact (mul_le_mul hf1 ((abs_add_le _ _).trans (add_le_add hA hB')) (abs_nonneg _)
          zero_le_one).trans (by norm_num)
      linarith [(abs_le.1 this).1]
    · have hev : (fun t => D (Circle.exp t, w)) =ᶠ[𝓝 θ] fun _ => (0 : ℝ) := by
        have hcl : IsClosed (⋃ z ∈ P, (fun s => z * Circle.exp s) '' Icc (-δ) δ) :=
          P.finite_toSet.isClosed_biUnion fun z _ =>
            (isCompact_Icc.image (by fun_prop : Continuous fun s => z * Circle.exp s)).isClosed
        filter_upwards [(Circle.exp.continuous.continuousAt (x := θ)).eventually
          (hcl.isOpen_compl.mem_nhds fun h' => by
            obtain ⟨z, hzP, s, hs, e⟩ := mem_iUnion₂.1 h'
            exact hz ⟨z, hzP, s, abs_le.2 hs, e.symm⟩)] with t ht
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z hzP => ?_)
        by_contra h'
        obtain ⟨s, hs, e⟩ := hmem (left_ne_zero_of_mul h')
        exact ht (mem_iUnion₂.2 ⟨z, hzP, s, abs_le.1 hs.le, e.symm⟩)
      simp [hev.deriv_eq]
  obtain ⟨A, hA, hAfix⟩ := exists_angleSlide hfo hf hD (R := 2 * ρ)
    (fun p hp => by simp [D, hfade0 p.2 hp.le]) hinc
  -- where the slide takes the level
  have key : ∀ y w, ‖w‖ ≤ ρ → (h (y, w) = r ↔ y * Circle.exp (D (y, w)) ∈ P) := by
    intro y w hw
    have hw2 : ‖w‖ ≤ 2 * ρ := hw.trans (by linarith)
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · have hyW : y ∈ W := by
        by_contra h'
        exact (hsmall hw2).1 y h' hy
      obtain ⟨z, hz, s, hs, rfl⟩ := mem_iUnion₂.1 hyW
      have hs' : |s| < δ / 2 := abs_lt.2 hs
      have hb1 : B (s / δ) = 1 := windowProfile.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hδ]
        show _ ≤ (1 / 2 : ℝ)
        rw [div_le_iff₀ hδ]
        linarith)
      rw [hsingle z hz s (by linarith) w, hfade1 w hw, one_mul, hβs z s (by linarith), hb1,
        one_mul, hE z hz s (by linarith),
        show tubeHeight f (t₀ z + s, w) = r by
          simpa only [tubeHeight, Circle.exp_add, ht₀, hh, discHeight] using hy,
        sub_self, zero_div, zero_sub]
      show z * Circle.exp s * Circle.exp (-s) ∈ P
      rw [mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, mul_one]
      exact hz
    · by_cases hne : ∃ z ∈ P, β z y ≠ 0
      · obtain ⟨z, hz, hb⟩ := hne
        obtain ⟨s, hs, rfl⟩ := hmem hb
        have hs1 : |s| < 1 := hs.trans hδ1
        rw [hsingle z hz s (by linarith) w, hfade1 w hw, one_mul, hβs z s hs1, mul_assoc,
          ← Circle.exp_add] at hy
        set e := B (s / δ) * E z (z * Circle.exp s, w) with he
        have he' : |e| ≤ δ / 2 := by
          rw [he, abs_mul]
          exact (mul_le_mul (hBle _) (hEbound z hz s hs.le w hw2) (abs_nonneg _)
            zero_le_one).trans (by nlinarith)
        have hse : |s + e| ≤ 3 * δ := by linarith [abs_add_le s e]
        have hz' := hsep z hz _ hy (s + e) hse rfl
        have h0 : s + e = 0 := by
          have h1 : Circle.exp (s + e) = Circle.exp 0 := by
            rw [Circle.exp_zero]
            exact mul_left_cancel (a := z) (by rw [mul_one]; exact hz'.symm)
          refine eq_of_exp_eq_exp ?_ h1
          rw [sub_zero]
          linarith [Real.two_le_pi]
        have hsmall' : |s| ≤ δ / 2 := by rwa [show s = -e by linarith, abs_neg]
        have hb1 : B (s / δ) = 1 := windowProfile.one_of_mem_closedBall (by
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hδ]
          show _ ≤ (1 / 2 : ℝ)
          rw [div_le_iff₀ hδ]
          linarith)
        rw [he, hb1, one_mul, hE z hz s hs1, add_sub_cancel, div_eq_zero_iff] at h0
        have := h0.resolve_right (ha hz)
        simpa only [tubeHeight, Circle.exp_add, ht₀, hh, discHeight, sub_eq_zero] using this
      · push Not at hne
        have hD0 : D (y, w) = 0 :=
          mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z hz => by simp [hne z hz])
        rw [hD0, Circle.exp_zero, mul_one] at hy
        have h1 := hne y hy
        have h2 := hβs y 0 (by simp)
        rw [Circle.exp_zero, mul_one, h1, zero_div] at h2
        exact absurd (h2.trans (windowProfile.one_of_mem_closedBall
          (mem_closedBall_self (by norm_num [windowProfile])))) zero_ne_one
  obtain ⟨η, hηc, hη⟩ := exists_symm_slide hfo hA hAfix
  refine ⟨A, D, P, ρ, hρ, min_le_right _ _, hD, fun p hp => by simp [D, hfade0 p.2 hp.le], hinc,
    hA, hAfix, fun z => hP, key, fun z hz => ⟨a z, ha hz, ?_⟩⟩
  have hy0 : η (z, 0) = z := by
    have hDz : D (z, 0) = 0 := by
      rw [show z = z * Circle.exp 0 by simp, hsingle z hz 0 (by simpa using hδ) 0,
        hE z hz 0 (by simp), show tubeHeight f (t₀ z + 0, 0) = r by
          simpa [tubeHeight, ht₀, hh, discHeight] using hP.1 hz]
      simp
    have hAz : A (f (z, 0)) = f (z, 0) := by rw [hA, hDz]; simp
    have := (hη (z, 0)).1
    rw [show A.symm (f (z, 0)) = f (z, 0) by
      conv_lhs => rw [← hAz]
      exact A.symm_apply_apply _] at this
    exact (congrArg Prod.fst (hfo.injective this)).symm
  let φ : ℝ → ℝ := fun t => Complex.arg (η (z * Circle.exp t, 0) / z : Circle)
  have hφc : ContinuousAt φ 0 := by
    refine ContinuousAt.comp (g := fun y : Circle => Complex.arg y) ?_
      (((hηc.comp (by fun_prop : Continuous fun t : ℝ => (z * Circle.exp t, (0 : ℂ)))).div'
        continuous_const).continuousAt)
    refine (TQFT.contMDiffAt_circleArg ?_).continuousAt
    simp [hy0, Real.pi_ne_zero.symm]
  filter_upwards [hφc.abs.eventually_lt (continuousAt_const (y := δ / 2))
      (by simp [φ, hy0, hδ]), (continuous_abs.continuousAt (x := (0 : ℝ))).eventually_lt
        (continuousAt_const (y := (1 : ℝ))) (by simp)] with t ht ht1
  show (A.symm (f (z * Circle.exp t, 0))).1 3 = _
  rw [(hη _).1]
  set y := η (z * Circle.exp t, 0)
  have hy : y = z * Circle.exp (φ t) := by
    simp only [φ, Circle.exp_arg]
    rw [mul_div_cancel]
  have h2 := (hη (z * Circle.exp t, 0)).2
  rw [show η (z * Circle.exp t, (0 : ℂ)) = z * Circle.exp (φ t) from hy,
    hsingle z hz _ (by linarith) 0, hfade1 0 (by simpa using hρ.le), one_mul,
    hβs z _ (by linarith), show B (φ t / δ) = 1 from windowProfile.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hδ]
      show _ ≤ (1 / 2 : ℝ)
      rw [div_le_iff₀ hδ]
      linarith),
    one_mul, hE z hz _ (by linarith), mul_assoc, ← Circle.exp_add, add_sub_cancel] at h2
  have h3 : (tubeHeight f (t₀ z + φ t, 0) - r) / a z = t := by
    refine eq_of_exp_eq_exp ?_ (mul_left_cancel h2)
    have hb := hEbound z hz (φ t) (by linarith) 0 (by simpa using hρ.le)
    rw [hE z hz _ (by linarith)] at hb
    have : |(tubeHeight f (t₀ z + φ t, 0) - r) / a z| ≤ 2 * κ * δ + δ / 2 := by
      linarith [abs_sub_abs_le_abs_sub ((tubeHeight f (t₀ z + φ t, 0) - r) / a z) (φ t)]
    refine (abs_sub _ _).trans_lt ?_
    nlinarith [Real.two_le_pi]
  rw [div_eq_iff (ha hz)] at h3
  rw [hy, show (f (z * Circle.exp (φ t), (0 : ℂ))).1 3 = tubeHeight f (t₀ z + φ t, 0) by
    simp [tubeHeight, Circle.exp_add, ht₀]]
  linear_combination h3

/-- A level that crosses the core transversely is adapted to the tube: after a diffeomorphism
along the tube it meets the tube of radius one in the normal discs over its crossing points. -/
theorem exists_adaptedLevel (hfo : IsOpenEmbedding f)
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) {r : ℝ}
    (hmeet : ∃ θ, tubeHeight f (θ, 0) = r)
    (hcore : ∀ θ, tubeHeight f (θ, 0) = r → deriv (fun t => tubeHeight f (t, 0)) θ ≠ 0) :
    ∃ (Φ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (ζ : Circle × ℂ → Circle) (c : ℂ → ℝ)
      (points : Finset Circle), Continuous ζ ∧ Continuous c ∧ (∀ w, 0 < c w) ∧
      (∀ w, ‖w‖ ≤ 1 → c w ≤ 1) ∧ points.Nonempty ∧
      (∀ z w, Φ (f (z, w)) = f (ζ (z, w), c w • w)) ∧ (∀ x ∉ range f, Φ x = x) ∧
      (∀ z, ∀ w : ℂ, ‖w‖ ≤ 1 → ((Φ (f (z, w))).1 3 = r ↔ z ∈ points)) ∧
      ∀ z ∈ points, deriv (fun t => (Φ (f (z * Circle.exp t, 0))).1 3) 0 ≠ 0 := by
  obtain ⟨A, D, P, ρ, hρ, hρ1, -, -, -, hA, hAfix, hP, key, hcross⟩ :=
    exists_levelSlide hfo hf hcore
  obtain ⟨Q, c, hcc, hcpos, hcρ, hQ, hQfix⟩ := exists_discSqueeze hfo hf hρ hρ1
  obtain ⟨η, hηc, hη⟩ := exists_symm_slide hfo hA hAfix
  refine ⟨Q.trans A.symm, fun p => η (p.1, c p.2 • p.2), c, P, hηc.comp (by fun_prop), hcc,
    hcpos, fun w hw => (hcρ w hw).trans_le hρ1, ?_, fun z w => ?_, fun x hx => ?_, fun z w hw => ?_,
    fun z hz => ?_⟩
  · obtain ⟨θ, hθ⟩ := hmeet
    exact ⟨Circle.exp θ, (hP _).2 hθ⟩
  · show A.symm (Q (f (z, w))) = _
    rw [hQ]
    exact (hη _).1
  · show A.symm (Q x) = x
    rw [hQfix x hx]
    conv_lhs => rw [← hAfix x hx]
    exact A.symm_apply_apply x
  · show (A.symm (Q (f (z, w)))).1 3 = r ↔ _
    rw [hQ, (hη _).1]
    have hcw : ‖c w • w‖ ≤ ρ := by
      rw [norm_smul, hcρ w hw, Real.norm_of_nonneg hρ.le]
      exact mul_le_of_le_one_right hρ.le hw
    rw [key _ _ hcw, (hη (z, c w • w)).2]
  · obtain ⟨a, ha, heq⟩ := hcross z hz
    rw [Filter.EventuallyEq.deriv_eq (f := fun t => r + a * t) (heq.mono fun t ht => by
        show (A.symm (Q (f (z * Circle.exp t, 0)))).1 3 = _
        rw [hQ, smul_zero, ht]),
      (((hasDerivAt_id' (0 : ℝ)).const_mul a).const_add r).deriv, mul_one]
    exact ha

end Canon.ThinPosition

end
