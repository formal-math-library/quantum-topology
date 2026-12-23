import Canon.Lemmas.Port.Manifold.PropertyR.ThinPosition.Position.Standard
import Canon.Lemmas.Port.Manifold.Supported.Diffeomorph
import Canon.Lemmas.Port.Topology.Plane.DiscArcs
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

* `Port.ThinPosition.exists_angleSlide`: the slide by a small angle.
* `Port.ThinPosition.exists_discSqueeze`: the squeeze of the normal discs.
* `Port.ThinPosition.exists_levelSlide`: the slide that straightens a level near the core.
* `Port.ThinPosition.exists_adaptedLevel`
-/

noncomputable section

open Set Filter Function Module Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace

namespace Port.ThinPosition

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
    have h := (TQFT.isLocalDiffeomorph_circleExp.prodMap'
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

/-- The profile of a window: one within a half, zero from one on. -/
private def windowProfile : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The height on the tube. -/
private def discHeight (f : Circle × ℂ → SphereThree) (p : Circle × ℂ) : ℝ := (f p).1 3

end Port.ThinPosition

end
