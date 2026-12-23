/-
Dehn twists act on the classes of maps to the circle modulo two by transvections.
-/
import Canon.Lemmas.Surface.AnnulusDualMap
import Canon.Lemmas.Surface.AnnulusLog
import Canon.Lemmas.Surface.TwistTransvection.ParityForm
import Canon.Surface.DehnTwist

/-!
# Twists on the classes of maps to the circle

The dual map of an embedded annulus winds once across it.  The twist of the annulus multiplies a map to the circle by the power of the dual map
given by the degree on the core.  Modulo two this is `v ↦ v + e v • D`, and when the twist keeps a
non-degenerate alternating form `B`, it is the identity or `B v D = e v`: a transvection.

## Main results

* `Surface.IsDehnTwist.exists_pullbackModTwo_eq`: the action of a representative of a twist.
* `Surface.pullbackModTwo_eq_of_mk_eq`: the action depends only on the mapping class.
* `LinearMap.BilinForm.eq_transvection_of_isometry`: a map `v ↦ v + e v • D` that keeps the form
  is a transvection.
-/

open Set Bruschlinsky
open scoped Manifold ContDiff Topology

noncomputable section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- If `v ↦ v + e v • D` keeps a non-degenerate alternating form over two elements, then it is
the identity, or `e` is the pairing with `D`. -/
theorem eq_transvection_of_isometry {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt)
    (hnd : ∀ v, (∀ w, B v w = 0) → v = 0) (e : V →ₗ[ZMod 2] ZMod 2) (D : V)
    (h : ∀ v w, B (v + e v • D) (w + e w • D) = B v w) :
    e = 0 ∨ D = 0 ∨ ∀ v, B v D = e v := by
  by_cases he : e = 0
  · exact Or.inl he
  by_cases hD : D = 0
  · exact Or.inr (Or.inl hD)
  refine Or.inr (Or.inr fun v => ?_)
  have hone : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  obtain ⟨w, hw⟩ : ∃ w, e w = 1 := by
    obtain ⟨w, hw⟩ : ∃ w, e w ≠ 0 := by
      by_contra hne
      push Not at hne
      exact he (LinearMap.ext hne)
    exact ⟨w, hone _ hw⟩
  have key : ∀ v, B v D + e v * B D w = 0 := fun v => by
    have := h v w
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hw, one_smul,
      hB.self_eq_zero, smul_eq_mul] at this
    linear_combination this
  rcases eq_or_ne (B D w) 0 with h0 | h0
  · refine absurd (hnd D fun v => ?_) hD
    have := key v
    rw [h0, mul_zero, add_zero] at this
    rw [← LinearMap.IsAlt.neg hB, this, neg_zero]
  · have := key v
    rw [hone _ h0, mul_one] at this
    exact CharTwo.add_eq_zero.1 this

end LinearMap.BilinForm

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

open AnnulusTwist

/-- **The twist of an annulus on maps to the circle.**  It adds the class of the dual map times
the degree on the core. -/
theorem cls_comp_twist {e : C(Circle × Icc (0 : ℝ) 1, S)} (he : Topology.IsEmbedding e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p))
    {f : C(S, S)} (hfe : ∀ p, f (e p) = e (twist 1 p)) (hfo : ∀ x, x ∉ range e → f x = x)
    {d : C(S, Circle)} (hd : ∀ p, d (e p) = Circle.exp (2 * Real.pi * profile p.2))
    (hdo : ∀ x, x ∉ range e → d x = 1) (u : C(S, Circle)) :
    cls (u.comp f) = cls u + degree (core e) (cls u) • cls d := by
  obtain ⟨L, hL, hL'⟩ := exists_twist_log (u.comp e) 1
  set m : ℤ := Circle.degree (u.comp (core e))
  have hL1 : ∀ p, 2 / 3 ≤ (p.2 : ℝ) → L p = 2 * Real.pi * m := fun p hp => by
    rw [(hL' p).2 hp]
    simp [m, core, ContinuousMap.comp_assoc]
  classical
  let G : S → ℝ := fun x =>
    if h : x ∈ range e then L h.choose - 2 * Real.pi * m * profile h.choose.2 else 0
  have hG : ∀ p, G (e p) = L p - 2 * Real.pi * m * profile p.2 := fun p => by
    have h : e p ∈ range e := mem_range_self p
    simp only [G, dif_pos h, he.injective h.choose_spec]
  have hGc : Continuous G := by
    refine continuous_of_annulus he hsm hbij (z₀ := 0) ?_ fun x hx => ?_
    · simp only [hG]
      exact L.continuous.sub (continuous_const.mul
        (contDiff_profile.continuous.comp (continuous_subtype_val.comp continuous_snd)))
    · by_cases h : x ∈ range e
      · obtain ⟨p, rfl⟩ := h
        rw [hG]
        rcases le_or_gt (p.2 : ℝ) (1 / 4) with hp | hp
        · rw [(hL' p).1 (by linarith), profile_of_le (by linarith), mul_zero, sub_zero]
        · have hp' : 3 / 4 ≤ (p.2 : ℝ) := by
            by_contra hp'
            exact hx ⟨p, ⟨hp, by linarith [not_le.1 hp']⟩, rfl⟩
          rw [hL1 p (by linarith), profile_of_ge (by linarith), mul_one, sub_self]
      · exact dif_neg h
  rw [degree_cls, ← cls_zsmul, ← cls_mul, cls_eq_cls_iff]
  refine ⟨⟨G, hGc⟩, fun x => ?_⟩
  change u (f x) / (u x * d x ^ m) = Circle.exp (G x)
  rw [div_eq_iff_eq_mul]
  by_cases h : x ∈ range e
  · obtain ⟨p, rfl⟩ := h
    have hu : u (e (twist 1 p)) = u (e p) * Circle.exp (L p) := by exact_mod_cast hL p
    rw [hfe, hu, hd, hG, ← Circle.exp_intCast_mul, mul_left_comm, ← Circle.exp_add]
    congr 2
    ring
  · rw [hfo x h, hdo x h, one_zpow, mul_one]
    rw [show G x = 0 from dif_neg h, Circle.exp_zero, one_mul]

variable {o : Manifold.Orientation I S} {P : Set S}

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- Representatives of one mapping class act alike on the classes modulo two. -/
theorem pullbackModTwo_eq_of_mk_eq {f g : diffeoGroup o P}
    (h : (QuotientGroup.mk f : Mod o P) = QuotientGroup.mk g) :
    pullbackModTwo ((f : S ≃ₜ S) : C(S, S)) = pullbackModTwo ((g : S ≃ₜ S) : C(S, S)) := by
  obtain ⟨F, -, hs, h0, h1⟩ := Mod.mk_eq_mk_iff.1 h
  have hh : ((f : S ≃ₜ S) : C(S, S)).Homotopic ((g : S ≃ₜ S) : C(S, S)) :=
    ⟨⟨⟨fun p : unitInterval × S => F (p.1 : ℝ) p.2,
      hs.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
      fun x => by simp [h0], fun x => by simp [h1]⟩⟩
  refine LinearMap.ext fun a => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact congrArg _ (pullback_eq_of_homotopic hh a)

/-- **A Dehn twist on the classes modulo two.**  There are a parametrised core and the class `D`
of a dual map such that every representative acts by `v ↦ v + deg v • D`, `deg` being the degree
on the core modulo two. -/
theorem IsDehnTwist.exists_pullbackModTwo_eq {c : Set S} {φ : Mod o P}
    (h : IsDehnTwist o P c φ) :
    ∃ (e : C(Circle × Icc (0 : ℝ) 1, S)) (d : C(S, Circle)),
      range (core e) = c ∧
      Topology.IsEmbedding e ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e ∧
      (∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p)) ∧
      (∀ p, d (e p) = Circle.exp (2 * Real.pi * profile p.2)) ∧
      (∀ x, x ∉ range e → d x = 1) ∧
      ∀ f : diffeoGroup o P, (QuotientGroup.mk f : Mod o P) = φ → ∀ v,
        pullbackModTwo ((f : S ≃ₜ S) : C(S, S)) v =
          v + degreeModTwo (core e) v • ModN.mkQ 2 (cls d) := by
  obtain ⟨e₀, f₀, he, hsm, hor, -, hc, hfe, hfo, hf₀⟩ := h
  have hbij := AnnulusExtension.bijective_mfderiv_of_preserves hor
  obtain ⟨d, hd, hdo⟩ := exists_dualMap he hsm hbij
  let e : C(Circle × Icc (0 : ℝ) 1, S) := ⟨e₀, he.continuous⟩
  refine ⟨e, d, ?_, he, hsm, hbij, hd, hdo, fun f hf v => ?_⟩
  · rw [← hc]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, congrArg e₀ (Prod.ext rfl (Subtype.ext hp.symm))⟩
  · rw [pullbackModTwo_eq_of_mk_eq (hf.trans hf₀.symm)]
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨u, rfl⟩ := cls_surjective a
    change ModN.mkQ 2 (cls (u.comp ((f₀ : S ≃ₜ S) : C(S, S)))) = _
    rw [cls_comp_twist (e := e) he hsm hbij hfe hfo hd hdo, map_add, map_zsmul]
    congr 1
    exact (Int.cast_smul_eq_zsmul (ZMod 2) _ _).symm

end Surface
