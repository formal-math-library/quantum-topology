/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.AbsorbCylinder
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Collar

/-!
# A coloured cobordism is pushed off a collar

A coloured cobordism embeds into itself onto the complement of the part of a collar below height
one.  It slides back along the lines of the collar, and this part collapses onto the surface.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.Collar.Push`: such embeddings, with the slide.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.Collar.nonempty_push`: they exist.
-/

open Set Function CategoryTheory TensorCat HQFT Manifold
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

/-- A diffeomorphism of the line that raises no point by more than one, and none that is high. -/
theorem SmoothReparam.exists_diffeomorph_shift_le :
    ∃ (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (R : ℝ), (∀ t, 0 < deriv Φ t) ∧ (∀ t ≤ 1, Φ t = t + 1) ∧
      (∀ t, R ≤ t → Φ t = t) ∧ ∀ t, t ≤ Φ t := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    ((contDiff_step 0 1).continuous_deriv (by simp)).continuousOn
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, zero_le_one⟩)
  have hd : ∀ t, deriv (step 0 1) t < K + 1 := fun t => by
    rcases le_total t 0 with h₀ | h₀
    · rw [deriv_step_of_le one_pos h₀]
      positivity
    rcases le_total t 1 with h₁ | h₁
    · exact ((le_abs_self _).trans (hK t ⟨h₀, h₁⟩)).trans_lt (lt_add_one K)
    · rw [deriv_step_of_ge one_pos h₁]
      positivity
  have hL : 0 < K + 1 := by positivity
  let φ : ℝ → ℝ := fun t => t + 1 - step 0 1 ((t - 1) / (K + 1))
  have hφ : ContDiff ℝ ∞ φ := (contDiff_id.add contDiff_const).sub
    ((contDiff_step 0 1).comp (by fun_prop))
  have hφd : ∀ t, 0 < deriv φ t := fun t => by
    have h := ((hasDerivAt_id t).add_const 1).sub ((hasDerivAt_step 0 1 ((t - 1) / (K + 1))).comp t
      (((hasDerivAt_id t).sub_const 1).div_const (K + 1)))
    rw [show deriv φ t = _ from h.deriv, sub_pos, mul_one_div, div_lt_one hL]
    exact hd _
  have h₀ : ∀ t ≤ 1, φ t = 1 * t + 1 := fun t ht => by
    show t + 1 - _ = _
    rw [step_of_le one_pos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hL.le), sub_zero,
      one_mul]
  have h₁ : ∀ t, K + 2 ≤ t → φ t = 1 * t + 0 := fun t ht => by
    show t + 1 - _ = _
    rw [step_of_ge one_pos ((one_le_div hL).2 (by linarith)), add_sub_cancel_right, one_mul,
      add_zero]
  refine ⟨diffeomorph φ hφ hφd (tendsto_atTop_of_eq_affine one_pos h₁)
    (tendsto_atBot_of_eq_affine one_pos h₀), K + 2, hφd, fun t ht => (h₀ t ht).trans (by ring),
    fun t ht => (h₁ t ht).trans (by ring), fun t => ?_⟩
  show t ≤ t + 1 - _
  linarith [step_le_one 0 1 ((t - 1) / (K + 1))]

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} {f : M.EndIso P o}
  {T : M.marks → ℝ × ℝ → M.M}

/-- A **push** of a manifold off its collar `c`: it embeds the manifold onto the complement of the
part of the collar below height one.  The slide takes this back, where the part below height one
collapses onto the boundary. -/
structure Collar.Push (c : f.Collar T) where
  /-- The heights after the push. -/
  shift : ℝ → ℝ
  continuous_shift : Continuous shift
  strictMono_shift : StrictMono shift
  shift_zero : shift 0 = 1
  /-- The push. -/
  toFun : P.space.W → P.space.W
  contMDiff : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ toFun
  injective : Function.Injective toFun
  isPreserving : P.space.orientation.IsPreserving P.space.orientation toFun
  range_toFun : range toFun = (c.map '' {q | halfLineCoord q.1 < 1})ᶜ
  toFun_map : ∀ t m, toFun (c.map (t, m)) = c.map (halfLineMk (shift (halfLineCoord t)), m)
  toFun_of_notMem : ∀ w ∉ range c.map, toFun w = w
  /-- The slide. -/
  slide : I × P.space.W → P.space.W
  continuous_slide : Continuous slide
  slide_one : ∀ w, slide (1, w) = w
  slide_toFun : ∀ w, slide (0, toFun w) = w
  slide_map : ∀ s t m, ∃ t', halfLineCoord t' ≤ halfLineCoord t ∧
    slide (s, c.map (t, m)) = c.map (t', m)
  slide_of_notMem : ∀ s, ∀ w ∉ range c.map, slide (s, w) = w
  slide_low : ∀ t m, halfLineCoord t ≤ 1 → slide (0, c.map (t, m)) = f.toFun m

/-- **There is a push off every collar.** -/
theorem Collar.nonempty_push (c : f.Collar T) : Nonempty c.Push := by
  obtain ⟨Φ, R, hd, h₁, hR, hle⟩ := SmoothReparam.exists_diffeomorph_shift_le
  have hmono : StrictMono Φ := strictMono_of_deriv_pos hd
  have hΦ0 : Φ 0 = 1 := by rw [h₁ 0 zero_le_one, zero_add]
  have h0 : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => ht.trans (hle t)
  have hR' : ∀ t, R ≤ t → Φ.symm t = t := fun t ht =>
    (congrArg Φ.symm (hR t ht)).symm.trans (Φ.symm_apply_apply t)
  have hsymm : ∀ t, Φ.symm t ≤ t := fun t => (hle _).trans_eq (Φ.apply_symm_apply t)
  have hlow : ∀ t ≤ 1, Φ.symm t ≤ 0 := fun t ht => hmono.le_iff_le.1 (by
    rwa [Φ.apply_symm_apply, hΦ0])
  let τ : I → ℝ → ℝ := fun s t => (1 - (s : ℝ)) * Φ.symm t + s * t
  have hτ : ∀ s t, τ s t ≤ t := fun s t => by
    have := mul_le_mul_of_nonneg_left (hsymm t) (sub_nonneg.2 s.2.2)
    show (1 - (s : ℝ)) * Φ.symm t + s * t ≤ t
    linarith
  have hτ₀ : τ 0 = Φ.symm := funext fun t => by simp [τ]
  have hτ₁ : τ 1 = id := funext fun t => by simp [τ]
  have hcont := continuous_collarTwist_family (T := I)
    (.of_continuous_injective_isOpenMap c.isLocalDiffeomorph.contMDiff.continuous c.injective
      c.isLocalDiffeomorph.isOpenMap) (φ := τ) (R := R)
    (by
      have := Φ.symm.contMDiff.continuous
      unfold uncurry τ
      fun_prop)
    (fun s t ht => by simp only [τ, hR' t ht]; ring)
  refine ⟨{
    shift := Φ
    continuous_shift := Φ.contMDiff.continuous
    strictMono_shift := hmono
    shift_zero := hΦ0
    toFun := collarTwist c.map Φ
    contMDiff := contMDiff_collarTwist c.isLocalDiffeomorph c.injective Φ.contMDiff.contDiff h0 hR
    injective := injective_collarTwist c.injective h0 hmono.injective.injOn
    isPreserving := (ManifoldOrientation.isPreserving_iff_preservesAt _ _).2
      (Orientation.preserves_collarTwist _ c.isLocalDiffeomorph c.injective Φ.contMDiff.contDiff h0
        hR fun t => (hd t).ne')
    range_toFun := ?_
    toFun_map := fun t m => collarTwist_apply c.injective _ _
    toFun_of_notMem := fun w hw => collarTwist_of_notMem_range hw _
    slide := fun q => collarTwist c.map (τ q.1) q.2
    continuous_slide := hcont
    slide_one := fun w => by rw [hτ₁, collarTwist_id c.injective]; rfl
    slide_toFun := fun w => ?_
    slide_map := fun s t m => ⟨_, ?_, collarTwist_apply c.injective _ _⟩
    slide_of_notMem := fun s w hw => collarTwist_of_notMem_range hw _
    slide_low := fun t m ht => ?_ }⟩
  · rw [range_collarTwist c.injective (h0 0 le_rfl) (fun t ht => hmono.monotone ht) fun t ht =>
      ⟨Φ.symm t, hmono.le_iff_le.1 (ht.trans_eq (Φ.apply_symm_apply t).symm),
        Φ.apply_symm_apply t⟩, hΦ0]
  · rw [hτ₀]
    refine (collarTwist_collarTwist c.injective h0 w).trans ?_
    rw [show Φ.symm ∘ Φ = id from funext Φ.symm_apply_apply, collarTwist_id c.injective, id]
  · exact (halfLineCoord_mk _).trans_le (max_le (hτ s _) (halfLineCoord_nonneg t))
  · rw [hτ₀, ← c.map_zero]
    refine (collarTwist_apply c.injective _ _).trans
      (congrArg c.map (Prod.ext (halfLine_ext ?_) rfl))
    exact (halfLineCoord_mk _).trans ((max_eq_right (hlow _ ht)).trans
      (halfLineCoord_mk_of_nonneg le_rfl).symm)

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT

end
