/-
A direction map at the pairs of points of one solid torus.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.TubeSquare
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.FrameCoefficient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The chord of a solid torus as a direction map

On the pairs of points of a solid torus with a framing, the chord `(sin (θ' - θ), w' - w)`, read
in the mean of the framing at the two points, is an antisymmetric map to three-space which has
the inverse of the framing as differential on the diagonal.

## Main definitions and results

* `Knot.Tube.chordMap T i τ`: the chord in coordinates.
* `Knot.Tube.exists_chordDirection`: the direction map.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Knot.Tube

open Manifold Manifold3.KKT

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} (T : Tube L) (i : Fin n)
  (τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p)

/-- A vector at a point of the cylinder read in the framing. -/
def framingRead (q : ℝ × ℂ) : ℝ × ℂ →L[ℝ] E₃ :=
  (Gauge.tubeCoord.symm : ℝ × ℂ →L[ℝ] E₃).comp (frameCoefficient (T i) τ q).inverse

/-- The chord of two points of the cylinder read in the mean framing. -/
def chordMap (q : (ℝ × ℂ) × (ℝ × ℂ)) : E₃ :=
  ((1 / 2 : ℝ) • (T.framingRead i τ q.1 + T.framingRead i τ q.2))
    (Real.sin (q.2.1 - q.1.1), q.2.2 - q.1.2)

theorem chordMap_swap (q : (ℝ × ℂ) × (ℝ × ℂ)) : T.chordMap i τ q.swap = -T.chordMap i τ q := by
  rw [chordMap, chordMap, ← map_neg, Prod.fst_swap, Prod.snd_swap,
    add_comm (T.framingRead i τ q.2)]
  congr 1
  rw [← neg_sub q.2.1, Real.sin_neg, ← neg_sub q.2.2]
  rfl

/-- A solid torus is smooth on the normed space `ℝ × ℂ`. -/
theorem contMDiff_model : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) := by
  have h := T.contMDiff i
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h

/-- Its differential there is bijective. -/
theorem bijective_mfderiv_model (q : ℝ × ℂ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) q) := by
  have h := T.mfderiv_injective i q
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (show ℝ × ℂ →L[ℝ] E₃ from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) q).toLinearMap)
    (by simp [Complex.finrank_real_complex])).1 h⟩

/-- The differential is the same at congruent points. -/
theorem mfderiv_model_add (k : ℤ) (q : ℝ × ℂ) (v : ℝ × ℂ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (q.1 + k * (2 * Real.pi), q.2) v : E₃) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) q v := by
  let s : ℝ × ℂ → ℝ × ℂ := fun z => (z.1 + k * (2 * Real.pi), z.2)
  have hs : HasFDerivAt s (ContinuousLinearMap.id ℝ (ℝ × ℂ)) q :=
    (hasFDerivAt_id q).add_const ((k * (2 * Real.pi) : ℝ), (0 : ℂ)) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp [s, Prod.ext_iff])
  have h : T i ∘ s = T i := funext fun z => T.apply_add_int_mul i z.1 k z.2
  conv_rhs => rw [← h, mfderiv_comp q ((T.contMDiff_model i).mdifferentiableAt (by simp))
    hs.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hs.fderiv]
  rfl

/-- The reading of the framing is periodic. -/
theorem framingRead_add (k : ℤ) (q : ℝ × ℂ) :
    T.framingRead i τ (q.1 + k * (2 * Real.pi), q.2) = T.framingRead i τ q := by
  refine congrArg (fun A : ℝ × ℂ →L[ℝ] ℝ × ℂ =>
    (Gauge.tubeCoord.symm : ℝ × ℂ →L[ℝ] E₃).comp A.inverse) ?_
  refine frameCoefficient_eq_of_mfderiv (T.bijective_mfderiv_model i _) _ fun v => ?_
  refine (T.mfderiv_model_add i k q _).trans
    ((mfderiv_frameCoefficient (T.bijective_mfderiv_model i q) v).trans ?_)
  exact congrArg (fun x => (show E₃ from τ x (Gauge.tubeCoord.symm v)))
    (T.apply_add_int_mul i q.1 k q.2).symm

/-- The chord depends only on the pair of points. -/
theorem chordMap_congr {a b a' b' : ℝ × ℂ} (ha : T i a = T i a') (hb : T i b = T i b') :
    T.chordMap i τ (a, b) = T.chordMap i τ (a', b') := by
  obtain ⟨-, hw, k, hk⟩ := T.injective ha
  obtain ⟨-, hz, l, hl⟩ := T.injective hb
  have ea : a = (a'.1 + k * (2 * Real.pi), a'.2) := Prod.ext (by linarith) hw
  have eb : b = (b'.1 + l * (2 * Real.pi), b'.2) := Prod.ext (by linarith) hz
  rw [ea, eb]
  simp only [chordMap, framingRead_add]
  congr 2
  rw [show b'.1 + l * (2 * Real.pi) - (a'.1 + k * (2 * Real.pi)) =
    b'.1 - a'.1 + ((l - k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_int_mul_two_pi]

variable [IsManifold (𝓡 3) ∞ M] {τ} {U : Set M}

/-- The reading of the framing is smooth. -/
theorem contDiffAt_framingRead (hU : IsOpen U)
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun j p => τ p (EuclideanSpace.single j 1)) U) {q : ℝ × ℂ}
    (hq : T i q ∈ U) : ContDiffAt ℝ ∞ (T.framingRead i τ) q := by
  have hb := bijective_frameCoefficient (σ := τ) (T.bijective_mfderiv_model i q)
  set A := frameCoefficient (T i) τ q
  have hA : A = ((LinearEquiv.ofBijective (A : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) hb).toContinuousLinearEquiv :
      ℝ × ℂ →L[ℝ] ℝ × ℂ) := rfl
  have hs := contDiffAt_frameCoefficient hU hτ hq (T.contMDiff_model i q)
    (T.bijective_mfderiv_model i q)
  refine contDiffAt_const.clm_comp ?_
  refine ContDiffAt.comp (g := ContinuousLinearMap.inverse) q ?_ hs
  rw [show frameCoefficient (T i) τ q = A from rfl, hA]
  exact contDiffAt_map_inverse _

/-- **The chord as a direction map**: on the pairs of points of an open solid torus on which the
framing is smooth there is an antisymmetric smooth map which is zero on the diagonal and has
there the inverse of the framing as differential. -/
theorem exists_chordDirection (hU : IsOpen U)
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun j p => τ p (EuclideanSpace.single j 1)) U) {ρ : ℝ}
    (hρU : ∀ (t : ℝ) (w : ℂ), ‖w‖ < ρ → T i (t, w) ∈ U) :
    ∃ G : M × M → E₃, (∀ p : M × M, G p.swap = -G p) ∧
      (∀ p ∈ (T i '' (univ ×ˢ ball (0 : ℂ) ρ)) ×ˢ (T i '' (univ ×ˢ ball (0 : ℂ) ρ)),
        ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ G p) ∧
      ∀ x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ), ∀ v : E₃,
        mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G (x, y)) x (τ x v) = v := by
  classical
  set D : Set ((ℝ × ℂ) × (ℝ × ℂ)) := (univ ×ˢ ball (0 : ℂ) ρ) ×ˢ (univ ×ˢ ball (0 : ℂ) ρ)
  set P : (ℝ × ℂ) × (ℝ × ℂ) → M × M := Prod.map (T i) (T i) with hPdef
  let G : M × M → E₃ := fun p =>
    if h : p ∈ P '' D then T.chordMap i τ h.choose else 0
  have hG : ∀ a ∈ D, G (P a) = T.chordMap i τ a := fun a ha => by
    have h : P a ∈ P '' D := mem_image_of_mem P ha
    rw [show G (P a) = T.chordMap i τ h.choose from dif_pos h]
    exact T.chordMap_congr i τ (congrArg Prod.fst h.choose_spec.2)
      (congrArg Prod.snd h.choose_spec.2)
  have hanti : ∀ p : M × M, G p.swap = -G p := by
    intro p
    by_cases h : p ∈ P '' D
    · obtain ⟨a, ha, rfl⟩ := h
      rw [show (P a).swap = P a.swap from rfl, hG _ ⟨ha.2, ha.1⟩, hG a ha, chordMap_swap]
    · have h' : p.swap ∉ P '' D := fun ⟨a, ha, e⟩ => h ⟨a.swap, ⟨ha.2, ha.1⟩, by
        rw [show P a.swap = (P a).swap from rfl, e, Prod.swap_swap]⟩
      rw [show G p = 0 from dif_neg h, show G p.swap = 0 from dif_neg h', neg_zero]
  have hchord : ∀ a ∈ D, ContDiffAt ℝ ∞ (T.chordMap i τ) a := fun a ha => by
    have h1 := (T.contDiffAt_framingRead i hU hτ
      (hρU a.1.1 a.1.2 (mem_ball_zero_iff.1 ha.1.2))).comp a contDiffAt_fst
    have h2 := (T.contDiffAt_framingRead i hU hτ
      (hρU a.2.1 a.2.2 (mem_ball_zero_iff.1 ha.2.2))).comp a contDiffAt_snd
    exact ((h1.add h2).const_smul (1 / 2 : ℝ)).clm_apply
      (((contDiff_fst.comp contDiff_snd).sub (contDiff_fst.comp contDiff_fst)).sin.contDiffAt.prodMk
        ((contDiff_snd.comp contDiff_snd).sub (contDiff_snd.comp contDiff_fst)).contDiffAt)
  have hDo : IsOpen D := (isOpen_univ.prod isOpen_ball).prod (isOpen_univ.prod isOpen_ball)
  have hsm : ∀ a ∈ D, ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ G (P a) := by
    intro a ha
    obtain ⟨q, hq⟩ := (bijective_squareCoord one_ne_zero).2 a
    have hl := T.isLocalDiffeomorphAt_squareMap i one_ne_zero q
    have hΦq : T.squareMap i 1 q = P a := by
      rw [← hq]
      rfl
    set g := hl.localInverse
    have hgq : g (T.squareMap i 1 q) = q := hl.localInverse_left_inv hl.localInverse_mem_target
    have hgs : ContMDiffAt I₂ _ ∞ g (T.squareMap i 1 q) := hl.localInverse_contMDiffAt
    set c : _ → (ℝ × ℂ) × (ℝ × ℂ) := fun z => (squareFst 1 z, squareSnd 1 z)
    have hP : ∀ z, P (c z) = T.squareMap i 1 z := fun z => rfl
    have hcs : ContMDiffAt I₂ 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ∞ (c ∘ g) (T.squareMap i 1 q) := by
      have hf : ∀ A : _ →L[ℝ] ℝ × ℂ, ContMDiff _ 𝓘(ℝ, ℝ × ℂ) ∞ A := fun A =>
        ((contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℂ))).comp (contMDiff_square A)).prodMk_space
          ((contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℂ))).comp (contMDiff_square A))
      exact (((hf (squareFst 1)).prodMk_space (hf (squareSnd 1))).contMDiffAt).comp _ hgs
    rw [← hΦq]
    refine ((hchord _ ?_).contMDiffAt.comp _ hcs).congr_of_eventuallyEq ?_
    · show c (g (T.squareMap i 1 q)) ∈ D
      rw [hgq, show c q = a from hq]
      exact ha
    · have hmem : ∀ᶠ y in 𝓝 (T.squareMap i 1 q), c (g y) ∈ D :=
        hcs.continuousAt.preimage_mem_nhds (hDo.mem_nhds (by
          show c (g (T.squareMap i 1 q)) ∈ D
          rw [hgq, show c q = a from hq]
          exact ha))
      filter_upwards [hmem, hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source]
        with y hy hys
      show G y = T.chordMap i τ (c (g y))
      rw [← hG _ hy, hP, hl.localInverse_right_inv hys]
  refine ⟨G, hanti, ?_, ?_⟩
  · rintro ⟨_, _⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    exact hsm (a, b) ⟨ha, hb⟩
  rintro _ ⟨a, ha, rfl⟩ v
  set f : M → E₃ := fun y => G (T i a, y)
  have hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, E₃) ∞ f (T i a) :=
    (hsm (a, a) ⟨ha, ha⟩).comp (T i a) (contMDiffAt_const.prodMk contMDiffAt_id)
  have hev : f ∘ T i =ᶠ[𝓝 a] fun w => T.chordMap i τ (a, w) := by
    filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds ha] with w hw
    exact hG (a, w) ⟨ha, hw⟩
  set B := T.framingRead i τ
  have hB : HasFDerivAt B (fderiv ℝ B a) a :=
    ((T.contDiffAt_framingRead i hU hτ (hρU a.1 a.2 (mem_ball_zero_iff.1 ha.2))).differentiableAt
      (by simp)).hasFDerivAt
  have hu : HasFDerivAt (fun w : ℝ × ℂ => (Real.sin (w.1 - a.1), w.2 - a.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) a := by
    have h := ((hasFDerivAt_fst (p := a)).sub_const a.1).sin.prodMk
      ((hasFDerivAt_snd (p := a)).sub_const a.2)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
  have hd : HasFDerivAt (fun w => T.chordMap i τ (a, w)) (B a) a := by
    have h := ((hB.const_add (B a)).const_smul (1 / 2 : ℝ)).clm_apply hu
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp [Prod.mk_zero_zero]
    rw [← two_smul ℝ, smul_smul]
    norm_num
  have hc := mfderiv_comp a (hf.mdifferentiableAt (by simp))
    ((T.contMDiff_model i a).mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq, mfderiv_eq_fderiv, hd.fderiv] at hc
  have hb := T.bijective_mfderiv_model i a
  set A := frameCoefficient (T i) τ a
  have hu' : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) a (A (Gauge.tubeCoord v)) : E₃) = τ (T i a) v := by
    rw [show (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) a (A (Gauge.tubeCoord v)) : E₃) = _ from
      mfderiv_frameCoefficient (σ := τ) hb (Gauge.tubeCoord v), Gauge.tubeCoord.symm_apply_apply]
  show mfderiv (𝓡 3) 𝓘(ℝ, E₃) f (T i a) (τ (T i a) v) = v
  refine (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, E₃) f (T i a)) hu'.symm).trans ?_
  refine (congrArg (fun Λ : ℝ × ℂ →L[ℝ] E₃ => Λ (A (Gauge.tubeCoord v))) hc).symm.trans ?_
  show Gauge.tubeCoord.symm (A.inverse (A (Gauge.tubeCoord v))) = v
  have hinv : A.IsInvertible :=
    ⟨(LinearEquiv.ofBijective (A : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)
      (bijective_frameCoefficient (σ := τ) hb)).toContinuousLinearEquiv, rfl⟩
  obtain ⟨Ae, hAe⟩ := hinv
  rw [← hAe, ContinuousLinearMap.inverse_equiv]
  simp

end Knot.Tube

end
