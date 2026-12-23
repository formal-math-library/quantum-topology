/-
The action of the boundary torus of a knot complement seen in a surgery of the knot.
-/
import Canon.Lemmas.Skein.KnotPairing.TubeFill
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Skein.CollarAction
import Canon.Lemmas.Skein.LensSpace.Gluing
import Canon.Skein.SolidTorus

/-!
# The action of the boundary torus seen in a surgery

Let `e` embed the complement of a knot of the 3-sphere in a 3-manifold `M` as the complement of
the core of a solid torus, glued by the matrix of a surgery of coefficient `p / q`.  For a skein
`v` of the complement the map `x ↦ e (x · v)` factors through the skein module of the new solid
torus, the curve `(m, n)` of the collar of the conjugate tube going to the curve
`(q m + p n, s m + r n)`.

## Main results

* `Skein.IsGluedTube`: the gluing formula.
* `Skein.IsGluedTube.tubeFill_shell_gluing`: the new solid torus is the old collar.
* `Skein.IsGluedTube.exists_factor_collarAction`: the factorisation.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Knot.Link (𝓡 3) M 1} {N : Knot.Tube L} {e : K.complement → M} {p : ℕ} {q r s : ℤ}

/-- The map `e` of the complement of `K` carries the tube `T` to the tube `N`, the angles changed
by the matrix `(p r; q s)` of determinant one. -/
structure IsGluedTube (T : Knot.Tube K) (N : Knot.Tube L) (e : K.complement → M) (p : ℕ)
    (q r s : ℤ) : Prop where
  det : s * p - q * r = 1
  glue : ∀ (y : K.complement) (t u θ : ℝ),
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 ((q : ℝ) * θ + (s : ℝ) * t,
      Complex.exp ((u : ℂ) + (((p : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
    e y = N 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))

namespace IsGluedTube

/-- The matrix of the curves of the collar has determinant minus one. -/
theorem det_gluing (hg : IsGluedTube T N e p q r s) : q * r - s * (p : ℤ) = -1 := by
  linarith [hg.det]

/-- The thin end of the new solid torus, read on its shell through the gluing map, is the image
of the collar of the conjugate tube, followed by the change of heights. -/
theorem tubeFill_shell_gluing (hg : IsGluedTube T N e p q r s) (ℓ : ℝ)
    (x : (Circle × Circle) × ℝ) :
    tubeFill N.conj (Real.exp (-ℓ)) (Lens.shell (Lens.gluing q s p r x)) =
      e (tubeCollar T.conj (x.1, fillHeight ℓ x.2)) := by
  obtain ⟨⟨a, b⟩, t⟩ := x
  obtain ⟨α, rfl⟩ := Circle.exp_surjective a
  obtain ⟨β, rfl⟩ := Circle.exp_surjective b
  have hz : ∀ (n : ℤ) (z : ℝ), Circle.exp z ^ n = Circle.exp (n * z) := fun n z => by
    rw [← zsmul_eq_mul, Circle.exp_zsmul]
  have hl : (Circle.exp α) ^ (-q) * (Circle.exp β) ^ (-(p : ℤ)) =
      Circle.exp (-((q : ℝ) * α + p * β)) := by
    rw [hz, hz, ← Circle.exp_add]
    congr 1
    push_cast
    ring
  have hm : (Circle.exp α) ^ (-s) * (Circle.exp β) ^ (-r) =
      Circle.exp (-((s : ℝ) * α + r * β)) := by
    rw [hz, hz, ← Circle.exp_add]
    congr 1
    push_cast
    ring
  rw [Lens.gluing_apply, hl, hm, Lens.shell_exp, tubeFill_exp, neg_neg]
  set τ : ℝ := fillHeight ℓ t with hτ
  have hy : ((tubeCollar T.conj ((Circle.exp α, Circle.exp β), τ) : K.complement) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 ((q : ℝ) * (-((s : ℝ) * α + r * β)) + (s : ℝ) * ((q : ℝ) * α + p * β),
        Complex.exp (((-τ : ℝ) : ℂ) + (((p : ℝ) * (-((s : ℝ) * α + r * β)) +
          (r : ℝ) * ((q : ℝ) * α + p * β) : ℝ) : ℂ) * Complex.I)) := by
    have hd : (s : ℝ) * p - q * r = 1 := by exact_mod_cast hg.det
    rw [coe_tubeCollar_exp, Knot.Tube.conj_apply]
    have e1 : (q : ℝ) * (-((s : ℝ) * α + r * β)) + (s : ℝ) * ((q : ℝ) * α + p * β) = β := by
      linear_combination β * hd
    have e2 : (p : ℝ) * (-((s : ℝ) * α + r * β)) + (r : ℝ) * ((q : ℝ) * α + p * β) = -α := by
      linear_combination (-α) * hd
    rw [e1, e2]
    congr 2
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [hg.glue _ _ _ _ hy, Knot.Tube.conj_apply]
  refine congrArg (fun w => N 0 ((q : ℝ) * α + p * β, w)) ?_
  set φ : ℝ := -((s : ℝ) * α + r * β) with hφ
  have hn : (Real.exp (-t) * Real.cos φ) ^ 2 + (-(Real.exp (-t) * Real.sin φ)) ^ 2 =
      Real.exp (-t) ^ 2 := by
    linear_combination (Real.exp (-t) ^ 2) * Real.sin_sq_add_cos_sq φ
  rw [Complex.exp_add, ← Complex.ofReal_exp, exp_neg_fillHeight]
  simp only [discPoint, hn]
  generalize Real.exp (-ℓ) * (Real.sqrt (1 + Real.exp (-t) ^ 2))⁻¹ = k
  generalize Real.exp (-t) = c
  apply Complex.ext <;>
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring

variable [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  (h : IsCollarOfEnd Surface.torusOrientation
    ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T.conj))
  (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
  (heo : ((Manifold.sphereOrientation 3).restrictOpens K.complement).Preserves oM e)

include h he heo

/-- The thin end of the new solid torus preserves orientation. -/
theorem preserves_tubeFill (hg : IsGluedTube T N e p q r s) (ℓ : ℝ) :
    (thickenedOrientation annulusOrientation).Preserves oM
      (tubeFill N.conj (Real.exp (-ℓ))) := by
  have hc := Real.exp_pos (-ℓ)
  have hdet := hg.det_gluing
  have hlev := Collar.preserves_level h.1.contMDiff h.2.2.1 (contDiff_fillHeight ℓ)
    (deriv_fillHeight_pos ℓ)
  have hlevc := Collar.contMDiff_level h.1.contMDiff (contDiff_fillHeight ℓ)
  set x₀ : (Circle × Circle) × ℝ := ((1, 1), 0)
  set σ : (Circle × Circle) × ℝ → (Circle × ℝ) × ℝ := Lens.shell ∘ Lens.gluing q s p r with hσ
  have hσc : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      σ := Lens.contMDiff_shell.comp (Lens.contMDiff_gluing q s p r)
  have hσp : (thickenedOrientation Surface.torusOrientation).PreservesAt
      (thickenedOrientation annulusOrientation) σ x₀ :=
    (Lens.preserves_shell _).comp (Lens.preserves_gluing hdet x₀)
      (Lens.contMDiff_shell.mdifferentiableAt (by simp))
      ((Lens.contMDiff_gluing q s p r).mdifferentiableAt (by simp))
  have hval : (thickenedOrientation Surface.torusOrientation).PreservesAt oM
      (e ∘ fun x : (Circle × Circle) × ℝ => tubeCollar T.conj (x.1, fillHeight ℓ x.2)) x₀ :=
    (heo _).comp (hlev x₀) (he.mdifferentiableAt (by simp)) (hlevc.mdifferentiableAt (by simp))
  have hcomp : (e ∘ fun x : (Circle × Circle) × ℝ => tubeCollar T.conj (x.1, fillHeight ℓ x.2)) =
      tubeFill N.conj (Real.exp (-ℓ)) ∘ σ :=
    funext fun x => (hg.tubeFill_shell_gluing ℓ x).symm
  rw [hcomp] at hval
  have h0 := hσp.of_comp_right hval ((contMDiff_tubeFill _ _).mdifferentiableAt (by simp))
    (hσc.mdifferentiableAt (by simp))
  intro x
  have hconn : IsPreconnected (univ : Set ((Circle × ℝ) × ℝ)) := by
    have := (isPreconnected_univ (α := EuclideanSpace ℝ (Fin 3))).image (Lens.solidCover 1)
      (Lens.contMDiff_solidCover 1).continuous.continuousOn
    rwa [image_univ_of_surjective] at this
    rintro ⟨⟨l, u⟩, v⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective l
    exact ⟨!₂[θ, u, v], by simp [Lens.solidCover_apply]⟩
  exact h0.of_isPreconnected hconn
    (fun y _ => ((contMDiff_tubeFill _ _).of_le (by simp)).contMDiffAt)
    (fun y _ => bijective_mfderiv_tubeFill N.conj hc y) (mem_univ _) (mem_univ x)

omit [IsManifold (𝓡 3) ∞ M] he heo in
/-- A link of the complement pushed below the height `1` of the collar misses the thin end of
the new solid torus. -/
theorem disjoint_range_tubeFill (hg : IsGluedTube T N e p q r s) (hei : Injective e)
    (hr : ∀ t, N 0 (t, 0) ∉ range e) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    Disjoint (range (tubeFill N.conj (Real.exp (-ℓ))))
      (range (e ∘ Collar.shrink (tubeCollar T.conj))) := by
  refine disjoint_left.2 ?_
  rintro _ hx ⟨w, rfl⟩
  obtain ⟨⟨t, z⟩, ⟨-, hz⟩, htz⟩ := range_tubeFill_subset N.conj (Real.exp_pos _) hx
  rw [mem_ball_zero_iff] at hz
  simp only [Knot.Tube.conj_apply, comp_apply] at htz
  obtain rfl | hz0 := eq_or_ne z 0
  · exact hr t ⟨_, by rw [← htz, map_zero]⟩
  have hz' : (starRingEnd ℂ) z ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).2 hz0
  set ρ : ℝ := Real.log ‖z‖
  set θ : ℝ := Complex.arg ((starRingEnd ℂ) z)
  have hzexp : (starRingEnd ℂ) z = Complex.exp ((ρ : ℂ) + (θ : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hz0),
      ← Complex.norm_conj z, Complex.norm_mul_exp_arg_mul_I]
  set y : K.complement := tubeCollar T.conj
    ((Circle.exp (-((p : ℝ) * θ + r * t)), Circle.exp ((q : ℝ) * θ + s * t)), -ρ) with hy
  have hyT : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 ((q : ℝ) * θ + (s : ℝ) * t,
      Complex.exp ((ρ : ℂ) + (((p : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
    rw [hy, coe_tubeCollar_exp, Knot.Tube.conj_apply, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_exp,
      ← Complex.exp_add]
    push_cast
    ring_nf
  have hwy : Collar.shrink (tubeCollar T.conj) w = y := hei (by
    rw [hg.glue y t ρ θ hyT, ← hzexp, htz])
  refine disjoint_left.1 (Collar.disjoint_range_push h.2.1 Collar.squeeze_lt_one)
    (mem_range_self w) ⟨_, ?_, hwy.symm⟩
  show (1 : ℝ) ≤ -ρ
  have h1 := Real.log_lt_log (norm_pos_iff.2 hz0) hz
  rw [Real.log_exp] at h1
  linarith

variable [T2Space M] (R : Type*) [CommRing R] (A : Rˣ)

/-- The action of a skein of the thickened torus on a link of the complement, seen in `M`. -/
theorem map_collarAction_mk (hg : IsGluedTube T N e p q r s) (hei : Injective e)
    (hr : ∀ t, N 0 (t, 0) ∉ range e) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (L₂ : FramedLink (𝓡 3) K.complement) (x : SkeinAlgebra Surface.torusOrientation R A) :
    SkeinModule.map ((Manifold.sphereOrientation 3).restrictOpens K.complement) oM R A e
        (collarAction h R A x
          (SkeinModule.mk ((Manifold.sphereOrientation 3).restrictOpens K.complement) R A L₂)) =
      SkeinModule.unionRight (thickenedOrientation annulusOrientation) oM R A
        (tubeFill N.conj (Real.exp (-ℓ))) (L₂.map (e ∘ Collar.shrink (tubeCollar T.conj)))
        (solidTorusPush R A
          (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
            (thickenedOrientation Surface.torusOrientation) R A (Lens.gluing q s p r) x)) := by
  set col := tubeCollar T.conj
  set oS := (Manifold.sphereOrientation 3).restrictOpens K.complement
  have hdet := hg.det_gluing
  have hsm := Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2
  have hsi := Collar.injective_shrink (e := col) h.2.1
  have hso := Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2
  have hvs : ContMDiff (𝓡 3) (𝓡 3) ∞ (e ∘ Collar.shrink col) := he.comp hsm
  have hvi : Injective (e ∘ Collar.shrink col) := hei.comp hsi
  have hvp : oS.Preserves oM (e ∘ Collar.shrink col) :=
    fun w => (heo _).comp (hso w) (he.mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp))
  have hjs := contMDiff_tubeFill N.conj (Real.exp (-ℓ))
  have hji := injective_tubeFill N.conj (Real.exp_pos (-ℓ))
  have hjp := hg.preserves_tubeFill h he heo ℓ
  have hdisj : Disjoint (range (tubeFill N.conj (Real.exp (-ℓ))))
      ((L₂.map (e ∘ Collar.shrink col) : FramedLink (𝓡 3) M) : Set M) := by
    rw [FramedLink.coe_map hvs hvi hvp]
    exact (hg.disjoint_range_tubeFill h hei hr hℓ).mono_right (image_subset_range _ _)
  induction x using SkeinModule.induction_on with
  | hadd y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]
  | hsmul c y hy => simp only [map_smul, LinearMap.smul_apply, hy]
  | hmk L₁ =>
    obtain ⟨C, hC⟩ : ∃ C : FramedLink (𝓡 3) K.complement,
        (C : Set K.complement) = Collar.shrink col '' (L₂ : Set K.complement) :=
      ⟨L₂.map (Collar.shrink col), FramedLink.coe_map hsm hsi hso L₂⟩
    have h1 : ∀ t, 1 < fillHeight ℓ t := fun t => hℓ.trans_lt (lt_fillHeight ℓ t)
    have hexists : ∀ {η : ℝ → ℝ}, ContDiff ℝ ∞ η → (∀ t, 0 < deriv η t) → (∀ t, 1 < η t) →
        ∃ L' : FramedLink (𝓡 3) K.complement, (L' : Set K.complement) =
          (fun x : (Circle × Circle) × ℝ => col (x.1, η x.2)) ''
              (L₁ : Set ((Circle × Circle) × ℝ)) ∪
            Collar.shrink col '' (L₂ : Set K.complement) := fun hc hd hlt =>
      FramedLink.exists_coe_eq_image_union_image (Collar.contMDiff_level h.1.contMDiff hc)
        (Collar.injective_level h.2.1 hd) (Collar.preserves_level h.1.contMDiff h.2.2.1 hc hd)
        hsm hsi hso
        (((Collar.disjoint_range_push h.2.1 Collar.squeeze_lt_one).mono_right
          (Collar.range_level_subset (S := {t | 1 ≤ t}) fun t => (hlt t).le)).symm) L₁ L₂
    obtain ⟨K₀, hK₀⟩ :=
      hexists Collar.contDiff_lift Collar.deriv_lift_pos Collar.one_lt_lift
    obtain ⟨K₁, hK₁⟩ := hexists (contDiff_fillHeight ℓ) (deriv_fillHeight_pos ℓ) h1
    rw [h.collarAction_mk_mk R A hK₀]
    rw [← hC] at hK₀ hK₁
    rw [Collar.mk_eq_of_level_family R A h.1.contMDiff h.2.1 h.2.2.1 Collar.contDiff_lift
      (contDiff_fillHeight ℓ) Collar.deriv_lift_pos (deriv_fillHeight_pos ℓ)
      (S := Ioi 1) (fun u t => (convex_Ioi (1 : ℝ)) (Collar.one_lt_lift t) (h1 t)
        (sub_nonneg.2 (Real.smoothTransition.le_one u)) (Real.smoothTransition.nonneg u)
        (sub_add_cancel 1 _)) (C := C) ?_ L₁ hK₀ hK₁]
    swap
    · rw [hC]
      refine (((Collar.disjoint_range_push h.2.1 Collar.squeeze_lt_one).mono_right ?_).symm
        ).mono_right (image_subset_range _ _)
      exact image_mono fun x hx => le_of_lt (show (1 : ℝ) < x.2 from hx)
    have hgl := Lens.contMDiff_gluing q s p r
    have hgi := Lens.injective_gluing hdet
    have hgo := Lens.preserves_gluing hdet
    rw [solidTorusPush, SkeinModule.map_mk hgl hgi hgo,
      SkeinModule.map_mk Lens.contMDiff_shell Lens.injective_shell Lens.preserves_shell,
      SkeinModule.map_mk he hei heo]
    refine (SkeinModule.unionRight_mk_of_coe_eq hjs hji hjp hdisj ?_).symm
    rw [FramedLink.coe_map he hei heo, hK₁, hC, image_union]
    refine congrArg₂ (fun a b : Set _ => a ∪ b) ?_
      ((image_comp _ _ _).symm.trans (FramedLink.coe_map hvs hvi hvp L₂).symm)
    refine Eq.trans ?_ (congrArg (image (tubeFill N.conj (Real.exp (-ℓ))))
      ((FramedLink.coe_map Lens.contMDiff_shell Lens.injective_shell Lens.preserves_shell
        (L₁.map (Lens.gluing q s p r))).trans
        (congrArg (image Lens.shell) (FramedLink.coe_map hgl hgi hgo L₁)))).symm
    rw [← image_comp, ← image_comp, ← image_comp]
    exact image_congr fun x _ => (hg.tubeFill_shell_gluing ℓ x).symm

/-- **The factorisation.**  For each `v` the map `x ↦ e (x · v)` factors through the skein
module of the new solid torus. -/
theorem exists_factor_collarAction (hg : IsGluedTube T N e p q r s) (hei : Injective e)
    (hr : ∀ t, N 0 (t, 0) ∉ range e)
    (v : SkeinModule ((Manifold.sphereOrientation 3).restrictOpens K.complement) R A) :
    ∃ G : SkeinAlgebra annulusOrientation R A →ₗ[R] SkeinModule oM R A, ∀ x,
      SkeinModule.map ((Manifold.sphereOrientation 3).restrictOpens K.complement) oM R A e
          (collarAction h R A x v) =
        G (solidTorusPush R A (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation Surface.torusOrientation) R A (Lens.gluing q s p r) x)) := by
  induction v using SkeinModule.induction_on with
  | hmk L₂ => exact ⟨_, fun x => hg.map_collarAction_mk h he heo R A hei hr le_rfl L₂ x⟩
  | hadd v w hv hw =>
    obtain ⟨G, hG⟩ := hv
    obtain ⟨G', hG'⟩ := hw
    exact ⟨G + G', fun x => by simp only [map_add, LinearMap.add_apply, hG x, hG' x]⟩
  | hsmul c v hv =>
    obtain ⟨G, hG⟩ := hv
    exact ⟨c • G, fun x => by simp only [map_smul, LinearMap.smul_apply, hG x]⟩

end IsGluedTube

end Skein

end
