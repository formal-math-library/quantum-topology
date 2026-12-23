/-
The action of the boundary torus followed by the inclusion of a knot complement in the sphere.
-/
import Canon.Lemmas.Skein.KnotPairing.TubeFill
import Canon.Lemmas.Skein.CollarAction
import Canon.Lemmas.Skein.LensSpace.Gluing
import Canon.Lemmas.Skein.LensSpace.Shell

/-!
# The action of the boundary torus seen in the sphere

Let `v` be in the skein module of the complement of a knot with an end collar given by a tube.
The linear map `x ↦ ε (x · v)`, `ε` the inclusion in the sphere, factors through the skein module
of the solid torus which fills the thin end of the tube.

## Main results

* `Skein.inclusion_collarAction_mk`: the value on the classes of framed links.
* `Skein.exists_factor_inclusion_collarAction`: the factorisation.
* `Skein.inclusion_collarAction_mk_empty`: for the empty link it is the image under the thin
  solid torus.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  (h : IsCollarOfEnd Surface.torusOrientation
    ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T))
  (R : Type*) [CommRing R] (A : Rˣ)

include h

/-- A framed link of the complement pushed below the height `1` of the collar, in the sphere,
misses the thin solid torus of radius at most `exp (-1)`. -/
theorem disjoint_range_tubeFill_shrink {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    Disjoint (range (tubeFill T (Real.exp (-ℓ))))
      (range ((Subtype.val : K.complement → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∘
        Collar.shrink (tubeCollar T))) := by
  refine disjoint_left.2 ?_
  rintro x hx ⟨w, rfl⟩
  obtain ⟨⟨s, z⟩, ⟨-, hz⟩, hsz⟩ := range_tubeFill_subset T (Real.exp_pos _) hx
  rw [mem_ball_zero_iff] at hz
  by_cases hz0 : z = 0
  · have hw := (Collar.shrink (tubeCollar T) w).2
    change (Subtype.val (Collar.shrink (tubeCollar T) w)) ∉ K.carrier at hw
    rw [show Subtype.val (Collar.shrink (tubeCollar T) w) = T 0 (s, z) from hsz.symm,
      T.apply_mem_carrier_iff] at hw
    exact hw hz0
  · refine disjoint_left.1 (Collar.disjoint_range_push h.2.1 Collar.squeeze_lt_one)
      (mem_range_self w) ⟨((Circle.exp (Complex.arg z), Circle.exp s), -Real.log ‖z‖), ?_,
        Subtype.ext ((coe_tubeCollar_arg_log T s hz0).trans hsz)⟩
    show (1 : ℝ) ≤ -Real.log ‖z‖
    have h1 := Real.log_lt_log (norm_pos_iff.2 hz0) hz
    rw [Real.log_exp] at h1
    linarith

/-- The action of a framed link of the thickened torus on one of the complement, seen in the
sphere: the second link is pushed below the height `1` and the first one enters through the thin
solid torus. -/
theorem inclusion_collarAction_mk {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (L₂ : FramedLink (𝓡 3) K.complement)
    (x : SkeinAlgebra Surface.torusOrientation R A) :
    inclusionToSphere K R A (collarAction h R A x
        (SkeinModule.mk ((Manifold.sphereOrientation 3).restrictOpens K.complement) R A L₂)) =
      SkeinModule.unionRight (thickenedOrientation annulusOrientation)
        (Manifold.sphereOrientation 3) R A (tubeFill T (Real.exp (-ℓ)))
        (L₂.map ((Subtype.val : K.complement → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∘
          Collar.shrink (tubeCollar T)))
        (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation annulusOrientation) R A Lens.shell
          (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
            (thickenedOrientation Surface.torusOrientation) R A (Lens.gluing 0 1 1 0) x)) := by
  have hdet : (0 : ℤ) * 0 - 1 * ((1 : ℕ) : ℤ) = -1 := by norm_num
  -- the maps in use
  have hsm := Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2
  have hsi := Collar.injective_shrink (e := tubeCollar T) h.2.1
  have hso := Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2
  have hvo := (Manifold.sphereOrientation 3).restrictOpens_preserves K.complement
  have hvs : ContMDiff (𝓡 3) (𝓡 3) ∞
      ((Subtype.val : K.complement → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∘
        Collar.shrink (tubeCollar T)) :=
    (contMDiff_subtype_val (n := ∞)).comp hsm
  have hvi : Injective ((Subtype.val : K.complement → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∘
      Collar.shrink (tubeCollar T)) :=
    Subtype.val_injective.comp hsi
  have hvp : ((Manifold.sphereOrientation 3).restrictOpens K.complement).Preserves
      (Manifold.sphereOrientation 3)
      ((Subtype.val : K.complement → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∘
        Collar.shrink (tubeCollar T)) :=
    fun w => (hvo _).comp (hso w)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp))
  have hjs := contMDiff_tubeFill T (Real.exp (-ℓ))
  have hji := injective_tubeFill T (Real.exp_pos (-ℓ))
  have hjp := preserves_tubeFill T h ℓ
  have hdisj : Disjoint (range (tubeFill T (Real.exp (-ℓ))))
      ((L₂.map ((Subtype.val : K.complement → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∘
          Collar.shrink (tubeCollar T)) :
          FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
        Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [FramedLink.coe_map hvs hvi hvp]
    exact (disjoint_range_tubeFill_shrink h hℓ).mono_right (image_subset_range _ _)
  induction x using SkeinModule.induction_on with
  | hadd y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]
  | hsmul r y hy => simp only [map_smul, LinearMap.smul_apply, hy]
  | hmk L₁ =>
    obtain ⟨C, hC⟩ : ∃ C : FramedLink (𝓡 3) K.complement,
        (C : Set K.complement) = Collar.shrink (tubeCollar T) '' (L₂ : Set K.complement) :=
      ⟨L₂.map (Collar.shrink (tubeCollar T)), FramedLink.coe_map hsm hsi hso L₂⟩
    have h1 : ∀ t, 1 < fillHeight ℓ t := fun t => hℓ.trans_lt (lt_fillHeight ℓ t)
    have hexists : ∀ {η : ℝ → ℝ}, ContDiff ℝ ∞ η → (∀ t, 0 < deriv η t) → (∀ t, 1 < η t) →
        ∃ L : FramedLink (𝓡 3) K.complement, (L : Set K.complement) =
          (fun p : (Circle × Circle) × ℝ => tubeCollar T (p.1, η p.2)) ''
              (L₁ : Set ((Circle × Circle) × ℝ)) ∪
            Collar.shrink (tubeCollar T) '' (L₂ : Set K.complement) := fun hc hd hlt =>
      FramedLink.exists_coe_eq_image_union_image (Collar.contMDiff_level h.1.contMDiff hc)
        (Collar.injective_level h.2.1 hd) (Collar.preserves_level h.1.contMDiff h.2.2.1 hc hd)
        hsm hsi hso
        (((Collar.disjoint_range_push h.2.1 Collar.squeeze_lt_one).mono_right
          (Collar.range_level_subset (S := {s | 1 ≤ s}) fun t => (hlt t).le)).symm) L₁ L₂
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
      exact image_mono fun p hp => le_of_lt (show (1 : ℝ) < p.2 from hp)
    have hg := Lens.contMDiff_gluing 0 1 1 0
    have hgi := Lens.injective_gluing hdet
    have hgo := Lens.preserves_gluing hdet
    rw [SkeinModule.map_mk hg hgi hgo,
      SkeinModule.map_mk Lens.contMDiff_shell Lens.injective_shell Lens.preserves_shell]
    unfold inclusionToSphere
    rw [SkeinModule.map_mk (contMDiff_subtype_val (n := ∞)) Subtype.val_injective hvo]
    refine (SkeinModule.unionRight_mk_of_coe_eq hjs hji hjp hdisj ?_).symm
    rw [FramedLink.coe_map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective hvo, hK₁, hC,
      image_union]
    refine congrArg₂ (fun a b : Set _ => a ∪ b) ?_
      ((image_comp _ _ _).symm.trans (FramedLink.coe_map hvs hvi hvp L₂).symm)
    refine Eq.trans ?_ (congrArg (image (tubeFill T (Real.exp (-ℓ))))
      ((FramedLink.coe_map Lens.contMDiff_shell Lens.injective_shell Lens.preserves_shell
        (L₁.map (Lens.gluing 0 1 1 0))).trans
        (congrArg (image Lens.shell) (FramedLink.coe_map hg hgi hgo L₁)))).symm
    rw [← image_comp, ← image_comp, ← image_comp]
    exact image_congr fun p _ => (tubeFill_shell_gluing T ℓ p).symm

/-- For each `v` the map `x ↦ ε (x · v)` factors through the skein module of the solid torus. -/
theorem exists_factor_inclusion_collarAction (v : KnotSkeinModule K R A) :
    ∃ G : SkeinAlgebra annulusOrientation R A →ₗ[R] SphereSkeinModule R A, ∀ x,
      inclusionToSphere K R A (collarAction h R A x v) =
        G (solidTorusPush R A (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation Surface.torusOrientation) R A (Lens.gluing 0 1 1 0) x)) := by
  induction v using SkeinModule.induction_on with
  | hmk L₂ => exact ⟨_, fun x => inclusion_collarAction_mk h R A le_rfl L₂ x⟩
  | hadd v w hv hw =>
    obtain ⟨G, hG⟩ := hv
    obtain ⟨G', hG'⟩ := hw
    exact ⟨G + G', fun x => by simp only [map_add, LinearMap.add_apply, hG x, hG' x]⟩
  | hsmul r v hv =>
    obtain ⟨G, hG⟩ := hv
    exact ⟨r • G, fun x => by simp only [map_smul, LinearMap.smul_apply, hG x]⟩

/-- For the empty link the action seen in the sphere is induced by the thin solid torus. -/
theorem inclusion_collarAction_mk_empty {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (x : SkeinAlgebra Surface.torusOrientation R A) :
    inclusionToSphere K R A (collarAction h R A x (KnotSkeinModule.empty K R A)) =
      SkeinModule.map (thickenedOrientation annulusOrientation) (Manifold.sphereOrientation 3) R A
        (tubeFill T (Real.exp (-ℓ)))
        (solidTorusPush R A (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation Surface.torusOrientation) R A (Lens.gluing 0 1 1 0) x)) := by
  have hjs := contMDiff_tubeFill T (Real.exp (-ℓ))
  have hji := injective_tubeFill T (Real.exp_pos (-ℓ))
  have hjp := preserves_tubeFill T h ℓ
  refine (inclusion_collarAction_mk h R A hℓ ∅ x).trans
    (LinearMap.congr_fun (SkeinModule.hom_ext _ R A fun L => ?_) _)
  rw [FramedLink.map_empty, SkeinModule.map_mk hjs hji hjp]
  refine SkeinModule.unionRight_mk_of_coe_eq hjs hji hjp ?_ ?_
  · rw [FramedLink.coe_empty]
    exact disjoint_empty _
  · rw [FramedLink.coe_empty, union_empty, FramedLink.coe_map hjs hji hjp]

end Skein
