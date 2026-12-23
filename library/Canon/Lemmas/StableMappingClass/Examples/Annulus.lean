/-
The annulus in itself and in the torus.
-/
import Canon.Surface.Torus
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Surface.PlanarType
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The annulus in itself and in the torus

The annulus `Circle × [0, 1]` is squeezed into its lower half, which leaves out an annulus and
moves exactly one of its two boundary circles off the boundary; and it is wrapped over half of the
torus, which also leaves out an annulus but takes both circles off the boundary.

## Main results

* `StableMappingClass.Annulus.boundary_sdiff_preimage_collar`: the collar glues one circle.
* `StableMappingClass.Annulus.boundary_sdiff_preimage_band`: the band glues both circles.
* `StableMappingClass.Annulus.isOfType_collar`, `StableMappingClass.Annulus.isOfType_band`: both
  leave out an annulus.
-/

namespace StableMappingClass.Annulus

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

/-- The model of the annulus. -/
abbrev model := (𝓡 1).prod (𝓡∂ 1)

/-- The annulus `Circle × [0, 1]`. -/
abbrev Ann := Circle × Icc (0 : ℝ) 1

/-- The interval squeezed onto its lower half. -/
def half (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩

/-- The interval squeezed onto its upper half. -/
def upperHalf (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩

/-- The annulus squeezed onto its lower half. -/
def collar : Ann → Ann := Prod.map id half

/-- The annulus wrapped over half of the torus. -/
def band : Ann → Circle × Circle := Prod.map id fun t => Circle.exp (Real.pi * t)

/-- An inclusion of the interval in the line has bijective derivative. -/
theorem bijective_mfderiv_val (t : Icc (0 : ℝ) 1) :
    Bijective (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t) := by
  set L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
    (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t).toLinearMap
  have h1 : ∃ v, L v = 1 :=
    ⟨(1 : TangentSpace (𝓡∂ 1) t), mfderiv_subtypeVal_Icc_one t⟩
  obtain ⟨v, hv⟩ := h1
  have hs : Surjective L := fun w => ⟨w • v, by rw [map_smul, hv, smul_eq_mul, mul_one]⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) (by simp)).2 hs, hs⟩

/-- The squeeze of the interval is smooth. -/
theorem contMDiff_half : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ half :=
  contMDiff_iff_comp_subtypeVal_Icc.2 ⟨by unfold half; fun_prop,
    (contDiff_id.div_const (2 : ℝ)).contMDiff.comp contMDiff_subtypeVal_Icc⟩

/-- The squeeze of the interval has bijective derivative. -/
theorem bijective_mfderiv_half (t : Icc (0 : ℝ) 1) :
    Bijective (mfderiv (𝓡∂ 1) (𝓡∂ 1) half t) := by
  have hd : ∀ s, MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) s := fun s =>
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  have hg : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => s / 2) (t : ℝ)
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ) := by
    have h2 : HasFDerivAt (𝕜 := ℝ) (fun s : ℝ => s / 2)
        ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ) (t : ℝ) := by
      simpa [div_eq_inv_mul] using (hasFDerivAt_id (𝕜 := ℝ) (t : ℝ)).const_mul (2 : ℝ)⁻¹
    exact h2.hasMFDerivAt
  have h := (hg.comp t (hd t).hasMFDerivAt).mfderiv.symm.trans
    (mfderiv_comp (g := (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) (f := half) t (hd _)
      (contMDiff_half.mdifferentiableAt (by simp)))
  have hb : Bijective (fun v : EuclideanSpace ℝ (Fin 1) =>
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (half t)
        (mfderiv (𝓡∂ 1) (𝓡∂ 1) half t v)) := by
    have e := congrArg DFunLike.coe h
    refine (congrArg Bijective e).mp ?_
    exact (mulLeft_bijective₀ (2 : ℝ)⁻¹ (by norm_num)).comp (bijective_mfderiv_val t)
  exact (Bijective.of_comp_iff' (bijective_mfderiv_val (half t)) _).1 hb

/-- The collar is smooth. -/
theorem contMDiff_collar : ContMDiff model model ∞ collar :=
  contMDiff_id.prodMap contMDiff_half

/-- The collar has bijective differential. -/
theorem bijective_mfderiv_collar (p : Ann) : Bijective (mfderiv model model collar p) := by
  rw [show collar = Prod.map id half from rfl,
    mfderiv_prodMap mdifferentiableAt_id (contMDiff_half.mdifferentiableAt (by simp)), mfderiv_id]
  exact Bijective.prodMap bijective_id (bijective_mfderiv_half _)

/-- The band is smooth. -/
theorem contMDiff_band : ContMDiff model ((𝓡 1).prod (𝓡 1)) ∞ band :=
  contMDiff_id.prodMap (contMDiff_circleExp.comp
    ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_subtypeVal_Icc))

/-- The band has bijective differential. -/
theorem bijective_mfderiv_band (p : Ann) :
    Bijective (mfderiv model ((𝓡 1).prod (𝓡 1)) band p) := by
  have hl := Manifold.isLocalDiffeomorph_circleExp_mul (n := (∞ : ℕ∞ω)) Real.pi_ne_zero
  have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2 :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  have hg := hl.contMDiff.mdifferentiable (by simp) (p.2 : ℝ)
  have hb : Bijective
      (mfderiv (𝓡∂ 1) (𝓡 1) (fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t)) p.2) := by
    rw [show (fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t)) =
      (fun t : ℝ => Circle.exp (Real.pi * t)) ∘ Subtype.val from rfl, mfderiv_comp p.2 hg hv]
    exact ((hl (p.2 : ℝ)).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (bijective_mfderiv_val _)
  rw [show band = Prod.map id (fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t)) from rfl,
    mfderiv_prodMap (g := fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t)) mdifferentiableAt_id
      (hg.comp p.2 hv), mfderiv_id]
  exact Bijective.prodMap bijective_id hb

/-- The orientation of the annulus that makes the band orientation preserving. -/
def orientation : Manifold.Orientation model Ann :=
  Surface.torusOrientation.comap band (contMDiff_band.of_le (by simp)) bijective_mfderiv_band

/-- The collar is a closed embedding. -/
theorem isClosedEmbedding_collar : IsClosedEmbedding collar :=
  contMDiff_collar.continuous.isClosedEmbedding <| injective_id.prodMap fun s t h =>
    Subtype.ext (by linarith [show (s : ℝ) / 2 = (t : ℝ) / 2 from congrArg Subtype.val h])

/-- Exponentials of `π s` and `π t` agree only for `s = t`, if `|s - t| < 2`. -/
theorem eq_of_exp_pi_mul_eq {s t : ℝ} (h : Circle.exp (Real.pi * s) = Circle.exp (Real.pi * t))
    (h₁ : t - 2 < s) (h₂ : s < t + 2) : s = t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hm' : s = t + 2 * m := mul_left_cancel₀ Real.pi_ne_zero (by rw [hm]; ring)
  have h₃ : ((m : ℝ)) < 1 := by linarith
  have h₄ : (-1 : ℝ) < m := by linarith
  have : m = 0 := by
    have : m < 1 := by exact_mod_cast h₃
    have : -1 < m := by exact_mod_cast h₄
    omega
  simpa [this] using hm'

/-- The band is a closed embedding. -/
theorem isClosedEmbedding_band : IsClosedEmbedding band :=
  contMDiff_band.continuous.isClosedEmbedding <| injective_id.prodMap fun s t h =>
    Subtype.ext (eq_of_exp_pi_mul_eq h (by linarith [s.2.1, t.2.2]) (by linarith [t.2.1, s.2.2]))

/-- The boundary of the annulus is formed by its two ends. -/
theorem mem_boundary {p : Ann} :
    p ∈ model.boundary Ann ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
  rw [boundary_product]
  exact ⟨fun h => h.2.imp (congrArg Subtype.val) (congrArg Subtype.val),
    fun h => ⟨trivial, h.imp Subtype.ext Subtype.ext⟩⟩

/-- The two ends lie in different components of the boundary. -/
theorem not_isPreconnected_of_mem {s : Set Ann} (hs : s ⊆ model.boundary Ann) {p q : Ann}
    (hp : p ∈ s) (hq : q ∈ s) (hp0 : (p.2 : ℝ) = 0) (hq1 : (q.2 : ℝ) = 1) :
    ¬ IsPreconnected s := by
  intro h
  obtain ⟨r, hr, hr'⟩ := (h.image (fun r : Ann => (r.2 : ℝ)) (by fun_prop)).Icc_subset
    (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
    (show (1 / 2 : ℝ) ∈ Icc (p.2 : ℝ) q.2 by rw [hp0, hq1]; norm_num)
  rcases mem_boundary.1 (hs hr) with h0 | h0 <;> simp [h0] at hr'

/-- The boundary of the annulus is not connected. -/
theorem not_isPreconnected_boundary : ¬ IsPreconnected (model.boundary Ann) :=
  not_isPreconnected_of_mem subset_rfl (p := (1, 0)) (q := (1, 1))
    (mem_boundary.2 (Or.inl rfl)) (mem_boundary.2 (Or.inr rfl)) rfl rfl

/-- The end `Circle × {1}` is a component of the boundary. -/
theorem connectedComponentIn_boundary_top :
    connectedComponentIn (model.boundary Ann) (1, 1) = univ ×ˢ {1} := by
  have h1 : ((1 : Circle), (1 : Icc (0 : ℝ) 1)) ∈ model.boundary Ann :=
    mem_boundary.2 (Or.inr rfl)
  refine subset_antisymm ?_ ?_
  · intro p hp
    refine ⟨trivial, Subtype.ext ?_⟩
    refine (mem_boundary.1 (connectedComponentIn_subset _ _ hp)).resolve_left fun h0 => ?_
    exact not_isPreconnected_of_mem (connectedComponentIn_subset _ _) hp
      (mem_connectedComponentIn h1) h0 rfl isPreconnected_connectedComponentIn
  · exact (isPreconnected_univ.prod isPreconnected_singleton).subset_connectedComponentIn
      ⟨trivial, rfl⟩ fun p hp => mem_boundary.2 (Or.inr (congrArg Subtype.val (hp.2 : p.2 = 1)))

/-- The collar takes exactly one circle off the boundary, and keeps the other. -/
theorem boundary_sdiff_preimage_collar :
    model.boundary Ann \ collar ⁻¹' model.boundary Ann =
      connectedComponentIn (model.boundary Ann) (1, 1) := by
  rw [connectedComponentIn_boundary_top]
  ext p
  simp only [mem_sdiff, mem_preimage, mem_boundary, collar, Prod.map_snd, half, mem_prod, mem_univ,
    true_and, mem_singleton_iff, Subtype.ext_iff, Icc.coe_one]
  constructor
  · rintro ⟨h | h, hn⟩
    · exact absurd (Or.inl (by rw [h]; norm_num)) hn
    · exact h
  · intro h
    exact ⟨Or.inr h, by rw [h]; norm_num⟩

/-- The band takes both circles off the boundary. -/
theorem boundary_sdiff_preimage_band :
    model.boundary Ann \ band ⁻¹' ((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle) =
      model.boundary Ann := by
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty (I := (𝓡 1).prod (𝓡 1)), preimage_empty,
    sdiff_empty]

/-- The part of the annulus off its ends is dense. -/
theorem dense_interior : Dense {p : Ann | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
  have h : Dense {t : Icc (0 : ℝ) 1 | 0 < (t : ℝ) ∧ (t : ℝ) < 1} := by
    refine Subtype.dense_iff.2 fun t ht => ?_
    rw [show (Subtype.val '' {t : Icc (0 : ℝ) 1 | 0 < (t : ℝ) ∧ (t : ℝ) < 1}) = Ioo (0 : ℝ) 1 from
      subset_antisymm (image_subset_iff.2 fun s hs => hs) fun s hs =>
        ⟨⟨s, Ioo_subset_Icc_self hs⟩, hs, rfl⟩, closure_Ioo (by norm_num)]
    exact ht
  exact (dense_univ.prod h).mono fun p hp => hp.2

/-- A second piece that covers the rest and meets the first only at its ends is the closure of
what the first piece leaves out. -/
theorem closure_compl_range {X : Type*} [TopologicalSpace X] {e j : Ann → X}
    (hj : IsClosedEmbedding j) (hu : range e ∪ range j = univ)
    (hd : ∀ p : Ann, 0 < (p.2 : ℝ) → (p.2 : ℝ) < 1 → j p ∉ range e) :
    closure (range e)ᶜ = range j :=
  subset_antisymm
    (closure_minimal (compl_subset_iff_union.2 hu) hj.isClosed_range)
    ((hj.continuous.range_subset_closure_image_dense dense_interior).trans
      (closure_mono (image_subset_iff.2 fun p hp => hd p hp.1 hp.2)))

/-- What the collar leaves out closes up to an annulus. -/
theorem isOfType_collar : Surface.IsOfType ↥(closure (range collar)ᶜ) 0 2 0 := by
  have hc : Continuous upperHalf := by unfold upperHalf; fun_prop
  have hj : IsClosedEmbedding (Prod.map id upperHalf : Ann → Ann) :=
    (continuous_id.prodMap hc).isClosedEmbedding <| injective_id.prodMap fun s t h =>
      Subtype.ext (by
        linarith [show ((s : ℝ) + 1) / 2 = ((t : ℝ) + 1) / 2 from congrArg Subtype.val h])
  rw [closure_compl_range hj ?_ ?_]
  · exact Surface.isOfType_cylinder.of_homeomorph hj.isEmbedding.toHomeomorph
  · refine eq_univ_of_forall fun ⟨z, t⟩ => ?_
    rcases le_total (t : ℝ) (1 / 2) with h | h
    · exact Or.inl ⟨(z, ⟨2 * t, by constructor <;> linarith [t.2.1]⟩),
        Prod.ext rfl (Subtype.ext (mul_div_cancel_left₀ _ two_ne_zero))⟩
    · exact Or.inr ⟨(z, ⟨2 * t - 1, by constructor <;> linarith [t.2.2]⟩),
        Prod.ext rfl (Subtype.ext (show (2 * (t : ℝ) - 1 + 1) / 2 = t by ring))⟩
  · rintro p hp - ⟨q, hq⟩
    have : (q.2 : ℝ) / 2 = ((p.2 : ℝ) + 1) / 2 := congrArg (fun r : Ann => (r.2 : ℝ)) hq
    linarith [q.2.2.2]

/-- What the band leaves out closes up to an annulus. -/
theorem isOfType_band : Surface.IsOfType ↥(closure (range band)ᶜ) 0 2 0 := by
  let j : Ann → Circle × Circle := Prod.map id fun t => Circle.exp (Real.pi * ((t : ℝ) + 1))
  have hj : IsClosedEmbedding j :=
    (continuous_id.prodMap (by fun_prop)).isClosedEmbedding <| injective_id.prodMap fun s t h =>
      Subtype.ext (add_right_cancel (eq_of_exp_pi_mul_eq h
        (by linarith [s.2.1, t.2.2]) (by linarith [t.2.1, s.2.2])))
  rw [closure_compl_range hj ?_ ?_]
  · exact Surface.isOfType_cylinder.of_homeomorph hj.isEmbedding.toHomeomorph
  · refine eq_univ_of_forall fun ⟨z, w⟩ => ?_
    have ha := Complex.neg_pi_lt_arg (w : ℂ)
    have hb := Complex.arg_le_pi (w : ℂ)
    have hπ := Real.pi_pos
    rcases le_total 0 (Complex.arg (w : ℂ)) with h | h
    · refine Or.inl ⟨(z, ⟨Complex.arg (w : ℂ) / Real.pi, div_nonneg h hπ.le,
        (div_le_one hπ).2 hb⟩), Prod.ext rfl ?_⟩
      show Circle.exp (Real.pi * (Complex.arg (w : ℂ) / Real.pi)) = w
      rw [mul_div_cancel₀ _ hπ.ne', Circle.exp_arg]
    · refine Or.inr ⟨(z, ⟨Complex.arg (w : ℂ) / Real.pi + 1, ?_, ?_⟩), Prod.ext rfl ?_⟩
      · rw [div_add_one hπ.ne']
        exact div_nonneg (by linarith) hπ.le
      · linarith [div_nonpos_of_nonpos_of_nonneg h hπ.le]
      · show Circle.exp (Real.pi * (Complex.arg (w : ℂ) / Real.pi + 1 + 1)) = w
        rw [show Real.pi * (Complex.arg (w : ℂ) / Real.pi + 1 + 1) =
          Complex.arg (w : ℂ) + 2 * Real.pi by field_simp; ring, Circle.exp_add_two_pi,
          Circle.exp_arg]
  · rintro p hp hp' ⟨q, hq⟩
    have := eq_of_exp_pi_mul_eq (congrArg Prod.snd hq)
      (by linarith [q.2.2.1]) (by linarith [q.2.2.2])
    linarith [q.2.2.2]

end

end StableMappingClass.Annulus
