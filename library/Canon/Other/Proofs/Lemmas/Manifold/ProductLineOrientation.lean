import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.PlaneDegree
import Canon.Other.Proofs.Lemmas.Manifold.LinearSphereClass
import Mathlib.LinearAlgebra.Determinant

/-!
# A surface whose product with the line is orientable

If the product of a surface with the line is orientable then so is the surface. The class of a
plane homeomorphism times the identity of the line is that of the linear automorphism of its class
times the identity, so the charts of the surface that sit in the oriented atlas of the product
with one of two classes differing by a reflection form an oriented atlas.

## Main results

* `Canon.isOrientableManifold_two_of_prod_real`
* `Canon.isOrientationPreservingAt_prod_height_iff`: a height does not change the sense.
-/

noncomputable section

open Filter Topology Metric Set Function
open scoped unitInterval

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Cls₃ := C(sphere (0 : E3) 1, {v : E3 // v ≠ 0})

/-- The coordinates of the plane times the line, the line last. -/
private def planeProdLine : (E2 × ℝ) ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q.1 0, q.1 1, q.2]
      invFun := fun w => (!₂[w 0, w 1], w 2)
      left_inv := fun q => by
        refine Prod.ext (PiLp.ext fun i => ?_) (by simp)
        fin_cases i <;> simp
      right_inv := fun w => by ext i; fin_cases i <;> simp
      map_add' := fun q q' => by ext i; fin_cases i <;> simp
      map_smul' := fun c q => by ext i; fin_cases i <;> simp }

/-- A linear automorphism of the plane times the identity of the line. -/
private def vertical (L : E2 ≃L[ℝ] E2) : E3 ≃L[ℝ] E3 :=
  planeProdLine.symm.trans ((L.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans planeProdLine)

/-- The product with the identity of the line keeps the determinant. -/
private lemma det_vertical (L : E2 ≃L[ℝ] E2) :
    (vertical L : E3 →L[ℝ] E3).det = (L : E2 →L[ℝ] E2).det := by
  have h : ((vertical L : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) =
      (planeProdLine.toLinearEquiv : (E2 × ℝ) →ₗ[ℝ] E3) ∘ₗ
        (LinearMap.prodMap (L : E2 →L[ℝ] E2).toLinearMap LinearMap.id) ∘ₗ
        (planeProdLine.toLinearEquiv.symm : E3 →ₗ[ℝ] (E2 × ℝ)) := LinearMap.ext fun v => rfl
  rw [ContinuousLinearMap.det, h, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id,
    mul_one]

/-- A bounded family times a weight is continuous where the weight vanishes. -/
private lemma continuous_smul_of_bounded {A : Type*} [TopologicalSpace A] {m : A → ℝ}
    (hm : Continuous m) {f : A → E2} {C : ℝ} (hC : ∀ a, ‖f a‖ ≤ C)
    (hf : ∀ a, m a ≠ 0 → ContinuousAt f a) : Continuous fun a => m a • f a := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  by_cases ha : m a = 0
  · have h0 : Tendsto (fun b => |m b| * C) (𝓝 a) (𝓝 0) := by
      simpa [ha, Pi.mul_def] using ((hm.abs.mul (continuous_const (y := C))).tendsto a)
    simpa [ContinuousAt, ha] using squeeze_zero_norm (fun b => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC b) (abs_nonneg _)) h0
  · exact hm.continuousAt.smul (hf a ha)

/-- The class of a plane homeomorphism times the identity of the line. -/
private lemma hasLocalClass_prod_line {g : E2 → E2} {p : E2} {U : Set E2} (hU : U ∈ 𝓝 p)
    (hc : ContinuousOn g U) (hi : InjOn g U) {L : E2 ≃L[ℝ] E2}
    (hL : HasLocalClass g p (linearSphereClass L)) (t : ℝ) :
    HasLocalClass (fun w => planeProdLine (g (planeProdLine.symm w).1, (planeProdLine.symm w).2))
      (planeProdLine (p, t)) (linearSphereClass (vertical L)) := by
  set κ := planeProdLine
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  obtain ⟨D, hD0, hD⟩ : ∃ D > (0 : ℝ), ∀ u : sphere (0 : E3) 1, ‖(κ.symm u.1).1‖ ≤ D := by
    refine ⟨‖(κ.symm : E3 →L[ℝ] E2 × ℝ)‖ + 1, by positivity, fun u => ?_⟩
    have := (κ.symm : E3 →L[ℝ] E2 × ℝ).le_opNorm u.1
    rw [mem_sphere_zero_iff_norm.1 u.2, mul_one] at this
    exact (norm_fst_le _).trans (this.trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨ρ₀, hρ₀, hρG⟩ : ∃ ρ₀ ∈ Ioc 0 R, ∀ ρ ∈ Ioc (0 : ℝ) ρ₀,
      ∃ G : C(sphere (0 : E2) 1, {v : E2 // v ≠ 0}),
        (∀ u : sphere (0 : E2) 1, (G u : E2) = g (p + ρ • (u : E2)) - g p) ∧
        G.Homotopic (linearSphereClass L) := by
    obtain ⟨ε, hε, hεG⟩ := (mem_nhdsGT_iff_exists_Ioc_subset.1 hL)
    exact ⟨min ε R, ⟨lt_min hε hR, min_le_right _ _⟩, fun ρ hρ =>
      hεG ⟨hρ.1, hρ.2.trans (min_le_left _ _)⟩⟩
  refine Filter.mem_of_superset (Ioc_mem_nhdsGT (div_pos hρ₀.1 hD0)) fun r hr => ?_
  -- the plane ball of radius `ρ` holds the projection of the sphere of radius `r`
  obtain ⟨ρ, rfl⟩ : ∃ ρ, r = ρ / D := ⟨r * D, by field_simp⟩
  have hρ : ρ ∈ Ioc 0 ρ₀ := ⟨by
    have := mul_pos hr.1 hD0
    rwa [div_mul_cancel₀ _ hD0.ne'] at this, (div_le_div_iff_of_pos_right hD0).1 hr.2⟩
  obtain ⟨G, hG, ⟨H⟩⟩ := hρG ρ hρ
  let v : sphere (0 : E3) 1 → E2 := fun u => D⁻¹ • (κ.symm u.1).1
  let s : sphere (0 : E3) 1 → ℝ := fun u => (κ.symm u.1).2
  have hvc : Continuous v :=
    (continuous_fst.comp (κ.symm.continuous.comp continuous_subtype_val)).const_smul D⁻¹
  have hsc : Continuous s :=
    continuous_snd.comp (κ.symm.continuous.comp continuous_subtype_val)
  have hv1 : ∀ u, ‖v u‖ ≤ 1 := fun u => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hD0.le, inv_mul_le_one₀ hD0]
    exact hD u
  have hvs : ∀ u, s u = 0 → v u ≠ 0 := fun u hs hv => by
    refine ne_of_mem_sphere u.2 one_ne_zero ?_
    have h1 : (κ.symm u.1).1 = 0 := by
      simpa [v, smul_eq_zero, hD0.ne'] using hv
    exact κ.symm.injective ((Prod.ext h1 hs : κ.symm u.1 = 0).trans κ.symm.map_zero.symm)
  -- shrink the map radially to the cone over its values on the circle
  let m : I × sphere (0 : E3) 1 → ℝ := fun a => max (a.1 : ℝ) ‖v a.2‖
  let shrink : I × sphere (0 : E3) 1 → E2 := fun a =>
    m a • (g (p + (ρ / m a) • v a.2) - g p)
  have hmem : ∀ a, p + (ρ / m a) • v a.2 ∈ closedBall p ρ := fun a => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hρ.1.le (le_max_of_le_left a.1.2.1))]
    rcases (le_max_of_le_left a.1.2.1 : (0 : ℝ) ≤ m a).eq_or_lt with h | h
    · simp [← h, hρ.1.le]
    · rw [div_mul_eq_mul_div, div_le_iff₀ h]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.1.le
  have hball : closedBall p ρ ⊆ U :=
    (closedBall_subset_closedBall (hρ.2.trans hρ₀.2)).trans hRU
  obtain ⟨C, hC⟩ := (isCompact_closedBall p ρ).exists_bound_of_continuousOn
    ((hc.mono hball).sub continuousOn_const (g := fun _ => g p))
  have hmc : Continuous m := (continuous_subtype_val.comp continuous_fst).max
    (hvc.comp continuous_snd).norm
  have hshrink : Continuous shrink :=
    continuous_smul_of_bounded hmc (fun a => hC _ (hmem a)) fun a ha => by
      refine ContinuousAt.sub ?_ continuousAt_const
      have hat : ContinuousAt (fun b => p + (ρ / m b) • v b.2) a :=
        continuousAt_const.add ((continuousAt_const.div hmc.continuousAt ha).smul
          (hvc.comp continuous_snd).continuousAt)
      exact ((hc.mono hball) _ (hmem a)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hat, Eventually.of_forall hmem⟩)
  have hshrink0 : ∀ a, shrink a = 0 → v a.2 = 0 := fun a ha => by
    by_contra hv
    have hm : 0 < m a := lt_max_of_lt_right (norm_pos_iff.2 hv)
    rcases smul_eq_zero.1 ha with h | h
    · exact hm.ne' h
    · have := hi (hball (hmem a)) (hball (mem_closedBall_self hρ.1.le)) (sub_eq_zero.1 h)
      rw [add_eq_left, smul_eq_zero] at this
      exact this.elim (div_pos hρ.1 hm).ne' hv
  -- cone off the homotopy on the circle
  classical
  let cone : I × sphere (0 : E3) 1 → E2 := fun a =>
    ‖v a.2‖ • (if hv : v a.2 = 0 then 0 else (H (a.1, unitSphereRetraction E2 ⟨_, hv⟩)).1)
  obtain ⟨C', hC'⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_subtype_val.comp H.continuous).continuousOn
  have hcone : Continuous cone :=
    continuous_smul_of_bounded (hvc.comp continuous_snd).norm (C := max C' 0) (fun a => by
      split_ifs
      · simp
      · exact (hC' _ (mem_univ _)).trans (le_max_left _ _)) fun a ha => by
      have hopen : IsOpen {b : I × sphere (0 : E3) 1 | v b.2 ≠ 0} :=
        isOpen_ne.preimage (hvc.comp continuous_snd)
      refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
        (hopen.mem_nhds (norm_ne_zero_iff.1 ha))
      refine Continuous.congr (f := fun b : {b : I × sphere (0 : E3) 1 | v b.2 ≠ 0} =>
        (H (b.1.1, unitSphereRetraction E2 ⟨_, b.2⟩)).1) ?_ fun b => ?_
      · exact continuous_subtype_val.comp (H.continuous.comp
          ((continuous_fst.comp continuous_subtype_val).prodMk
            ((unitSphereRetraction E2).continuous.comp
              ((hvc.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))))
      · simp only [Set.domRestrict_apply, dif_neg (show v b.1.2 ≠ 0 from b.2)]
  have hcone0 : ∀ a, cone a = 0 → v a.2 = 0 := fun a ha => by
    by_contra hv
    simp only [cone, smul_eq_zero, norm_eq_zero, hv, false_or] at ha
    exact (H (a.1, unitSphereRetraction E2 ⟨_, hv⟩)).2 ha
  -- four families of classes
  have hclass : ∀ (b : I × sphere (0 : E3) 1 → E2 × ℝ), Continuous b →
      (∀ a, b a = 0 → v a.2 = 0 ∧ s a.2 = 0) →
      ∃ F : C(I × sphere (0 : E3) 1, {w : E3 // w ≠ 0}), ∀ a, (F a).1 = κ (b a) :=
    fun b hb hb0 => ⟨⟨fun a => ⟨κ (b a), fun h => by
      obtain ⟨h1, h2⟩ := hb0 a (κ.injective (h.trans κ.map_zero.symm))
      exact hvs _ h2 h1⟩, (κ.continuous.comp hb).subtype_mk _⟩, fun a => rfl⟩
  have hr0 : ρ / D ≠ 0 := hr.1.ne'
  obtain ⟨F₁, hF₁⟩ := hclass (fun a => (shrink a, ρ / D * s a.2))
    (hshrink.prodMk (continuous_const.mul (hsc.comp continuous_snd))) fun a ha =>
      ⟨hshrink0 a (Prod.ext_iff.1 ha).1,
        (mul_eq_zero.1 (Prod.ext_iff.1 ha).2).resolve_left hr0⟩
  obtain ⟨F₂, hF₂⟩ := hclass (fun a => (cone a, ρ / D * s a.2))
    (hcone.prodMk (continuous_const.mul (hsc.comp continuous_snd))) fun a ha =>
      ⟨hcone0 a (Prod.ext_iff.1 ha).1,
        (mul_eq_zero.1 (Prod.ext_iff.1 ha).2).resolve_left hr0⟩
  have hpos : ∀ (a b : ℝ) (τ : I), 0 < a → 0 < b → (1 - (τ : ℝ)) * a + τ * b ≠ 0 :=
    fun a b τ ha hb => (convex_Ioi (0 : ℝ) ha hb (sub_nonneg.2 τ.2.2) τ.2.1
      (sub_add_cancel 1 _)).ne'
  have hτ : Continuous fun a : I × sphere (0 : E3) 1 => (a.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  obtain ⟨F₃, hF₃⟩ := hclass
    (fun a => (((1 - (a.1 : ℝ)) * 1 + a.1 * D) • L (v a.2),
      ((1 - (a.1 : ℝ)) * (ρ / D) + a.1 * 1) * s a.2))
    (Continuous.prodMk
      ((((continuous_const.sub hτ).mul continuous_const).add (hτ.mul continuous_const)).smul
        (L.continuous.comp (hvc.comp continuous_snd)))
      ((((continuous_const.sub hτ).mul continuous_const).add (hτ.mul continuous_const)).mul
        (hsc.comp continuous_snd))) fun a ha => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ha
      refine ⟨L.injective (((smul_eq_zero.1 h1).resolve_left ?_).trans L.map_zero.symm),
        (mul_eq_zero.1 h2).resolve_left ?_⟩
      · exact hpos 1 D a.1 one_pos hD0
      · exact hpos (ρ / D) 1 a.1 (div_pos hρ.1 hD0) one_pos
  let at_ : C(I × sphere (0 : E3) 1, {w : E3 // w ≠ 0}) → I → Cls₃ := fun F τ =>
    ⟨fun u => F (τ, u), by fun_prop⟩
  have hat : ∀ F, (at_ F 0).Homotopic (at_ F 1) := fun F =>
    ⟨{ toFun := F, continuous_toFun := F.continuous, map_zero_left := fun u => rfl
       map_one_left := fun u => rfl }⟩
  have e12 : at_ F₁ 0 = at_ F₂ 0 := ContinuousMap.ext fun u => Subtype.ext <| by
    show (F₁ (0, u)).1 = (F₂ (0, u)).1
    rw [hF₁, hF₂]
    congr 2
    have hm : m (0, u) = ‖v u‖ := max_eq_right (norm_nonneg _)
    simp only [shrink, cone, hm]
    by_cases hv : v u = 0
    · simp [hv]
    · rw [dif_neg hv, H.apply_zero, hG, coe_unitSphereRetraction]
      show ‖v u‖ • (g (p + (ρ / ‖v u‖) • v u) - g p) =
        ‖v u‖ • (g (p + ρ • ‖v u‖⁻¹ • v u) - g p)
      rw [div_eq_mul_inv, ← smul_smul]
  have e23 : at_ F₂ 1 = at_ F₃ 0 := ContinuousMap.ext fun u => Subtype.ext <| by
    show (F₂ (1, u)).1 = (F₃ (0, u)).1
    rw [hF₂, hF₃]
    simp only [cone, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, one_smul]
    congr 2
    by_cases hv : v u = 0
    · simp [hv]
    · rw [dif_neg hv, H.apply_one]
      show ‖v u‖ • L (unitSphereRetraction E2 ⟨v u, hv⟩).1 = L (v u)
      rw [coe_unitSphereRetraction, ← map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv),
        one_smul]
  have e3 : at_ F₃ 1 = linearSphereClass (vertical L) :=
      ContinuousMap.ext fun u => Subtype.ext <| by
    show (F₃ (1, u)).1 = vertical L u.1
    rw [hF₃]
    simp [v, s, vertical, smul_smul, hD0.ne', κ]
  refine ⟨at_ F₁ 1, fun u => ?_, (hat F₁).symm.trans
    (e12 ▸ (hat F₂).trans (e23 ▸ (e3 ▸ hat F₃)))⟩
  show (F₁ (1, u)).1 = _
  have hm : m (1, u) = 1 := max_eq_left (hv1 u)
  rw [hF₁, ← map_sub]
  congr 1
  simp only [shrink, hm, div_one, one_smul, map_add, map_smul, κ.symm_apply_apply, v, s]
  refine Prod.ext ?_ ?_
  · simp [smul_smul, div_eq_mul_inv]
  · simp

/-! ### Classes of charts of the surface in the atlas of the product -/

variable {M : Type*} [TopologicalSpace M]

/-- The chart of the product with the line that comes from a chart of the surface. -/
private def upChart (c : OpenPartialHomeomorph M E2) : OpenPartialHomeomorph (M × ℝ) E3 :=
  (c.prod (OpenPartialHomeomorph.refl ℝ)).transHomeomorph planeProdLine.toHomeomorph

/-- The value of the chart of the product. -/
private lemma upChart_apply (c : OpenPartialHomeomorph M E2) (x : M) (τ : ℝ) :
    upChart c (x, τ) = planeProdLine (c x, τ) := rfl

/-- The chart of the product is defined over the domain of the chart. -/
private lemma mem_upChart_source {c : OpenPartialHomeomorph M E2} {x : M} (hx : x ∈ c.source)
    (τ : ℝ) : (x, τ) ∈ (upChart c).source := by
  simp [upChart, hx]

/-- The chart of the product has the target of the chart times the line as target. -/
private lemma upChart_target (c : OpenPartialHomeomorph M E2) :
    (upChart c).target = planeProdLine '' (c.target ×ˢ univ) := by
  ext z
  simp only [upChart, OpenPartialHomeomorph.transHomeomorph_target,
    OpenPartialHomeomorph.prod_target, OpenPartialHomeomorph.refl_target, mem_preimage]
  exact ⟨fun h => ⟨_, h, planeProdLine.apply_symm_apply z⟩,
    fun ⟨q, hq, hqz⟩ => by rw [← hqz]; simpa using hq⟩

variable (A : Set (OpenPartialHomeomorph (M × ℝ) E3))

/-- The class at `w` of the chart of the product coming from `c`, read in the atlas `A`. -/
private def HasChartClass (c : OpenPartialHomeomorph M E2) (w : E3) (G : Cls₃) : Prop :=
  ∃ e ∈ A, (upChart c).symm w ∈ e.source ∧ HasLocalClass (e ∘ (upChart c).symm) w G

/-- The atlas is oriented. -/
private def IsOrientedAtlas : Prop :=
  (∀ q ∈ manifoldInterior 3 (M × ℝ), ∃ e ∈ A, q ∈ e.source) ∧
    ∀ e ∈ A, ∀ e' ∈ A, ∀ q ∈ e.source ∩ e'.source,
      IsOrientationPreservingAt (e' ∘ e.symm) (e q)

variable {A} {c c' : OpenPartialHomeomorph M E2} {w : E3} {G G' : Cls₃}

/-- The class of a chart is the same in every chart of the atlas. -/
private lemma HasChartClass.hasLocalClass (hA : IsOrientedAtlas A) (hw : w ∈ (upChart c).target)
    (h : HasChartClass A c w G) {e' : OpenPartialHomeomorph (M × ℝ) E3} (he' : e' ∈ A)
    (hwe' : (upChart c).symm w ∈ e'.source) :
    HasLocalClass (e' ∘ (upChart c).symm) w G := by
  obtain ⟨e, he, hwe, hG⟩ := h
  have hh : e ((upChart c).symm w) ∈ (e.symm.trans e').source :=
    ⟨e.map_source hwe, by simpa [e.left_inv hwe] using hwe'⟩
  have hcl : HasLocalClass (e.symm.trans e') (e ((upChart c).symm w)) (sphereToPunctured 3) :=
    hA.2 e he e' he' _ ⟨hwe, hwe'⟩
  have h1 := HasLocalClass.comp (g := e.symm.trans e') (f := e ∘ (upChart c).symm) hcl hG
  refine ((h1 ?_ (OpenPartialHomeomorph.eventually_continuousAt _ hh) ?_).of_homotopic
    (sphereClassComp_left_homotopic G)).congr ?_
  · exact (e.continuousAt hwe).comp ((upChart c).continuousAt_symm hw)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds ((e.symm.trans e').open_source.mem_nhds hh),
      self_mem_nhdsWithin] with y hy hne h
    exact hne ((e.symm.trans e').injOn hy hh h)
  · filter_upwards [((upChart c).continuousAt_symm hw).preimage_mem_nhds
      (e.open_source.mem_nhds hwe)] with y hy
    simp [e.left_inv hy]

/-- Every chart has a class, with a left inverse. -/
private lemma exists_hasChartClass (hA : IsOrientedAtlas A) (hw : w ∈ (upChart c).target) :
    ∃ G K, HasChartClass A c w G ∧
      (sphereClassComp K G).Homotopic (sphereToPunctured 3) := by
  obtain ⟨e, he, hwe⟩ := hA.1 ((upChart c).symm w) ⟨upChart c, (upChart c).map_target hw⟩
  have hsrc : w ∈ ((upChart c).symm.trans e).source := ⟨hw, hwe⟩
  obtain ⟨G, hG⟩ := exists_hasLocalClass ((upChart c).symm.trans e).continuousOn
    ((upChart c).symm.trans e).injOn (((upChart c).symm.trans e).open_source.mem_nhds hsrc)
  obtain ⟨K, hK⟩ := exists_left_inverse_class _ hsrc hG
  exact ⟨G, K, ⟨e, he, hwe, hG⟩, hK⟩

/-- A chart has one class only. -/
private lemma HasChartClass.homotopic (hA : IsOrientedAtlas A) (hw : w ∈ (upChart c).target)
    (h : HasChartClass A c w G) (h' : HasChartClass A c w G') : G.Homotopic G' := by
  obtain ⟨e', he', hwe', hG'⟩ := h'
  exact HasLocalClass.homotopic (h.hasLocalClass hA hw he' hwe') hG'

/-- Over a connected target the class of a chart is constant. -/
private lemma hasChartClass_iff (hA : IsOrientedAtlas A) (hc : IsPreconnected c.target)
    (hw : w ∈ (upChart c).target) {w' : E3} (hw' : w' ∈ (upChart c).target) (G : Cls₃) :
    HasChartClass A c w G ↔ HasChartClass A c w' G := by
  refine IsPreconnected.induction₂ (upChart_target c ▸ (hc.prod isPreconnected_univ).image _
    planeProdLine.continuous.continuousOn : IsPreconnected (upChart c).target)
    (fun x y => ∀ G, HasChartClass A c x G ↔ HasChartClass A c y G) (fun x hx => ?_)
    (fun _ _ _ _ _ _ h h' G => (h G).trans (h' G)) (fun _ _ _ _ h G => (h G).symm) hw hw' G
  refine mem_nhdsWithin_of_mem_nhds ?_
  obtain ⟨e, he, hxe⟩ := hA.1 ((upChart c).symm x) ⟨upChart c, (upChart c).map_target hx⟩
  set g := (upChart c).symm.trans e
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1 (g.open_source.mem_nhds ⟨hx, hxe⟩)
  filter_upwards [ball_mem_nhds x hR] with y hy G
  have hcls : HasLocalClass g x G ↔ HasLocalClass g y G :=
    hasLocalClass_iff_of_isPreconnected isOpen_ball (convex_ball x R).isPreconnected
      (g.continuousOn.mono hsub) (g.injOn.mono hsub) (mem_ball_self hR) hy
  exact ⟨fun h => ⟨e, he, (hsub hy).2, hcls.1 (h.hasLocalClass hA hx he hxe)⟩,
    fun h => ⟨e, he, hxe, hcls.2 (h.hasLocalClass hA (hsub hy).1 he (hsub hy).2)⟩⟩

/-- A change of chart composes the class with that of its linear part times the identity. -/
private lemma HasChartClass.change {x : M} (hx : x ∈ c.source) (hx' : x ∈ c'.source)
    {L : E2 ≃L[ℝ] E2} (hL : HasLocalClass (c.symm.trans c') (c x) (linearSphereClass L))
    (hG' : HasChartClass A c' (upChart c' (x, 0)) G') :
    HasChartClass A c (upChart c (x, 0))
      (sphereClassComp G' (linearSphereClass (vertical L))) := by
  obtain ⟨e, he, hxe, hG⟩ := hG'
  have hg : c x ∈ (c.symm.trans c').source := ⟨c.map_source hx, by simpa [hx] using hx'⟩
  rw [(upChart c').left_inv (mem_upChart_source hx' 0)] at hxe
  refine ⟨e, he, by rwa [(upChart c).left_inv (mem_upChart_source hx 0)], ?_⟩
  set k : E3 → E3 := fun w => planeProdLine
    ((c.symm.trans c') (planeProdLine.symm w).1, (planeProdLine.symm w).2)
  have hk : k (upChart c (x, 0)) = upChart c' (x, 0) := by
    simp [k, upChart_apply, c.left_inv hx]
  have hw' : upChart c' (x, 0) ∈ ((upChart c').symm.trans e).source :=
    ⟨(upChart c').map_source (mem_upChart_source hx' 0), by
      show (upChart c').symm _ ∈ e.source
      rwa [(upChart c').left_inv (mem_upChart_source hx' 0)]⟩
  have hG2 : HasLocalClass ((upChart c').symm.trans e) (k (upChart c (x, 0))) G' := hk.symm ▸ hG
  have hkc : ContinuousAt k (upChart c (x, 0)) := by
    refine planeProdLine.continuous.continuousAt.comp (ContinuousAt.prodMk ?_ ?_)
    · refine ContinuousAt.comp ?_ (continuous_fst.comp planeProdLine.symm.continuous).continuousAt
      show ContinuousAt (c.symm.trans c') (planeProdLine.symm (upChart c (x, 0))).1
      rw [upChart_apply, planeProdLine.symm_apply_apply]
      exact (c.symm.trans c').continuousAt hg
    · exact (continuous_snd.comp planeProdLine.symm.continuous).continuousAt
  have hcls := hasLocalClass_prod_line ((c.symm.trans c').open_source.mem_nhds hg)
    (c.symm.trans c').continuousOn (c.symm.trans c').injOn hL 0
  rw [upChart_apply] at hk hkc hG2 ⊢
  refine (HasLocalClass.comp hG2 hcls hkc ?_ ?_).congr ?_
  · rw [hk]
    exact OpenPartialHomeomorph.eventually_continuousAt _ hw'
  · rw [hk]
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (((upChart c').symm.trans e).open_source.mem_nhds hw'), self_mem_nhdsWithin] with y hy hne h
    exact hne (((upChart c').symm.trans e).injOn hy hw' h)
  · have hnhd : ∀ᶠ w in 𝓝 (planeProdLine (c x, (0 : ℝ))),
        (planeProdLine.symm w).1 ∈ (c.symm.trans c').source :=
      (continuous_fst.comp planeProdLine.symm.continuous).continuousAt.preimage_mem_nhds
        ((c.symm.trans c').open_source.mem_nhds (by simpa using hg))
    filter_upwards [hnhd] with w hw
    show e ((upChart c').symm (k w)) = e ((upChart c).symm w)
    refine congrArg e ?_
    simp only [k, upChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    show ((c'.prod (OpenPartialHomeomorph.refl ℝ)).symm (planeProdLine.symm (planeProdLine _))) = _
    rw [planeProdLine.symm_apply_apply]
    exact Prod.ext (c'.left_inv hw.2) rfl

/-- The class of a local homeomorphism of the plane is that of a linear automorphism. -/
private lemma exists_hasLocalClass_linearSphereClass {g : OpenPartialHomeomorph E2 E2} {p : E2}
    (hp : p ∈ g.source) : ∃ L : E2 ≃L[ℝ] E2, HasLocalClass g p (linearSphereClass L) := by
  obtain ⟨F, hF⟩ := exists_hasLocalClass g.continuousOn g.injOn (g.open_source.mem_nhds hp)
  obtain ⟨K, hK⟩ := exists_left_inverse_class g hp hF
  rcases homotopic_or_reflection_of_comp hK with h | h
  · refine ⟨ContinuousLinearEquiv.refl ℝ E2, hF.of_homotopic (h.trans ?_)⟩
    exact ((linearSphereClass_homotopic_iff _).2 (by simp [ContinuousLinearMap.det])).symm
  · exact ⟨coordReflection 2, hF.of_homotopic h⟩

/-- The class of the reflection times the identity. -/
private def flipCl : Cls₃ := linearSphereClass (vertical (coordReflection 2))

/-- Determinants of composites multiply. -/
private lemma det_trans (L L' : E3 ≃L[ℝ] E3) :
    ((L.trans L' : E3 ≃L[ℝ] E3) : E3 →L[ℝ] E3).det =
      (L' : E3 →L[ℝ] E3).det * (L : E3 →L[ℝ] E3).det := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det,
    ← LinearMap.det_comp]
  rfl

/-- Reflecting twice gives a class back. -/
private lemma flip_flip (G : Cls₃) :
    (sphereClassComp (sphereClassComp G flipCl) flipCl).Homotopic G := by
  have hd : 0 < (((vertical (coordReflection 2)).trans (vertical (coordReflection 2)) :
      E3 ≃L[ℝ] E3) : E3 →L[ℝ] E3).det := by
    rw [det_trans, det_vertical]
    exact mul_pos_of_neg_of_neg det_coordReflection det_coordReflection
  have h2 : (sphereClassComp flipCl flipCl).Homotopic (sphereToPunctured 3) :=
    (sphereClassComp_linearSphereClass _ _).trans ((linearSphereClass_homotopic_iff _).2 hd)
  have hassoc : ∀ H H' H'' : Cls₃, sphereClassComp (sphereClassComp H H') H'' =
      sphereClassComp H (sphereClassComp H' H'') := fun _ _ _ => rfl
  have h1 := sphereClassComp_homotopic (ContinuousMap.Homotopic.refl G) h2
  rw [sphereClassComp_sphereToPunctured, ← hassoc] at h1
  exact h1

/-- Two classes are the same or differ by the reflection. -/
private def Alike (F G : Cls₃) : Prop :=
  F.Homotopic G ∨ F.Homotopic (sphereClassComp G flipCl)

/-- A class composed with that of a linear map times the identity is alike to it. -/
private lemma alike_comp_vertical (L : E2 ≃L[ℝ] E2) (G : Cls₃) :
    Alike (sphereClassComp G (linearSphereClass (vertical L))) G := by
  have hne : (vertical L : E3 →L[ℝ] E3).det ≠ 0 :=
    (vertical L).toLinearEquiv.isUnit_det'.ne_zero
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact Or.inr (sphereClassComp_homotopic (.refl _)
      (linearSphereClass_homotopic_of_det_mul_pos
        (mul_pos_of_neg_of_neg hneg ((det_vertical _).symm ▸ det_coordReflection))))
  · refine Or.inl ?_
    have := sphereClassComp_homotopic (ContinuousMap.Homotopic.refl G)
      ((linearSphereClass_homotopic_iff _).2 hpos)
    rwa [sphereClassComp_sphereToPunctured] at this

/-- The chosen one of a class and its reflection. -/
private def preferred (G : Cls₃) : Cls₃ := @Classical.epsilon Cls₃ ⟨G⟩ fun F => Alike F G

/-- The chosen class is one of the two. -/
private lemma alike_preferred (G : Cls₃) : Alike (preferred G) G :=
  Classical.epsilon_spec (p := fun F => Alike F G) ⟨G, Or.inl (.refl G)⟩

/-- The choice depends on the pair of classes only. -/
private lemma preferred_eq (h : Alike G' G) : preferred G' = preferred G := by
  refine congrArg (@Classical.epsilon Cls₃ ⟨G⟩) (funext fun F => propext ?_)
  rcases h with h | h
  · exact or_congr ⟨fun e => e.trans h, fun e => e.trans h.symm⟩
      ⟨fun e => e.trans (sphereClassComp_homotopic h (.refl _)),
        fun e => e.trans (sphereClassComp_homotopic h.symm (.refl _))⟩
  · have h' := (sphereClassComp_homotopic h (.refl flipCl)).trans (flip_flip G)
    refine or_comm.trans ?_
    exact or_congr ⟨fun e => e.trans h', fun e => e.trans h'.symm⟩
      ⟨fun e => e.trans h, fun e => e.trans h.symm⟩

variable (A) in
/-- The charts whose class is the preferred one of the two. -/
private def preferredCharts : Set (OpenPartialHomeomorph M E2) :=
  {c | ∃ G, (preferred G).Homotopic G ∧
    ∀ x ∈ c.source, HasChartClass A c (upChart c (x, 0)) G}

/-- Every interior point lies in a preferred chart. -/
private lemma exists_mem_preferredCharts (hA : IsOrientedAtlas A) {x : M}
    (hx : x ∈ manifoldInterior 2 M) : ∃ c ∈ preferredCharts A, x ∈ c.source := by
  obtain ⟨c₀, hx₀⟩ := hx
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1
    (c₀.open_target.mem_nhds (c₀.map_source hx₀))
  let c := (c₀.symm.restrOpen _ (isOpen_ball (x := c₀ x) (ε := R))).symm
  have hcx : x ∈ c.source := by simp [c, hx₀, hR]
  have hct : IsPreconnected c.target := by
    have : c.target = ball (c₀ x) R := by simp [c, inter_eq_self_of_subset_right hsub]
    exact this ▸ (convex_ball _ R).isPreconnected
  obtain ⟨G, -, hG, -⟩ :=
    exists_hasChartClass hA ((upChart c).map_source (mem_upChart_source hcx 0))
  have hGall : ∀ y ∈ c.source, HasChartClass A c (upChart c (y, 0)) G := fun y hy =>
    (hasChartClass_iff hA hct ((upChart c).map_source (mem_upChart_source hcx 0))
      ((upChart c).map_source (mem_upChart_source hy 0)) G).1 hG
  rcases alike_preferred G with h | h
  · exact ⟨c, ⟨G, h, hGall⟩, hcx⟩
  let c' := c.transHomeomorph (coordReflection 2).toHomeomorph
  refine ⟨c', ⟨sphereClassComp G flipCl, ?_, fun y hy => ?_⟩, by simpa [c'] using hcx⟩
  · rw [preferred_eq (G := G) (Or.inr (.refl _))]
    exact h
  have hy' : y ∈ c.source := by simpa [c'] using hy
  have hL : HasLocalClass (c'.symm.trans c) (c' y)
      (linearSphereClass (coordReflection 2).symm) := by
    refine (hasLocalClass_linear (coordReflection 2).symm (c' y)).congr ?_
    filter_upwards [c'.open_target.mem_nhds (c'.map_source hy)] with z hz
    have hz' : (coordReflection 2).symm z ∈ c.target := by simpa [c'] using hz
    simp [c', c.right_inv hz']
  obtain ⟨e, he, hee, hQ⟩ := (hGall y hy').change hy hy' hL
  refine ⟨e, he, hee, hQ.of_homotopic (sphereClassComp_homotopic (.refl _)
    (linearSphereClass_homotopic_of_det_mul_pos ?_))⟩
  rw [det_vertical, det_vertical]
  have h1 : ((coordReflection 2) : E2 →L[ℝ] E2).det *
      ((coordReflection 2).symm : E2 →L[ℝ] E2).det = 1 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
      show (((coordReflection 2) : E2 →L[ℝ] E2).toLinearMap).comp
        ((coordReflection 2).symm : E2 →L[ℝ] E2).toLinearMap = LinearMap.id from
        LinearMap.ext fun z => (coordReflection 2).apply_symm_apply z, LinearMap.det_id]
  rw [mul_comm, h1]
  exact one_pos

/-- The changes of preferred charts preserve orientation. -/
private lemma isOrientationPreservingAt_change (hA : IsOrientedAtlas A) (hc : c ∈ preferredCharts A)
    (hc' : c' ∈ preferredCharts A) {x : M} (hx : x ∈ c.source) (hx' : x ∈ c'.source) :
    IsOrientationPreservingAt (c' ∘ c.symm) (c x) := by
  obtain ⟨G, hG, hcG⟩ := hc
  obtain ⟨G', hG', hcG'⟩ := hc'
  have hg : c x ∈ (c.symm.trans c').source := ⟨c.map_source hx, by simpa [hx] using hx'⟩
  obtain ⟨L, hL⟩ := exists_hasLocalClass_linearSphereClass (g := c.symm.trans c') hg
  have hGc := (hcG x hx).homotopic hA ((upChart c).map_source (mem_upChart_source hx 0))
    ((hcG' x hx').change hx hx' hL)
  have hpeq : preferred G = preferred G' := preferred_eq (by
    rcases alike_comp_vertical L G' with h | h
    exacts [Or.inl (hGc.trans h), Or.inr (hGc.trans h)])
  obtain ⟨G₀, K, hG₀, hK⟩ :=
    exists_hasChartClass hA ((upChart c').map_source (mem_upChart_source hx' 0))
  have h0 := (hcG' x hx').homotopic hA ((upChart c').map_source (mem_upChart_source hx' 0)) hG₀
  have hdet := det_pos_of_sphereClassComp_homotopic
    ((sphereClassComp_homotopic (.refl K) h0).trans hK)
    (L := vertical L) (hGc.symm.trans (hG.symm.trans (hpeq ▸ hG')))
  rw [det_vertical] at hdet
  exact hL.of_homotopic ((linearSphereClass_homotopic_iff L).2 hdet)

/-- A surface whose product with the line is orientable is orientable. -/
theorem isOrientableManifold_two_of_prod_real {M : Type*} [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary 2 M) (h : IsOrientableManifold 3 (M × ℝ)) :
    IsOrientableManifold 2 M :=
  let ⟨_, A, hA⟩ := h
  ⟨hM, preferredCharts A, fun _ hx => exists_mem_preferredCharts hA hx,
    fun _ hc _ hc' _ hx => isOrientationPreservingAt_change hA hc hc' hx.1 hx.2⟩

/-- A local homeomorphism of the plane, with the height kept, has the sense that it has in the
plane. -/
theorem isOrientationPreservingAt_prod_height_iff
    {g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ g.source) :
    IsOrientationPreservingAt (fun w : EuclideanSpace ℝ (Fin 3) =>
      !₂[g !₂[w 0, w 1] 0, g !₂[w 0, w 1] 1, w 2]) !₂[p 0, p 1, 0] ↔
      IsOrientationPreservingAt g p := by
  obtain ⟨L, hL⟩ := exists_hasLocalClass_linearSphereClass hp
  have h := hasLocalClass_prod_line (g.open_source.mem_nhds hp) g.continuousOn g.injOn hL 0
  have e : planeProdLine (p, (0 : ℝ)) = !₂[p 0, p 1, 0] := rfl
  have h3 : HasLocalClass (fun w : E3 => !₂[g !₂[w 0, w 1] 0, g !₂[w 0, w 1] 1, w 2])
      !₂[p 0, p 1, 0] (linearSphereClass (vertical L)) := e ▸ h
  rw [isOrientationPreservingAt_iff, isOrientationPreservingAt_iff]
  have k3 := linearSphereClass_homotopic_iff (vertical L)
  rw [det_vertical, ← linearSphereClass_homotopic_iff] at k3
  exact ⟨fun hw => hL.of_homotopic (k3.1 (h3.homotopic hw)),
    fun hw => h3.of_homotopic (k3.2 (hL.homotopic hw))⟩

end Canon
