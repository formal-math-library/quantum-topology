/-
Gauss's form as a propagator on three-space and on the three-sphere.
-/
import Canon.Manifold.Propagator
import Canon.Lemmas.Manifold.PropagatorModels.ThreeSphere
import Canon.Lemmas.Manifold.SolidAngle
import Canon.Lemmas.Manifold.ModelSpaceChart
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Gauss's propagator

The pull-back of the solid angle by `y - x` is a propagator: on three-space in inverted coordinates,
where the point at infinity is the origin, and on the three-sphere `ℝ³ ∪ {∞}` with two charts.
Both are models for the tests of propagators and of the integrals fed with them.
-/

noncomputable section

namespace Manifold.PropagatorSanity

open Set Module EuclideanGeometry
open scoped Manifold ContDiff RealInnerProductSpace

/-- Three-space, in the coordinates in which the point at infinity is the origin. -/
abbrev E : Type := EuclideanSpace ℝ (Fin 3)

/-- The inversion in the unit sphere. -/
def invert : E → E := inversion 0 1

theorem invert_apply (x : E) : invert x = (‖x‖ ^ 2)⁻¹ • x := by
  simp [invert, inversion, div_eq_mul_inv]

theorem invert_smul {s : ℝ} (hs : 0 < s) (x : E) : invert (s • x) = s⁻¹ • invert x := by
  simp only [invert_apply, norm_smul, Real.norm_of_nonneg hs.le, smul_smul]
  congr 1
  field_simp

theorem invert_ne_zero {x : E} (hx : x ≠ 0) : invert x ≠ 0 := by
  simp [invert_apply, hx]

theorem invert_injective : Function.Injective invert := inversion_injective 0 one_ne_zero

theorem contDiffAt_invert {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ invert x :=
  contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx

theorem fderiv_invert {x : E} (hx : x ≠ 0) (v : E) :
    fderiv ℝ invert x v = (‖x‖ ^ 2)⁻¹ • (v - (2 * ⟪x, v⟫ / ‖x‖ ^ 2) • x) := by
  rw [invert, (hasFDerivAt_inversion hx).fderiv]
  simp [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, neg_sub,
    div_eq_mul_inv, two_mul, two_nsmul, add_mul, add_smul]

/-- Gauss's map `(x, y) ↦ y - x`, in inverted coordinates. -/
def gap (p : E × E) : E := invert p.2 - invert p.1

theorem contDiffAt_gap {p : E × E} (h₁ : p.1 ≠ 0) (h₂ : p.2 ≠ 0) : ContDiffAt ℝ ∞ gap p :=
  ((contDiffAt_invert h₂).comp p contDiffAt_snd).sub ((contDiffAt_invert h₁).comp p contDiffAt_fst)

theorem gap_ne_zero {p : E × E} (h : p.1 ≠ p.2) : gap p ≠ 0 :=
  sub_ne_zero.2 fun h' => h (invert_injective h'.symm)

/-- Gauss's form. -/
def gaussForm (p : E × E) : TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  show (E × E) [⋀^Fin 2]→L[ℝ] ℝ from
    (solidAngleForm (gap p)).compContinuousLinearMap (fderiv ℝ gap p)

/-- The pull-back of the solid angle by a map to three-space. -/
def pullSolid {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (G : P → E) (q : P) :
    P [⋀^Fin 2]→L[ℝ] ℝ :=
  (solidAngleForm (G q)).compContinuousLinearMap (fderiv ℝ G q)

theorem contDiffOn_solidAngleForm : ContDiffOn ℝ ∞ solidAngleForm {(0 : E)}ᶜ := fun y hy =>
  ((((contDiffAt_const.mul ((contDiffAt_id.norm ℝ hy).pow 3)).inv
    (by have : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy; positivity)).smul
      spaceVolume.curryLeft.contDiff.contDiffAt)).contDiffWithinAt

theorem contDiffAt_pullSolid {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → E}
    {q : P} (hG : ContDiffAt ℝ ∞ G q) (h : G q ≠ 0) : ContDiffAt ℝ ∞ (pullSolid G) q :=
  have hθ : ContDiffAt ℝ ∞ (fun x => solidAngleForm (G x)) q :=
    (contDiffOn_solidAngleForm.contDiffAt (isOpen_compl_singleton.mem_nhds h)).comp q hG
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ G) q := hG.fderiv_right (m := ∞) le_rfl
  contDiff_alternating_compContinuousLinearMap.contDiffAt.comp q (hθ.prodMk hd)

/-- Rescaling by a positive function does not change the pull-back of the solid angle. -/
theorem pullSolid_smul {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → E}
    {c : P → ℝ} {q : P} (hG : DifferentiableAt ℝ G q) (hc : DifferentiableAt ℝ c q)
    (h : 0 < c q) : pullSolid (fun x => c x • G x) q = pullSolid G q := by
  ext v
  obtain ⟨a, b, rfl⟩ : ∃ a b, v = ![a, b] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
  simp only [pullSolid, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hd : ∀ w, fderiv ℝ (fun x => c x • G x) q w =
      c q • fderiv ℝ G q w + (fderiv ℝ c q w / c q) • (c q • G q) := fun w => by
    rw [show fderiv ℝ (fun x => c x • G x) q = _ from (hc.hasFDerivAt.smul hG.hasFDerivAt).fderiv]
    simp [smul_smul, h.ne']
  have e : ∀ L : P →L[ℝ] E, ⇑L ∘ ![a, b] = ![L a, L b] := fun L => by
    ext i : 1; fin_cases i <;> rfl
  rw [e, e, hd a, hd b, SolidAngle.apply_add_radial, SolidAngle.apply_smul _ _ _ h]

/-- Three-space, oriented so that the inversion preserves the orientation. -/
def invertedOrientation : Orientation (𝓡 3) E := -Orientation.euclidean 3

open Classical in
/-- The frame of translations, in inverted coordinates. -/
def translations (p : E) : E ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  show E ≃ₗ[ℝ] E from ((ℝ ∙ p)ᗮ.reflection).toLinearEquiv.trans
    (if hp : p = 0 then LinearEquiv.refl ℝ E
      else LinearEquiv.smulOfNeZero ℝ E (‖p‖ ^ 2) (pow_ne_zero 2 (norm_ne_zero_iff.2 hp)))

theorem translations_apply {p : E} (hp : p ≠ 0) (v : E) :
    (translations p v : E) = ‖p‖ ^ 2 • v - (2 * ⟪p, v⟫) • p := by
  have h : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have he : (translations p v : E) = ‖p‖ ^ 2 • (ℝ ∙ p)ᗮ.reflection v := by
    simp only [translations, dif_neg hp]
    rfl
  rw [he, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [smul_sub, neg_sub, smul_smul, two_nsmul, smul_add, RCLike.ofReal_real_eq_id, id]
  rw [← add_smul]
  refine congrArg (fun c : ℝ => ‖p‖ ^ 2 • v - c • p) ?_
  field_simp
  ring

theorem translations_symm_apply {p : E} (hp : p ≠ 0) (u : E) :
    (translations p).symm u = fderiv ℝ invert p u := by
  have h : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have he : (translations p (fderiv ℝ invert p u) : E) = u := by
    rw [translations_apply hp, fderiv_invert hp]
    simp [inner_sub_right, inner_smul_right, smul_sub, smul_smul]
    rw [mul_inv_cancel₀ (pow_ne_zero 2 h), one_smul, sub_sub, ← add_smul]
    refine (congrArg (fun c : ℝ => u - c • p) (?_ : _ = (0 : ℝ))).trans (by simp)
    field_simp
    ring
  exact (LinearEquiv.symm_apply_eq _).2 he.symm

theorem fderiv_invert_invert {p : E} (hp : p ≠ 0) (v : E) :
    fderiv ℝ invert (invert p) v = translations p v := by
  have h : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  rw [translations_apply hp, fderiv_invert (invert_ne_zero hp), invert_apply]
  simp [norm_smul, inner_smul_left, smul_sub, smul_smul]
  match_scalars <;> field_simp

theorem contMDiffAt_translations {p : E} (hp : p ≠ 0) (v : E) :
    ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E)) ∞
      (fun q : E => (Bundle.TotalSpace.mk' E q (translations q v) : TangentBundle (𝓡 3) E)) p := by
  have h : ContDiffAt ℝ ∞ (fun q : E => ‖q‖ ^ 2 • v - (2 * ⟪q, v⟫) • q) p :=
    ((contDiff_norm_sq ℝ).contDiffAt.smul contDiffAt_const).sub
      (((contDiffAt_const.mul (contDiffAt_id.inner ℝ contDiffAt_const))).smul contDiffAt_id)
  refine contMDiffAt_vectorSpace_iff_contDiffAt.2 (h.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_compl_singleton.mem_nhds hp] with q hq using translations_apply hq v

theorem isEndParametrisation_id : IsEndParametrisation invertedOrientation (id : E → E) :=
  ⟨(Diffeomorph.refl (𝓡 3) E ∞).isLocalDiffeomorph.isLocalDiffeomorphOn _,
    Function.injective_id.injOn, fun w _ => by
      refine ⟨LinearEquiv.refl ℝ E, fun v => by rw [mfderiv_id]; rfl, ?_⟩
      refine Eq.trans ?_ (neg_neg ((Orientation.euclidean 3).toFun w)).symm
      simp only [finCongr_refl, _root_.Orientation.reindex_refl]
      rfl⟩

theorem map_translations {p : E} (hp : p ≠ 0) :
    _root_.Orientation.map (Fin (finrank ℝ E)) (translations p)
      ((Orientation.euclidean 3).toFun 0) = invertedOrientation.toFun p := by
  have h3 : finrank ℝ E = 3 := finrank_euclideanSpace_fin
  obtain ⟨g, hg⟩ : ∃ g : E ≃ₗ[ℝ] E, g = translations p := ⟨translations p, rfl⟩
  suffices _root_.Orientation.map (Fin (finrank ℝ E)) g ((Orientation.euclidean 3).toFun 0) =
      -((Orientation.euclidean 3).toFun 0) by subst hg; exact this
  refine (_root_.Orientation.map_eq_neg_iff_det_neg _ g (by simp)).2 ?_
  have hr : (g : E →ₗ[ℝ] E) = (‖p‖ ^ 2) • ((ℝ ∙ p)ᗮ.reflection.toLinearMap) := by
    ext v : 1
    subst hg
    simp only [translations, dif_neg hp]
    rfl
  rw [hr, LinearMap.det_smul, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hp, h3]
  have : 0 < ‖p‖ := norm_pos_iff.2 hp
  nlinarith [pow_pos this 6]

/-- the frame of translations is standard at infinity. -/
theorem translations_isStandardAtInfinity :
    IsStandardAtInfinity invertedOrientation (id : E → E) 1 translations := by
  refine ⟨isEndParametrisation_id, one_pos, le_rfl, ?_, fun p hp => map_translations hp, ?_⟩
  · have hb : ∀ p : E, (fun i => translations p (EuclideanSpace.single i 1)) =
        ⇑((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (translations p)) := fun p => by
      funext i
      rw [Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    refine ⟨fun {p} _ => ?_, fun {p} _ => ?_, fun i p hp => ?_⟩
    · show LinearIndependent ℝ fun i => translations p (EuclideanSpace.single i 1)
      rw [hb]
      exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (translations p)).linearIndependent
    · show ⊤ ≤ Submodule.span ℝ (Set.range fun i => translations p (EuclideanSpace.single i 1))
      rw [hb]
      exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (translations p)).span_eq.ge
    · exact (contMDiffAt_translations hp _).contMDiffWithinAt
  · intro w hw _ v
    rw [mfderiv_id]
    exact (fderiv_invert_invert hw v).symm

theorem formInChartB_gaussForm (p₀ : E × E) :
    formInChartB ((𝓡 3).prod (𝓡 3)) p₀ gaussForm = pullSolid gap := by
  funext z
  have hz : (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm z = z := by
    simp [chartAt_self_eq]
  unfold formInChartB
  rw [hz]
  have hc : tangentCoordChange ((𝓡 3).prod (𝓡 3)) p₀ z z = ContinuousLinearMap.id ℝ (E × E) := by
    rw [tangentCoordChange_def]
    have h : fderivWithin ℝ ((extChartAt ((𝓡 3).prod (𝓡 3)) z) ∘
        (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm) (Set.range ((𝓡 3).prod (𝓡 3)))
        (extChartAt ((𝓡 3).prod (𝓡 3)) p₀ z) = fderiv ℝ (id : E × E → E × E) z := by
      rw [show Set.range ((𝓡 3).prod (𝓡 3)) = univ by simp [modelWithCornersSelf_coe],
        fderivWithin_univ]
      congr 1
    rw [h, fderiv_id]
  rw [hc]
  ext v
  rfl

theorem smooth_gaussForm (p₀ : E × E) :
    ContDiffOn ℝ ∞ (formInChartB ((𝓡 3).prod (𝓡 3)) p₀ gaussForm)
    ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩
      (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹' {p | p.1 ≠ p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}) := by
  rw [formInChartB_gaussForm]
  rintro z ⟨-, hz⟩
  have hz' : z.1 ≠ z.2 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0 := by
    simpa [extChartAt_prod, chartAt_self_eq] using hz
  exact (contDiffAt_pullSolid (contDiffAt_gap hz'.2.1 hz'.2.2)
    (gap_ne_zero hz'.1)).contDiffWithinAt

theorem closed_gaussForm {p : E × E} (h : p.1 ≠ p.2) (h₁ : p.1 ≠ 0) (h₂ : p.2 ≠ 0) :
    extDeriv ((𝓡 3).prod (𝓡 3)) gaussForm p = 0 := by
  unfold extDeriv
  rw [formInChartB_gaussForm]
  have hr : Set.range ((𝓡 3).prod (𝓡 3)) = univ := by simp [modelWithCornersSelf_coe]
  have hp : extChartAt ((𝓡 3).prod (𝓡 3)) p p = p := by simp [chartAt_self_eq]
  rw [hr, hp, extDerivWithin_univ]
  show _root_.extDeriv (fun x => (solidAngleForm (gap x)).compContinuousLinearMap
    (fderiv ℝ gap x)) p = 0
  rw [_root_.extDeriv_pullback
    ((SolidAngle.differentiableAt_solidAngleForm _ (gap_ne_zero h)))
    ((contDiffAt_gap h₁ h₂).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)) (by simp),
    SolidAngle.extDeriv_eq_zero _ (gap_ne_zero h)]
  ext v
  simp

theorem antisymm_gaussForm {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (a b a' b' : E) :
    gaussForm (y, x) ![(b, a), (b', a')] = -gaussForm (x, y) ![(a, b), (a', b')] := by
  have hd : ∀ (u w a b : E), u ≠ 0 → w ≠ 0 →
      fderiv ℝ gap (u, w) (a, b) = fderiv ℝ invert w b - fderiv ℝ invert u a := by
    intro u w a b hu hw
    have h := (((contDiffAt_invert hw).differentiableAt (by simp)).hasFDerivAt.comp (u, w)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (u, w)))).sub
        (((contDiffAt_invert hu).differentiableAt (by simp)).hasFDerivAt.comp
          (u, w) (hasFDerivAt_fst (𝕜 := ℝ) (p := (u, w))))
    rw [show fderiv ℝ gap (u, w) = _ from h.fderiv]
    rfl
  have e : ∀ (L : E × E →L[ℝ] E) (c d : E × E), ⇑L ∘ ![c, d] = ![L c, L d] := fun L c d => by
    ext i : 1; fin_cases i <;> rfl
  show solidAngleForm (gap (y, x)) (⇑(fderiv ℝ gap (y, x)) ∘ ![(b, a), (b', a')]) =
    -solidAngleForm (gap (x, y)) (⇑(fderiv ℝ gap (x, y)) ∘ ![(a, b), (a', b')])
  rw [e, e, hd _ _ _ _ hy hx, hd _ _ _ _ hy hx, hd _ _ _ _ hx hy, hd _ _ _ _ hx hy,
    ← SolidAngle.apply_neg]
  simp [gap]

/-- The derivative of a map to pairs of points of three-space is the usual one. -/
theorem mfderiv_pair {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Q : P → E × E} {q : P}
    (hQ : DifferentiableAt ℝ Q q) :
    mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q = fderiv ℝ Q q := by
  have h₁ : MDifferentiableAt 𝓘(ℝ, P) (𝓡 3) (fun x => (Q x).1) q :=
    (differentiableAt_fst.comp q hQ).mdifferentiableAt
  have h₂ : MDifferentiableAt 𝓘(ℝ, P) (𝓡 3) (fun x => (Q x).2) q :=
    (differentiableAt_snd.comp q hQ).mdifferentiableAt
  rw [show mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q = _ from mfderiv_prodMk h₁ h₂,
    mfderiv_eq_fderiv, mfderiv_eq_fderiv, hQ.hasFDerivAt.fst.fderiv, hQ.hasFDerivAt.snd.fderiv]
  rfl

/-- A boundary value from an explicit smooth map to the directions. -/
theorem hasBoundaryValue_gaussForm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {Q : P → E × E} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G D : P → E} {c : P → ℝ}
    (hQ : ∀ q, ContDiffAt ℝ ∞ Q q) (hD : ∀ q ∈ dom, ContDiffAt ℝ ∞ D q)
    (hD0 : ∀ q ∈ dom, D q ≠ 0)
    (hin : ∀ q ∈ dom, (∀ i, 0 < depth i q) →
      0 < c q ∧ DifferentiableAt ℝ c q ∧ (Q q).1 ≠ 0 ∧ (Q q).2 ≠ 0 ∧
        ∀ᶠ x in nhds q, gap (Q x) = c x • D x)
    (hface : ∀ i, ∀ q ∈ dom, depth i q = 0 → ∀ a b, depth i a = 0 → depth i b = 0 →
      pullSolid D q ![a, b] = solidAngleForm (G q) ![fderiv ℝ G q a, fderiv ℝ G q b]) :
    HasBoundaryValue gaussForm Q dom depth G := by
  refine ⟨pullSolid D, fun q hq => (contDiffAt_pullSolid (hD q hq) (hD0 q hq)).contDiffWithinAt,
    fun q hq hpos => ?_, hface⟩
  obtain ⟨hc, hcd, h₁, h₂, heq⟩ := hin q hq hpos
  have hdQ : DifferentiableAt ℝ Q q := (hQ q).differentiableAt (by simp)
  rw [mfderiv_pair hdQ, ← pullSolid_smul ((hD q hq).differentiableAt (by simp)) hcd hc]
  show (solidAngleForm (c q • D q)).compContinuousLinearMap (fderiv ℝ (fun x => c x • D x) q) =
    ((solidAngleForm (gap (Q q))).compContinuousLinearMap (fderiv ℝ gap (Q q))).compContinuousLinearMap
      (fderiv ℝ Q q)
  rw [← Filter.EventuallyEq.fderiv_eq heq, ← heq.self_of_nhds,
    show fderiv ℝ (fun x => gap (Q x)) q = _ from
      (((contDiffAt_gap h₁ h₂).differentiableAt (by simp)).hasFDerivAt.comp q
        hdQ.hasFDerivAt).fderiv]
  rfl

/-- Property: the direction at infinity is that of the difference of the inversions. -/
theorem invert_add_sub_invert {t : ℝ} {a δ : E} (ha : a ≠ 0) (hb : a + t • δ ≠ 0) :
    invert (a + t • δ) - invert a = (t / (‖a‖ ^ 2 * ‖a + t • δ‖ ^ 2)) • infinityDirection t a δ := by
  have h₁ : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have h₂ : ‖a + t • δ‖ ≠ 0 := norm_ne_zero_iff.2 hb
  have hn : ‖a + t • δ‖ ^ 2 = ‖a‖ ^ 2 + 2 * (t * ⟪a, δ⟫) + t ^ 2 * ‖δ‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [invert_apply, infinityDirection]
  match_scalars <;> field_simp
  rw [hn]
  ring

theorem infinityDirection_ne_zero {t : ℝ} (ht : 0 ≤ t) {a δ : E} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (hb : a + t • δ ≠ 0) : infinityDirection t a δ ≠ 0 := by
  intro h
  rcases ht.eq_or_lt with rfl | ht
  · apply hδ
    have h' := congrArg (fun x => ⟪a, x⟫) h
    simp [infinityDirection, inner_sub_right, inner_smul_right] at h'
    have h0 : ⟪a, δ⟫ = 0 := by nlinarith [pow_pos (norm_pos_iff.2 ha) 2]
    simpa [infinityDirection, h0, ha] using h
  · have h' := invert_add_sub_invert ha hb
    rw [h, smul_zero, sub_eq_zero] at h'
    have h'' := invert_injective h'
    simp [ht.ne', hδ] at h''

theorem contDiff_infinityDirection : ContDiff ℝ ∞ fun q : ℝ × E × E => infinityDirection q.1 q.2.1 q.2.2 :=
  (((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd)).smul
      (contDiff_snd.comp contDiff_snd)).sub
    (((contDiff_const.mul ((contDiff_fst.comp contDiff_snd).inner ℝ
      (contDiff_snd.comp contDiff_snd))).add
        (contDiff_fst.mul ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd)))).smul
      (contDiff_fst.comp contDiff_snd))

theorem hasInfinityValue_gaussForm : HasInfinityValue gaussForm (id : E → E) 1 := by
  refine hasBoundaryValue_gaussForm
    (D := fun q => infinityDirection q.2.1 q.2.2.1 q.2.2.2)
    (c := fun q => q.2.1 / (q.1 * (‖q.2.2.1‖ ^ 2 * ‖q.2.2.1 + q.2.1 • q.2.2.2‖ ^ 2)))
    ?_ (fun q _ => contDiff_infinityDirection.contDiffAt.comp q contDiffAt_snd)
    (fun q hq => infinityDirection_ne_zero hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1) ?_ ?_
  · intro q
    exact ((contDiff_fst.smul (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_fst.smul ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).add
        ((contDiff_fst.comp contDiff_snd).smul
          (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))).contDiffAt
  · rintro ⟨s, t, a, δ⟩ ⟨-, -, ha, -, hb, -, -⟩ hpos
    have hs : 0 < s := hpos 0
    have ht : 0 < t := hpos 1
    refine ⟨by positivity, ?_, smul_ne_zero hs.ne' ha, smul_ne_zero hs.ne' hb, ?_⟩
    · simp only [div_eq_mul_inv]
      refine DifferentiableAt.mul (differentiableAt_fst.comp _ differentiableAt_snd)
        (DifferentiableAt.inv ?_ (by positivity))
      exact differentiableAt_fst.mul ((DifferentiableAt.norm_sq ℝ (by fun_prop)).mul
        (DifferentiableAt.norm_sq ℝ (by fun_prop)))
    · filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hs),
        (continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)).eventually_ne ha,
        ((continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)).add
          ((continuousAt_fst.comp continuousAt_snd).smul
            (continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd)))).eventually_ne hb]
        with ⟨u, w, c, d⟩ hu hc hd
      simp only [gap, id, Pi.add_apply, Pi.smul_apply', Function.comp_apply] at *
      rw [invert_smul hu, invert_smul hu, ← smul_sub, invert_add_sub_invert hc hd, smul_smul]
      congr 1
      field_simp
  · intro i q _ _ a b _ _
    simp only [pullSolid, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    ext j : 1
    fin_cases j <;> rfl

theorem hasFasterInfinityValue_gaussForm : HasFasterInfinityValue gaussForm (id : E → E) 1 := by
  refine hasBoundaryValue_gaussForm
    (D := fun q => fasterInfinityDirection q.2.1 q.2.2.1 q.2.2.2)
    (c := fun q => (q.1 * q.2.1 * (‖q.2.2.1‖ ^ 2 * ‖q.2.2.2‖ ^ 2))⁻¹)
    ?_ ?_ ?_ ?_ ?_
  · intro q
    exact (((contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).smul
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).prodMk (contDiff_fst.smul
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))).contDiffAt
  · intro q _
    refine ContDiff.contDiffAt ?_
    unfold fasterInfinityDirection
    exact (((contDiff_fst.comp contDiff_snd).mul ((contDiff_norm_sq ℝ).comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).smul
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).sub
      (((contDiff_norm_sq ℝ).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).smul
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
  · rintro ⟨s, t, α, b⟩ ⟨-, ht, hα, hb, hne, -, -⟩ h
    unfold fasterInfinityDirection at h
    have hb' : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
    rcases ht.eq_or_lt with rfl | ht
    · simp [hb', hα] at h
    · have hnα : ‖α‖ ≠ 0 := norm_ne_zero_iff.2 hα
      refine hne (invert_injective ?_)
      rw [invert_smul ht, invert_apply, invert_apply, smul_smul]
      have h' := congrArg (fun x => (t * (‖α‖ ^ 2 * ‖b‖ ^ 2))⁻¹ • x) h
      simp only [smul_sub, smul_smul, smul_zero, sub_eq_zero] at h'
      convert h'.symm using 2 <;> field_simp
  · rintro ⟨s, t, α, b⟩ ⟨-, -, hα, hb, -, -, -⟩ hpos
    have hs : 0 < s := hpos 0
    have ht : 0 < t := hpos 1
    refine ⟨by positivity, ?_, smul_ne_zero (mul_pos hs ht).ne' hα, smul_ne_zero hs.ne' hb, ?_⟩
    · refine DifferentiableAt.inv ?_ (by positivity)
      exact (differentiableAt_fst.mul (differentiableAt_fst.comp _ differentiableAt_snd)).mul
        ((DifferentiableAt.norm_sq ℝ (by fun_prop)).mul (DifferentiableAt.norm_sq ℝ (by fun_prop)))
    · filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hs),
        (continuousAt_fst.comp continuousAt_snd).eventually (lt_mem_nhds ht),
        (continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)).eventually_ne hα,
        (continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd)).eventually_ne hb]
        with ⟨u, w, c, d⟩ hu hw hc hd
      simp only [gap, Function.comp_apply, id] at *
      have hc' : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
      have hd' : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd
      rw [invert_smul hu, invert_smul (mul_pos hu hw), invert_apply, invert_apply,
        fasterInfinityDirection]
      match_scalars <;> field_simp
  · intro i q _ _ a b _ _
    simp only [pullSolid, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    ext j : 1
    fin_cases j <;> rfl

theorem extChartAt_symm_flat (x₀ z : E) : (extChartAt (𝓡 3) x₀).symm z = z := by
  simp [chartAt_self_eq]

theorem hasFirstInfinityValue_gaussForm (x₀ : E) :
    HasFirstInfinityValue gaussForm (id : E → E) 1 x₀ := by
  let D : ℝ × E × E → E := fun q => (q.1 * ‖q.2.1‖ ^ 2) • invert q.2.2 - q.2.1
  have hD : ∀ q : ℝ × E × E, q.2.2 ≠ 0 → ContDiffAt ℝ ∞ D q := fun q hz =>
    ((contDiffAt_fst.mul ((contDiff_norm_sq ℝ).contDiffAt.comp q
      (contDiffAt_fst.comp q contDiffAt_snd))).smul
        ((contDiffAt_invert hz).comp q (contDiffAt_snd.comp q contDiffAt_snd))).sub
      (contDiffAt_fst.comp q contDiffAt_snd)
  refine hasBoundaryValue_gaussForm (D := D)
    (c := fun q => (q.1 * ‖q.2.1‖ ^ 2)⁻¹) ?_
    (fun q hq => hD q (by simpa [chartAt_self_eq] using hq.2.2.2.2.1)) ?_ ?_ ?_
  · intro q
    simp only [extChartAt_symm_flat, id]
    exact ((contDiff_fst.smul (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)).contDiffAt
  · rintro ⟨s, α, z⟩ ⟨hs, hα, -, -, hz, hne⟩ h
    simp only [extChartAt_symm_flat, id, D] at hz hne h
    rcases hs.eq_or_lt with rfl | hs
    · simp [hα] at h
    · have hnα : ‖α‖ ≠ 0 := norm_ne_zero_iff.2 hα
      refine hne (invert_injective ?_)
      rw [invert_smul hs, invert_apply α, smul_smul]
      have h' := congrArg (fun x => (s * ‖α‖ ^ 2)⁻¹ • x) h
      simp only [smul_sub, smul_smul, smul_zero, sub_eq_zero] at h'
      rw [inv_mul_cancel₀ (by positivity), one_smul] at h'
      rw [h']
      congr 1
      field_simp
  · rintro ⟨s, α, z⟩ ⟨-, hα, -, -, hz, -⟩ hpos
    simp only [extChartAt_symm_flat, id] at hz
    have hs : 0 < s := hpos 0
    refine ⟨by positivity, ?_, smul_ne_zero hs.ne' hα, by simpa [chartAt_self_eq] using hz, ?_⟩
    · exact DifferentiableAt.inv (differentiableAt_fst.mul
        (DifferentiableAt.norm_sq ℝ (by fun_prop))) (by positivity)
    · filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hs),
        (continuousAt_fst.comp continuousAt_snd).eventually_ne hα]
        with ⟨u, c, d⟩ hu hc
      simp only [gap, Function.comp_apply, id, extChartAt_symm_flat, D] at *
      have hc' : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
      rw [invert_smul hu, invert_apply c]
      match_scalars <;> field_simp
  · rintro i ⟨s, α, z⟩ hq hzero a b ha hb
    obtain rfl : s = 0 := hzero
    have hz : z ≠ 0 := by simpa [chartAt_self_eq] using hq.2.2.2.2.1
    have hf : ∀ v : ℝ × E × E, v.1 = 0 → fderiv ℝ D (0, α, z) v = -v.2.1 := by
      intro v hv
      let π : ℝ × E × E →L[ℝ] ℝ × E × E :=
        (0 : ℝ × E × E →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (E × E))
      have h₁ := ((hD (0, α, z) hz).differentiableAt (by simp)).hasFDerivAt
      have hp : π (0, α, z) = (0, α, z) := Prod.ext rfl rfl
      rw [← hp] at h₁
      have h₂ : HasFDerivAt (fun q => D (π q)) ((fderiv ℝ D (π (0, α, z))).comp π) (0, α, z) :=
        h₁.comp (0, α, z) π.hasFDerivAt
      rw [hp] at h₂
      have h₃ : (fun q => D (π q)) = fun q : ℝ × E × E => -q.2.1 := by
        funext q
        simp [π, D]
      rw [h₃] at h₂
      have h₄ := h₂.unique
        (-((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E)))).hasFDerivAt
      have hπ : π v = v := Prod.ext hv.symm rfl
      calc fderiv ℝ D (0, α, z) v = fderiv ℝ D (0, α, z) (π v) := by rw [hπ]
        _ = -v.2.1 := DFunLike.congr_fun h₄ v
    have hG : fderiv ℝ (fun q : ℝ × E × E => -q.2.1) (0, α, z) =
        -((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))) :=
      (-((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E)))).fderiv
    have e : ⇑(fderiv ℝ D (0, α, z)) ∘ ![a, b] = ![-a.2.1, -b.2.1] := by
      ext j : 1
      fin_cases j
      · exact hf a ha
      · exact hf b hb
    show solidAngleForm (D (0, α, z)) (⇑(fderiv ℝ D (0, α, z)) ∘ ![a, b]) = _
    rw [e, hG]
    simp [D]

theorem hasDiagonalValue_gaussForm (x₀ : E) :
    HasDiagonalValue gaussForm (id : E → E) translations x₀ := by
  let D : E × ℝ × E → E := fun q => infinityDirection q.2.1 q.1 q.2.2
  have hg : ContDiff ℝ ∞ fun q : E × ℝ × E => (q.2.1, q.1, q.2.2) :=
    (contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  have hD : ∀ q : E × ℝ × E, ContDiffAt ℝ ∞ D q := fun q =>
    (contDiff_infinityDirection.comp hg).contDiffAt
  refine hasBoundaryValue_gaussForm (D := D)
    (c := fun q => q.2.1 / (‖q.1‖ ^ 2 * ‖q.1 + q.2.1 • q.2.2‖ ^ 2)) ?_ (fun q _ => hD q) ?_ ?_ ?_
  · intro q
    simp only [extChartAt_symm_flat, polarMap]
    exact (contDiff_fst.prodMk (contDiff_fst.add
      ((contDiff_fst.comp contDiff_snd).smul (contDiff_snd.comp contDiff_snd)))).contDiffAt
  · rintro ⟨z, t, u⟩ ⟨⟨-, -, ht, hu⟩, hz, hzu⟩
    simp only [extChartAt_symm_flat, polarMap, id] at hz hzu
    exact infinityDirection_ne_zero ht hz hu hzu
  · rintro ⟨z, t, u⟩ ⟨-, hz, hzu⟩ hpos
    simp only [extChartAt_symm_flat, polarMap, id] at hz hzu
    have ht : 0 < t := hpos 0
    refine ⟨by positivity, ?_, by simpa [chartAt_self_eq, polarMap] using hz,
      by simpa [chartAt_self_eq, polarMap] using hzu, ?_⟩
    · simp only [div_eq_mul_inv]
      refine DifferentiableAt.mul (differentiableAt_fst.comp _ differentiableAt_snd)
        (DifferentiableAt.inv ?_ (by positivity))
      exact (DifferentiableAt.norm_sq ℝ (by fun_prop)).mul
        (DifferentiableAt.norm_sq ℝ (by fun_prop))
    · filter_upwards [continuousAt_fst.eventually_ne hz,
        (continuousAt_fst.add ((continuousAt_fst.comp continuousAt_snd).smul
          (continuousAt_snd.comp continuousAt_snd))).eventually_ne hzu]
        with ⟨w, r, v⟩ hw hd
      simp only [gap, polarMap, extChartAt_symm_flat, Pi.add_apply, Pi.smul_apply',
        Function.comp_apply, D] at *
      exact invert_add_sub_invert hw hd
  · rintro i ⟨z, t, u⟩ ⟨⟨-, -, -, hu⟩, hz, -⟩ hzero a b ha hb
    obtain rfl : t = 0 := hzero
    simp only [extChartAt_symm_flat, polarMap, id] at hz
    let π : E × ℝ × E →L[ℝ] E × ℝ × E :=
      (ContinuousLinearMap.fst ℝ E (ℝ × E)).prod ((0 : E × ℝ × E →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ E (ℝ × E))))
    let D₀ : E × ℝ × E → E := fun q => D (π q)
    have hπ : ∀ v : E × ℝ × E, v.2.1 = 0 → π v = v := fun v hv =>
      Prod.ext rfl (Prod.ext hv.symm rfl)
    have h₀ : DifferentiableAt ℝ D₀ (z, 0, u) :=
      ((hD _).differentiableAt (by simp)).comp (z, 0, u) π.differentiableAt
    have hev : (fun q : E × ℝ × E => framedDirection x₀ translations (q.1, q.2.2)) =ᶠ[nhds (z, 0, u)]
        fun q => (‖q.1‖ ^ 2 * ‖q.1‖ ^ 2)⁻¹ • D₀ q := by
      filter_upwards [continuousAt_fst.eventually_ne hz] with ⟨w, r, v⟩ hw
      have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
      simp only [framedDirection, extChartAt_symm_flat]
      rw [tangentCoordChange_modelSpace_eq_id]
      refine (translations_symm_apply hw v).trans ?_
      rw [fderiv_invert hw]
      simp [D₀, D, π, infinityDirection, smul_sub, smul_smul]
      match_scalars <;> field_simp
    have hd : ∀ v : E × ℝ × E, v.2.1 = 0 →
        fderiv ℝ D₀ (z, 0, u) v = fderiv ℝ D (z, 0, u) v := by
      intro v hv
      have hp : π (z, 0, u) = (z, 0, u) := hπ _ rfl
      have h := ((hD (π (z, 0, u))).differentiableAt (by simp)).hasFDerivAt.comp (z, 0, u)
        (π.hasFDerivAt (x := (z, 0, u)))
      rw [show fderiv ℝ D₀ (z, 0, u) = _ from h.fderiv, hp]
      simp [hπ v hv]
    have hs := pullSolid_smul (G := D₀) (c := fun q : E × ℝ × E => (‖q.1‖ ^ 2 * ‖q.1‖ ^ 2)⁻¹)
      (q := (z, 0, u)) h₀
      (DifferentiableAt.inv ((DifferentiableAt.norm_sq ℝ differentiableAt_fst).mul
        (DifferentiableAt.norm_sq ℝ differentiableAt_fst)) (by positivity))
      (by positivity)
    have e : ∀ (L : E × ℝ × E →L[ℝ] E) (c d : E × ℝ × E), ⇑L ∘ ![c, d] = ![L c, L d] := by
      intro L c d
      ext j : 1
      fin_cases j <;> rfl
    calc pullSolid D (z, 0, u) ![a, b]
        = pullSolid D₀ (z, 0, u) ![a, b] := by
          simp only [pullSolid, ContinuousAlternatingMap.compContinuousLinearMap_apply, e,
            hd a ha, hd b hb]
          simp [D₀, hπ]
      _ = _ := by
          rw [← hs]
          simp only [pullSolid, ContinuousAlternatingMap.compContinuousLinearMap_apply, e]
          rw [hev.fderiv_eq,
            show framedDirection x₀ translations (z, u) = _ from hev.self_of_nhds]

/-- Gauss's form of three-space is a propagator for the frame of translations, the point
at infinity being the origin of the inverted coordinates. -/
theorem gaussForm_isPropagator :
    IsPropagator invertedOrientation (id : E → E) 1 translations gaussForm :=
  ⟨translations_isStandardAtInfinity, smooth_gaussForm,
    fun _ h h₁ h₂ => closed_gaussForm h h₁ h₂,
    fun _ _ _ hx hy a b a' b' => antisymm_gaussForm hx hy a b a' b',
    fun x₀ => ⟨hasDiagonalValue_gaussForm x₀, hasFirstInfinityValue_gaussForm x₀⟩,
    hasInfinityValue_gaussForm, hasFasterInfinityValue_gaussForm⟩

section Sphere

open PropagatorWitnesses (end₃ inv₃ chartX chartW)
attribute [local instance] PropagatorWitnesses.chartedSpace PropagatorWitnesses.isManifold

/-- Three-space with a point at infinity. -/
abbrev S : Type := OnePoint E

/-- Gauss's map in the coordinates `x` off the point at infinity. -/
def displacement (p : E × E) : E := p.2 - p.1

theorem contDiff_displacement : ContDiff ℝ ∞ displacement := contDiff_snd.sub contDiff_fst

/-- Gauss's form on the pairs of points of the three-sphere other than the point at infinity. -/
def sphereForm : (p : S × S) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ
  | (OnePoint.some x, OnePoint.some y) =>
    show (E × E) [⋀^Fin 2]→L[ℝ] ℝ from pullSolid displacement (x, y)
  | _ => 0

/-- The frame of translations of the three-sphere, in its preferred coordinates. -/
def sphereFrame (p : S) : E ≃ₗ[ℝ] TangentSpace (𝓡 3) p := LinearEquiv.refl ℝ E

theorem isEndParametrisation_end₃ : IsEndParametrisation PropagatorWitnesses.orientation end₃ :=
  ⟨PropagatorWitnesses.isLocalDiffeomorphOn_end₃ _, PropagatorWitnesses.end₃_injective.injOn,
    fun w _ => PropagatorWitnesses.preservesAt_end₃ w⟩

/-- the frame of translations of the three-sphere is standard at infinity. -/
theorem sphereFrame_isStandardAtInfinity :
    IsStandardAtInfinity PropagatorWitnesses.orientation end₃ 1 sphereFrame := by
  refine ⟨isEndParametrisation_end₃, one_pos, le_rfl, ⟨fun {p} _ => ?_, fun {p} _ => ?_,
    fun i p hp => ?_⟩, fun p hp => ?_, fun w hw _ v => ?_⟩
  · show LinearIndependent ℝ fun i => (EuclideanSpace.single i 1 : E)
    have h : LinearIndependent ℝ ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis :=
      Basis.linearIndependent _
    rwa [OrthonormalBasis.coe_toBasis,
      show ⇑(EuclideanSpace.basisFun (Fin 3) ℝ) = fun i => (EuclideanSpace.single i 1 : E) from
        funext fun i => EuclideanSpace.basisFun_apply (Fin 3) ℝ i] at h
  · show ⊤ ≤ Submodule.span ℝ (Set.range fun i => (EuclideanSpace.single i 1 : E))
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq.ge
    rw [OrthonormalBasis.coe_toBasis,
      show ⇑(EuclideanSpace.basisFun (Fin 3) ℝ) = fun i => (EuclideanSpace.single i 1 : E) from
        funext fun i => EuclideanSpace.basisFun_apply (Fin 3) ℝ i] at h
    exact h
  · rw [PropagatorWitnesses.end₃_zero] at hp
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe x =>
      refine ContMDiffAt.contMDiffWithinAt ?_
      rw [Bundle.contMDiffAt_section]
      refine (contMDiffAt_const (c := (EuclideanSpace.single i 1 : E))).congr_of_eventuallyEq ?_
      filter_upwards [OnePoint.isOpen_range_coe.mem_nhds (mem_range_self x)] with q hq
      obtain ⟨y, rfl⟩ := hq
      simp only [TangentBundle.trivializationAt_apply]
      exact DFunLike.congr_fun (PropagatorWitnesses.tangentCoordChange_coe y x y) _
  · rw [PropagatorWitnesses.end₃_zero] at hp
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe x => exact PropagatorWitnesses.map_refl_apply _
  · rw [(PropagatorWitnesses.hasMFDerivAt_end₃ hw).mfderiv]
    show v = fderiv ℝ invert w (fderiv ℝ invert (invert w) v)
    rw [fderiv_invert_invert hw]
    exact ((translations w).symm_apply_apply v).symm.trans (translations_symm_apply hw _)

/-- The pull-back of the form of the sphere along a map given in the coordinates `x`. -/
theorem sphereForm_pull {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Q : P → S × S}
    {Q₀ : P → E × E} {q : P} (h₀ : DifferentiableAt ℝ Q₀ q)
    (heq : Q =ᶠ[nhds q] fun x => ((↑(Q₀ x).1 : S), (↑(Q₀ x).2 : S))) :
    (sphereForm (Q q)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q) = pullSolid (fun x => displacement (Q₀ x)) q := by
  have h₁ := (PropagatorWitnesses.hasMFDerivAt_coe (Q₀ q).1).comp q
    h₀.hasFDerivAt.fst.hasMFDerivAt
  have h₂ := (PropagatorWitnesses.hasMFDerivAt_coe (Q₀ q).2).comp q
    h₀.hasFDerivAt.snd.hasMFDerivAt
  rw [((h₁.prodMk h₂).congr_of_eventuallyEq heq).mfderiv, heq.self_of_nhds]
  unfold pullSolid
  rw [show fderiv ℝ (fun x => displacement (Q₀ x)) q = _ from
    ((contDiff_displacement.differentiable (by simp) (Q₀ q)).hasFDerivAt.comp q
      h₀.hasFDerivAt).fderiv]
  rfl

/-- A boundary value of Gauss's form in the inverted coordinates is one of the form of the
sphere. -/
theorem hasBoundaryValue_sphereForm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {Q' : P → S × S} {Q : P → E × E} {dom dom' : Set P} {depth : Fin k → P →L[ℝ] ℝ}
    {G G' : P → E} (h : HasBoundaryValue gaussForm Q dom depth G) (hsub : dom' ⊆ dom)
    (hQ : Differentiable ℝ Q)
    (hin : ∀ q ∈ dom', (∀ i, 0 < depth i q) → (Q q).1 ≠ 0 ∧ (Q q).2 ≠ 0)
    (hQ' : ∀ q, Q' q = (end₃ (Q q).1, end₃ (Q q).2))
    (hG : ∀ i, ∀ q ∈ dom', depth i q = 0 → G' =ᶠ[nhds q] G) :
    HasBoundaryValue sphereForm Q' dom' depth G' := by
  obtain ⟨F, hF, hFη, hFb⟩ := h
  refine ⟨F, hF.mono hsub, fun q hq hpos => ?_, fun i q hq h0 a b ha hb => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hin q hq hpos
    have hev : Q' =ᶠ[nhds q] fun x => ((↑(invert (Q x).1) : S), (↑(invert (Q x).2) : S)) := by
      filter_upwards [(hQ q).continuousAt.fst.eventually_ne h₁,
        (hQ q).continuousAt.snd.eventually_ne h₂] with x hx₁ hx₂
      rw [hQ', PropagatorWitnesses.end₃_apply hx₁, PropagatorWitnesses.end₃_apply hx₂]
      rfl
    rw [hFη q (hsub hq) hpos, mfderiv_pair (hQ q),
      sphereForm_pull (Q₀ := fun x => (invert (Q x).1, invert (Q x).2))
        ((((contDiffAt_invert h₁).differentiableAt (by simp)).comp q (hQ q).fst).prodMk
          (((contDiffAt_invert h₂).differentiableAt (by simp)).comp q (hQ q).snd)) hev]
    show _ = pullSolid (fun x => gap (Q x)) q
    unfold pullSolid
    rw [show fderiv ℝ (fun x => gap (Q x)) q = _ from
      (((contDiffAt_gap h₁ h₂).differentiableAt (by simp)).hasFDerivAt.comp q
        (hQ q).hasFDerivAt).fderiv]
    rfl
  · rw [hFb i q (hsub hq) h0 a b ha hb, (hG i q hq h0).fderiv_eq, (hG i q hq h0).self_of_nhds]

theorem extChartAt_symm_coe (a z : E) : (extChartAt (𝓡 3) (a : S)).symm z = ↑z := rfl

theorem extChartAt_symm_infty (z : E) :
    (extChartAt (𝓡 3) (OnePoint.infty : S)).symm z = end₃ z := rfl

theorem hasInfinityValue_sphereForm : HasInfinityValue sphereForm end₃ 1 :=
  hasBoundaryValue_sphereForm hasInfinityValue_gaussForm Subset.rfl
    (by simp only [id]; fun_prop)
    (fun _ hq hpos => ⟨smul_ne_zero (hpos 0).ne' hq.2.2.1,
      smul_ne_zero (hpos 0).ne' hq.2.2.2.2.1⟩)
    (fun _ => rfl) fun _ _ _ _ => Filter.EventuallyEq.rfl

theorem hasFasterInfinityValue_sphereForm : HasFasterInfinityValue sphereForm end₃ 1 :=
  hasBoundaryValue_sphereForm hasFasterInfinityValue_gaussForm Subset.rfl
    (by simp only [id]; fun_prop)
    (fun _ hq hpos => ⟨smul_ne_zero (mul_pos (hpos 0) (hpos 1)).ne' hq.2.2.1,
      smul_ne_zero (hpos 0).ne' hq.2.2.2.1⟩)
    (fun _ => rfl) fun _ _ _ _ => Filter.EventuallyEq.rfl

theorem hasFirstInfinityValue_sphereForm (x₀ : S) :
    HasFirstInfinityValue sphereForm end₃ 1 x₀ := by
  induction x₀ using OnePoint.rec with
  | infty =>
    refine hasBoundaryValue_sphereForm (hasFirstInfinityValue_gaussForm 0) ?_ ?_ ?_ (fun _ => rfl)
      fun _ _ _ _ => Filter.EventuallyEq.rfl
    · rintro q ⟨hs, hα, hr, -, hz, hne⟩
      simp only [extChartAt_symm_infty] at hz hne
      refine ⟨hs, hα, hr, by simp [chartAt_self_eq], ?_, ?_⟩
      · simpa only [extChartAt_symm_flat, id] using fun h => hz (congrArg end₃ h)
      · simpa only [extChartAt_symm_flat, id] using fun h => hne (congrArg end₃ h)
    · simp only [extChartAt_symm_flat, id]
      fun_prop
    · rintro ⟨s, α, z⟩ ⟨-, hα, -, -, hz, -⟩ hpos
      simp only [extChartAt_symm_flat, id]
      exact ⟨smul_ne_zero (hpos 0).ne' hα,
        fun h => hz ((extChartAt_symm_infty z).trans (congrArg end₃ h))⟩
  | coe a =>
    let D : ℝ × E × E → E := fun q => (q.1 * ‖q.2.1‖ ^ 2) • q.2.2 - q.2.1
    have hD : ContDiff ℝ ∞ D :=
      ((contDiff_fst.mul ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd))).smul
        (contDiff_snd.comp contDiff_snd)).sub (contDiff_fst.comp contDiff_snd)
    refine ⟨pullSolid D, fun q hq => (contDiffAt_pullSolid hD.contDiffAt ?_).contDiffWithinAt,
      fun q hq hpos => ?_, ?_⟩
    · obtain ⟨s, α, z⟩ := q
      obtain ⟨hs, hα, -, -, -, hne⟩ := hq
      intro h
      rcases hs.eq_or_lt with rfl | hs
      · simp [D, hα] at h
      · refine hne ?_
        have hnα : ‖α‖ ≠ 0 := norm_ne_zero_iff.2 hα
        rw [extChartAt_symm_coe, PropagatorWitnesses.end₃_apply (smul_ne_zero hs.ne' hα)]
        show (↑z : S) = ↑(invert (s • α))
        rw [OnePoint.coe_eq_coe, invert_smul hs, invert_apply α, smul_smul]
        have h' := congrArg (fun x => (s * ‖α‖ ^ 2)⁻¹ • x) (sub_eq_zero.1 h)
        simp only [smul_smul] at h'
        rw [inv_mul_cancel₀ (by positivity), one_smul] at h'
        rw [h']
        congr 1
        field_simp
    · obtain ⟨s, α, z⟩ := q
      obtain ⟨-, hα, -, -, -, -⟩ := hq
      have hs : 0 < s := hpos 0
      let Q₀ : ℝ × E × E → E × E := fun q => (invert (q.1 • q.2.1), q.2.2)
      have hQ₀ : DifferentiableAt ℝ Q₀ (s, α, z) :=
        (((contDiffAt_invert (smul_ne_zero hs.ne' hα)).differentiableAt (by simp)).comp
          (s, α, z) (f := fun q : ℝ × E × E => q.1 • q.2.1) (by fun_prop)).prodMk (by fun_prop)
      have hev : (fun q : ℝ × E × E => (end₃ (q.1 • q.2.1),
          (extChartAt (𝓡 3) (a : S)).symm q.2.2)) =ᶠ[nhds (s, α, z)]
          fun q => ((↑(Q₀ q).1 : S), (↑(Q₀ q).2 : S)) := by
        have hc : Continuous fun q : ℝ × E × E => q.1 • q.2.1 := by fun_prop
        filter_upwards [hc.continuousAt.eventually_ne
          (show (fun q : ℝ × E × E => q.1 • q.2.1) (s, α, z) ≠ 0 from smul_ne_zero hs.ne' hα)]
          with q hq
        rw [PropagatorWitnesses.end₃_apply hq]
        rfl
      refine Eq.trans ?_ (sphereForm_pull hQ₀ hev).symm
      rw [← pullSolid_smul (G := D)
        (c := fun q : ℝ × E × E => (q.1 * ‖q.2.1‖ ^ 2)⁻¹) (hD.differentiable (by simp) _)
        (DifferentiableAt.inv (differentiableAt_fst.mul
          (DifferentiableAt.norm_sq ℝ (by fun_prop))) (by positivity)) (by positivity)]
      have hcD : (fun x => displacement (Q₀ x)) =ᶠ[nhds (s, α, z)]
          fun q => (q.1 * ‖q.2.1‖ ^ 2)⁻¹ • D q := by
        filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hs),
          (continuousAt_fst.comp continuousAt_snd).eventually_ne hα] with ⟨u, c, d⟩ hu hc
        simp only [Function.comp_apply] at hc
        have hc' : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
        simp only [displacement, Q₀, D]
        rw [invert_smul hu, invert_apply c]
        match_scalars <;> field_simp
      simp only [pullSolid, hcD.fderiv_eq, hcD.self_of_nhds]
    · rintro i ⟨s, α, z⟩ _ hzero u v hu hv
      obtain rfl : s = 0 := hzero
      have hf : ∀ w : ℝ × E × E, w.1 = 0 → fderiv ℝ D (0, α, z) w = -w.2.1 := by
        intro w hw
        have hd : HasDerivAt (D ∘ fun t : ℝ => (0, α, z) + t • w) (fderiv ℝ D (0, α, z) w) 0 := by
          refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_
            (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (0, α, z))
          simpa using (hD.differentiable (by simp) (0, α, z)).hasFDerivAt
        have hl : (D ∘ fun t : ℝ => (0, α, z) + t • w) = fun t => -α + t • -w.2.1 := by
          funext t
          simp [D, hw, neg_add_rev, add_comm]
        rw [hl] at hd
        exact hd.unique (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-w.2.1)).const_add (-α))
      have e : ⇑(fderiv ℝ D (0, α, z)) ∘ ![u, v] = ![-u.2.1, -v.2.1] := by
        ext j : 1
        fin_cases j
        · exact hf u hu
        · exact hf v hv
      show solidAngleForm (D (0, α, z)) (⇑(fderiv ℝ D (0, α, z)) ∘ ![u, v]) = _
      rw [e, show fderiv ℝ (fun q : ℝ × E × E => -q.2.1) (0, α, z) = _ from
        (-((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E)))).fderiv]
      simp [D]

theorem hasDiagonalValue_sphereForm (x₀ : S) :
    HasDiagonalValue sphereForm end₃ sphereFrame x₀ := by
  induction x₀ using OnePoint.rec with
  | infty =>
    refine hasBoundaryValue_sphereForm (hasDiagonalValue_gaussForm 0) ?_ ?_ ?_ (fun _ => rfl) ?_
    · rintro q ⟨⟨-, -, ht, hu⟩, hz, hzu⟩
      simp only [extChartAt_symm_infty] at hz hzu
      refine ⟨⟨by simp [chartAt_self_eq], by simp [chartAt_self_eq], ht, hu⟩, ?_, ?_⟩
      · simpa only [extChartAt_symm_flat, id] using fun h => hz (congrArg end₃ h)
      · simpa only [extChartAt_symm_flat, id] using fun h => hzu (congrArg end₃ h)
    · simp only [extChartAt_symm_flat, polarMap]
      fun_prop
    · rintro q ⟨-, hz, hzu⟩ -
      simp only [extChartAt_symm_flat]
      exact ⟨fun h => hz (congrArg end₃ h), fun h => hzu (congrArg end₃ h)⟩
    · rintro i ⟨z, t, u⟩ ⟨-, hz, -⟩ -
      filter_upwards [continuousAt_fst.eventually_ne
        (show z ≠ 0 from fun h => hz (congrArg end₃ h))] with p hp
      simp only [framedDirection, extChartAt_symm_infty, extChartAt_symm_flat]
      rw [PropagatorWitnesses.end₃_apply hp, tangentCoordChange_modelSpace_eq_id,
        PropagatorWitnesses.tangentCoordChange_of_infty (mt PropagatorWitnesses.inv₃_eq_zero.1 hp),
        PropagatorWitnesses.inv₃_inv₃]
      exact (translations_symm_apply hp _).symm
  | coe a =>
    refine ⟨pullSolid fun q : E × ℝ × E => q.2.2, fun q hq => (contDiffAt_pullSolid
      (contDiffAt_snd.comp q contDiffAt_snd) hq.1.2.2.2).contDiffWithinAt,
      fun q hq hpos => ?_, fun i q hq _ u v _ _ => ?_⟩
    · refine Eq.trans ?_ (sphereForm_pull (Q₀ := polarMap) (by unfold polarMap; fun_prop)
        (Filter.Eventually.of_forall fun _ => rfl)).symm
      rw [← pullSolid_smul (G := fun q : E × ℝ × E => q.2.2) (c := fun q => q.2.1)
          (by fun_prop) (by fun_prop) (hpos 0)]
      simp [polarMap, displacement]
    · have hG : (fun p : E × ℝ × E => framedDirection (a : S) sphereFrame (p.1, p.2.2)) =
          fun p => p.2.2 := by
        funext p
        simp only [framedDirection, extChartAt_symm_coe]
        exact DFunLike.congr_fun (PropagatorWitnesses.tangentCoordChange_coe a p.1 p.1) p.2.2
      simp only [congrFun hG, pullSolid, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1
      ext j : 1
      fin_cases j <;> rfl

/-- The coordinates of the chart at `p` which give the coordinates `x`. -/
def toFinite (p : S) : E → E := p.elim inv₃ fun _ => id

theorem formInChartB_sphereForm (p₀ : S × S) {z : E × E}
    (hz : z ∈ (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target)
    (h₁ : ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm z).1 ≠ OnePoint.infty)
    (h₂ : ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm z).2 ≠ OnePoint.infty) :
    formInChartB ((𝓡 3).prod (𝓡 3)) p₀ sphereForm z =
        pullSolid (fun w => displacement (toFinite p₀.1 w.1, toFinite p₀.2 w.2)) z ∧
      ContDiffAt ℝ ∞ (fun w : E × E => (toFinite p₀.1 w.1, toFinite p₀.2 w.2)) z ∧
      (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm z =
        ((↑(toFinite p₀.1 z.1) : S), (↑(toFinite p₀.2 z.2) : S)) := by
  have key : ∀ (p : S) (w : E), (extChartAt (𝓡 3) p).symm w ≠ OnePoint.infty →
      ContDiffAt ℝ ∞ (toFinite p) w ∧
        (extChartAt (𝓡 3) p).symm =ᶠ[nhds w] fun v => (↑(toFinite p v) : S) := by
    intro p w hw
    induction p using OnePoint.rec with
    | infty =>
      have hw0 : w ≠ 0 := fun h => hw (h ▸ PropagatorWitnesses.end₃_zero)
      refine ⟨contDiffAt_invert hw0, ?_⟩
      filter_upwards [isOpen_compl_singleton.mem_nhds hw0] with v hv
      exact PropagatorWitnesses.end₃_apply hv
    | coe a => exact ⟨contDiffAt_id, Filter.Eventually.of_forall fun _ => rfl⟩
  obtain ⟨p, p'⟩ := p₀
  rw [extChartAt_prod] at h₁ h₂ hz
  obtain ⟨hc₁, he₁⟩ := key p z.1 h₁
  obtain ⟨hc₂, he₂⟩ := key p' z.2 h₂
  have hX : ContDiffAt ℝ ∞ (fun w : E × E => (toFinite p w.1, toFinite p' w.2)) z :=
    (hc₁.comp z contDiffAt_fst).prodMk (hc₂.comp z contDiffAt_snd)
  have hev : ∀ᶠ w in nhds z, (extChartAt ((𝓡 3).prod (𝓡 3)) (p, p')).symm w =
      ((↑(toFinite p w.1) : S), (↑(toFinite p' w.2) : S)) := by
    filter_upwards [continuousAt_fst.eventually he₁, continuousAt_snd.eventually he₂] with w a b
    rw [extChartAt_prod]
    exact Prod.ext a b
  refine ⟨?_, hX, hev.self_of_nhds⟩
  have hd : tangentCoordChange ((𝓡 3).prod (𝓡 3)) (p, p')
      ((extChartAt ((𝓡 3).prod (𝓡 3)) (p, p')).symm z)
      ((extChartAt ((𝓡 3).prod (𝓡 3)) (p, p')).symm z) =
      fderiv ℝ (fun w : E × E => (toFinite p w.1, toFinite p' w.2)) z := by
    rw [tangentCoordChange_def, PartialEquiv.right_inv _ (by rwa [extChartAt_prod]),
      show Set.range ((𝓡 3).prod (𝓡 3)) = univ by simp [modelWithCornersSelf_coe],
      fderivWithin_univ, hev.self_of_nhds]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hev] with w hw
    show extChartAt ((𝓡 3).prod (𝓡 3)) ((↑(toFinite p z.1) : S), (↑(toFinite p' z.2) : S))
        ((extChartAt ((𝓡 3).prod (𝓡 3)) (p, p')).symm w) = _
    rw [hw, extChartAt_prod]
    exact Prod.ext (PropagatorWitnesses.chartX_coe _) (PropagatorWitnesses.chartX_coe _)
  unfold formInChartB pullSolid
  rw [hd, hev.self_of_nhds, show fderiv ℝ (fun w => displacement (toFinite p w.1, toFinite p' w.2)) z
    = _ from ((contDiff_displacement.differentiable (by simp) _).hasFDerivAt.comp z
      (hX.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

theorem smooth_sphereForm (p₀ : S × S) :
    ContDiffOn ℝ ∞ (formInChartB ((𝓡 3).prod (𝓡 3)) p₀ sphereForm)
    ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩
      (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹'
        {p | p.1 ≠ p.2 ∧ p.1 ≠ end₃ 0 ∧ p.2 ≠ end₃ 0}) := by
  simp only [PropagatorWitnesses.end₃_zero]
  rintro z ⟨hz, hne, h₁, h₂⟩
  obtain ⟨he, hX, hval⟩ := formInChartB_sphereForm p₀ hz h₁ h₂
  refine ((contDiffAt_pullSolid (contDiff_displacement.contDiffAt.comp z hX) ?_
    ).contDiffWithinAt.congr (fun w hw => ?_) he)
  · refine sub_ne_zero.2 fun h => hne ?_
    rw [hval]
    exact congrArg OnePoint.some h.symm
  · exact (formInChartB_sphereForm p₀ hw.1 hw.2.2.1 hw.2.2.2).1

theorem closed_sphereForm {p : S × S} (h : p.1 ≠ p.2) (h₁ : p.1 ≠ end₃ 0) (h₂ : p.2 ≠ end₃ 0) :
    extDeriv ((𝓡 3).prod (𝓡 3)) sphereForm p = 0 := by
  rw [PropagatorWitnesses.end₃_zero] at h₁ h₂
  obtain ⟨p, p'⟩ := p
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h₁
  | coe x =>
  induction p' using OnePoint.rec with
  | infty => exact absurd rfl h₂
  | coe y =>
    have hpt : extChartAt ((𝓡 3).prod (𝓡 3)) ((↑x : S), (↑y : S)) ((↑x : S), (↑y : S)) = (x, y) := by
      rw [extChartAt_prod]
      exact Prod.ext (PropagatorWitnesses.chartX_coe x) (PropagatorWitnesses.chartX_coe y)
    have hform : formInChartB ((𝓡 3).prod (𝓡 3)) ((↑x : S), (↑y : S)) sphereForm =
        pullSolid displacement := by
      funext z
      refine (formInChartB_sphereForm _ ?_ ?_ ?_).1
      · rw [extChartAt_prod]
        exact ⟨by simp [chartX, PropagatorWitnesses.chartAt_coe],
          by simp [chartX, PropagatorWitnesses.chartAt_coe]⟩
      · rw [extChartAt_prod]
        exact OnePoint.coe_ne_infty _
      · rw [extChartAt_prod]
        exact OnePoint.coe_ne_infty _
    have hne : displacement (x, y) ≠ 0 := sub_ne_zero.2 fun e => h (congrArg OnePoint.some e.symm)
    unfold extDeriv
    rw [hform, hpt, show Set.range ((𝓡 3).prod (𝓡 3)) = univ by simp [modelWithCornersSelf_coe],
      extDerivWithin_univ]
    show _root_.extDeriv (fun w => (solidAngleForm (displacement w)).compContinuousLinearMap
      (fderiv ℝ displacement w)) (x, y) = 0
    rw [_root_.extDeriv_pullback (SolidAngle.differentiableAt_solidAngleForm _ hne)
      (contDiff_displacement.contDiffAt.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)) (by simp),
      SolidAngle.extDeriv_eq_zero _ hne]
    ext v
    simp

theorem antisymm_sphereForm {p p' : S} (h₁ : p ≠ end₃ 0) (h₂ : p' ≠ end₃ 0) (a b a' b' : E) :
    sphereForm (p', p) ![(b, a), (b', a')] = -sphereForm (p, p') ![(a, b), (a', b')] := by
  rw [PropagatorWitnesses.end₃_zero] at h₁ h₂
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h₁
  | coe x =>
  induction p' using OnePoint.rec with
  | infty => exact absurd rfl h₂
  | coe y =>
    have hd : ∀ u : E × E, fderiv ℝ displacement u =
        ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E := fun u =>
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E).fderiv (x := u)
    have e : ∀ (L : E × E →L[ℝ] E) (c d : E × E), ⇑L ∘ ![c, d] = ![L c, L d] := fun L c d => by
      ext i : 1; fin_cases i <;> rfl
    show solidAngleForm (displacement (y, x)) (⇑(fderiv ℝ displacement (y, x)) ∘ ![(b, a), (b', a')])
      = -solidAngleForm (displacement (x, y)) (⇑(fderiv ℝ displacement (x, y)) ∘ ![(a, b), (a', b')])
    rw [e, e, hd, hd, ← SolidAngle.apply_neg]
    simp [displacement]

/-- on the three-sphere, a closed manifold, Gauss's form is a propagator for the frame of
translations. -/
theorem sphereForm_isPropagator :
    IsPropagator PropagatorWitnesses.orientation end₃ 1 sphereFrame sphereForm :=
  ⟨sphereFrame_isStandardAtInfinity, smooth_sphereForm,
    fun _ h h₁ h₂ => closed_sphereForm h h₁ h₂,
    fun _ _ _ hx hy a b a' b' => antisymm_sphereForm hx hy a b a' b',
    fun x₀ => ⟨hasDiagonalValue_sphereForm x₀, hasFirstInfinityValue_sphereForm x₀⟩,
    hasInfinityValue_sphereForm, hasFasterInfinityValue_sphereForm⟩

end Sphere

end Manifold.PropagatorSanity

end
