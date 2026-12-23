/-
Torsion structures on an end and the rational first Chern class.
-/
import Canon.HeegaardFloer.TorsionStructure
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.FloerAnalysis.SpinCFour.Algebra
import Canon.Lemmas.Manifold.CircleLattice.SphereMap
import Canon.Lemmas.NegativeDefiniteFilling.Domain.CollarFrame
import Canon.Lemmas.NegativeDefiniteFilling.Domain.EndChern

/-!
# Torsion structures on an end

If a `Spin^c` structure of a four-manifold restricts on a framed piece of the boundary to a
structure with torsion first Chern class, its rational first Chern class vanishes on the piece.

## Main results

* `FloerAnalysis.IsEndFrame.map_isRationalImage_eq_zero`.
-/

open Set Function Module
open scoped Manifold ContDiff
open FloerAnalysis.LoopSurgery AlgebraicTopology BordismPresentation.SignatureLayer

noncomputable section

namespace AlgebraicTopology.relativeCohomology

/-- A map which kills the real classes kills the rational ones. -/
theorem map_rat_eq_zero_of_real {Z T : Type} [TopologicalSpace Z] [TopologicalSpace T] {n : ℕ}
    (f : C(Z, T)) (h : ∀ x : relativeCohomology ℝ T ℝ (∅ : Set T) (n + 1),
      map ℝ ℝ (n + 1) f (mapsTo_empty _ _) x = (0 : relativeCohomology ℝ Z ℝ ∅ (n + 1)))
    (x : relativeCohomology ℚ T ℚ (∅ : Set T) (n + 1)) :
    map ℚ ℚ (n + 1) f (mapsTo_empty _ _) x = (0 : relativeCohomology ℚ Z ℚ ∅ (n + 1)) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h1 := h (Submodule.Quotient.mk ⟨_, FloerAnalysis.realCochain_mem_relativeCocycles φ.2⟩)
  rw [map_mk, mk_eq_zero_iff] at h1 ⊢
  obtain ⟨β, -, hβ⟩ := mem_relativeCoboundaries_succ_iff.1 h1
  obtain ⟨g, hg⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  refine mem_relativeCoboundaries_succ_iff.2 ⟨g.toAddMonoidHom ∘ β,
    mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim, ?_⟩
  rw [singularCoboundary_comp_addMonoidHom_ringChange ℝ ℚ, hβ]
  exact funext fun σ => LinearMap.congr_fun hg _

end AlgebraicTopology.relativeCohomology

namespace FloerAnalysis

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- The coefficients of a combination of the fields of a frame. -/
theorem coeff_frameMap (F : InstantonFloer.Closed.OrientedFrame oY) (y : Y) (d : E3) (i : Fin 3) :
    F.isFrame.coeff i y (frameMap F y d) = d i := by
  have h : frameMap F y d = (F.isFrame.toBasisAt (mem_univ y)).equivFun.symm d.ofLp := by
    simp [frameMap, Basis.equivFun_symm_apply]
  rw [F.isFrame.coeff_apply_of_mem (mem_univ y) (fun y => frameMap F y d), h]
  exact congrFun ((F.isFrame.toBasisAt (mem_univ y)).equivFun.apply_symm_apply d.ofLp) i

/-- The direction of a combination of the fields of a frame. -/
theorem direction_frameMap (F : InstantonFloer.Closed.OrientedFrame oY) (d : Y → E3) (y : Y) :
    SeibergWitten.direction F.isFrame (fun y => frameMap F y (d y)) y = (‖d y‖⁻¹ • d y).ofLp := by
  simp only [SeibergWitten.direction, coeff_frameMap, EuclideanSpace.norm_eq, Real.norm_eq_abs,
    sq_abs]
  rfl

/-- The combinations of the fields of a frame with smooth coefficients are smooth. -/
theorem contMDiff_frameMap (F : InstantonFloer.Closed.OrientedFrame oY) {d : Y → E3}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, E3) ∞ d) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E3)) ∞
      fun y => (⟨y, frameMap F y (d y)⟩ : TangentBundle (𝓡 3) Y) := by
  have e : ∀ y, frameMap F y (d y) = ∑ i, d y i • F.toFun i y := fun y => by simp [frameMap]
  simp only [e]
  exact contMDiffOn_univ.1 (ContMDiffOn.sum_section fun i _ => ContMDiffOn.smul_section
    (((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contMDiff.comp hd).contMDiffOn)
    (F.isFrame.contMDiffOn i))

variable [T2Space Y] [CompactSpace Y]

/-- The direction of a smooth field with torsion first Chern class kills the second real cohomology
of the sphere. -/
theorem map_sphere_eq_zero_of_torsion (F : InstantonFloer.Closed.OrientedFrame oY) {d : Y → E3}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, E3) ∞ d)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun y => frameMap F y (d y))
    (ht : HasTorsionChernClass oY (Manifold.VectorFieldClass.mk _ hu))
    {f : C(Y, Metric.sphere (0 : E3) 1)} (hf : ∀ y, (f y : E3) = ‖d y‖⁻¹ • d y)
    (ξ : relativeCohomology ℝ (Metric.sphere (0 : E3) 1) ℝ ∅ 2) :
    relativeCohomology.map ℝ ℝ 2 f (mapsTo_empty _ _) ξ = (0 : relativeCohomology ℝ Y ℝ ∅ 2) := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h0 : ∀ y, d y ≠ 0 := fun y h => hu.2.1 y (by
    show frameMap F y (d y) = 0
    rw [h, map_zero])
  have hs := contMDiff_frameMap F hd
  have hfs : ContMDiff (𝓡 3) (𝓡 2) ∞ f := by
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, E3) ∞ fun y => (f y : E3) := by
      simp only [hf]
      exact fun y => ContMDiffAt.smul
        (((contDiffAt_norm ℝ (h0 y)).inv (norm_ne_zero_iff.2 (h0 y))).contMDiffAt.comp y (hd y))
        (hd y)
    exact h1.codRestrict_sphere fun y => (f y).2
  have hdir : SeibergWitten.direction F.isFrame (fun y => frameMap F y (d y)) =
      fun y => (f y : E3).ofLp := funext fun y => by rw [direction_frameMap, hf]
  refine CircleLattice.map_sphere_eq_zero oY hfs (fun θ hθ hθ1 => ?_) ξ
  have h2 := ht F.toFun F.isFrame _ hu θ F.positive rfl hs hθ hθ1
  have h3 : SeibergWitten.IsHalfChernClass.halfChernForm F.isFrame
      (fun y => frameMap F y (d y)) = ((2 : ℝ)⁻¹ * (2 * Real.pi)⁻¹) • Manifold.pullback (𝓡 3)
        𝓘(ℝ, Fin 3 → ℝ) (fun y => (f y : E3).ofLp) SeibergWitten.solidAngle := by
    rw [mul_smul, ← hdir, ← SeibergWitten.detChernForm_eq_pullback F.isFrame _
      ((SeibergWitten.contMDiff_direction F.isFrame _ hs hu.2.1).mdifferentiable (by simp))]
    rfl
  rw [SeibergWitten.IsTuraevClass.degree, h3, Manifold.wedgeOne_smul_right,
    Manifold.LocalCohomology.integral_smul_form (I := 𝓡 3) oY _ _
      finrank_euclideanSpace_fin.symm] at h2
  exact (mul_eq_zero.1 h2).resolve_left (by positivity)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ 4) X} {j : C(Y, X)}
  {A : ∀ y : Y, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (j y)}
  {F : InstantonFloer.Closed.OrientedFrame oY} (h : IsEndFrame oX oY j (frameMap F) A)
  (hj : IsBoundaryPiece j)
include h hj

/-- On an end the direction of a pair is homotopic to a map which kills the second real cohomology
of the sphere, if the structure is torsion there. -/
theorem IsEndFrame.exists_homotopic_direction {S : AlmostComplexPair oX}
    {t : Manifold.VectorFieldClass (𝓡 3) Y} (hr : RestrictsTo oY j S.spinC t)
    (ht : HasTorsionChernClass oY t) :
    ∃ e f : C(Y, Metric.sphere (0 : E3) 1), e.Homotopic f ∧
      (∀ y, (e y : E3) = direction (tubeRead (A y) (S.J (j y)))) ∧
      ∀ ξ : relativeCohomology ℝ (Metric.sphere (0 : E3) 1) ℝ ∅ 2,
        relativeCohomology.map ℝ ℝ 2 f (mapsTo_empty _ _) ξ =
          (0 : relativeCohomology ℝ Y ℝ ∅ 2) := by
  have hP : ∀ y, j y ∉ S.punctures := IsEndFrame.notMem_punctures hj S
  -- the vector of the structure in the frame and a smooth one near it
  let w : Y → E3 := fun y => upright (tubeRead (A y) (S.J (j y)))
  have hw : Continuous w := (((continuous_subtype_val.comp
    (S.readStructure h.reading hP).continuous).clm_apply continuous_const).fst).neg
  have hw0 : ∀ y, w y ≠ 0 := fun y => upright_ne_zero (S.readStructure h.reading hP y).sq
  obtain ⟨d, hd, -⟩ := Continuous.exists_contMDiff_approx (𝓡 3) ⊤ hw hw.norm
    fun y => norm_pos_iff.2 (hw0 y)
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, (1 - s) • w y + s • d y ≠ 0 := fun s hs y h0 => by
    have h1 : ‖s • (d y - w y)‖ = ‖w y‖ := by
      rw [show s • (d y - w y) = -w y by
        rw [smul_sub, eq_neg_iff_add_eq_zero, ← h0]
        module, norm_neg]
    have h2 := hd y
    rw [dist_eq_norm] at h2
    rw [norm_smul, Real.norm_of_nonneg hs.1] at h1
    nlinarith [norm_nonneg ((d y : E3) - w y), hs.2, norm_pos_iff.2 (hw0 y)]
  have hd0 : ∀ y, d y ≠ 0 := fun y h0 => hseg 1 (right_mem_Icc.2 zero_le_one) y (by simp [h0])
  have hdc : Continuous d := d.contMDiff.continuous
  -- the class of the smooth field
  have hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun y => frameMap F y (d y) := by
    refine ⟨h.continuous.comp (continuous_id.prodMk hdc), fun y h0 => hd0 y ?_, fun y hy => ?_⟩
    · exact (h.bijective y).1 (h0.trans (map_zero _).symm)
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
      exact hy.elim
  have hcls : Manifold.VectorFieldClass.mk _ hu =
      Manifold.VectorFieldClass.mk _ (h.isRelativeVectorField_endField hj S) := by
    refine Quotient.sound (SpinClass.homologous_of_homotopy_off_finite hu
      (h.isRelativeVectorField_endField hj S) finite_empty
      (H := fun s y => frameMap F y (s • w y + (1 - s) • d y)) ?_ (fun s hs y _ h0 => ?_)
      fun y _ => ?_)
    · exact (h.continuous.comp (continuous_snd.prodMk ((continuous_fst.smul
        (hw.comp continuous_snd)).add ((continuous_const.sub continuous_fst).smul
          (hdc.comp continuous_snd))))).continuousOn
    · refine hseg (1 - s) ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩ y ?_
      rw [sub_sub_cancel]
      exact (h.bijective y).1 (h0.trans (map_zero _).symm)
    · exact ⟨by simp, by simp [endField, w]⟩
  -- the directions
  let v : unitInterval × Y → E3 := fun p => (1 - (p.1 : ℝ)) • w p.2 + (p.1 : ℝ) • d p.2
  have hp : Continuous fun p : unitInterval × Y => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hv : Continuous v := ((continuous_const.sub hp).smul (hw.comp continuous_snd)).add
    (hp.smul (hdc.comp continuous_snd))
  have hv0 : ∀ p, v p ≠ 0 := fun p => hseg p.1 p.1.2 p.2
  let N : C(unitInterval × Y, Metric.sphere (0 : E3) 1) :=
    ⟨fun p => ⟨‖v p‖⁻¹ • v p, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hv0 p))⟩,
      ((hv.norm.inv₀ fun p => norm_ne_zero_iff.2 (hv0 p)).smul hv).subtype_mk _⟩
  let e : unitInterval → C(Y, Metric.sphere (0 : E3) 1) := fun s =>
    N.comp ⟨fun y => (s, y), by fun_prop⟩
  refine ⟨e 0, e 1, ⟨⟨N, fun _ => rfl, fun _ => rfl⟩⟩, fun y => ?_, fun ξ => ?_⟩
  · show ‖v (0, y)‖⁻¹ • v (0, y) = ‖w y‖⁻¹ • w y
    simp [v]
  · refine map_sphere_eq_zero_of_torsion F d.contMDiff hu ?_ (fun y => ?_) ξ
    · rwa [hcls, ← (h.restrictsTo_iff hj S t).1 hr]
    · show ‖v (1, y)‖⁻¹ • v (1, y) = ‖d y‖⁻¹ • d y
      simp [v]

/-- **The rational first Chern class vanishes on an end** where the structure has torsion first
Chern class. -/
theorem IsEndFrame.map_isRationalImage_eq_zero [T2Space X] [CompactSpace X]
    {S : AlmostComplexPair oX} {t : Manifold.VectorFieldClass (𝓡 3) Y}
    (hr : RestrictsTo oY j S.spinC t) (ht : HasTorsionChernClass oY t)
    {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2} (hc : S.IsChernClass c)
    {c' : relativeCohomology ℚ X ℚ (∅ : Set X) 2} (hc' : IsRationalImage c c') :
    relativeCohomology.map ℚ ℚ 2 j (mapsTo_empty _ _) c' = (0 : relativeCohomology ℚ Y ℚ ∅ 2) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · generalize relativeCohomology.map ℚ ℚ 2 j _ c' = x
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h0 : φ = 0 := Subtype.ext (funext fun σ =>
      (IsEmpty.false (SingularSimplex.toMap σ (Classical.arbitrary _))).elim)
    rw [h0, Submodule.Quotient.mk_zero]
  have : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact E3 Y
  obtain ⟨e, f, hef, he, hf⟩ := h.exists_homotopic_direction hj hr ht
  obtain ⟨κ, hκ⟩ := exists_map_isChernClass_eq S h.reading (IsEndFrame.notMem_punctures hj S) hc he
  obtain ⟨κ', rfl⟩ := (relativeCohomology.forget_empty_bijective ℤ ℤ
    (rfl : (∅ : Set (Metric.sphere (0 : E3) 1)) = ∅) 2).2 κ
  rw [singularCohomologyB.map_eq_of_homotopic ℤ ℤ 2 hef] at hκ
  obtain ⟨κq, hκq, -⟩ := existsUnique_isRationalImage κ'
  apply relativeCohomology.forget_injective_of_eq_empty ℚ ℚ (rfl : (∅ : Set Y) = ∅) 2
  rw [relativeCohomology.forget_map, hc'.map_eq_map hκq hκ,
    ← relativeCohomology.forget_map ℚ ℚ 2 f (mapsTo_empty f ∅),
    relativeCohomology.map_rat_eq_zero_of_real f hf]

end FloerAnalysis
