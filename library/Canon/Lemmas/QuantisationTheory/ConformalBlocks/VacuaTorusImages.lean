/-
Images of sections on tori with different Lagrangian subgroups.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor
import Canon.Lemmas.Bordism.MarkedTorusComp
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.SectionImage
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.PeriodRatio
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.AssocImage
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.TorusConnection

/-!
# The frame in the images of sections on tori

The exponent from the line of `a` to that of `b` on the torus of `k = 0` is `log (P / 2 π)`, not
zero.  So at a positive level the image of a non-zero section under the identity between the tori
with these lines is not, at an image of a curve, the value times the anomaly.

## Main results

* `QuantisationTheory.VacuaTests.ghostFactor_idMorphism`: the action of the identity.
* `QuantisationTheory.VacuaTests.exists_isSectionImage_not_anomaly`: images carry the frame.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface Manifold.FlatTorus
  FarTopology.ConformalBlocks FarTopology.PlumbedTorus
open scoped Manifold ContDiff Real
open Complex (I)

noncomputable section

namespace QuantisationTheory.VacuaTests

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- The central charge is a positive real number at a positive level. -/
theorem exists_centralCharge_eq (hN : 2 ≤ N) (hK : 0 < K) :
    ∃ r : ℝ, 0 < r ∧ centralCharge N K = r := by
  refine ⟨(K : ℝ) * ((N : ℝ) ^ 2 - 1) / ((K : ℝ) + N), ?_, ?_⟩
  · have h1 : (1 : ℝ) < (N : ℝ) ^ 2 :=
      one_lt_pow₀ (by exact_mod_cast hN) two_ne_zero
    have h2 : (0 : ℝ) < K := by exact_mod_cast hK
    have h3 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact div_pos (mul_pos h2 (by linarith)) (by linarith)
  · simp [centralCharge]

/-- A scalar whose exponent has a non-zero real part is not the anomaly. -/
theorem frameFactor_ne_anomaly (hN : 2 ≤ N) (hK : 0 < K) {Λ : ℂ} (hΛ : Λ.re ≠ 0) (s : ℤ) :
    frameFactor (centralCharge N K) Λ s ≠ frameFactor (centralCharge N K) 0 s := by
  intro h
  obtain ⟨r, hr, e⟩ := exists_centralCharge_eq (N := N) hN hK
  have h' := congrArg (Real.log ‖·‖) h
  simp [frameFactor, Complex.norm_exp, e, hΛ, hr.ne'] at h'

/-- An image of a section at a curve where it is not zero carries one scalar alone. -/
theorem not_isPushforward_smul_of_isSectionImage {X Y : MarkedSurface.Labeled (LevelLabel hN K)}
    {f : X ⟶ Y} {φ : Morphism.MarkedDiffeo X.toMarkedSurface Y.toMarkedSurface}
    (hφ : Quot.mk _ φ = f.toMorphism.isotopyClass) {m : ℕ}
    {c : PointedCurve X.toMarkedSurface m} {c' : PointedCurve Y.toMarkedSurface m}
    (hc : PointedCurve.IsImage φ c c') {w : ℂ}
    (hne : ghostFactor (centralCharge N K / 2) f.toMorphism c' ≠ w)
    {Φ : sectionSpace X} {Ψ : sectionSpace Y} (hΨ : IsSectionImage f Φ Ψ) (h0 : Φ.1 m c ≠ 0)
    (hl : ∀ p : X.toMarkedSurface.points,
      labelWeight Y ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = labelWeight X p) :
    ¬ IsPushforward hN φ (labelWeight X) (labelWeight Y) hl (w • Φ.1 m c) (Ψ.1 m c') := by
  intro h
  have e := ((isPushforward_iff hl).1 (hΨ φ hφ m c c' hc)).symm.trans
    ((isPushforward_iff hl).1 h)
  have e' := (pushForm hN φ _ _ hl).injective e
  rw [← sub_eq_zero, ← sub_smul] at e'
  exact (smul_eq_zero.1 e').elim (fun h' => hne (sub_eq_zero.1 h')) h0

/-- The torus with a Lagrangian subgroup and no marked point, labelled. -/
def labeledTorus (hN : 2 ≤ N) (K : ℕ)
    {L : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}
    (hL : BordismB.flatTorus.IsCupLagrangian L) : MarkedSurface.Labeled (LevelLabel hN K) :=
  MarkedSurface.Labeled.mk (markedTorus ∅ single_zero_one_ne_zero hL)
    fun p => absurd p.2 (Finset.notMem_empty _)

variable {L L' : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}

/-- The identity between two tori with no marked point. -/
def idDiffeo (hL : BordismB.flatTorus.IsCupLagrangian L)
    (hL' : BordismB.flatTorus.IsCupLagrangian L') :
    Morphism.MarkedDiffeo (markedTorus ∅ single_zero_one_ne_zero hL)
      (markedTorus ∅ single_zero_one_ne_zero hL') :=
  ⟨Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞,
    Morphism.isMarkedDiffeo_refl (markedTorus ∅ single_zero_one_ne_zero hL)⟩

/-- The morphism of the identity with the integer `s`. -/
def idMorphism (hN : 2 ≤ N) (K : ℕ) (hL : BordismB.flatTorus.IsCupLagrangian L)
    (hL' : BordismB.flatTorus.IsCupLagrangian L') (s : ℤ) :
    labeledTorus hN K hL ⟶ labeledTorus hN K hL' :=
  ⟨⟨Quot.mk _ (idDiffeo hL hL'), s⟩, fun _ _ p => absurd p.2 (Finset.notMem_empty _)⟩

/-- **The action of the identity from the line of `a` to that of `b`** on the power `c / 2` of the
ghost theory, at an image of the torus curve: the power `c / 2` of `P / 2 π` with the anomaly of the
integer. -/
theorem ghostFactor_idMorphism (hN : 2 ≤ N) (K : ℕ) (s : ℤ) :
    ghostFactor (centralCharge N K / 2)
      (idMorphism hN K isIntegralLagrangian_flatTorus_span_windingClassOne
        isIntegralLagrangian_flatTorus_span_windingClassTwo s).toMorphism
      (PointedCurve.image
        (show PointedCurve (labeledTorus hN K
            isIntegralLagrangian_flatTorus_span_windingClassOne).toMarkedSurface 1 from
          torusCurve (fun _ => rayOfNeZero ℝ _ single_zero_one_ne_zero) 0)
        (idDiffeo isIntegralLagrangian_flatTorus_span_windingClassOne
          isIntegralLagrangian_flatTorus_span_windingClassTwo)) =
      frameFactor (centralCharge N K) (Real.log (period / (2 * π)) : ℂ) s := by
  let φ := idDiffeo isIntegralLagrangian_flatTorus_span_windingClassOne
    isIntegralLagrangian_flatTorus_span_windingClassTwo
  let c : PointedCurve (markedTorus ∅ single_zero_one_ne_zero
      isIntegralLagrangian_flatTorus_span_windingClassOne) 1 :=
    torusCurve (fun _ => rayOfNeZero ℝ _ single_zero_one_ne_zero) 0
  have hid' : Morphism.push (Quot.mk _ φ) (Submodule.span ℤ {windingClassTwo ℤ}) =
      Submodule.span ℤ {windingClassTwo ℤ} := Morphism.push_mk_span_singleton φ (by
    change singularCohomologyB.map ℤ ℤ 1 (ContinuousMap.id _) _ = _
    rw [singularCohomologyB.map_id]
    rfl)
  refine (ghostFactor_eq _ (Eq.mp (congrArg (fun M => @IsFrameExponent BordismB.flatTorus
      (c.image φ).complexStructure.chartedSpace
      (Morphism.push (Quot.mk _ φ) (Submodule.span ℤ {windingClassOne ℤ})) M
      (Real.log (period / (2 * π)) : ℂ)) hid')
    ((c.isImage_image φ).isFrameExponent (L := Submodule.span ℤ {windingClassOne ℤ})
      (L' := Submodule.span ℤ {windingClassTwo ℤ}) isFrameExponent_circles_symm))).trans ?_
  refine congrArg Complex.exp ?_
  simp only [idMorphism, MarkedSurface.Labeled.Hom.toMorphism]
  ring

/-- **Images carry the frame**: at a positive level some section of the torus with the line of `a`
has, under the identity to the line of `b` with any integer, an image which at some image of a curve
is not the push-forward of the value times the anomaly alone. -/
theorem exists_isSectionImage_not_anomaly (hN : 2 ≤ N) (hK : 0 < K) (s : ℤ) :
    ∃ (Φ : sectionSpace (labeledTorus hN K isIntegralLagrangian_flatTorus_span_windingClassOne))
      (Ψ : sectionSpace (labeledTorus hN K isIntegralLagrangian_flatTorus_span_windingClassTwo))
      (c : PointedCurve (labeledTorus hN K
        isIntegralLagrangian_flatTorus_span_windingClassOne).toMarkedSurface 1)
      (c' : PointedCurve (labeledTorus hN K
        isIntegralLagrangian_flatTorus_span_windingClassTwo).toMarkedSurface 1),
      IsSectionImage (idMorphism hN K isIntegralLagrangian_flatTorus_span_windingClassOne
        isIntegralLagrangian_flatTorus_span_windingClassTwo s) Φ Ψ ∧
      PointedCurve.IsImage (idDiffeo isIntegralLagrangian_flatTorus_span_windingClassOne
        isIntegralLagrangian_flatTorus_span_windingClassTwo) c c' ∧
      ¬ IsPushforward hN (idDiffeo isIntegralLagrangian_flatTorus_span_windingClassOne
          isIntegralLagrangian_flatTorus_span_windingClassTwo)
        (labelWeight (labeledTorus hN K isIntegralLagrangian_flatTorus_span_windingClassOne))
        (labelWeight (labeledTorus hN K isIntegralLagrangian_flatTorus_span_windingClassTwo))
        (fun p => absurd p.2 (Finset.notMem_empty _))
        (frameFactor (centralCharge N K) 0 s • Φ.1 1 c) (Ψ.1 1 c') := by
  have hB := isIntegralLagrangian_flatTorus_span_windingClassOne
  have hA := isIntegralLagrangian_flatTorus_span_windingClassTwo
  let r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)) :=
    fun _ => rayOfNeZero ℝ _ single_zero_one_ne_zero
  set X := labeledTorus hN K hB
  set f := idMorphism hN K hB hA s
  set φ := idDiffeo hB hA
  let c : PointedCurve X.toMarkedSurface 1 := torusCurve r' 0
  let c' := c.image φ
  obtain ⟨Φ₀, hΦ₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (TorusConnection.flatSections_torus_ne_bot r' hN
      (fun p : (SphereTorus.markedTorusWith ∅ r').points =>
        (absurd p.2 (Finset.notMem_empty _) : LevelLabel hN K)))
  let Φ : sectionSpace X := ⟨Φ₀, hΦ₀⟩
  obtain ⟨Ψ, hΨ, -⟩ := existsUnique_isSectionImage f Φ
  have hlog : ((Real.log (period / (2 * π)) : ℝ) : ℂ).re ≠ 0 :=
    (Real.log_neg (div_pos period_pos Real.two_pi_pos)
      ((div_lt_one Real.two_pi_pos).2 period_lt_two_pi)).ne
  refine ⟨Φ, Ψ, c, c', hΨ, c.isImage_image φ, not_isPushforward_smul_of_isSectionImage
    (f := f) rfl (c.isImage_image φ)
    ((ghostFactor_idMorphism hN K s).trans_ne (frameFactor_ne_anomaly hN hK hlog s)) hΨ
    (fun hzero => hne ?_) _⟩
  exact congrArg Subtype.val ((bijective_vacuumValue hN (labelWeight X) c).1
    (a₁ := ⟨Φ₀, hΦ₀⟩) (a₂ := 0) (Subtype.ext (hzero.trans rfl)))

end QuantisationTheory.VacuaTests

end
