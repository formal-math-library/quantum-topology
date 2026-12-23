import Canon.Other.Proofs.Knot.Sphere.UntwistedDouble
import Canon.Other.Proofs.Lemmas.Knot.KnotCurve
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.TubeFrame
import Canon.Other.Proofs.Lemmas.Knot.Tube.Framing
import Canon.Other.Proofs.Lemmas.Knot.WhiteheadDouble.Diagram

/-!
# A diagram of an untwisted Whitehead double

An untwisted Whitehead double of a knot has a diagram with the code of the double of a cut diagram
of writhe zero of the knot, the double having writhe minus two or two with its clasp.

## Main results

* `Canon.Knot.IsUntwistedWhiteheadDouble.exists_diagram`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

open SphereThree

/-- A pattern run backwards from a parameter is a pattern. -/
theorem IsLoopPattern.comp_const_sub {P : ℝ → ℝ × ℂ} (hP : IsLoopPattern P) (c : ℝ) :
    IsLoopPattern fun t => P (c - t) := by
  refine ⟨hP.contDiff.comp (contDiff_const.sub contDiff_id), fun t => ?_, fun t t' k e => ?_,
    fun t => ?_⟩
  · show P (c - (t + 1)) = P (c - t)
    rw [sub_add_eq_sub_sub, hP.periodic.sub_eq]
  · obtain ⟨m, hm⟩ := hP.injective _ _ k e
    exact ⟨-m, by push_cast; linarith⟩
  · rw [deriv_comp_const_sub]
    exact neg_ne_zero.2 (hP.deriv_ne_zero _)

namespace DoublePattern

/-- The Whitehead pattern, or with `s = -1` its mirror image, as a pattern in the cylinder. -/
def startCurve (s t : ℝ) : ℝ × ℂ := ((curve s 0 t).1, -Complex.I * (curve s 0 t).2)

lemma startCurve_eq (s t : ℝ) : startCurve s t = (2 / 3 * sin (2 * π * t),
    ⟨s * sin (2 * π * t) * cos (2 * π * t) / 4, cos (2 * π * t) / 2⟩) := by
  rw [startCurve, curve_zero, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

lemma isLoopPattern_startCurve {s : ℝ} (hs : s ≠ 0) : IsLoopPattern (startCurve s) :=
  (isLoopPattern_curve hs (left_mem_Icc.2 zero_le_one)).mul_const
    (neg_ne_zero.2 Complex.I_ne_zero)

lemma conj_startCurve (t : ℝ) : startCurve (-1) t =
    ((startCurve 1 (1 / 2 - t)).1, conj (startCurve 1 (1 / 2 - t)).2) := by
  simp only [startCurve_eq, show 2 * π * (1 / 2 - t) = π - 2 * π * t by ring, sin_pi_sub,
    cos_pi_sub]
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp; ring

/-- The Whitehead pattern passes each level finitely often in a period. -/
lemma finite_level (s x : ℝ) :
    {t ∈ Ico (0 : ℝ) 1 | ∃ k : ℤ, (startCurve s t).1 = x + k}.Finite := by
  have hA : ((fun k : ℤ => 3 / 2 * (x + k)) '' Icc ⌊-x - 1⌋ ⌈-x + 1⌉).Finite :=
    (finite_Icc _ _).image _
  refine Finite.of_finite_image (f := fun t => (sin (2 * π * t), cos (2 * π * t)))
    ((hA.biUnion fun a _ => ((finite_singleton (a, -√(1 - a ^ 2))).insert
      (a, √(1 - a ^ 2)))).subset ?_) fun t ht t' ht' e => ?_
  · rintro _ ⟨t, ⟨-, k, hk⟩, rfl⟩
    rw [startCurve_eq] at hk
    simp only at hk
    have h := abs_le.1 (abs_sin_le_one (2 * π * t))
    refine mem_iUnion₂.2 ⟨_, ⟨k, ⟨Int.cast_le.1 ((Int.floor_le _).trans (by linarith) :
        ((⌊-x - 1⌋ : ℤ) : ℝ) ≤ k), Int.cast_le.1 ((show (k : ℝ) ≤ -x + 1 by linarith).trans
          (Int.le_ceil _))⟩, show 3 / 2 * (x + k) = sin (2 * π * t) by linarith⟩, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show cos (2 * π * t) ^ 2 =
        √(1 - sin (2 * π * t) ^ 2) ^ 2 by
      rw [sq_sqrt (by nlinarith [sin_sq_le_one (2 * π * t)]), cos_sq']) with e | e
    · exact mem_insert_iff.2 (.inl (Prod.ext rfl e))
    · exact mem_insert_iff.2 (.inr (Prod.ext rfl e))
  · obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (congrArg Prod.snd e) (congrArg Prod.fst e))
    have h : t = t' + m := mul_left_cancel₀ two_pi_pos.ne' (by rw [mul_add]; linarith)
    rw [Link.sub_eq_zero_of_mem_Ico ht'.1 ht.1 h, Int.cast_zero, add_zero] at h
    exact h

end DoublePattern

open DoublePattern

/-- An untwisted Whitehead double of a knot has the doubled code of a cut diagram of writhe zero
of the knot, with writhe `-2` or `2` with the clasp. -/
theorem Knot.IsUntwistedWhiteheadDouble.exists_diagram {C K : Knot}
    (hK : C.IsUntwistedWhiteheadDouble K) :
    ∃ (D : LinkDiagram) (Kc : CutDiagram) (ψ : Fin Kc.numCrossings ≃ Fin D.numCrossings)
      (σ : Bool) (D' : LinkDiagram),
      (∃ M, C.1.IsIsotopicUnoriented M ∧ D.IsProjectionOf M) ∧ D.writhe = 0 ∧
      (∀ y, D.edge (Prod.map ψ id y) = Prod.map ψ id (Kc.closeEdge y)) ∧
      (∃ M, K.1.IsIsotopicUnoriented M ∧ D'.IsProjectionOf M) ∧
      D'.toUnorientedDiagram.IsIso (Kc.whiteheadDouble σ) ∧
      D'.writhe = if σ then -2 else 2 := by
  obtain ⟨τ, L, hS, ⟨f, hf, hfs, hfi, hτf⟩, hcore, hL, hKL⟩ := hK
  have hnp0 : ∀ z, f (z, 0) ≠ northPole := fun z e =>
    C.1.northPole_notMem_sphereImage (hcore ▸ ⟨z, by rw [comp_apply, hτf]; exact e⟩)
  obtain ⟨ρ, hρ, hρf⟩ := exists_radius_ne_northPole hf.continuous hnp0
  set G := tubeFrame f ρ with hG
  have hax : ∀ x, G x 0 = spaceLift f (x, 0) := fun x => by
    simp [hG, tubeFrame, discCutoff_of_le hρ (show ‖(0 : ℂ)‖ ≤ ρ / 2 by simp; linarith)]
  -- the pattern carried into space
  have hpat : ∀ t, τ (Circle.exp (4 * π / 3 * sin (2 * π * t)), whiteheadDisc t) =
      f (Circle.exp (2 * π * (startCurve 1 t).1), (startCurve 1 t).2) := fun t => by
    rw [hτf, startCurve_eq]
    refine congrArg f (Prod.ext ?_ ?_)
    · show Circle.exp _ = Circle.exp _
      congr 1; ring
    · simp [whiteheadDisc]
  have hnp : ∀ t, f (Circle.exp (2 * π * (startCurve 1 t).1), (startCurve 1 t).2) ≠ northPole :=
    fun t e => L.1.northPole_notMem_sphereImage (by
      rw [hL, ← e, ← hpat]; exact ⟨_, ⟨t, rfl⟩, rfl⟩)
  have hrange : ∀ {L₀ : Link} (e : Fin 1 ≃ Fin L₀.numComponents) (g : ℝ → ℝ), Surjective g →
      L₀.curve (e 0) = (fun t => spaceLift f (startCurve 1 (g t))) →
        L.1.IsIsotopicUnoriented L₀ := fun {L₀} e g hg he => by
    refine Link.isIsotopicUnoriented_of_range_eq (finCongr (L.2 : L.1.numComponents = 1).symm) e
      (toSphereThree_injective.image_injective ?_)
    rw [Knot.curve_apply, ← Knot.image_eq_range, show toSphereThree '' L.1.image = L.1.sphereImage
      from rfl, hL, he, whiteheadPattern, ← range_comp, ← range_comp]
    refine Eq.trans ?_ (hg.range_comp (fun t => toSphereThree (spaceLift f (startCurve 1 t)))).symm
    exact congrArg range (funext fun t => (hpat t).trans
      (toSphereThree_ofSphereThree (hnp t)).symm)
  -- the frame map, with the clasp
  obtain ⟨s, σ, G', hsσ, hG', hax', hfield, L₀, hmod, hKL₀⟩ :
      ∃ (s : ℝ) (σ : Bool) (G' : ℝ → ℂ → EuclideanSpace ℝ (Fin 3)),
        s = (if σ then 1 else -1) ∧ IsFrameMap G' ∧ (∀ x, G' x 0 = G x 0) ∧
          frameField G' = frameField G ∧
            ∃ L₀ : Link, IsLoopModel G' (startCurve s) L₀ ∧ L.1.IsIsotopicUnoriented L₀ := by
    rcases exists_isFrameMap_tubeFrame hfs hρ hρf hf.injective hfi with h | h <;>
      rw [← hG] at h
    · obtain ⟨L₀, ⟨e, he⟩, hmod⟩ := eventually_isIsotopic_tubeFrame hfs hf.injective hfi hρ hρf
        (isLoopPattern_startCurve one_ne_zero) (finite_level 1) hnp
      exact ⟨1, true, G, rfl, h, fun _ => rfl, rfl, L₀, hmod, hrange e id surjective_id he⟩
    · have hfin : ∀ x : ℝ,
          {t ∈ Ico (0 : ℝ) 1 | ∃ k : ℤ, (startCurve 1 (1 / 2 - t)).1 = x + k}.Finite := fun x => by
        convert finite_level (-1) x using 5 with t k
        rw [conj_startCurve t]
      obtain ⟨L₀, ⟨e, he⟩, hmod⟩ := eventually_isIsotopic_tubeFrame hfs hf.injective hfi hρ hρf
        ((isLoopPattern_startCurve one_ne_zero).comp_const_sub (1 / 2)) hfin fun t => hnp _
      refine ⟨-1, false, fun x ζ => G x (conj ζ), rfl, h, fun x => by simp,
        frameField_conj (contDiff_tubeFrame hfs hρ hρf), L₀, ?_,
        hrange e (fun t => 1 / 2 - t) (fun y => ⟨1 / 2 - y, by ring⟩) he⟩
      rw [show startCurve (-1) = _ from funext conj_startCurve]
      exact hmod.conj
  have hs0 : s ≠ 0 := by cases σ <;> simp [hsσ]
  obtain ⟨C₀, hC₀⟩ := hG'.exists_axisKnot
  have hC₀' : C₀.curve = fun x => spaceLift f (x, 0) := by
    rw [hC₀]; exact funext fun x => (hax' x).trans (hax x)
  have hCC₀ : C.1.IsIsotopicUnoriented C₀.1 := by
    refine Link.isIsotopicUnoriented_of_range_eq (finCongr (C.2 : C.1.numComponents = 1).symm)
      (finCongr (C₀.2 : C₀.1.numComponents = 1).symm) (toSphereThree_injective.image_injective ?_)
    rw [Knot.curve_apply, Knot.curve_apply, ← Knot.image_eq_range,
      show toSphereThree '' C.1.image = C.1.sphereImage from rfl, ← hcore, hC₀', ← range_comp,
      tubeCore]
    have hsurj : Surjective fun x : ℝ => Circle.exp (2 * π * x) := fun z => by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      exact ⟨θ / (2 * π), by simp [mul_div_cancel₀ θ two_pi_pos.ne']⟩
    rw [← hsurj.range_comp (τ ∘ SolidTorus.core)]
    exact congrArg range (funext fun x => by
      simp [spaceLift, hτf, SolidTorus.core, toSphereThree_ofSphereThree (hnp0 _)])
  have h0 : HasPushOffLinking C₀.curve (frameField G') 0 := by
    rw [hfield, hG]
    exact hasPushOffLinking_frameField_tubeFrame hfs hf.injective hfi hρ hρf hS hτf C₀ hC₀'
  obtain ⟨D, M, e, hD, hw, hCM, hmove⟩ := exists_blackboard_isLoopModel hG' hC₀ h0
  have hMk : M.IsKnot := hCM.numComponents_eq.symm.trans C₀.2
  have himm := M.isShadowImmersed hD.1.immersed (e 0)
  have hB := isFrameMap_blackboardFrame himm fun x x' h => (M.eq_imp _ _ _ _ h).2
  set γ := M.curve (e 0)
  -- turn the pattern and flatten it
  let z : ℝ → ℂ := fun u => Complex.exp (((-(π / 2) * u : ℝ) : ℂ) * Complex.I)
  have hz : ContDiff ℝ ∞ z := by
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)).mul contDiff_const)
  have hz1 : z 1 = -Complex.I := by
    simp only [z]
    rw [Complex.exp_ofReal_mul_I]
    simp
  have hcs : ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a →
      ContDiff ℝ ∞ (uncurry fun u t => DoublePattern.curve s (a u) t) := fun a ha =>
    (DoublePattern.contDiff_curve s).comp ((ha.comp contDiff_fst).prodMk contDiff_snd)
  have hG2 : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => blackboardFrame γ y.2.1 y.2.2 :=
    hB.contDiff.comp contDiff_snd
  have hflat0 : IsLoopModel (blackboardFrame γ) (DoublePattern.curve s 0) L₀ := by
    have hz0 : z 0 = 1 := by simp [z]
    have hm := hmove _ _ (isLoopPattern_startCurve hs0) hmod
    simpa [hz0] using IsLoopModel.of_family (G := fun _ => blackboardFrame γ)
      (P := fun u t => ((DoublePattern.curve s 0 t).1, z u * (DoublePattern.curve s 0 t).2)) hG2
      (((hcs _ contDiff_const).fst).prodMk ((hz.comp contDiff_fst).mul (hcs _ contDiff_const).snd))
      (fun _ _ => hB) (fun u _ => (isLoopPattern_curve hs0 (left_mem_Icc.2 zero_le_one)).mul_const
        (Complex.exp_ne_zero _))
      (by simp only [hz1]; exact hm)
  have hflat : IsLoopModel (blackboardFrame γ) (DoublePattern.curve s 1) L₀ := by
    simpa using IsLoopModel.of_family (G := fun _ => blackboardFrame γ)
      (P := fun u t => DoublePattern.curve s (1 - u) t) hG2 (hcs _ (contDiff_const.sub contDiff_id))
      (fun _ _ => hB)
      (fun u hu => isLoopPattern_curve hs0 ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      (by simpa using hflat0)
  obtain ⟨Kc, ψ, Φ, hclose, hev⟩ := exists_isProjectionOf_double hMk hD (e 0) σ
  rw [← hsσ] at hev
  have hP := (isLoopPattern_curve hs0 (right_mem_Icc.2 zero_le_one)).reparam Φ
  have hex := eventually_loopLink (G := fun _ => blackboardFrame γ)
    (P := fun _ t => (Φ.toFun (DoublePattern.curve s 1 t).1, (DoublePattern.curve s 1 t).2)) hG2
    (hP.contDiff.comp contDiff_snd) (fun _ _ => hB) (fun _ _ => hP)
  obtain ⟨ε, hε, hε', hε''⟩ :=
    (((isLoopModel_reparam_iff hB
      (isLoopPattern_curve hs0 (right_mem_Icc.2 zero_le_one)) Φ).2 hflat).and (hev.and hex)).exists
  obtain ⟨L', hL'⟩ := hε''.1 1 (by simp)
  obtain ⟨D', hD', hiso, hwr⟩ := hε' L' hL'
  exact ⟨D, Kc, ψ, σ, D', ⟨M, hCC₀.trans hCM.isIsotopicUnoriented, hD⟩, hw, hclose,
    ⟨L', (hKL.trans hKL₀).trans (hε L' hL').symm.isIsotopicUnoriented, hD'⟩, hiso, hwr⟩

end Canon
