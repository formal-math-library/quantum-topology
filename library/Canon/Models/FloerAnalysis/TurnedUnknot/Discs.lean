/-
The discs of the diagram of the outgoing end of the zero-framed unknot.
-/
import Canon.FloerAnalysis.TurnedUnknot.Diagrams
import Canon.Lemmas.FloerTheory.SphereCircleVertex.Witnesses.Bigons
import Canon.Lemmas.HeegaardFloer.Conjugation.Triangle
import Canon.Models.FurtherNotions.GenusOneTriangles.FingerDiscs

/-!
# Discs of the diagrams of the zero-framed unknot

An antiholomorphic map of the torus carries the meridian and the sine wave over it to the finger of
the meridian and the meridian.  So these have two crossings, two bigons lead from the first to the
second, and for the complex structure no disc is counted.  The finger and the longitude have
constant discs.

## Main definitions

* `FloerAnalysis.TurnedUnknot.lowCorner`: the second crossing of the finger and the meridian.

## Main results

* `FloerAnalysis.TurnedUnknot.eq_lowerThetaCorner_or_eq_lowCorner`: the crossings.
* `FloerAnalysis.TurnedUnknot.exists_bigonClasses`: the classes of the two bigons.
* `FloerAnalysis.TurnedUnknot.levelCount_side`: no disc is counted.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer HeegaardFloer.Conjugation
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.FingerTriangle
open FloerTheory.SphereCircleVertex
open FloerAnalysis.SineBigon (wave upperGen lowerGen bigonClass reflectClass mem_range_flat
  mem_range_wave)

noncomputable section

namespace FloerAnalysis.TurnedUnknot

/-- The reflection `(x, y) ↦ (π / 2 - x, π + y)` of the torus. -/
def reflection : AngleTorus ≃ₜ AngleTorus where
  toFun q := AngleTorus.mk (Circle.exp (π / 2) * q.1⁻¹) (Circle.exp π * q.2)
  invFun q := AngleTorus.mk (Circle.exp (π / 2) * q.1⁻¹) ((Circle.exp π)⁻¹ * q.2)
  left_inv q := Prod.ext (by
    show Circle.exp (π / 2) * (Circle.exp (π / 2) * q.1⁻¹)⁻¹ = q.1
    rw [mul_inv, inv_inv, mul_inv_cancel_left]) (inv_mul_cancel_left (Circle.exp π) q.2)
  right_inv q := Prod.ext (by
    show Circle.exp (π / 2) * (Circle.exp (π / 2) * q.1⁻¹)⁻¹ = q.1
    rw [mul_inv, inv_inv, mul_inv_cancel_left]) (mul_inv_cancel_left (Circle.exp π) q.2)
  continuous_toFun := AngleTorus.continuous_mk (continuous_const.mul AngleTorus.continuous_fst.inv)
    (continuous_const.mul AngleTorus.continuous_snd)
  continuous_invFun := AngleTorus.continuous_mk
    (continuous_const.mul AngleTorus.continuous_fst.inv)
    (continuous_const.mul AngleTorus.continuous_snd)

/-- It is antiholomorphic. -/
theorem isAntiBiholomorphic_reflection : IsAntiBiholomorphic reflection := by
  refine isAntiBiholomorphic_of_isChartLinear (neg_ne_zero.2 one_ne_zero)
    ⟨reflection.continuous, fun p w hw => ?_⟩
  obtain ⟨h1, h2⟩ := TorusSymmetries.mem_Ioo_of_mem_target hw
  rw [AngleTorus.chart_symm_apply, AngleTorus.chart_apply]
  change ((AngleTorus.angleChart (Circle.exp (π / 2) * p.1⁻¹)
        (Circle.exp (π / 2) * (p.1 * Circle.exp w.re)⁻¹) : ℝ) : ℂ) +
    ((AngleTorus.angleChart (Circle.exp π * p.2)
      (Circle.exp π * (p.2 * Circle.exp w.im)) : ℝ) : ℂ) * Complex.I = _
  rw [← mul_assoc (Circle.exp π), AngleTorus.angleChart_mul_exp _ h2.1 h2.2, mul_inv,
    ← Circle.exp_neg, ← mul_assoc, AngleTorus.angleChart_mul_exp _ (by linarith [h1.2])
      (by linarith [h1.1])]
  apply Complex.ext <;> simp

/-- It carries the meridian and the wave to the meridian and its finger. -/
theorem isConjugateCurves_reflection :
    IsConjugateCurves reflection (range ∘ TorusSlopes.flat) (range ∘ wave 1) (range ∘ finger')
      (range ∘ lowerCircle) := by
  have hsurj : Function.Surjective fun u : Circle => Circle.exp (π / 2) * u⁻¹ := fun v =>
    ⟨(Circle.exp (π / 2))⁻¹⁻¹ * v⁻¹, by simp⟩
  refine ⟨isAntiBiholomorphic_reflection, ⟨Equiv.refl _, fun k => ?_⟩, ⟨Equiv.refl _, fun k => ?_⟩,
    isClosed_flat_wave.1, isClosed_flat_wave.2,
    fun i j e => absurd (Subsingleton.elim i j) e, fun i j e => absurd (Subsingleton.elim i j) e⟩
  · show range (finger' k) = reflection '' range (wave 1 k)
    rw [← range_comp, ← hsurj.range_comp (finger' k)]
    refine congrArg range (funext fun u => Prod.ext rfl ?_)
    show Circle.exp (fingerHeight 1 ((Circle.exp (π / 2) * u⁻¹ : Circle) : ℂ)) =
      Circle.exp π * Circle.exp (1 * (u : ℂ).im)
    rw [← Circle.exp_add, fingerHeight, one_mul, one_mul]
    congr 2
    simp [Circle.coe_exp]
  · show range (lowerCircle k) = reflection '' range (TorusSlopes.flat k)
    rw [← range_comp, ← hsurj.range_comp (lowerCircle k)]
    exact congrArg range (funext fun u => Prod.ext rfl (mul_one (Circle.exp π)).symm)

/-- It carries the basepoint outside the bigons to the basepoint. -/
theorem reflection_antipode : reflection antipode = swap point := by
  refine Prod.ext ?_ ?_
  · show Circle.exp (π / 2) * (Circle.exp π)⁻¹ = Circle.exp (-(π / 2))
    rw [← Circle.exp_neg, ← Circle.exp_add]
    congr 1
    ring
  · show Circle.exp π * Circle.exp π = 1
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]

/-- The second crossing of the finger and the meridian, at the angle `-π / 2`. -/
def lowCorner : SymmetricProductSpace AngleTorus 1 := symHomeomorph reflection 1 lowerGen.1

/-- The first crossing is the image of the one of the wave at the angle `0`. -/
theorem symHomeomorph_upperGen : symHomeomorph reflection 1 upperGen.1 = lowerThetaCorner := by
  refine (symHomeomorph_mk _ _).trans (congrArg SymmetricProductSpace.mk (funext fun _ =>
    Prod.ext ?_ ?_))
  · show Circle.exp (π / 2) * (Circle.exp 0)⁻¹ = Circle.exp (π / 2)
    rw [Circle.exp_zero, inv_one, mul_one]
  · exact mul_one (Circle.exp π)

/-- **The crossings** of the finger and the meridian. -/
theorem eq_lowerThetaCorner_or_eq_lowCorner {x : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus (range ∘ finger') ∩ torus (range ∘ lowerCircle)) :
    x = lowerThetaCorner ∨ x = lowCorner := by
  obtain ⟨y, hy⟩ := isConjugateCurves_reflection.generatorEquiv.surjective ⟨x, hx⟩
  have e : symHomeomorph reflection 1 y.1 = x := congrArg Subtype.val hy
  rcases SineBigon.eq_upperGen_or_eq_lowerGen y with rfl | rfl
  · exact Or.inl (e.symm.trans symHomeomorph_upperGen)
  · exact Or.inr e.symm

/-- They differ. -/
theorem lowCorner_ne : lowCorner ≠ lowerThetaCorner := fun h => SineBigon.upperGen_ne_lowerGen
  (Subtype.ext ((symHomeomorph reflection 1).injective (symHomeomorph_upperGen.trans h.symm)))

/-- The second one is a crossing. -/
theorem lowCorner_mem : lowCorner ∈ torus (range ∘ finger') ∩ torus (range ∘ lowerCircle) :=
  (isConjugateCurves_reflection.generatorEquiv lowerGen).2

/-- **No disc of the finger and the meridian is counted** for the complex structure. -/
theorem levelCount_side {x y : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus (range ∘ finger') ∩ torus (range ∘ lowerCircle))
    (hy : y ∈ torus (range ∘ finger') ∩ torus (range ∘ lowerCircle)) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ finger') (range ∘ lowerCircle) (swap point)
      (complexStructurePath (SymmetricProductSpace AngleTorus 1)) x y n = 0 := by
  have H := isConjugateCurves_reflection
  have hJ : IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ)
      (complexStructurePath (SymmetricProductSpace AngleTorus 1)) :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  obtain ⟨x, rfl⟩ : ∃ x', (H.generatorEquiv x').1 = x :=
    ⟨H.generatorEquiv.symm ⟨x, hx⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨y, rfl⟩ : ∃ y', (H.generatorEquiv y').1 = y :=
    ⟨H.generatorEquiv.symm ⟨y, hy⟩, by rw [Equiv.apply_symm_apply]⟩
  rw [← reflection_antipode]
  refine (levelCount_symHomeomorph H antipode hJ hJ (intertwinesConjugate_smulI H.anti) x.1 y.1
    n).trans (Eq.trans ?_ (SineBigon.levelCount_eq_zero x y n))
  unfold levelCount
  exact if_congr Iff.rfl rfl (congrArg (diskCount _ _ _ _ x.1 y.1) (funext fun φ =>
    propext (and_congr Iff.rfl (forall_congr' fun k =>
      iff_congr (hasClassMultiplicity_antipode_iff φ k) Iff.rfl))))

/-- It carries the points off the curves to points off the curves. -/
theorem reflection_mem_offCurves {q : AngleTorus} :
    reflection q ∈ offCurves (range ∘ finger') (range ∘ lowerCircle) ↔
      q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1) := by
  have H := isConjugateCurves_reflection
  obtain ⟨σ, hσ⟩ := H.lower
  obtain ⟨τ, hτ⟩ := H.upper
  refine not_congr (or_comm.trans (or_congr ?_ ?_)) <;>
    refine mem_iUnion.trans ((exists_congr fun k => ?_).trans mem_iUnion.symm)
  · rw [hτ, Subsingleton.elim (α := Fin 1) (τ k) k]
    exact reflection.injective.mem_set_image
  · rw [hσ, Subsingleton.elim (α := Fin 1) (σ k) k]
    exact reflection.injective.mem_set_image

/-- **The classes of the two bigons** lead from the first crossing to the second, have no negative
multiplicity and differ at a point off the longitude. -/
theorem exists_bigonClasses :
    ∃ (φ : Bool → WhitneyClass (torus (range ∘ finger')) (torus (range ∘ lowerCircle))
        lowerThetaCorner lowCorner) (f : Bool → AngleTorus → ℤ),
      (∀ b, ∀ p ∈ offCurves (range ∘ finger') (range ∘ lowerCircle), 0 ≤ f b p ∧
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ finger') (range ∘ lowerCircle) p
          (φ b) (f b p)) ∧
      ∃ p ∈ offCurves (range ∘ finger') (range ∘ lowerCircle), (∀ k, p ∉ range (upperCircle k)) ∧
        f true p ≠ f false p := by
  have H := isConjugateCurves_reflection
  obtain ⟨f, hf, hf'⟩ := exists_domain_upper
  obtain ⟨g, hg, hg'⟩ := exists_domain_lower
  obtain ⟨⟨q, hq, hqu⟩, -⟩ := exists_mem_regions
  let c : Bool → WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
    upperGen.1 lowerGen.1 := fun b => bif b then bigonClass else reflectClass bigonClass
  have key : ∀ b, ∀ p ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1),
      0 ≤ (bif b then f else g) p ∧ HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ TorusSlopes.flat) (range ∘ wave 1) p (c b) ((bif b then f else g) p) :=
    fun b p hp => by
      cases b
      · refine ⟨?_, (hg p hp _).2 rfl⟩
        by_cases h : p ∈ lowerRegion
        exacts [((hg' p hp).1 h).ge.trans' zero_le_one, ((hg' p hp).2 h).ge]
      · refine ⟨?_, (hf p hp _).2 rfl⟩
        by_cases h : p ∈ upperRegion
        exacts [((hf' p hp).1 h).ge.trans' zero_le_one, ((hf' p hp).2 h).ge]
  rw [← symHomeomorph_upperGen]
  refine ⟨fun b => H.classEquiv _ _ (c b), fun b => (bif b then f else g) ∘ reflection.symm,
    fun b p hp => ?_, reflection q, reflection_mem_offCurves.2 hq, fun k => ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := reflection.surjective p
    obtain ⟨h0, h1⟩ := key b p (reflection_mem_offCurves.1 hp)
    simp only [Function.comp_apply, reflection.symm_apply_apply]
    exact ⟨h0, (hasClassMultiplicity_classEquiv_iff H p _ _).2 h1⟩
  · rintro ⟨u, hu⟩
    have h1 : Circle.exp π * q.1 = Circle.exp (π / 2) :=
      (mul_inv_eq_iff_eq_mul.1 (congrArg Prod.fst hu).symm).symm
    have h3 : 0 < (q.1 : ℂ).im := hqu.1.trans hqu.2
    have h4 := congrArg (fun u : Circle => (u : ℂ).im) h1
    simp [Circle.coe_exp] at h4
    linarith
  · simp only [Function.comp_apply, reflection.symm_apply_apply, cond_true, cond_false]
    rw [(hf' q hq).1 hqu, (hg' q hq).2 (disjoint_left.1 disjoint_regions hqu)]
    exact one_ne_zero

end FloerAnalysis.TurnedUnknot

end
