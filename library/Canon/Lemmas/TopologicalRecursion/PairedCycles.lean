/-
Symplectic bases of cycles from smooth closed curves that cross in pairs.
-/
import Canon.Lemmas.FurtherTheory.LogCurve.Marking
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.IntersectionForm
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Hyperbolic.FigureEightShapes
import Canon.Lemmas.Links2.Surface.PairedCurves
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension
import Canon.Lemmas.Surface.CurveIntersection.ClosedForm
import Canon.Lemmas.Surface.CurveIntersection.Form

/-!
# Cycles that cross in pairs

On a compact connected Riemann surface of genus `g` let `2 g` smoothly embedded closed curves cross
in pairs.  After the reversal of some of them they are the cycles of
`TopologicalRecursion.IsMarking`, and their classes are a basis of the first homology with the
standard symplectic matrix.

## Main results

* `TopologicalRecursion.MarkingClasses.isMarking_of_isPairedCurves`: the cycles.
* `TopologicalRecursion.MarkingClasses.apply_curveClass_of_isPairedCurves`: their intersection
  numbers.
* `TopologicalRecursion.MarkingClasses.exists_basis_of_symplectic`: vectors with these numbers are a
  basis.
-/

open Set Function Module AlgebraicTopology StableMappingClass.Moduli
open StandardForms.Blanchfield (curveClass)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace TopologicalRecursion.MarkingClasses

/-- Vectors of a free module with the standard symplectic Gram matrix, as many as its rank, are a
basis. -/
theorem exists_basis_of_symplectic {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {g : ℕ} (e : Basis (Fin g ⊕ Fin g) R V) (Q : LinearMap.BilinForm R V) {v : Fin g ⊕ Fin g → V}
    (hv : ∀ i j, Q (v i) (v j) = -Matrix.J (Fin g) R i j) :
    ∃ b : Basis (Fin g ⊕ Fin g) R V, ⇑b = v := by
  let T := e.constr R v
  have h : LinearMap.BilinForm.toMatrix e (Q.comp T T) = (Matrix.J (Fin g) R).transpose := by
    rw [Matrix.J_transpose]
    ext i j
    simp [T, hv]
  have hT : IsUnit (LinearMap.toMatrix e e T).det := by
    have h1 := congrArg Matrix.det (h.symm.trans (LinearMap.BilinForm.toMatrix_comp e e Q T T))
    rw [Matrix.det_mul, Matrix.det_transpose] at h1
    exact isUnit_of_mul_isUnit_right (h1 ▸ Matrix.isUnit_det_J (Fin g) R)
  exact ⟨e.map (LinearEquiv.ofIsUnitDet hT), funext fun i => by simp [T]⟩

section Velocity

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The velocity of a closed curve read on the interval `[0, 1]`. -/
theorem velocity_comp_circleExp {c : Circle → X}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) (t : ℝ) :
    velocity (fun t => c (Circle.exp (2 * π * t))) t =
      2 * π * HeegaardFloer.velocity c (Circle.exp (2 * π * t)) := by
  have h1 := HeegaardFloer.CurveFamily.hasDerivAt_velocity hc (2 * π * t)
  have h2 := h1.scomp t ((hasDerivAt_id t).const_mul (2 * π))
  exact (HasDerivAt.deriv h2).trans (by simp)

variable [CompactSpace X] [ConnectedSpace X] {g : ℕ} {c : Fin g ⊕ Fin g → C(Circle, X)}

/-- Curves which cross in pairs, and positively, are a symplectic basis of cycles. -/
theorem isMarking_of_isPairedCurves (hc : Surface.IsPairedCurves 𝓘(ℝ, ℂ) c)
    (hpos : ∀ k s t, c (.inl k) s = c (.inr k) t →
      0 < (conj (HeegaardFloer.velocity (c (.inl k)) s) *
        HeegaardFloer.velocity (c (.inr k)) t).im) (hg : Surface.genus X = g) :
    IsMarking (fun k t => c (.inl k) (Circle.exp (2 * π * t)))
      fun k t => c (.inr k) (Circle.exp (2 * π * t)) := by
  have hsm : ∀ x, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c x (Circle.exp θ) := fun x =>
    (hc.contMDiff x).of_le (by simp)
  have hloop : ∀ x, RiemannSurface.IsSimpleLoop fun t => c x (Circle.exp (2 * π * t)) := fun x =>
    { periodic := fun t => by simp [mul_add, Circle.exp_add]
      contMDiff := (hsm x).comp (contDiff_const.mul contDiff_id).contMDiff
      injOn := fun s hs t ht h => by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc.injective x h)
        have h1 : s = t + m := mul_left_cancel₀ (by positivity : 2 * π ≠ 0) (by linarith)
        have h2 : (m : ℝ) < 1 := by linarith [hs.2, ht.1]
        have h3 : (-1 : ℝ) < m := by linarith [hs.1, ht.2]
        obtain rfl : m = 0 := by
          have h4 : m < 1 := by exact_mod_cast h2
          have h5 : -1 < m := by exact_mod_cast h3
          omega
        simpa using h1 }
  have hdis : ∀ x y, Sum.elim id id x ≠ Sum.elim id id y →
      Disjoint (range fun t => c x (Circle.exp (2 * π * t)))
        (range fun t => c y (Circle.exp (2 * π * t))) := fun x y h => by
    rw [disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hc.disjoint x y h _ _ ht.symm
  refine FurtherTheory.Marking.isMarking_iff.2 ⟨
    { isSimpleLoop_A := fun k => hloop _
      isSimpleLoop_B := fun k => hloop _
      disjoint_A_A := fun i j h => hdis _ _ h
      disjoint_B_B := fun i j h => hdis _ _ h
      disjoint_A_B := fun i j h => hdis _ _ h
      exists_crossing := fun k => by
        obtain ⟨s, t, h, -⟩ := hc.cross k
        refine ⟨s / (2 * π), t / (2 * π), ?_⟩
        simpa [mul_div_cancel₀, Real.pi_ne_zero] using h
      crossing_unique := fun k s t s' t' h h' => by
        obtain ⟨u, v, -, h0, -⟩ := hc.cross k
        exact congrArg _ ((h0 _ _ h).1.trans (h0 _ _ h').1.symm)
      isPositiveCrossing := fun k s t h => ⟨h, ?_⟩ }, (finrank_holomorphicOneForms X).trans hg⟩
  have h1 : 0 < (conj (velocity (fun t => c (.inl k) (Circle.exp (2 * π * t))) s) *
      velocity (fun t => c (.inr k) (Circle.exp (2 * π * t))) t).im := by
    rw [velocity_comp_circleExp (hsm _), velocity_comp_circleExp (hsm _)]
    have h2 := hpos k _ _ h
    have h3 : ∀ v w : ℂ, conj (2 * π * v) * (2 * π * w) =
        ((2 * π) ^ 2 : ℝ) * (conj v * w) := fun v w => by
      simp only [map_mul, Complex.conj_ofReal, map_ofNat]
      push_cast
      ring
    rw [h3, Complex.im_ofReal_mul]
    positivity
  rwa [velocity, velocity, ← h] at h1

omit [CompactSpace X] [ConnectedSpace X] in
/-- The velocity of a closed curve in terms of its angle. -/
theorem velocity_circleExp {c : C(Circle, X)}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ)) (θ : ℝ) :
    HeegaardFloer.velocity c (Circle.exp θ) = Surface.circleVelocity 𝓘(ℝ, ℂ) c θ :=
  (FloerAnalysis.RegionIndex.curveVelocity_comp_exp (hc.of_le (by simp)) θ).symm

omit [CompactSpace X] [ConnectedSpace X] in
/-- Of two curves which cross in one point one may be reversed such that they cross positively. -/
theorem exists_isPairedCurves_pos (hc : Surface.IsPairedCurves 𝓘(ℝ, ℂ) c) :
    ∃ c' : Fin g ⊕ Fin g → C(Circle, X), Surface.IsPairedCurves 𝓘(ℝ, ℂ) c' ∧
      ∀ k s t, c' (.inl k) s = c' (.inr k) t →
        0 < (conj (HeegaardFloer.velocity (c' (.inl k)) s) *
          HeegaardFloer.velocity (c' (.inr k)) t).im := by
  classical
  choose s t hst h0 hli using hc.cross
  have hne : ∀ k, (conj (HeegaardFloer.velocity (c (.inl k)) (Circle.exp (s k))) *
      HeegaardFloer.velocity (c (.inr k)) (Circle.exp (t k))).im ≠ 0 := fun k h => by
    rw [velocity_circleExp (hc.contMDiff _), velocity_circleExp (hc.contMDiff _)] at h
    refine (Hyperbolic.FigureEightShapes.linearIndependent_pair_iff_det_ne_zero _ _).1 (hli k) ?_
    simpa [sub_eq_add_neg] using h
  let r : C(Circle, Circle) := ⟨fun z => z⁻¹, continuous_inv⟩
  let c' : Fin g ⊕ Fin g → C(Circle, X) := Sum.elim (fun k => c (.inl k)) fun k =>
    if 0 < (conj (HeegaardFloer.velocity (c (.inl k)) (Circle.exp (s k))) *
      HeegaardFloer.velocity (c (.inr k)) (Circle.exp (t k))).im then c (.inr k)
    else (c (.inr k)).comp r
  have he : ∀ k, ¬ 0 < (conj (HeegaardFloer.velocity (c (.inl k)) (Circle.exp (s k))) *
      HeegaardFloer.velocity (c (.inr k)) (Circle.exp (t k))).im → ∀ z,
      c' (.inr k) z = c (.inr k) z⁻¹ := fun k h z => by
    simp only [c', Sum.elim_inr, if_neg h]
    rfl
  have hc' : Surface.IsPairedCurves 𝓘(ℝ, ℂ) c' := hc.of_inv <| by
    rintro (k | k)
    · exact .inl rfl
    · exact (em _).imp (fun h => if_pos h) (he k)
  refine ⟨c', hc', fun k z w hzw => ?_⟩
  by_cases h : 0 < (conj (HeegaardFloer.velocity (c (.inl k)) (Circle.exp (s k))) *
      HeegaardFloer.velocity (c (.inr k)) (Circle.exp (t k))).im
  · have e : c' (.inr k) = c (.inr k) := if_pos h
    rw [e] at hzw ⊢
    obtain ⟨rfl, rfl⟩ := h0 k z w hzw
    exact h
  · obtain ⟨rfl, h2⟩ := h0 k z w⁻¹ (hzw.trans (he k h w))
    obtain rfl : w = Circle.exp (-t k) := by rw [Circle.exp_neg, ← h2, inv_inv]
    rw [velocity_circleExp (hc'.contMDiff (.inr k)), Surface.circleVelocity_inv (hc.contMDiff _)
      (he k h), neg_neg, ← velocity_circleExp (hc.contMDiff _), mul_neg, Complex.neg_im,
      Left.neg_pos_iff]
    exact (not_lt.1 h).lt_of_ne (hne k)

end Velocity

section Classes

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {g : ℕ}
  {o : Manifold.Orientation 𝓘(ℝ, ℂ) X} {c : Fin g ⊕ Fin g → C(Circle, X)}

/-- **Intersection numbers.** The classes of curves which cross in pairs, and positively, have the
standard symplectic matrix. -/
theorem apply_curveClass_of_isPairedCurves (hX : Surface.IsOfType X g 0 0)
    (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    (hc : Surface.IsPairedCurves 𝓘(ℝ, ℂ) c)
    (hpos : ∀ k s t, c (.inl k) s = c (.inr k) t →
      0 < (conj (HeegaardFloer.velocity (c (.inl k)) s) *
        HeegaardFloer.velocity (c (.inr k)) t).im) (x y : Fin g ⊕ Fin g) :
    Q (curveClass (c x)) (curveClass (c y)) = -Matrix.J (Fin g) ℤ x y := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real X
  have hemb : ∀ x, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c x) := fun x =>
    (Published2.SymplecticSystem.isSmoothEmbedding_iff fun _ =>
      BoundarylessManifold.isInteriorPoint).2
        ⟨hc.contMDiff x, hc.velocity_ne_zero x, hc.injective x⟩
  have hdis : ∀ x y, Sum.elim id id x ≠ Sum.elim id id y →
      Q (curveClass (c x)) (curveClass (c y)) = 0 := fun x y h => by
    refine (Surface.CurveIntersection.apply_curveClass_curveClass hX ho hQ (hemb x) (hemb y)
      fun s t hst => (hc.disjoint x y h s t hst).elim).trans ?_
    refine FloerTheory.AbsoluteGrading.algebraicIntersection_eq_zero_of_disjoint ?_
    rw [disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hc.disjoint x y h _ _ ht.symm
  have hself : ∀ v, Q v v = 0 := Surface.CurveIntersection.apply_self hQ
  have hpair : ∀ k, Q (curveClass (c (.inl k))) (curveClass (c (.inr k))) = 1 := fun k => by
    have h1 : ∀ s t, c (.inl k) s = c (.inr k) t →
        FloerAnalysis.crossingSign (c (.inl k)) (c (.inr k)) s t = 1 := fun s t h => by
      rw [FloerAnalysis.crossingSign, sign_pos (hpos k s t h)]
      rfl
    refine (Surface.CurveIntersection.apply_curveClass_curveClass hX ho hQ (hemb _) (hemb _)
      fun s t hst => by rw [h1 s t hst]; exact one_ne_zero).trans ?_
    obtain ⟨s, t, hst, h0, -⟩ := hc.cross k
    rw [FloerAnalysis.algebraicIntersection, show {p : Circle × Circle | c (.inl k) p.1 =
      c (.inr k) p.2} = {(Circle.exp s, Circle.exp t)} from ?_, finsum_mem_singleton, h1 _ _ hst]
    ext p
    refine ⟨fun hp => Prod.ext (h0 _ _ hp).1 (h0 _ _ hp).2, ?_⟩
    rintro rfl
    exact hst
  have hanti : ∀ v w, Q v w = -Q w v := fun v w => by
    have h := hself (v + w)
    simp only [map_add, LinearMap.add_apply, hself] at h
    linarith
  have hJ : ∀ i j, Q (curveClass (c (.inl i))) (curveClass (c (.inr j))) =
      (1 : Matrix (Fin g) (Fin g) ℤ) i j := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · rw [hpair, Matrix.one_apply_eq]
    · rw [hdis (.inl i) (.inr j) hij, Matrix.one_apply_ne hij]
  have hz : ∀ x y, (x = y ∨ Sum.elim id id x ≠ Sum.elim id id y) →
      Q (curveClass (c x)) (curveClass (c y)) = 0 := fun x y h =>
    h.elim (fun h => h ▸ hself _) (hdis x y)
  rcases x with i | i <;> rcases y with j | j
  · rw [hz _ _ ((eq_or_ne i j).imp (congrArg _) id)]
    simp [Matrix.J]
  · rw [hJ]
    simp [Matrix.J]
  · rw [hanti, hJ]
    simp [Matrix.J, Matrix.one_apply, eq_comm]
  · rw [hz _ _ ((eq_or_ne i j).imp (congrArg _) id)]
    simp [Matrix.J]

end Classes

end TopologicalRecursion.MarkingClasses
