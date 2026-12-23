/-
The orientation of a ring in a page.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.TurnedStrip
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.PairAnnulus
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.Sweep
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.TurnedBook
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Rings in a page

A ring embedded in a page of an open book, such that the page off its core reaches the binding, is a
twist annulus after a reflection if necessary.

## Main results

* `RefinedNotions.OpenBookClass.isTwistAnnulus_or`: the ring or its reflection is a twist annulus.
-/

open Set Function Filter Topology FurtherProofs.ContactClass
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {A : ℂ → M}

/-- The turns of a ring in the page are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_sweep (h : IsTurnedBook o T ρ H)
    (hA : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ A ring)
    (hm : MapsTo A ring ({q | ρ q = -1} \ L.carrier))
    (hi : ∀ z ∈ ring, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) A z)) {p : ℝ × ℂ} (hp : p.2 ∈ ring) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (sweep H A) p := by
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  have hU : IsOpen (e ⁻¹' ring) := isOpen_ring.preimage e.continuous
  have he : ∀ p, HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) e p (e : ℝ × ℝ →L[ℝ] ℂ) := fun p =>
    e.hasFDerivAt.hasMFDerivAt
  have h1 := HalfTwist.isLocalDiffeomorphAt_turnedStrip h.contMDiffAt_angle h.contMDiff h.isPageTurn
    (F := A ∘ e) hU (hA.comp e.contDiff.contMDiff.contMDiffOn fun _ h => h) (fun p hp => by
      have h2 :=
        ((hA.contMDiffAt (isOpen_ring.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
      rw [(h2.comp p (he p)).mfderiv]
      exact (hi _ hp).comp e.injective) (fun p hp => hm hp) (p := p) (by
      exact (congrArg (· ∈ ring) (Complex.equivRealProdCLM.symm_apply_apply p.2)).mpr hp)
  exact h1

open Module in
/-- A ring whose turns preserve the orientation is positive. -/
theorem orientation_eq_of_preservesAt (h : IsTurnedBook o T ρ H)
    (hA : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ A ring)
    (hm : MapsTo A ring ({q | ρ q = -1} \ L.carrier))
    (hi : ∀ z ∈ ring, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) A z)) {z : ℂ} (hz : z ∈ ring)
    (hP : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o (sweep H A) (0, z))
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (A z))}
    (h0 : b (finCongr finrank_euclideanSpace_fin.symm 0) = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) A z (1 : ℂ))
    (h1 : b (finCongr finrank_euclideanSpace_fin.symm 1) = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) A z Complex.I)
    (h2 : 0 < (conj (ρ (A z)) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (A z)
      (b (finCongr finrank_euclideanSpace_fin.symm 2)))).im) : b.orientation = o.toFun (A z) := by
  have hloc := isLocalDiffeomorphAt_sweep h hA hm hi (p := (0, z)) hz
  have hd := hloc.contMDiffAt.mdifferentiableAt (by simp)
  have hs0 : sweep H A (0, z) = A z := h.turn_zero _
  let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (sweep H A) (0, z)
  have hD : ∀ c : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) A z c = D (0, c) := fun c => by
    have h3 := mfderiv_comp_apply (f := fun w : ℂ => ((0 : ℝ), w)) z hd
      (hasFDerivAt_prodMk_right (0 : ℝ) z).differentiableAt.mdifferentiableAt c
    rw [mfderiv_eq_fderiv (f := fun w : ℂ => ((0 : ℝ), w)),
      (hasFDerivAt_prodMk_right (0 : ℝ) z).fderiv] at h3
    rw [← show sweep H A ∘ (fun w : ℂ => ((0 : ℝ), w)) = A from funext fun w => h.turn_zero _]
    exact h3
  obtain ⟨⟨a, w⟩, hw⟩ := (hloc.mfderivToContinuousLinearEquiv (by simp)).surjective
    (b (finCongr finrank_euclideanSpace_fin.symm 2))
  have hw' : D (a, w) = b (finCongr finrank_euclideanSpace_fin.symm 2) := hw
  have hO : IsOpen {p : ℝ × ℂ | p.2 ∈ ring} := isOpen_ring.preimage continuous_snd
  have ha : 0 < a := by
    have h3 := mfderiv_comp_apply (g := ρ) (0, z) (by
      rw [hs0]
      exact (h.contMDiffAt_angle _ (hm hz).2).mdifferentiableAt (by simp)) hd (a, w)
    have he : ρ ∘ sweep H A =ᶠ[𝓝 (0, z)] fun r => -(Circle.exp r.1 : ℂ) := by
      filter_upwards [hO.mem_nhds hz] with r hr
      refine (h.angle_turn r.1 (hm hr).2).trans ?_
      rw [show ρ (A r.2) = -1 from (hm hr).1, mul_neg, mul_one]
    have hexp : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ)) Complex.I ((0 : ℝ), z).1 := by
      simpa [Circle.coe_exp] using
        ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
    rw [he.mfderiv_eq, mfderiv_eq_fderiv,
      HasFDerivAt.fderiv (f := fun r : ℝ × ℂ => -(Circle.exp r.1 : ℂ))
        (hexp.neg.hasFDerivAt.comp ((0 : ℝ), z) hasFDerivAt_fst)] at h3
    have h4 : (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (A z)
        (b (finCongr finrank_euclideanSpace_fin.symm 2))) = a • -Complex.I := by
      rw [← hw', ← hs0]
      exact h3.symm
    rw [h4, show ρ (A z) = -1 from (hm hz).1] at h2
    simpa using h2
  have hcast : ∀ {x y : M}, x = y → ∀ {u v w : EuclideanSpace ℝ (Fin 3)},
      IsPositiveTriple o x u v w → IsPositiveTriple o y u v w := by
    rintro x _ rfl u v w h
    exact h
  refine IsPositiveTriple.orientation_eq ?_
  rw [h0, h1, hD, hD, ← hw']
  refine hcast hs0 (isPositiveTriple_of_preservesAt hP ?_)
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]
  simpa using ha

/-- A reflection of the plane reverses the orientation of its product with the line. -/
theorem preservesAt_conj (p : ℝ × ℂ) : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
    Manifold3.stdOrientationRealComplex).PreservesAt (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex) (fun p : ℝ × ℂ => (p.1, conj p.2)) p := by
  let D : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg (D := D)
    (show _ = Manifold3.stdOrientationRealComplex from rfl) rfl ?_ ?_
  · rw [mfderiv_eq_fderiv]
    exact D.hasFDerivAt.fderiv
  · have h1 := LinearMap.det_prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      Complex.conjAe.toLinearEquiv.toLinearMap
    rw [LinearMap.det_id, Complex.det_conjAe] at h1
    refine lt_of_eq_of_lt h1 (by norm_num)

/-- The ring is connected. -/
theorem isPreconnected_ring : IsPreconnected ring := by
  have h1 : ring = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
      (Ioo (1 / 2) 3 ×ˢ univ) := by
    ext z
    constructor
    · exact fun hz => ⟨(‖z‖, z.arg), ⟨hz, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
      have h2 : ‖(r : ℂ) * Complex.exp (t * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (le_trans (by norm_num) hr.1.le)]
      rwa [ring, mem_ofPred_eq, h2]
  rw [h1]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- **A ring in a page or its reflection is a twist annulus**, if the page off its core reaches the
binding. -/
theorem isTwistAnnulus_or (h : IsTurnedBook o T ρ H) (hA : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ A ring)
    (hj : InjOn A ring) (hm : MapsTo A ring ({q | ρ q = -1} \ L.carrier))
    (hi : ∀ z ∈ ring, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) A z))
    (hc : ∀ q ∈ ({q | ρ q = -1} \ L.carrier) \ A '' Metric.sphere 0 (3 / 2),
      (closure (connectedComponentIn (({q | ρ q = -1} \ L.carrier) \
        A '' Metric.sphere 0 (3 / 2)) q) ∩ L.carrier).Nonempty) :
    IsTwistAnnulus o L ρ A ∨ IsTwistAnnulus o L ρ (A ∘ conj) := by
  have hR : IsPreconnected (Prod.mk (0 : ℝ) '' ring) :=
    isPreconnected_ring.image _ (by fun_prop)
  have hloc : ∀ x ∈ Prod.mk (0 : ℝ) '' ring,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (sweep H A) x := by
    rintro _ ⟨z, hz, rfl⟩
    exact isLocalDiffeomorphAt_sweep h hA hm hi hz
  have h0 : (1 : ℂ) ∈ ring := by constructor <;> norm_num
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex) o
      ((hloc _ (mem_image_of_mem _ h0)).mfderivToContinuousLinearEquiv (by simp)).bijective with
    hP | hP
  · exact Or.inl {
      contMDiffOn := hA
      injOn := hj
      mapsTo := hm
      injective_mfderiv := fun z h1 h2 => hi z ⟨h1, h2⟩
      orientation_eq := fun z h1 h2 b h3 h4 h5 => orientation_eq_of_preservesAt h hA hm hi ⟨h1, h2⟩
        (hP.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) hR hloc (mem_image_of_mem _ h0)
          (mem_image_of_mem _ ⟨h1, h2⟩)) h3 h4 h5
      nonempty_closure_inter := hc }
  have hconj : ∀ z ∈ ring, conj z ∈ ring := fun z hz => by
    rwa [ring, mem_ofPred_eq, Complex.norm_conj]
  have hcd : ∀ z, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) conj z (Complex.conjCLE : ℂ →L[ℝ] ℂ) := fun z =>
    Complex.conjCLE.hasFDerivAt.hasMFDerivAt
  have hA' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (A ∘ conj) ring :=
    hA.comp Complex.conjCLE.contDiff.contMDiff.contMDiffOn hconj
  have hm' : MapsTo (A ∘ conj) ring ({q | ρ q = -1} \ L.carrier) := hm.comp hconj
  have hi' : ∀ z ∈ ring, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (A ∘ conj) z) := fun z hz => by
    have h2 := ((hA.contMDiffAt (isOpen_ring.mem_nhds (hconj z hz))).mdifferentiableAt
      (by simp)).hasMFDerivAt
    rw [(h2.comp z (hcd z)).mfderiv]
    exact (hi _ (hconj z hz)).comp Complex.conjCLE.injective
  have him : (A ∘ conj) '' Metric.sphere 0 (3 / 2) = A '' Metric.sphere 0 (3 / 2) := by
    rw [image_comp]
    congr 1
    exact (Complex.conjLIE.image_sphere 0 (3 / 2)).trans (by rw [map_zero])
  refine Or.inr {
      contMDiffOn := hA'
      injOn := hj.comp (star_injective.injOn) hconj
      mapsTo := hm'
      injective_mfderiv := fun z h1 h2 => hi' z ⟨h1, h2⟩
      orientation_eq := fun z h1 h2 b h3 h4 h5 => orientation_eq_of_preservesAt h hA' hm' hi'
        ⟨h1, h2⟩ ?_ h3 h4 h5
      nonempty_closure_inter := by rwa [him] }
  have hz : (0, conj z) ∈ Prod.mk (0 : ℝ) '' ring := mem_image_of_mem _ (hconj z ⟨h1, h2⟩)
  exact Manifold.Orientation.PreservesAt.comp (f := fun p : ℝ × ℂ => (p.1, conj p.2)) (x := (0, z))
    (Manifold.Orientation.preservesAt_neg_left_iff.2 (hP.of_isPreconnected_of_isLocalDiffeomorphAt
      (by simp) hR hloc (mem_image_of_mem _ h0) hz)) (preservesAt_conj _)
    ((hloc _ hz).contMDiffAt.mdifferentiableAt (by simp))
    (differentiableAt_fst.prodMk (Complex.conjCLE.differentiableAt.comp _
      differentiableAt_snd)).mdifferentiableAt

end RefinedNotions.OpenBookClass
