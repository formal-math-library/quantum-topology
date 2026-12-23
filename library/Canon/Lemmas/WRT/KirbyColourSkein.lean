/-
The Kirby colour in the skein module of the solid torus.
-/
import Canon.Lemmas.PlanarDomain.Polar
import Canon.Lemmas.QuantumRep.Plane
import Canon.Lemmas.Skein.ChartCircle
import Canon.Lemmas.Skein.ChebyshevFrobenius.Generators
import Canon.Lemmas.Skein.ComplexPlaneBracket
import Canon.Skein.SolidTorusStacking
import Canon.WRT.KirbyColor

/-!
# The Kirby colour in the skein module of the solid torus

The skein module at `A` of the solid torus is the ring of polynomials in the core.  In it the Kirby
colour of level `r` is the sum of the elements `⟨e_i⟩ e_i` with `i ≤ r - 2`, where `⟨e_i⟩` is the
Kauffman bracket of the unknot with framing zero that is coloured by `e_i`.

## Main results

* `WRT.exists_bracket_map_aeval_annulusCoreClass`: the bracket of a coloured unknot.
* `WRT.exists_annulusPolynomialEquiv_symm_kirbyColor`: the Kirby colour.
-/

open Function Polynomial Skein
open scoped Manifold ContDiff

noncomputable section

namespace WRT

/-- For every orientation of the plane the annulus has an orientation-preserving embedding in the
plane that takes its core to the unit circle. -/
theorem exists_planar_annulus (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    ∃ f : Circle × ℝ → ℂ, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ f ∧ Injective f ∧
      annulusOrientation.Preserves o f ∧ ∀ a : Circle, f (a, 0) = a := by
  let f : Circle × ℝ → ℂ := fun x => (Real.exp x.2 : ℝ) * (x.1 : ℂ)
  let g : ℂ → Circle × ℝ := fun z => (PlanarDomain.dir z, Real.log ‖z‖)
  have hgf : LeftInverse g f := fun x => Prod.ext (PlanarDomain.dir_mul_coe (Real.exp_pos _) _) (by
    simp only [g, f, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      Real.abs_exp, Real.log_exp])
  have hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ f :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      ((((Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).contMDiff (n := ∞)).comp
        contMDiff_snd).prodMk_space (PlanarDomain.contMDiff_coe_circle.comp contMDiff_fst))
  have hbij : ∀ x, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) f x) := fun x => by
    have hx : f x ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') x.1.coe_ne_zero
    refine QuantumRep.bijective_mfderiv_of_leftInverse (g := g) hgf ?_
      (hf.mdifferentiableAt (by simp)) (((PlanarDomain.contMDiffAt_dir hx).prodMk
        ((contDiffAt_norm ℝ hx).log (norm_ne_zero_iff.2 hx)).contMDiffAt).mdifferentiableAt
          (by simp))
    rw [finrank_annulusModel, Complex.finrank_real_complex]
  have hloc : ∀ {o' : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ}, annulusOrientation.PreservesAt o' f (1, 0) →
      annulusOrientation.Preserves o' f := fun h x =>
    h.of_isPreconnected isPreconnected_univ (fun y _ => (hf y).of_le (by simp)) (fun y _ => hbij y)
      (Set.mem_univ _) (Set.mem_univ x)
  rcases Manifold.Orientation.preservesAt_or_neg annulusOrientation o (hbij (1, 0)) with h | h
  · exact ⟨f, hf, hgf.injective, hloc h, fun a => by simp [f]⟩
  · have hn : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map (id : Circle → Circle) (Neg.neg : ℝ → ℝ)) :=
      contMDiff_id.prodMap contDiff_neg.contMDiff
    have hno : annulusOrientation.Preserves (-annulusOrientation)
        (Prod.map (id : Circle → Circle) (Neg.neg : ℝ → ℝ)) := by
      have h1 : Manifold3.realLine.Preserves (-Manifold3.realLine) (Neg.neg : ℝ → ℝ) := fun t =>
        Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg t)
          (by norm_num) _
      have h2 := (Manifold.Orientation.Preserves.id Surface.circleOrientation).prodMap h1
        mdifferentiable_id differentiable_neg.mdifferentiable
      rwa [Manifold.Orientation.prod_neg] at h2
    refine ⟨f ∘ Prod.map id Neg.neg, hf.comp hn, hgf.injective.comp
      (injective_id.prodMap neg_injective), fun x => ?_, fun a => by simp [f]⟩
    have h1 := (hloc h (Prod.map id Neg.neg x)).neg_neg
    rw [Manifold.Orientation.neg_neg] at h1
    exact h1.comp (hno x) (hf.mdifferentiableAt (by simp)) (hn.mdifferentiableAt (by simp))

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- **The bracket of a coloured unknot.**  The solid torus has an orientation-preserving embedding
`j` in `ℝ³` that takes the core to the unit circle of the plane, with the framing zero, and the
bracket of the image of a polynomial `P` in the core is the value of `P` at `-A² - A⁻²`. -/
theorem exists_bracket_map_aeval_annulusCoreClass :
    ∃ j : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j ∧ Injective j ∧
      (thickenedOrientation annulusOrientation).Preserves (Manifold.Orientation.euclidean 3) j ∧
      (∀ (a : Circle) t, j ((a, 0), t) = !₂[(a : ℂ).re, (a : ℂ).im, t]) ∧
      ∀ P : R[X], SkeinModule.bracket A (SkeinModule.map (thickenedOrientation annulusOrientation)
        (Manifold.Orientation.euclidean 3) R A j (aeval (annulusCoreClass R A) P)) =
          P.eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) := by
  obtain ⟨o, ho⟩ := ComplexPlane.exists_orientation_preserves
  obtain ⟨f, hf, hinj, hfo, h0⟩ := exists_planar_annulus o
  have hF := contMDiff_prodMap_id hf
  have hFi := hinj.prodMap (injective_id (α := ℝ))
  have hFo := preserves_prodMap_id_of_contMDiff hf hfo
  refine ⟨ComplexPlane.toSpace ∘ Prod.map f id, ComplexPlane.contMDiff_toSpace.comp hF,
    ComplexPlane.injective_toSpace.comp hFi, fun x => (ho _).comp (hFo x)
      (ComplexPlane.contMDiff_toSpace.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp)),
    fun a t => ?_, fun P => ?_⟩
  · show joinEuclidean (ComplexPlane.toPlane (f (a, 0)), t) = _
    rw [h0]
    ext i
    fin_cases i <;> rfl
  rw [SkeinModule.map_comp ComplexPlane.contMDiff_toSpace ComplexPlane.injective_toSpace ho hF hFi
    hFo, LinearMap.comp_apply]
  let φ := (ComplexPlane.bracketHom A ho).comp
    (SkeinAlgebra.mapAlgHom (R := R) (A := A) hf hinj hfo)
  have hφ : φ (annulusCoreClass R A) = -((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ) := by
    obtain ⟨L, hL⟩ := exists_framedLink_prod_parallelStrip contMDiff_annulusCoreParam
      periodic_annulusCoreParam mfderiv_annulusCoreParam_ne_zero
      (fun t t' h => annulusCoreParam_eq h) (fun _ => BoundarylessManifold.isInteriorPoint) 1
    have hL' : (L : Set ((Circle × ℝ) × ℝ)) =
        (Set.range fun a : Circle => (a, (0 : ℝ))) ×ˢ Set.Icc (-1) 1 := by
      rw [hL, range_annulusCoreParam, parallelStrip_one]
      congr 1
      ext t
      simp [abs_le]
    let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ := ComplexPlane.toPlane.symm.trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 / 3 : ℝ) (by norm_num)))
    have he : f '' (Set.range fun a : Circle => (a, (0 : ℝ))) =
        Set.range (chartCircle e e.continuous) := by
      have hn : ∀ x, ‖e x‖ = 2 / 3 * ‖x‖ := fun x => by
        show ‖(2 / 3 : ℝ) • Complex.orthonormalBasisOneI.repr.symm x‖ = _
        rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by norm_num)]
      rw [range_chartCircle]
      ext z
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        have h := hn (e.symm (f (a, 0)))
        rw [e.apply_symm_apply, h0, Circle.norm_coe] at h
        exact ⟨e.symm a, mem_sphere_zero_iff_norm.2 (by linarith), by
          rw [e.apply_symm_apply, h0]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, ⟨⟨e x, mem_sphere_zero_iff_norm.2 (by
          rw [hn, mem_sphere_zero_iff_norm.1 hx]; norm_num)⟩, rfl⟩, h0 _⟩
    have h1 := SkeinAlgebra.mapAlgHom_curveClass (R := R) (A := A) hf hinj hfo hL'
    rw [he, curveClass_range_chartCircle o R A e.contDiff.contMDiff
      (fun x => (e.toDiffeomorph.isLocalDiffeomorph.mfderivToContinuousLinearEquiv
        (by simp) x).bijective) e.injective.injOn] at h1
    refine (congrArg (ComplexPlane.bracketHom A ho) h1).trans ?_
    rw [map_neg, map_smul]
    refine (congrArg (fun r => -(_ • r)) (map_one (ComplexPlane.bracketHom A ho))).trans ?_
    simp
    ring
  have h := aeval_algHom_apply φ (annulusCoreClass R A) P
  rw [hφ, coe_aeval_eq_eval] at h
  exact h.symm

/-- **The Kirby colour.**  In the skein module of the solid torus, the ring of polynomials in the
core, the Kirby colour of level `r` is the sum of the elements `⟨e_i⟩ e_i` for `i ≤ r - 2`.  Here
`⟨e_i⟩` is the Kauffman bracket of the unknot with framing zero that is coloured by `e_i`: of the
image of `e_i` under an embedding `j` of the solid torus in `ℝ³` that takes the core to the unit
circle of the plane. -/
theorem exists_annulusPolynomialEquiv_symm_kirbyColor :
    ∃ j : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j ∧ Injective j ∧
      (thickenedOrientation annulusOrientation).Preserves (Manifold.Orientation.euclidean 3) j ∧
      (∀ (a : Circle) t, j ((a, 0), t) = !₂[(a : ℂ).re, (a : ℂ).im, t]) ∧
      ∀ r, (annulusPolynomialEquiv R A).symm (kirbyColor A r) = ∑ i ∈ Finset.range (r - 1),
        SkeinModule.bracket A (SkeinModule.map (thickenedOrientation annulusOrientation)
          (Manifold.Orientation.euclidean 3) R A j
          (aeval (annulusCoreClass R A) (Chebyshev.S R i))) •
            aeval (annulusCoreClass R A) (Chebyshev.S R i) := by
  obtain ⟨j, hj, hinj, ho, h0, h⟩ := exists_bracket_map_aeval_annulusCoreClass (R := R) A
  refine ⟨j, hj, hinj, ho, h0, fun r => ?_⟩
  show aeval (annulusCoreClass R A) (kirbyColor A r) = _
  rw [kirbyColor, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h, ← smul_eq_C_mul, map_smul]

end WRT
