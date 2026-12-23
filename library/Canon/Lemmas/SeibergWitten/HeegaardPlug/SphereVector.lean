/-
Vectors of the three-sphere in complex coordinates.
-/
import Canon.Lemmas.Manifold.QuaternionFrameSmooth
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Frame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OuterGrowth

/-!
# Vectors of the three-sphere

The tangent vectors of the unit sphere of `ℂ²` are pairs of complex numbers.

## Main definition

* `SeibergWitten.HeegaardPlug.sphereVector`: the tangent vector with given complex coordinates.

## Main results

* `SeibergWitten.HeegaardPlug.mfderiv_eq_sphereVector`: the derivative of maps into the sphere.
* `SeibergWitten.HeegaardPlug.isPositiveFrame_sphereVector`: frames in complex coordinates.
-/

open Complex Manifold Metric Module Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The space `ℝ⁴`. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {x : sphere (0 : E4) 1} {z w : ℂ} {a : ℂ × ℂ} {c : ℝ} {p : ℂ × ℝ}

/-- The tangent vector of the three-sphere with the complex coordinates `a`. -/
def sphereVector (a : ℂ × ℂ) (x : sphere (0 : E4) 1) : TangentSpace (𝓡 3) x :=
  ∑ i, inner ℝ (pairPoint a) (quatMul x.1 (EuclideanSpace.single i 1)) •
    quatFrame x (EuclideanSpace.single i 1)

theorem sum_smul_sphereVector {ι : Type*} (s : Finset ι) (c : ι → ℝ) (a : ι → ℂ × ℂ) :
    ∑ k ∈ s, c k • sphereVector (a k) x = sphereVector (∑ k ∈ s, c k • a k) x := by
  simp only [sphereVector, map_sum, map_smul, sum_inner, inner_smul_left, Finset.sum_smul,
    Finset.smul_sum, conj_trivial, smul_smul]
  exact Finset.sum_comm

private theorem sphereVector_eq {u : TangentSpace (𝓡 3) x}
    (hu : mvfderiv (𝓡 3) ((↑) : sphere (0 : E4) 1 → E4) x u = pairPoint a) :
    sphereVector a x = u := by
  refine Eq.trans ?_ ((quatFrame x).apply_symm_apply u)
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr ((quatFrame x).symm u)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, quatFrame_symm_apply,
    hu]

theorem mvfderiv_sphereVector (hx : x.1 = pairPoint (z, w))
    (h : (conj z * a.1).re + (conj w * a.2).re = 0) :
    mvfderiv (𝓡 3) ((↑) : sphere (0 : E4) 1 → E4) x (sphereVector a x) = pairPoint a := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : pairPoint a ∈ (ℝ ∙ x.1)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2
    (by rw [hx, ← Prod.mk.eta (p := a), inner_pairPoint, h])
  rw [← range_mvfderiv_subtypeVal (n := 3)] at h1
  obtain ⟨u, hu⟩ := h1
  rw [sphereVector_eq hu]
  exact hu

/-- **The derivative** of a map into the three-sphere, in complex coordinates. -/
theorem mfderiv_eq_sphereVector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → sphere (0 : E4) 1} {A : E → ℂ × ℂ} {A' : E →L[ℝ] ℂ × ℂ} {p : E}
    (hf : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) f p) (h : ∀ᶠ q in 𝓝 p, (f q).1 = pairPoint (A q))
    (hA : HasFDerivAt A A' p) (v : E) :
    mfderiv 𝓘(ℝ, E) (𝓡 3) f p v = sphereVector (A' v) (f p) := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine (sphereVector_eq ?_).symm
  have h1 := mfderiv_comp p ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) (f p)) hf
  refine (DFunLike.congr_fun h1 v).symm.trans ?_
  rw [mfderiv_eq_fderiv]
  exact DFunLike.congr_fun
    ((pairPoint.hasFDerivAt.comp p hA).congr_of_eventuallyEq h).fderiv v

/-- Fields with smooth complex coordinates are smooth. -/
private theorem contMDiff_sphereVector {a : sphere (0 : E4) 1 → ℂ × ℂ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ a) : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x =>
      (⟨x, sphereVector (a x) x⟩ : TangentBundle (𝓡 3) (sphere (0 : E4) 1)) := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ContMDiff.sum_section (s := Finset.univ) fun i _ => ContMDiff.smul_section ?_
    (contMDiff_quatFrame (EuclideanSpace.single i 1))
  exact (contDiff_inner (𝕜 := ℝ) (E := E4)).contMDiff.comp
    ((pairPoint.contDiff.contMDiff.comp ha).prodMk_space
      ((contDiff_quatMul_left (EuclideanSpace.single i 1)).contMDiff.comp contMDiff_coe_sphere))

/-- **Positive frames** with given complex coordinates. -/
theorem isPositiveFrame_sphereVector {a : Fin 3 → sphere (0 : E4) 1 → ℂ × ℂ}
    (ha : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ (a k))
    (h : ∀ k x, mvfderiv (𝓡 3) ((↑) : sphere (0 : E4) 1 → E4) x (sphereVector (a k x) x) =
      pairPoint (a k x))
    (hd : ∀ x, 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      ![x.1, pairPoint (a 0 x), pairPoint (a 1 x), pairPoint (a 2 x)]) :
    IsPositiveFrame (sphereOrientation 3) fun k x => sphereVector (a k x) x := by
  have hli (x : sphere (0 : E4) 1) : LinearIndependent ℝ fun k => sphereVector (a k x) x := by
    have h1 := ((Basis.is_basis_iff_det _).2 (isUnit_iff_ne_zero.2 (hd x).ne')).1
    have h2 := (linearIndependent_finCons.1 h1).1
    refine LinearIndependent.of_comp
      (mvfderiv (𝓡 3) ((↑) : sphere (0 : E4) 1 → E4) x).toLinearMap ?_
    rwa [show _ ∘ (fun k => sphereVector (a k x) x) = ![pairPoint (a 0 x), pairPoint (a 1 x),
      pairPoint (a 2 x)] from funext fun k => by fin_cases k <;> exact h _ x]
  refine ⟨{ linearIndependent := fun {x} _ => hli x
            generating := fun {x} _ => ?_
            contMDiffOn := fun k => (contMDiff_sphereVector (ha k)).contMDiffOn },
    fun x => (basis_orientation_eq_sphereOrientation_iff 3 x _).2
      ((hd x).trans_eq (congrArg _ ?_))⟩
  · let v (k : Fin 3) : EuclideanSpace ℝ (Fin 3) := sphereVector (a k x) x
    have hv : LinearIndependent ℝ v := hli x
    exact (hv.span_eq_top_of_card_eq_finrank' (by simp)).ge
  · funext k
    fin_cases k
    · rfl
    all_goals
      refine (h _ x).symm.trans (congrArg _ ?_)
      rw [Basis.reindex_apply, IsLocalFrameOn.toBasisAt_coe]
      rfl

/-- Complex coordinates of the points of the sphere near a closed orbit. -/
def discPair (c a b : ℝ) (p : ℂ × ℝ) : ℂ × ℂ :=
  (exp (a * p.2 * I) * (c * p.1), exp (b * p.2 * I) * √(1 - c ^ 2 * ‖p.1‖ ^ 2))

theorem contDiffAt_discPair (a b : ℝ) (hp : c ^ 2 * ‖p.1‖ ^ 2 < 1) :
    ContDiffAt ℝ ∞ (discPair c a b) p := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ => 1 - c ^ 2 * ‖p.1‖ ^ 2 :=
    contDiff_const.sub (contDiff_const.mul (contDiff_fst.norm_sq ℝ))
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℝ => (p.2 : ℂ) := ofRealCLM.contDiff.comp contDiff_snd
  have h3 := ofRealCLM.contDiff.contDiffAt.comp p (h1.contDiffAt.sqrt (sub_pos.2 hp).ne')
  have h4 : ContDiff ℝ ∞ fun p : ℂ × ℝ => exp (a * p.2 * I) * (c * p.1) := by fun_prop
  have h5 : ContDiff ℝ ∞ fun p : ℂ × ℝ => exp (b * p.2 * I) := by fun_prop
  exact h4.contDiffAt.prodMk (h5.contDiffAt.mul h3)

theorem exists_hasFDerivAt_discPair (a b : ℝ) (hp : c ^ 2 * ‖p.1‖ ^ 2 < 1) :
    ∃ L : ℂ × ℝ →L[ℝ] ℂ × ℂ, HasFDerivAt (discPair c a b) L p ∧ ∀ v, L v =
      (exp (a * p.2 * I) * (c * (v.1 + a * v.2 * I * p.1)),
        exp (b * p.2 * I) * (b * v.2 * I * √(1 - c ^ 2 * ‖p.1‖ ^ 2) -
          (c ^ 2 * (conj p.1 * v.1).re / √(1 - c ^ 2 * ‖p.1‖ ^ 2) : ℝ))) := by
  have h1 := ((((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).norm_sq).const_mul (c ^ 2)).const_sub 1).sqrt
    (sub_pos.2 hp).ne'
  have h2 : HasFDerivAt (fun p : ℂ × ℝ => (p.2 : ℂ)) (ofRealCLM ∘L .snd ℝ ℂ ℝ) p :=
    (ofRealCLM ∘L .snd ℝ ℂ ℝ).hasFDerivAt
  have h3 := ((h2.const_mul (a : ℂ)).mul_const I).cexp.mul
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (c : ℂ))
  have h4 := ((h2.const_mul (b : ℂ)).mul_const I).cexp.mul (ofRealCLM.hasFDerivAt.comp p h1)
  refine ⟨_, h3.prodMk h4, fun v => Prod.ext ?_ ?_⟩
  · simp
    ring
  · simp
    ring

theorem norm_sq_discPair (a b : ℝ) (hp : c ^ 2 * ‖p.1‖ ^ 2 ≤ 1) :
    ‖(discPair c a b p).1‖ ^ 2 + ‖(discPair c a b p).2‖ ^ 2 = 1 := by
  have h1 := norm_exp_ofReal_mul_I (a * p.2)
  have h2 := norm_exp_ofReal_mul_I (b * p.2)
  push_cast at h1 h2
  rw [discPair, norm_mul, norm_mul, norm_mul, h1, h2, norm_real, norm_real, one_mul, one_mul,
    mul_pow, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.2 hp)]
  ring

end SeibergWitten.HeegaardPlug
