/-
The Cheeger–Chern–Simons cocycle on smooth cubes of SL(n, ℂ).
-/
import Canon.Lemmas.Analysis.HalfCube
import Canon.Lemmas.Gauge.CheegerChernSimons.ChainCocycleBoundary
import Canon.Lemmas.Ptolemy.Hexagon.Family

/-!
# The cocycle on smooth cubes

On the simplex of a family with three parameters the cocycle is, up to the boundary term, the
integral of the cubic density over the corner simplex; on its cube and on its prism over the
triangle it is the iterated integral.

## Main results

* `Ptolemy.Family.chainCocycle_sum_simplexMap`: the value on the simplex.
* `Ptolemy.Family.chainCocycle_cubeChain`, `Ptolemy.Family.chainCocycle_halfCubeChain`: the
  values on the cube and on the prism.
-/

open MeasureTheory SingularSubdivision CubeTriangulation Finsupp
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Ptolemy.Family

variable {n : ℕ}

/-- The family as a map to the open set of matrices. -/
def slitMap (F : Family n 3) (x : Fin 3 → ℝ) : Gauge.detSlit n :=
  Gauge.slInclusion n (F.toMap x)

theorem contMDiff_slitMap (F : Family n 3) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ F.slitMap := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact F.contDiff.contMDiff

/-- The simplex of a family as a smooth simplex. -/
def smoothSimplex (F : Family n 3) :
    Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Gauge.detSlit n) 3 :=
  ⟨(Gauge.slInclusion n).comp F.simplex, Set.univ, fun x => F.slitMap fun i => x i.succ,
    isOpen_univ, Set.subset_univ _,
    (F.contMDiff_slitMap.comp
      (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ).contMDiff).contMDiffOn,
    fun _ => rfl⟩

/-- The lift of the simplex of a family. -/
theorem toSChain_smoothSimplex (F : Family n 3) :
    Manifold.toSChain 3 (Finsupp.single F.smoothSimplex (1 : ℤ)) =
      push (Gauge.slInclusion n) 3 (Finsupp.single F.simplex (1 : ℤ)) := by
  rw [push_single]
  exact Finsupp.mapDomain_single

/-- The family as a gauge transformation of the space of parameters. -/
def gauge (F : Family n 3) :
    Gauge.GaugeTransformation 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Gauge.specialLinearMker n) :=
  (Gauge.unitDet n).comap F.contMDiff_slitMap

theorem gauge_apply (F : Family n 3) (x : Fin 3 → ℝ) : F.gauge x = F.val x :=
  Gauge.unitDet_apply_of_det_eq_one n (x := F.slitMap x) (F.toMap x).2

/-- The Maurer–Cartan form of a family is its left logarithmic derivative. -/
theorem maurerCartan_gauge (F : Family n 3) (x : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    F.gauge.maurerCartan x ![v] = Cubic.leftD F.val F.inv v x := by
  rw [Gauge.GaugeTransformation.maurerCartan_apply,
    Gauge.GaugeTransformation.differentialForm_apply, F.gauge_apply,
    show F.gauge.toFun = F.val from funext F.gauge_apply, mfderiv_eq_fderiv]
  show _ = F.inv x * fderiv ℝ F.val x v
  exact congrArg (· * fderiv ℝ F.val x v) (Matrix.SpecialLinearGroup.coe_inv (F.toMap x)).symm

/-- A component of the cubic form in the coordinate directions. -/
theorem realCubicForm_gauge_basis (L : ℂ →L[ℝ] ℝ) (F : Family n 3) (x : Fin 3 → ℝ) :
    Gauge.realCubicForm L F.gauge x (fun j => Pi.single j (1 : ℝ)) =
      L (-6 * F.cubicDensity x) := by
  refine (Gauge.realCubicForm_apply L F.gauge x _).trans ?_
  rw [cubicDensity, Cubic.density, ← Gauge.traceCLM_apply]
  erw [maurerCartan_gauge F x (Pi.single 0 (1 : ℝ)), maurerCartan_gauge F x (Pi.single 1 (1 : ℝ)),
    maurerCartan_gauge F x (Pi.single 2 (1 : ℝ))]
  simp only [Complex.real_smul]
  congr 1
  push_cast
  ring

/-- **The density of a linear reparametrisation** is multiplied by the determinant. -/
theorem cubicDensity_comp_linear (F : Family n 3) (A : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)
    (φ : C(Fin 3 → ℝ, Fin 3 → ℝ)) (hφ : ContDiff ℝ ∞ φ) (hA : ∀ x, φ x = A x) (x : Fin 3 → ℝ) :
    (F.comp φ hφ).cubicDensity x = LinearMap.det A • F.cubicDensity (A x) := by
  have key : ∀ L : ℂ →L[ℝ] ℝ,
      L (-6 * (F.comp φ hφ).cubicDensity x) = LinearMap.det A * L (-6 * F.cubicDensity (A x)) := by
    intro L
    rw [← realCubicForm_gauge_basis, ← realCubicForm_gauge_basis]
    have hg : Gauge.realCubicForm L (F.comp φ hφ).gauge =
        Gauge.realCubicForm L (F.gauge.comap (contMDiff_iff_contDiff.2 hφ)) := rfl
    rw [hg, Gauge.realCubicForm_comap]
    show Gauge.realCubicForm L F.gauge (φ x)
      (fun j => mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) φ x (Pi.single j 1)) = _
    have hd : ∀ v, mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) φ x v = A v := fun v => by
      rw [mfderiv_eq_fderiv, show ⇑φ = LinearMap.toContinuousLinearMap A from funext hA,
        ContinuousLinearMap.fderiv]
      rfl
    rw [hA]
    refine (congrArg (fun w : Fin 3 → Fin 3 → ℝ => (show (Fin 3 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ from
      Gauge.realCubicForm L F.gauge (A x)) w) (funext fun j => hd (Pi.single j (1 : ℝ)))).trans ?_
    let form : (Fin 3 → ℝ) [⋀^Fin 3]→ₗ[ℝ] ℝ :=
      (show (Fin 3 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ from
        Gauge.realCubicForm L F.gauge (A x)).toAlternatingMap
    have hform := congrArg (fun f => f fun j => A (Pi.single j 1))
      (form.eq_smul_basis_det (Pi.basisFun ℝ (Fin 3)))
    have hdet := Module.Basis.det_comp (Pi.basisFun ℝ (Fin 3)) A (Pi.basisFun ℝ (Fin 3))
    simp only [AlternatingMap.smul_apply, smul_eq_mul] at hform
    rw [Module.Basis.det_self, mul_one] at hdet
    have hb : ⇑(Pi.basisFun ℝ (Fin 3)) = fun j => Pi.single j (1 : ℝ) :=
      funext fun j => Pi.basisFun_apply ℝ (Fin 3) j
    refine hform.trans ((mul_comm _ _).trans (congrArg₂ (· * ·) ?_ (congrArg form hb)))
    rw [← hdet]
    exact congrArg _ (funext fun j => by simp [Function.comp_apply])
  refine Complex.ext ?_ ?_
  · have h := key Complex.reCLM
    simp at h ⊢
    linarith
  · have h := key Complex.imCLM
    simp at h ⊢
    linarith

/-- **The integral over the simplex of a family.** -/
theorem neg_sixth_cubicPeriod_smoothSimplex (F : Family n 3) :
    -(1 / 6) * Gauge.cubicPeriod (Gauge.unitDet n) (Finsupp.single F.smoothSimplex (1 : ℤ)) =
      ∫ x in corner 3, F.cubicDensity x := by
  have hint : IntegrableOn F.cubicDensity (corner 3) :=
    F.continuous_cubicDensity.continuousOn.integrableOn_compact (AffineSimplex.isCompact 3)
  have key : ∀ L : ℂ →L[ℝ] ℝ,
      Manifold.chainIntegral 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
        (Gauge.realCubicForm L (Gauge.unitDet n)) (Finsupp.single F.smoothSimplex (1 : ℤ)) =
      L (-6 * ∫ x in corner 3, F.cubicDensity x) := by
    intro L
    rw [Manifold.chainIntegral_single, Int.cast_one, one_mul, ← integral_const_mul,
      ← L.integral_comp_comm (hint.const_mul (-6))]
    refine setIntegral_congr_fun (AffineSimplex.isClosed 3).measurableSet fun x hx => ?_
    refine (F.smoothSimplex.integrand_eq _ isOpen_univ (Set.subset_univ _)
      F.contMDiff_slitMap.contMDiffOn (fun y hy => ?_) hx).trans ?_
    · rw [Manifold.SmoothSimplex.affine_of_mem _ hy]
      rfl
    · rw [← Gauge.realCubicForm_comap L (Gauge.unitDet n) F.contMDiff_slitMap]
      exact F.realCubicForm_gauge_basis L x
  refine Complex.ext ?_ ?_
  · have h := key Complex.reCLM
    simp [Gauge.cubicPeriod] at h ⊢
    linarith
  · have h := key Complex.imCLM
    simp [Gauge.cubicPeriod] at h ⊢
    linarith

variable {D : SChain (SpecialLinearGroup (Fin n) ℂ) 2 →+
    ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)}
  (hD : ∀ (z : SChain (SpecialLinearGroup (Fin n) ℂ) 3)
    (d : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Gauge.detSlit n) 3 →₀ ℤ),
    Manifold.toSChain 3 d = push (Gauge.slInclusion n) 3 z →
      Gauge.chainCocycle n z =
        ((-(1 / 6) * Gauge.cubicPeriod (Gauge.unitDet n) d : ℂ) :
          ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) + D (sbdry _ 2 z))

include hD

/-- The cocycle on a sum of simplices of families. -/
theorem chainCocycle_sum {ι : Type*} (s : Finset ι) (c : ι → ℤ) (F : ι → Family n 3) :
    Gauge.chainCocycle n (∑ i ∈ s, c i • Finsupp.single (F i).simplex (1 : ℤ)) =
      ((∑ i ∈ s, c i • ∫ x in corner 3, (F i).cubicDensity x : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) +
      D (sbdry _ 2 (∑ i ∈ s, c i • Finsupp.single (F i).simplex (1 : ℤ))) := by
  rw [hD _ (∑ i ∈ s, c i • Finsupp.single (F i).smoothSimplex (1 : ℤ)) (by
    simp only [map_sum, map_smul, toSChain_smoothSimplex])]
  simp only [map_sum, map_zsmul, Finset.mul_sum, mul_smul_comm,
    neg_sixth_cubicPeriod_smoothSimplex]

/-- The cocycle on simplices of the triangulated cube of a family. -/
theorem chainCocycle_sum_simplexMap (F : Family n 3) (s : Finset (Equiv.Perm (Fin 3))) :
    Gauge.chainCocycle n (∑ p ∈ s, ((Equiv.Perm.sign p : ℤˣ) : ℤ) •
        Finsupp.single (F.toMap.comp (simplexMap p)) (1 : ℤ)) =
      ((∑ p ∈ s, ∫ x in corner 3, F.cubicDensity (linearPart p x) : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) +
      D (sbdry _ 2 (∑ p ∈ s, ((Equiv.Perm.sign p : ℤˣ) : ℤ) •
        Finsupp.single (F.toMap.comp (simplexMap p)) (1 : ℤ))) := by
  let A := fun p : Equiv.Perm (Fin 3) => LinearMap.toContinuousLinearMap (linearPart p)
  let G := fun p => F.comp ⟨A p, (A p).continuous⟩ (A p).contDiff
  have hsimp : ∀ p, F.toMap.comp (simplexMap p) = (G p).simplex := fun p =>
    ContinuousMap.ext fun t => congrArg F.toMap (simplexMap_eq_linearPart p t)
  have hint : ∀ p, ((Equiv.Perm.sign p : ℤˣ) : ℤ) • ∫ x in corner 3, (G p).cubicDensity x =
      ∫ x in corner 3, F.cubicDensity (linearPart p x) := fun p => by
    simp only [G, cubicDensity_comp_linear F (linearPart p) ⟨A p, (A p).continuous⟩ (A p).contDiff
      (fun _ => rfl), det_linearPart, integral_smul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]
  simp only [hsimp, ← hint]
  exact chainCocycle_sum hD s _ G

/-- **The value on a cube.** -/
theorem chainCocycle_cubeChain (F : Family n 3) :
    Gauge.chainCocycle n (cubeChain F.toMap) =
      ((∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F.cubicDensity ![u, s, t] : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) + D (sbdry _ 2 (cubeChain F.toMap)) := by
  rw [← setIntegral_cube_three _ F.continuous_cubicDensity,
    ← sum_setIntegral_comp_linearPart _ F.continuous_cubicDensity, cubeChain]
  exact chainCocycle_sum_simplexMap hD F Finset.univ

/-- **The value on the prism over the triangle.** -/
theorem chainCocycle_halfCubeChain (F : Family n 3) :
    Gauge.chainCocycle n (halfCubeChain F.toMap) =
      ((∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, F.cubicDensity ![u, s, t] : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) + D (sbdry _ 2 (halfCubeChain F.toMap)) := by
  rw [← setIntegral_halfCube _ F.continuous_cubicDensity, halfCubeChain]
  exact chainCocycle_sum_simplexMap hD F _

end Ptolemy.Family

end
