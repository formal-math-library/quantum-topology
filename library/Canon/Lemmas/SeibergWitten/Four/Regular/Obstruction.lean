/-
Perturbations of the curvature equation reach every obstruction at an irreducible monopole.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.FibrewiseAdjoint
import Canon.Lemmas.Analysis.DiracSystem.SectionInner
import Canon.Lemmas.Analysis.DiracSystem.UniqueContinuation
import Canon.Lemmas.Manifold.SpincFour.CliffordTransitive
import Canon.Lemmas.Manifold.SpincFour.DiracLeibniz
import Canon.Lemmas.SeibergWitten.Four.Slice.Monopole
import Canon.Lemmas.SpectralFlow.RegularScale.Transversality

/-!
# Transversality at irreducible monopoles

At a section `p` of the unknowns whose spinor is harmonic for its connection and not identically
zero the linearised equation on the slice and the self-dual two-forms fill the equations.

An obstruction `w = (χ, (θ, f))` is orthogonal to the perturbations, so `θ = 0`, and to the
linearised values.  The gauge direction of `f` gives `df = 0`, so `f = 0`; the directions of the
one-forms give `χ = 0` where the spinor does not vanish, and unique continuation does the rest.

## Main results

* `sliceTwoForm_eq_zero`, `sliceScalar_eq_zero`, `minusPart_eq_zero`: the three steps.
* `exists_linearised_eq_add_sliceValue`: the perturbed linearisation is onto.
-/

open Module Set Filter Matrix MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix

noncomputable section

namespace SpectralFlow.SolvableOperator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {G : End ℝ V} {e : V}

/-- The image of `G` is killed by `1 - G` less the projection to a vector killed by `G`. -/
theorem sub_lineProjection_apply_image (hGG : ∀ u, G (G u) = G u) (hG : LinearMap.IsSymmetric G)
    (he : G e = 0) (u : V) : G u - G (G u) - lineProjection e (G u) = 0 := by
  rw [hGG, sub_self, zero_sub, neg_eq_zero, lineProjection_apply, ← hG, he, inner_zero_left,
    mul_zero, zero_smul]

/-- `1 - G` less the projection to a line is symmetric with `G`. -/
theorem inner_sub_lineProjection (hG : LinearMap.IsSymmetric G) (u v : V) :
    ⟪u - G u - lineProjection e u, v⟫ = ⟪u, v - G v - lineProjection e v⟫ := by
  simp only [lineProjection_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hG u v, real_inner_comm u e]
  ring

/-- A vector fixed by `1 - G` less the projection to a line is killed by `G` and orthogonal to
the line. -/
theorem eq_zero_of_sub_lineProjection_eq (hGG : ∀ u, G (G u) = G u) (he : G e = 0) {w : V}
    (hw : w - G w - lineProjection e w = w) : G w = 0 ∧ ⟪e, w⟫ = 0 := by
  rw [lineProjection_apply] at hw
  have h0 : G w = 0 := by
    have h := congrArg G hw
    rw [map_sub, map_sub, map_smul, he, smul_zero, sub_zero, hGG, sub_self] at h
    exact h.symm
  rw [h0, sub_zero, sub_eq_self, smul_eq_zero, mul_eq_zero, inv_eq_zero] at hw
  rcases hw with (h | h) | h
  · exact ⟨h0, by rw [inner_self_eq_zero.1 h, inner_zero_left]⟩
  · exact ⟨h0, h⟩
  · exact ⟨h0, by rw [h, inner_zero_left]⟩

end SpectralFlow.SolvableOperator

namespace Manifold

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- In a frame only the function parts of a pair meet a function. -/
theorem inner_selfDualCoeff_scalar_left {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
    {x : M} (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) x)
    (β : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) (r s : ℝ) :
    ⟪selfDualCoeff L (0, r), selfDualCoeff L (β, s)⟫ =
      ⟪selfDualCoeff L (0, r), selfDualCoeff L (0, s)⟫ := by
  have h : ((β, s) : (TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) × ℝ) = (β, 0) + (0, s) := by simp
  have h0 : ⟪selfDualCoeff L (0, r), selfDualCoeff L (β, 0)⟫ = 0 := by
    rw [show ((0, r) : (TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) × ℝ) = r • (0, 1) by simp,
      map_smul, real_inner_smul_left, inner_selfDualCoeff_scalar, mul_zero]
  rw [h, map_add, inner_add_right, h0, zero_add]

/-- A pair with vanishing two-form meets a pair as a function meets its function. -/
theorem inner_selfDualCoeff_congr {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
    {x : M} (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) x)
    (p q : (TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) × ℝ) (hp : p.1 = 0) {c : ℝ} (hq : q.2 = c) :
    ⟪selfDualCoeff L (0, c), selfDualCoeff L (0, p.2)⟫ =
      ⟪selfDualCoeff L p, selfDualCoeff L q⟫ := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  simp only at hp hq ⊢
  rw [hp, hq, inner_selfDualCoeff_scalar_left L q₁ p₂ c, real_inner_comm]

namespace SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- The two-form of a section in the equations. -/
def sliceTwoForm (w : S.sliceCharts.sections) :
    (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ :=
  fun x => (w.1 (Refined.toBase.symm x)).2.2.1

/-- The function of a section in the equations. -/
def sliceScalar (w : S.sliceCharts.sections) : M → ℝ :=
  fun x => (w.1 (Refined.toBase.symm x)).2.2.2

/-- The two-form of a section is smooth and self-dual, and its function is smooth. -/
theorem sliceTwoForm_sliceScalar_mem (w : S.sliceCharts.sections) :
    IsSmoothForm (𝓡 4) (S.sliceTwoForm w) ∧ IsSelfDual g o (S.sliceTwoForm w) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (S.sliceScalar w) :=
  (S.mem_selfDualCharts_sections_iff _ _).1
    (S.minusCharts.sndSection S.selfDualCharts (S.domainCharts.sndSection S.codomainCharts w)).2

/-- The linearisation of the quadratic term at a point, on the unknowns. -/
def linearQuadAt (p : ∀ x : S.Cover, S.SliceFibre x) (x : S.Cover) :
    S.SliceFibre x →ₗ[ℝ] S.SliceFibre x :=
  (S.quadAt x (p x) + (S.quadAt x).flip (p x)) ∘ₗ
    LinearMap.inl ℝ _ _ ∘ₗ LinearMap.fst ℝ _ _

/-- The linearised quadratic term keeps the fibres. -/
theorem linearQuadAt_mem (p : ∀ x : S.Cover, S.SliceFibre x) (x : S.Cover) (u : S.SliceFibre x) :
    S.linearQuadAt p x u ∈ S.sliceCharts.fibre x := by
  have h : ∀ φ ψ : Fin 2 → ℂ,
      -S.spinorTwoForm (S.indexAt x.base) x.base φ ψ ∈ selfDualSubmodule g o x.base :=
    fun φ ψ => neg_mem ((mem_selfDualSubmodule_iff
      (S.spinorTwoFormField (fun _ => φ) fun _ => ψ) x.base).2
        (congrFun (isSelfDual_spinorTwoFormField (S := S) (fun _ => φ) fun _ => ψ) x.base))
  have hq : ∀ a b : S.SliceFibre x, S.quadAt x a b ∈ S.sliceCharts.fibre x := fun a b =>
    Submodule.mem_prod.2 ⟨Submodule.mem_prod.2 ⟨trivial, trivial⟩,
      Submodule.mem_prod.2 ⟨trivial, Submodule.mem_prod.2 ⟨h _ _, trivial⟩⟩⟩
  rw [linearQuadAt, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply]
  exact add_mem (hq _ _) (hq _ _)

/-- The linearised quadratic term on a one-form. -/
theorem linearQuadAt_oneForm (p : ∀ x : S.Cover, S.SliceFibre x) (x : S.Cover)
    (β : S.OneFormAt x) : S.linearQuadAt p x ((0, β), 0) =
      ((0, 0), ((Complex.I / 2) • (S.oneFormAction (S.indexAt x.base) x.base β *ᵥ (p x).1.1),
        0, 0)) := by
  simp [linearQuadAt, quadAt]

/-- Clifford multiplication by a tangent vector is that by a covector. -/
theorem exists_oneFormAction_eq (i : S.Index) (x : M) (v : TangentSpace (𝓡 4) x) :
    ∃ β, S.oneFormAction i x β = S.clifford i x v := by
  obtain ⟨b, hb, -⟩ := exists_orthonormal_oriented_basis_four g o finrank_euclideanSpace_fin x
  refine ⟨ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 4) x) ℝ (0 : Fin 1)
    (g.inner x v), ?_⟩
  rw [oneFormAction_eq_sum _ hb]
  conv_rhs => rw [← b.sum_repr v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  refine congrArg (· • _) ?_
  show g.inner x v (b k) = _
  rw [g.symm]
  calc g.inner x (b k) v = g.inner x (b k) (∑ l, b.repr v l • b l) := by rw [b.sum_repr v]
    _ = b.repr v k := by
      rw [map_sum, Finset.sum_eq_single k]
      · rw [map_smul, hb, if_pos rfl, smul_eq_mul, mul_one]
      · intro l _ hl
        rw [map_smul, hb, if_neg (Ne.symm hl), smul_zero]
      · simp

/-- The spinor is not zero near a point at which it is not zero. -/
theorem eventually_plus_ne_zero (φ : S.plusSections) {y₀ : M} (h : φ.1 y₀ ≠ 0) :
    ∀ᶠ y in 𝓝 y₀, φ.1 y ≠ 0 := by
  have hx := (S.isOpen_baseSet (S.indexAt y₀)).mem_nhds (S.mem_baseSet_at y₀)
  have hc : ContinuousAt (S.plusCoord (S.indexAt y₀) φ.1) y₀ :=
    (φ.2 (S.indexAt y₀)).continuousOn.continuousAt hx
  filter_upwards [hc.eventually_ne (show S.plusCoord (S.indexAt y₀) φ.1 y₀ ≠ 0 by
    simpa [plusCoord, coordPlus_indexAt_self] using h)] with y hy h0
  exact hy (by simp [plusCoord, h0])

variable [T2Space M] [CompactSpace M]

/-- The inner product of a section of the equations with one with vanishing minus part: only the
last parts remain. -/
theorem inner_eq_sectionInner_selfDual {w r : S.sliceCharts.sections}
    (hw : ∀ x, (w.1 x).1 = 0) (hr : ∀ x, (r.1 x).2.1 = 0) :
    ⟪w, r⟫ = S.selfDualCharts.sectionInner volume (fun x => (w.1 x).2.2)
      (fun x => (r.1 x).2.2) := by
  show S.sliceCharts.sectionInner volume w.1 r.1 = _
  refine S.sliceCharts.sectionInner_congr volume S.selfDualCharts rfl fun x => ?_
  show ⟪WithLp.toLp 2 (S.domainCharts.coord x x (w.1 x).1,
      WithLp.toLp 2 (S.minusCharts.coord x x (w.1 x).2.1, S.selfDualCharts.coord x x (w.1 x).2.2)),
    WithLp.toLp 2 (S.domainCharts.coord x x (r.1 x).1,
      WithLp.toLp 2 (S.minusCharts.coord x x (r.1 x).2.1,
        S.selfDualCharts.coord x x (r.1 x).2.2))⟫ = _
  simp only [WithLp.prod_inner_apply, hw, hr, map_zero, inner_zero_left, inner_zero_right,
    zero_add]

/-- **The two-form of an obstruction vanishes.** -/
theorem sliceTwoForm_eq_zero {w : S.sliceCharts.sections} (hw1 : ∀ x, (w.1 x).1 = 0)
    (hpert : ∀ β hβ hβs, ⟪w, S.sliceValue 0 (β := β) hβ hβs⟫ = 0) (y : M) :
    S.sliceTwoForm w y = 0 := by
  obtain ⟨hθ, hθs, -⟩ := S.sliceTwoForm_sliceScalar_mem w
  set θ := S.sliceTwoForm w
  have h0 : S.sliceValue 0 hθ hθs = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
    rw [← hpert θ hθ hθs, S.inner_eq_sectionInner_selfDual (w := w) hw1 fun _ => rfl,
      S.inner_eq_sectionInner_selfDual (w := S.sliceValue 0 hθ hθs) (fun _ => rfl) fun _ => rfl]
    refine S.selfDualCharts.sectionInner_congr volume _ rfl fun x => ?_
    show ⟪selfDualCoeff _ (θ x.base, 0), selfDualCoeff _ (θ x.base, 0)⟫ =
      ⟪selfDualCoeff _ (θ x.base, S.sliceScalar w x.base), selfDualCoeff _ (θ x.base, 0)⟫
    set L := positiveFrameMap g o x.base x.base
    conv_rhs => rw [show ((θ x.base, S.sliceScalar w x.base) :
      (TangentSpace (𝓡 4) x.base [⋀^Fin 2]→L[ℝ] ℝ) × ℝ) =
        (0, S.sliceScalar w x.base) + (θ x.base, 0) by simp]
    rw [map_add, inner_add_left, inner_selfDualCoeff_scalar_left L (θ x.base), Prod.mk_zero_zero,
      map_zero, inner_zero_right, zero_add]
  exact congrArg (fun r : S.sliceCharts.sections => (r.1 (Refined.toBase.symm y)).2.2.1) h0

namespace DeterminantConnection

variable {S} (A : DeterminantConnection S)
  {ξ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
  (hξ : IsSmoothForm (𝓡 4) ξ) (hsd : IsSelfDual g o ξ)

/-- The bilinear term of the equation on the slice. -/
theorem sliceEquation_B : (A.sliceEquation hξ hsd).B = A.sliceQuad := rfl

/-- The idempotent of the equations on the slice. -/
theorem sliceEquation_Q (u : S.sliceCharts.sections) : (A.sliceEquation hξ hsd).Q u =
    u - S.domainCharts.fstGrading S.codomainCharts u -
      SpectralFlow.SolvableOperator.lineProjection S.constSection u := rfl

/-- The term of order zero of the linearisation, fibre by fibre. -/
theorem zeroOrderAt_apply_val (p u : S.sliceCharts.sections) (x : S.Cover) :
    ((A.sliceEquation hξ hsd).zeroOrderAt p u).1 x = S.linearQuadAt p.1 x (u.1 x) := by
  rw [SpectralFlow.SemilinearEquation.zeroOrderAt_apply]
  simp only [sliceEquation_B]
  rfl

/-- The linearised equation, point by point. -/
theorem linearised_apply_val (p v : S.sliceCharts.sections) (x : S.Cover) :
    ((A.sliceEquation hξ hsd).linearised p v).1 x =
      (A.sliceOperator v).1 x + S.quadAt x (p.1 x) (v.1 x) + S.quadAt x (v.1 x) (p.1 x) := by
  rw [SpectralFlow.SemilinearEquation.linearised_apply]
  simp only [sliceEquation_B]
  rfl

/-- A section of the equations has no unknowns and is orthogonal to the constants. -/
theorem eq_zero_and_inner_eq_zero_of_Q {w : S.sliceCharts.sections}
    (hw : (A.sliceEquation hξ hsd).Q w = w) :
    (∀ x, (w.1 x).1 = 0) ∧ ⟪S.constSection, w⟫ = 0 := by
  have h := SpectralFlow.SolvableOperator.eq_zero_of_sub_lineProjection_eq
    (G := S.domainCharts.fstGrading S.codomainCharts) (fun _ => rfl) S.fstGrading_constSection
    ((A.sliceEquation_Q hξ hsd w).symm.trans hw)
  exact ⟨fun x => congrArg (fun r : S.sliceCharts.sections => (r.1 x).1) h.1, h.2⟩

omit [T2Space M] [CompactSpace M] in
/-- **The gauge direction of a function**: for a spinor `φ` harmonic for `A + a` the spinor
`ψ = -(i/2) f φ` satisfies `D ψ + (i/2) γ(a) ψ + (i/2) γ(df) φ = 0`. -/
theorem diracPlus_gauge {φ ψ : S.plusSections}
    {a df : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hdir : ∀ x, (A.diracPlus φ).1 x +
      (Complex.I / 2) • (S.oneFormAction (S.indexAt x) x (a x) *ᵥ φ.1 x) = 0)
    {f : M → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (hψ : ∀ x, ψ.1 x = (-(Complex.I / 2) * (f x : ℂ)) • φ.1 x)
    (hdfv : ∀ x v, df x ![v] = mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f x v) (y : M) :
    (A.diracPlus ψ).1 y + (Complex.I / 2) • (S.oneFormAction (S.indexAt y) y (a y) *ᵥ ψ.1 y) +
      (Complex.I / 2) • (S.oneFormAction (S.indexAt y) y (df y) *ᵥ φ.1 y) = 0 := by
  obtain ⟨b, hb, -⟩ := exists_orthonormal_oriented_basis_four g o finrank_euclideanSpace_fin y
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (-(Complex.I / 2))
  have hLu : (fun z => -(Complex.I / 2) * (f z : ℂ)) = L ∘ f :=
    funext fun z => by simp [L]; ring
  have hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ fun z => -(Complex.I / 2) * (f z : ℂ) :=
    hLu ▸ L.contMDiff.comp hf
  have hdu : ∀ v, (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun z => -(Complex.I / 2) * (f z : ℂ)) y v) =
      -(Complex.I / 2) * ((show ℝ from mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f y v) : ℂ) := fun v => by
    rw [hLu, mfderiv_comp y L.differentiableAt.mdifferentiableAt (hf.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    show (show ℝ from mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f y v) • (-(Complex.I / 2) : ℂ) = _
    rw [Complex.real_smul]
    ring
  have hD := A.minusCoord_diracPlus_smul hu φ ψ hψ (S.mem_baseSet_at y) (f := b) hb
  simp only [minusCoord, plusCoord, coordMinus_indexAt_self, coordPlus_indexAt_self,
    one_mulVec] at hD
  have hsum : S.oneFormAction (S.indexAt y) y (df y) *ᵥ φ.1 y = ∑ k,
      ((show ℝ from mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f y (b k)) : ℂ) •
        (S.clifford (S.indexAt y) y (b k) *ᵥ φ.1 y) := by
    rw [oneFormAction_eq_sum _ hb, sum_mulVec]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show df y ![b k] = (show ℝ from mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f y (b k)) from hdfv y (b k),
      smul_mulVec, ← Complex.coe_smul]
  rw [hD, hψ y, mulVec_smul, smul_comm (Complex.I / 2), hsum, Finset.smul_sum,
    eq_neg_of_add_eq_zero_left (hdir y)]
  simp only [hdu, smul_neg, neg_mul, neg_smul, smul_smul, Finset.sum_neg_distrib]
  abel

/-- **The derivative of the function of an obstruction vanishes.** -/
theorem extDeriv_sliceScalar_eq_zero {p : S.sliceCharts.sections}
    (hdir : ∀ x, (A.diracPlus (S.sliceSpinor p)).1 x + (Complex.I / 2) •
      (S.oneFormAction (S.indexAt x) x (S.sliceForm p x) *ᵥ (S.sliceSpinor p).1 x) = 0)
    {w : S.sliceCharts.sections} (hw1 : ∀ x, (w.1 x).1 = 0)
    (hθ0 : ∀ y, S.sliceTwoForm w y = 0)
    (hlin : ∀ v, (A.sliceEquation hξ hsd).P v = v →
      ⟪w, (A.sliceEquation hξ hsd).linearised p v⟫ = 0) :
    extDeriv (𝓡 4) (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 4) z)
      (Fin 0) (S.sliceScalar w z)) = 0 := by
  obtain ⟨-, -, hf⟩ := S.sliceTwoForm_sliceScalar_mem w
  have hdf := ((isSmoothForm_constOfIsEmpty_iff (S.sliceScalar w)).2 hf).extDeriv
  obtain ⟨ψ, hψ⟩ : ∃ ψ : S.plusSections, ∀ z,
      ψ.1 z = (-(Complex.I / 2) * (S.sliceScalar w z : ℂ)) • (S.sliceSpinor p).1 z := by
    refine ⟨⟨fun z => (-(Complex.I / 2) * (S.sliceScalar w z : ℂ)) • (S.sliceSpinor p).1 z,
      fun i => ?_⟩, fun _ => rfl⟩
    have hc : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℂ) => (-(Complex.I / 2) * (q.1 : ℂ)) • q.2 :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).smul contDiff_snd
    exact (hc.contMDiff.comp_contMDiffOn (hf.contMDiffOn.prodMk_space
      ((S.sliceSpinor p).2 i))).congr fun z _ => by simp [plusCoord, mulVec_smul, mulVec_neg]
  have hgauge : ∀ x : S.Cover,
      (((A.sliceEquation hξ hsd).linearised p (S.slicePoint ψ hdf)).1 x).2.1 = 0 ∧
        (((A.sliceEquation hξ hsd).linearised p (S.slicePoint ψ hdf)).1 x).2.2.2 =
          codifferentialOne g o (extDeriv (𝓡 4) (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ
            (TangentSpace (𝓡 4) z) (Fin 0) (S.sliceScalar w z))) x.base := fun x => by
    simp only [A.linearised_apply_val hξ hsd, A.sliceOperator_slicePoint]
    refine ⟨A.diracPlus_gauge hdir hf hψ (fun z v => extDeriv_constOfIsEmpty_apply
      (S.sliceScalar w) z (hf.mdifferentiableAt (by simp)) v) x.base, ?_⟩
    show _ + 0 + 0 = _
    rw [add_zero, add_zero]
  let u : S.oneFormCharts.sections := ⟨_, (S.mem_oneFormCharts_sections_iff _).2 hdf⟩
  have h0 : IsSelfDual g o (0 : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :=
    map_zero (hodgeStar g o 2)
  have hu : S.oneFormCharts.sectionInner volume u.1 u.1 = 0 := by
    refine (S.sectionInner_codifferentialOne isSmoothForm_zero h0 hdf hf).symm.trans ?_
    rw [← hlin _ (S.fstGrading_slicePoint ψ hdf),
      S.inner_eq_sectionInner_selfDual hw1 fun x => (hgauge x).1]
    exact S.selfDualCharts.sectionInner_congr volume _ rfl fun x =>
      inner_selfDualCoeff_congr (positiveFrameMap g o x.base x.base)
        ((w.1 x).2.2) _ (hθ0 x.base) (hgauge x).2
  exact funext fun z => congrFun
    (congrArg Subtype.val (S.oneFormCharts.eq_zero_of_sectionInner_self volume u hu))
    (Refined.toBase.symm z)

/-- **The function of an obstruction vanishes.** -/
theorem sliceScalar_eq_zero [PreconnectedSpace M] {p : S.sliceCharts.sections}
    (hdir : ∀ x, (A.diracPlus (S.sliceSpinor p)).1 x + (Complex.I / 2) •
      (S.oneFormAction (S.indexAt x) x (S.sliceForm p x) *ᵥ (S.sliceSpinor p).1 x) = 0)
    {w : S.sliceCharts.sections} (hw1 : ∀ x, (w.1 x).1 = 0)
    (hwe : ⟪S.constSection, w⟫ = 0) (hθ0 : ∀ y, S.sliceTwoForm w y = 0)
    (hlin : ∀ v, (A.sliceEquation hξ hsd).P v = v →
      ⟪w, (A.sliceEquation hξ hsd).linearised p v⟫ = 0) (y : M) : S.sliceScalar w y = 0 := by
  have hd := A.extDeriv_sliceScalar_eq_zero hξ hsd hdir hw1 hθ0 hlin
  obtain ⟨-, -, hf⟩ := S.sliceTwoForm_sliceScalar_mem w
  have hconst : ∀ z, S.sliceScalar w z = S.sliceScalar w y := fun z => by
    simpa using eq_of_extDeriv_eq_zero ((isSmoothForm_constOfIsEmpty_iff _).2 hf) hd z y
  generalize S.sliceScalar w y = r at hconst ⊢
  have he : S.constSection ≠ 0 := fun he => one_ne_zero (α := ℝ)
    (congrArg (fun q : S.sliceCharts.sections => (q.1 (Refined.toBase.symm y)).2.2.2) he)
  have hee : ⟪w, S.constSection⟫ = ⟪r • S.constSection, S.constSection⟫ := by
    rw [S.inner_eq_sectionInner_selfDual hw1 fun _ => rfl,
      S.inner_eq_sectionInner_selfDual (w := r • S.constSection) (fun _ => smul_zero _)
        fun _ => rfl]
    refine S.selfDualCharts.sectionInner_congr volume _ rfl fun x => ?_
    show ⟪selfDualCoeff _ (S.sliceTwoForm w x.base, S.sliceScalar w x.base),
        selfDualCoeff _ (0, (1 : ℝ))⟫ =
      ⟪selfDualCoeff _ (r • 0, r • (1 : ℝ)), selfDualCoeff _ (0, (1 : ℝ))⟫
    rw [hθ0, hconst, smul_zero, smul_eq_mul, mul_one]
  rw [real_inner_comm, hwe, real_inner_smul_left, eq_comm, mul_eq_zero] at hee
  exact hee.resolve_right (inner_self_ne_zero.2 he)

/-- The inner product with a section which is a one-form is that of the one-forms. -/
theorem inner_slicePoint_zero (u : S.sliceCharts.sections)
    {τ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (hτ : IsSmoothForm (𝓡 4) τ) :
    ⟪u, S.slicePoint 0 hτ⟫ = S.oneFormCharts.sectionInner volume (fun x => (u.1 x).1.2)
      fun x : S.Cover => τ x.base := by
  show S.sliceCharts.sectionInner volume u.1 _ = _
  refine S.sliceCharts.sectionInner_congr volume S.oneFormCharts rfl fun x => ?_
  show ⟪WithLp.toLp 2 (WithLp.toLp 2 (S.plusCharts.coord x x (u.1 x).1.1,
        S.oneFormCharts.coord x x (u.1 x).1.2), S.codomainCharts.coord x x (u.1 x).2),
      WithLp.toLp 2 (WithLp.toLp 2 (S.plusCharts.coord x x 0,
        S.oneFormCharts.coord x x (τ x.base)), S.codomainCharts.coord x x 0)⟫ = _
  simp only [WithLp.prod_inner_apply, map_zero, inner_zero_right, zero_add, add_zero]

/-- **The one-form of the adjoint term of order zero at an obstruction vanishes.** -/
theorem sliceForm_adjoint_eq_zero {p : S.sliceCharts.sections} (C' : End ℝ S.sliceCharts.sections)
    {w : S.sliceCharts.sections}
    (hker : (A.sliceOperator + ((A.sliceEquation hξ hsd).zeroOrderAt p + C')) w = 0)
    (hw1 : ∀ x, (w.1 x).1 = 0) (hθ0 : ∀ y, S.sliceTwoForm w y = 0)
    (hf0 : ∀ y, S.sliceScalar w y = 0) : S.sliceForm (C' w) = 0 := by
  have hτ : IsSmoothForm (𝓡 4) (S.sliceForm (C' w)) := S.isSmoothForm_sliceForm _
  have h1 : ⟪w, A.sliceOperator (S.slicePoint 0 hτ)⟫ = 0 := by
    rw [S.inner_eq_sectionInner_selfDual hw1 fun x => by
      simp only [A.sliceOperator_slicePoint, map_zero]
      rfl]
    refine S.selfDualCharts.sectionInner_eq_zero volume fun x => ?_
    show ⟪selfDualCoeff _ (S.sliceTwoForm w x.base, S.sliceScalar w x.base), _⟫ = 0
    rw [hθ0, hf0, Prod.mk_zero_zero, map_zero, inner_zero_left]
  have h3 : (A.sliceEquation hξ hsd).zeroOrderAt p w = 0 := Subtype.ext <| funext fun x => by
    rw [A.zeroOrderAt_apply_val hξ hsd p w x]
    show S.linearQuadAt p.1 x (w.1 x) = 0
    simp [linearQuadAt, hw1 x, Prod.mk_zero_zero]
  have h4 : ⟪C' w, S.slicePoint 0 hτ⟫ = 0 := by
    have h := congrArg (fun r => ⟪r, S.slicePoint 0 hτ⟫) hker
    simpa only [LinearMap.add_apply, inner_add_left, h3, inner_zero_left, zero_add,
      A.solvable_sliceOperator.isSymmetric w (S.slicePoint 0 hτ), h1] using h
  rw [inner_slicePoint_zero] at h4
  exact funext fun z => congrFun (congrArg Subtype.val
    (S.oneFormCharts.eq_zero_of_sectionInner_self volume
      ⟨_, (S.mem_oneFormCharts_sections_iff _).2 hτ⟩ h4)) (Refined.toBase.symm z)

omit [T2Space M] [CompactSpace M] in
/-- A negative spinor orthogonal to all `(i/2) γ(β) φ` vanishes where `φ` does not. -/
theorem eq_zero_of_forall_inner_minusCoord {y : M} {φ χ : Fin 2 → ℂ} (hφ : φ ≠ 0)
    (h : ∀ β, ⟪(WithLp.toLp 2 ((Complex.I / 2) • (S.oneFormAction (S.indexAt y) y β *ᵥ φ)) :
      EuclideanSpace ℂ (Fin 2)), (WithLp.toLp 2 χ : EuclideanSpace ℂ (Fin 2))⟫ = 0) : χ = 0 := by
  have h0 : -Complex.I • χ = 0 :=
    S.eq_zero_of_forall_re_dotProduct (S.mem_baseSet_at y) hφ fun t => by
      obtain ⟨β, hβ⟩ := S.exists_oneFormAction_eq (S.indexAt y) y t
      have h' := h β
      rw [hβ, real_inner_comm] at h'
      simp [PiLp.inner_apply, dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] at h' ⊢
      linarith
  simpa using h0

omit [T2Space M] [CompactSpace M] in
/-- **The negative spinor of an obstruction vanishes where the spinor does not.** -/
theorem minusPart_eq_zero {p : S.sliceCharts.sections} (C' : End ℝ S.sliceCharts.sections)
    (hC' : ∀ v x, (C' v).1 x = S.sliceCharts.fibreAdjoint (S.linearQuadAt p.1) x (v.1 x))
    {w : S.sliceCharts.sections} (x : S.Cover) (hC0 : ((C' w).1 x).1.2 = 0) (hy : (p.1 x).1.1 ≠ 0) :
    (w.1 x).2.1 = 0 := by
  refine eq_zero_of_forall_inner_minusCoord (S := S) (y := x.base) hy fun β => ?_
  have hmem : (((0, β), 0) : S.SliceFibre x) ∈ S.sliceCharts.fibre x :=
    Submodule.mem_prod.2 ⟨Submodule.mem_prod.2 ⟨trivial, trivial⟩, Submodule.zero_mem _⟩
  have h := S.sliceCharts.inner_coord_fibreAdjoint
    (fun z u _ => S.linearQuadAt_mem p.1 z u) (mem_extChartAt_source (I := 𝓡 4) x) hmem (w.2.1 x)
  rw [← hC'] at h
  replace h := (congrArg (fun t => ⟪S.sliceCharts.coord x x t, S.sliceCharts.coord x x (w.1 x)⟫)
    (S.linearQuadAt_oneForm p.1 x β)).symm.trans h
  have hr : ⟪S.sliceCharts.coord x x (((0, β), 0) : S.SliceFibre x),
      S.sliceCharts.coord x x ((C' w).1 x)⟫ = 0 := by
    show ⟪WithLp.toLp 2 (WithLp.toLp 2 (S.plusCharts.coord x x 0, S.oneFormCharts.coord x x β),
        S.codomainCharts.coord x x 0),
      WithLp.toLp 2 (WithLp.toLp 2 (S.plusCharts.coord x x ((C' w).1 x).1.1,
        S.oneFormCharts.coord x x ((C' w).1 x).1.2),
        S.codomainCharts.coord x x ((C' w).1 x).2)⟫ = 0
    simp only [WithLp.prod_inner_apply, hC0, map_zero, inner_zero_left, inner_zero_right, add_zero]
  have h2 := h.trans hr
  change ⟪WithLp.toLp 2 (S.domainCharts.coord x x 0,
      WithLp.toLp 2 (S.minusCharts.coord x x
        ((Complex.I / 2) • (S.oneFormAction (S.indexAt x.base) x.base β *ᵥ (p.1 x).1.1)),
        S.selfDualCharts.coord x x 0)),
    WithLp.toLp 2 (S.domainCharts.coord x x (w.1 x).1,
      WithLp.toLp 2 (S.minusCharts.coord x x (w.1 x).2.1,
        S.selfDualCharts.coord x x (w.1 x).2.2))⟫ = 0 at h2
  simp only [WithLp.prod_inner_apply, map_zero, inner_zero_left, zero_add, add_zero] at h2
  change ⟪(WithLp.toLp 2 (S.coordMinus (S.indexAt x.base) (S.indexAt x.base) x.base *ᵥ
      ((Complex.I / 2) • (S.oneFormAction (S.indexAt x.base) x.base β *ᵥ (p.1 x).1.1))) :
        EuclideanSpace ℂ (Fin 2)),
    (WithLp.toLp 2 (S.coordMinus (S.indexAt x.base) (S.indexAt x.base) x.base *ᵥ (w.1 x).2.1) :
      EuclideanSpace ℂ (Fin 2))⟫ = 0 at h2
  simpa only [coordMinus_indexAt_self, one_mulVec] using h2

/-- **An obstruction orthogonal to the perturbations vanishes near a point at which the spinor
does not.** -/
theorem eventually_eq_zero_of_obstruction [PreconnectedSpace M] {p : S.sliceCharts.sections}
    (hdir : ∀ x, (A.diracPlus (S.sliceSpinor p)).1 x + (Complex.I / 2) •
      (S.oneFormAction (S.indexAt x) x (S.sliceForm p x) *ᵥ (S.sliceSpinor p).1 x) = 0)
    {y₀ : M} (hy₀ : (S.sliceSpinor p).1 y₀ ≠ 0) (C' : End ℝ S.sliceCharts.sections)
    (hC' : ∀ v x, (C' v).1 x = S.sliceCharts.fibreAdjoint (S.linearQuadAt p.1) x (v.1 x))
    {w : S.sliceCharts.sections} (hw : (A.sliceEquation hξ hsd).Q w = w)
    (hker : (A.sliceOperator + ((A.sliceEquation hξ hsd).zeroOrderAt p + C')) w = 0)
    (hlin : ∀ v, (A.sliceEquation hξ hsd).P v = v →
      ⟪w, (A.sliceEquation hξ hsd).linearised p v⟫ = 0)
    (hpert : ∀ β hβ hβs, ⟪w, S.sliceValue 0 (β := β) hβ hβs⟫ = 0) :
    ∀ᶠ x in 𝓝 (Refined.toBase.symm y₀ : S.Cover), w.1 x = 0 := by
  obtain ⟨hw1, hwe⟩ := A.eq_zero_and_inner_eq_zero_of_Q hξ hsd hw
  have hθ0 := S.sliceTwoForm_eq_zero hw1 hpert
  have hf0 := A.sliceScalar_eq_zero hξ hsd hdir hw1 hwe hθ0 hlin
  have hC0 := A.sliceForm_adjoint_eq_zero hξ hsd C' hker hw1 hθ0 hf0
  filter_upwards [(Refined.toBase (H := E4) (U := S.frameNhds)).continuous.continuousAt.eventually
    (show ∀ᶠ y in 𝓝 (Refined.toBase (Refined.toBase.symm y₀ : S.Cover)),
      (S.sliceSpinor p).1 y ≠ 0 from S.eventually_plus_ne_zero _ hy₀)] with x hx
  exact Prod.ext (hw1 x) (Prod.ext (minusPart_eq_zero C' hC' x (congrFun hC0 x.base) hx)
    (Prod.ext (hθ0 x.base) (hf0 x.base)))

omit [T2Space M] [CompactSpace M] in
/-- A combination of perturbations is a perturbation. -/
theorem exists_sliceValue_of_mem_span {s : S.sliceCharts.sections}
    (hs : s ∈ Submodule.span ℝ {s | ∃ β hβ hβs, s = S.sliceValue 0 (β := β) hβ hβs}) :
    ∃ β hβ hβs, s = S.sliceValue 0 (β := β) hβ hβs := by
  induction hs using Submodule.span_induction with
  | mem s hs => exact hs
  | zero => exact ⟨0, isSmoothForm_zero, map_zero _, Subtype.ext rfl⟩
  | add s t _ _ ihs iht =>
    obtain ⟨β, hβ, hβs, rfl⟩ := ihs
    obtain ⟨β', hβ', hβs', rfl⟩ := iht
    refine ⟨β + β', hβ.add hβ', ?_, Subtype.ext (funext fun x => ?_)⟩
    · show hodgeStar g o 2 _ = _
      rw [map_add, hβs, hβs']
    · show (((0 : Fin 2 → ℂ) + 0, (0 : S.OneFormAt x) + 0), ((0 : Fin 2 → ℂ) + 0,
        (β x.base + β' x.base, (0 : ℝ) + 0))) = _
      simp only [add_zero]
      rfl
  | smul r s _ ihs =>
    obtain ⟨β, hβ, hβs, rfl⟩ := ihs
    refine ⟨r • β, hβ.const_smul r, ?_, Subtype.ext (funext fun x => ?_)⟩
    · show hodgeStar g o 2 _ = _
      rw [map_smul, hβs]
    · show ((r • (0 : Fin 2 → ℂ), r • (0 : S.OneFormAt x)), (r • (0 : Fin 2 → ℂ),
        (r • β x.base, r • (0 : ℝ)))) = _
      simp only [smul_zero]
      rfl

/-- **The symmetrised linearisation**: the term of order zero has a fibrewise adjoint with
which it makes a solvable operator with unique continuation. -/
theorem exists_adjoint_zeroOrderAt [PreconnectedSpace M] (p : S.sliceCharts.sections) :
    ∃ C' : End ℝ S.sliceCharts.sections,
      (∀ v x, (C' v).1 x = S.sliceCharts.fibreAdjoint (S.linearQuadAt p.1) x (v.1 x)) ∧
      (∀ u v, ⟪(A.sliceEquation hξ hsd).zeroOrderAt p u, v⟫ = ⟪u, C' v⟫) ∧
      SpectralFlow.SolvableOperator
        (A.sliceOperator + ((A.sliceEquation hξ hsd).zeroOrderAt p + C')) ∧
      ∀ w, (A.sliceOperator + ((A.sliceEquation hξ hsd).zeroOrderAt p + C')) w = 0 →
        ∀ x₀ : S.Cover, (∀ᶠ x in 𝓝 x₀, w.1 x = 0) → w = 0 := by
  have : PreconnectedSpace S.Cover :=
    (Refined.toBase (H := E4) (U := S.frameNhds)).symm.surjective.denseRange.preconnectedSpace
      (Refined.toBase (H := E4) (U := S.frameNhds)).symm.continuous
  obtain ⟨C', hC', hadj, a₁, hdirac⟩ := S.sliceCharts.exists_adjoint_isDirac volume
    A.isDirac_sliceOperator ((A.sliceEquation hξ hsd).zeroOrderAt p) (S.linearQuadAt p.1)
    (fun x u _ => S.linearQuadAt_mem p.1 x u) (A.zeroOrderAt_apply_val hξ hsd p)
  exact ⟨C', hC', hadj, hdirac.solvableOperator, fun w hw x₀ h =>
    S.sliceCharts.eq_zero_of_eventually_eq_zero volume hdirac hw h⟩

/-- **Transversality at irreducible monopoles**: every section of the equations is a value of
the linearised equation plus a perturbation. -/
theorem exists_linearised_eq_add_sliceValue [PreconnectedSpace M] {p : S.sliceCharts.sections}
    (hdir : ∀ x, (A.diracPlus (S.sliceSpinor p)).1 x + (Complex.I / 2) •
      (S.oneFormAction (S.indexAt x) x (S.sliceForm p x) *ᵥ (S.sliceSpinor p).1 x) = 0)
    (hirr : ∃ x, (S.sliceSpinor p).1 x ≠ 0) {z : S.sliceCharts.sections}
    (hz : (A.sliceEquation hξ hsd).Q z = z) :
    ∃ v β hβ hβs, (A.sliceEquation hξ hsd).P v = v ∧
      (A.sliceEquation hξ hsd).linearised p v + S.sliceValue 0 (β := β) hβ hβs = z := by
  have hG : LinearMap.IsSymmetric (S.domainCharts.fstGrading S.codomainCharts) :=
    S.domainCharts.isSymmetric_fstGrading S.codomainCharts volume rfl
  have hval : ∀ β hβ hβs, (A.sliceEquation hξ hsd).Q (S.sliceValue 0 (β := β) hβ hβs) =
      S.sliceValue 0 hβ hβs := fun β hβ hβs => by
    simp only [sliceEquation_Q, S.fstGrading_sliceValue,
      SpectralFlow.SolvableOperator.lineProjection_apply, S.inner_constSection_sliceValue,
      mul_zero, zero_smul, sub_zero]
  obtain ⟨C', hC', hadj, hsolv, huc⟩ := A.exists_adjoint_zeroOrderAt hξ hsd p
  obtain ⟨y₀, hy₀⟩ := hirr
  obtain ⟨v, s, hv, hs, hvs⟩ := (A.sliceEquation hξ hsd).exists_linearised_eq_add_of_adjoint
    (fun u v => hG u v)
    (fun u v => SpectralFlow.SolvableOperator.inner_sub_lineProjection hG u v)
    (fun u => SpectralFlow.SolvableOperator.sub_lineProjection_apply_image (fun _ => rfl) hG
      S.fstGrading_constSection u) C' hadj hsolv
    (Submodule.span ℝ {s | ∃ β hβ hβs, s = S.sliceValue 0 (β := β) hβ hβs})
    (fun w hw hker hlin hpert => huc w hker _
      (A.eventually_eq_zero_of_obstruction hξ hsd hdir hy₀ C' hC' hw hker hlin fun β hβ hβs =>
        (congrArg (fun r => ⟪w, r⟫) (hval β hβ hβs)).symm.trans
          (hpert _ (Submodule.subset_span ⟨β, hβ, hβs, rfl⟩)))) hz
  obtain ⟨β, hβ, hβs, hs'⟩ := exists_sliceValue_of_mem_span hs
  refine ⟨v, β, hβ, hβs, hv, ?_⟩
  subst hs'
  exact (congrArg (fun r => _ + r) (hval β hβ hβs)).symm.trans hvs

end DeterminantConnection

end SpincStructureFour

end Manifold
