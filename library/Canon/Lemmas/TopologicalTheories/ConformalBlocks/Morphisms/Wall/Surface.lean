/-
The composition of frame exponents on a curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Periods
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Bilinear
import Canon.Lemmas.Supplements.FrameExponentBranch

/-!
# Frame exponents on a curve

The holomorphic representatives of the classes give every complex structure of a marked surface a
map of periods.  So all matrices of periods of two Lagrangian subgroups give the same frame exponent
and the exponents of three subgroups compose with Wall's index.

## Main results

* `FarTopology.ConformalBlocks.exists_isPeriodMap`: the map of periods.
* `FarTopology.ConformalBlocks.IsPeriodRatio.isFrameExponent`: the exponent of a matrix of periods.
* `FarTopology.ConformalBlocks.IsFrameExponent.unique`,
  `FarTopology.ConformalBlocks.IsFrameExponent.add_sub`: uniqueness and composition.
-/

open AlgebraicTopology BordismB StableMappingClass.Moduli
open scoped Manifold ComplexConjugate Matrix

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : MarkedSurface} (C : ComplexStructure S.surface)

/-- **Every curve has a map of periods.** -/
theorem exists_isPeriodMap :
    ∃ (n : ℕ) (per : singularCohomologyB ℤ S.surface.carrier ℤ 1 →ₗ[ℤ] (Fin n → ℂ)),
      letI := C.chartedSpace
      FrameCocycle.IsPeriodMap S per := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  let V := RiemannSurface.holomorphicOneForms S.surface.carrier
  let cd : InnerProductSpace.Core ℂ V := holomorphicCore
  let : NormedAddCommGroup V := cd.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore cd.toCore
  obtain ⟨Θ, hspan, -, hβ, hper⟩ := exists_holomorphicPeriods C
  refine FrameCocycle.exists_isPeriodMap Θ hspan (c := -4) (by norm_num)
    (fun a b => hβ S.cupForm S.isCupPairing_cupForm a b) fun η hη => ?_
  obtain ⟨θ, hθ, rfl⟩ := exists_covectorOfForm_eq C.hasRegularCharts hη
  have hc := isClosedField_of_mem_holomorphicForms C.hasRegularCharts C.contMDiffOn_chart
    (covectorOfForm_mem C.hasRegularCharts hθ)
  refine ⟨(-2 * Complex.I) • ⟨θ, hθ⟩, fun a γ hγ => ?_⟩
  rw [hc.pathIntegral_eq_periodMap hγ, hper a θ hθ hc, inner_smul_right]
  rfl

open FrameCocycle in
/-- A matrix of periods of one curve is a ratio of isotropic frames whose pairing is that of the
two bases. -/
theorem FrameCocycle.IsPeriodMap.ratio_spec [ChartedSpace ℂ S.surface.carrier] {g : ℕ}
    {per : singularCohomologyB ℤ S.surface.carrier ℤ 1 →ₗ[ℤ] (Fin g → ℂ)}
    (h : IsPeriodMap S per) {L L' : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hL : S.surface.IsCupLagrangian L) (hL' : S.surface.IsCupLagrangian L') {n : ℕ}
    {a b : Fin n → singularCohomologyB ℤ S.surface.carrier ℤ 1}
    (hal : LinearIndependent ℤ a) (ha : Submodule.span ℤ (Set.range a) = L)
    (hbl : LinearIndependent ℤ b) (hb : Submodule.span ℤ (Set.range b) = L')
    {γ δ : Fin n → ℝ → S.surface.carrier}
    (hγ : ∀ i, IsDualLoop S.surface (a i) (γ i)) (hδ : ∀ i, IsDualLoop S.surface (b i) (δ i))
    {η : Fin n → CovectorField S.surface.carrier}
    (hη : ∀ j, η j ∈ holomorphicForms S.surface.carrier)
    (hunit : ∀ i j, pathIntegral (η j) (γ i) = if i = j then 1 else 0) :
    let R : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => pathIntegral (η j) (δ i)
    R.det ≠ 0 ∧ (∀ z ∈ (conjRatio R).charpoly.roots, ‖z‖ = 1) ∧
      (conjRatio R).charpoly.rootMultiplicity 1 =
        n - (toComplex (Matrix.of fun i j => (S.cupForm (a j) (b i) : ℝ))).rank := by
  intro R
  obtain ⟨rfl, -⟩ := h.eq_ratio hL (B := L') (R := R)
    ⟨a, b, γ, δ, η, hal, ha, hbl, hb, fun i => ⟨hγ i, hδ i⟩, hη, fun i j => ⟨hunit i j, rfl⟩⟩
  choose w hw using fun j => h.exists_dotProduct (η j) (hη j)
  set P := periodMatrix per a with hPdef
  set Q := periodMatrix per b with hQdef
  let W : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun l j => w j l
  have hPW : P * W = 1 := by
    ext i j
    rw [Matrix.one_apply, ← hunit i j, hw j _ _ (hγ i), Matrix.mul_apply]
    simp [hPdef, periodMatrix, W, dotProduct, mul_comm]
  have hR : R = Q * P⁻¹ := by
    rw [Matrix.inv_eq_right_inv hPW]
    ext i j
    simp [R, hw j _ _ (hδ i), Matrix.mul_apply, hQdef, periodMatrix, W, dotProduct, mul_comm]
  have hP : P.det ≠ 0 := h.det_periodMatrix_ne_zero hL ha
  have hQ : Q.det ≠ 0 := h.det_periodMatrix_ne_zero hL' hb
  have hcross : ∀ {u v : Fin n → singularCohomologyB ℤ S.surface.carrier ℤ 1} (i j : Fin n),
      crossMatrix (periodMatrix per u) (periodMatrix per v) i j =
        (imForm n) (per (u j)) (per (v i)) := by
    intro u v i j
    show (((periodMatrix per v) * (periodMatrix per u)ᴴ) i j).im =
      (star (per (u j)) ⬝ᵥ per (v i)).im
    rw [Matrix.mul_apply, dotProduct]
    simp [periodMatrix, mul_comm]
  have hgram : ∀ {C : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
      {u : Fin n → singularCohomologyB ℤ S.surface.carrier ℤ 1},
      S.surface.IsCupLagrangian C → Submodule.span ℤ (Set.range u) = C →
        HasRealGram (periodMatrix per u) := by
    intro C u hC hu
    refine Matrix.ext fun i j => ?_
    refine (hcross i j).trans ((h.isLagrangianB_span hC).1 _ ?_ _ ?_) <;>
      exact Submodule.subset_span ⟨_, hu ▸ Submodule.subset_span ⟨_, rfl⟩, rfl⟩
  have hC : crossMatrix P Q = Matrix.of fun i j => (S.cupForm (a j) (b i) : ℝ) :=
    Matrix.ext fun i j => (hcross i j).trans (h.imForm_eq _ _)
  refine ⟨?_, hR ▸ norm_root_ratio hP hQ (hgram hL ha) (hgram hL' hb), ?_⟩
  · rw [hR, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero hQ (inv_ne_zero hP)
  · rw [hR, rootMultiplicity_ratio hP hQ (hgram hL ha) (hgram hL' hb), hC]

variable {A B D : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}

/-- **The logarithm followed from the cusp is Souriau's** for a matrix of periods. -/
theorem IsPeriodRatio.isCuspLogarithm_iff {S : BordismB.ClosedOrientedManifold 2}
    (C : ComplexStructure S) {A B : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hA : S.IsCupLagrangian A) (hB : S.IsCupLagrangian B) {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (h : letI := C.chartedSpace; IsPeriodRatio S A B R) {Λ : ℂ} :
    IsCuspLogarithm R Λ ↔ Λ = frameExponent R := by
  let := C.chartedSpace
  let T : MarkedSurface := ⟨S, ∅, fun p => absurd p.2 (Finset.notMem_empty _), A, hA⟩
  obtain ⟨g, per, hp⟩ := exists_isPeriodMap (S := T) C
  obtain ⟨a, b, γ, δ, η, hal, ha, hbl, hb, hd, hη, hR⟩ := h
  have hspec := hp.ratio_spec hA hB hal ha hbl hb (fun i => (hd i).1) (fun i => (hd i).2) hη
    fun i j => (hR i j).1
  rw [show (Matrix.of fun i j => pathIntegral (η j) (δ i)) = R from
    Matrix.ext fun i j => (hR i j).2.symm] at hspec
  exact Supplements.exists_continuousOn_iff_eq_frameExponent hspec.1 hspec.2.1

/-- **The exponent of a matrix of periods is the frame exponent** of the two subgroups. -/
theorem IsPeriodRatio.isFrameExponent {S : BordismB.ClosedOrientedManifold 2}
    (C : ComplexStructure S) {A B : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hA : S.IsCupLagrangian A) (hB : S.IsCupLagrangian B) {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (h : letI := C.chartedSpace; IsPeriodRatio S A B R) :
    letI := C.chartedSpace
    IsFrameExponent S A B (frameExponent R) :=
  ⟨⟨C, rfl⟩, hA, hB, n, R, h, (h.isCuspLogarithm_iff C hA hB).2 rfl⟩

/-- **The frame exponent is that of every matrix of periods** of the two subgroups. -/
theorem IsFrameExponent.eq_frameExponent {S : BordismB.ClosedOrientedManifold 2}
    {_ : ChartedSpace ℂ S.carrier} {A B : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)} {Λ : ℂ}
    (h : IsFrameExponent S A B Λ) {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : IsPeriodRatio S A B R) : Λ = frameExponent R := by
  obtain ⟨⟨C, rfl⟩, hA, hB, m, R', hR', hΛ⟩ := h
  let T : MarkedSurface := ⟨S, ∅, fun p => absurd p.2 (Finset.notMem_empty _), A, hA⟩
  let := C.chartedSpace
  obtain ⟨g, per, hp⟩ := exists_isPeriodMap (S := T) C
  rw [(hR'.isCuspLogarithm_iff C hA hB).1 hΛ]
  exact hp.frameExponent_eq hA hB hR' hR

/-- **The frame exponent of two subgroups is unique.** -/
theorem IsFrameExponent.unique {S : BordismB.ClosedOrientedManifold 2} {_ : ChartedSpace ℂ S.carrier}
    {A B : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)} {Λ Λ' : ℂ}
    (h : IsFrameExponent S A B Λ) (h' : IsFrameExponent S A B Λ') : Λ = Λ' := by
  obtain ⟨n, R, hR, -⟩ := h.2.2.2
  rw [h.eq_frameExponent hR, h'.eq_frameExponent hR]

/-- **Frame exponents compose with Wall's index.** -/
theorem IsFrameExponent.add_sub (hA : ∀ a ∈ A, ∀ b ∈ A, S.cupForm a b = 0)
    (hB : ∀ a ∈ B, ∀ b ∈ B, S.cupForm a b = 0) (hD : ∀ a ∈ D, ∀ b ∈ D, S.cupForm a b = 0)
    (hA' : S.surface.IsCupLagrangian A) (hB' : S.surface.IsCupLagrangian B)
    (hD' : S.surface.IsCupLagrangian D) {x y z : ℂ}
    (hx : letI := C.chartedSpace; IsFrameExponent S.surface A B x)
    (hy : letI := C.chartedSpace; IsFrameExponent S.surface B D y)
    (hz : letI := C.chartedSpace; IsFrameExponent S.surface A D z) :
    x + y - z = (Real.pi : ℂ) * Complex.I / 2 * (S.wallIndex A B D hA hB hD : ℂ) := by
  let := C.chartedSpace
  obtain ⟨n, per, hp⟩ := exists_isPeriodMap C
  obtain ⟨_, _, hR, -⟩ := hx.2.2.2
  obtain ⟨_, _, hR', -⟩ := hy.2.2.2
  obtain ⟨_, _, hR'', -⟩ := hz.2.2.2
  rw [hx.eq_frameExponent hR, hy.eq_frameExponent hR', hz.eq_frameExponent hR'']
  exact hp.frameExponent_add_sub hA hB hD hA' hB' hD' hR hR' hR''

end FarTopology.ConformalBlocks

end
