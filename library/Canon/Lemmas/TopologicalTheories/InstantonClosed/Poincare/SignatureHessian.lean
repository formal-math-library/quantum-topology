/-
The odd signature operator for one orientation and the extended Hessian in a frame of the other.
-/
import Canon.Gauge.SpectralFlow
import Canon.InstantonFloer.Closed.Trajectory
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Poincare.CovariantForms
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.SmoothStar
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.HodgeStarInverse
import Canon.Lemmas.Manifold.HodgeStarOrthonormal
import Canon.Lemmas.SpectralFlow.Flow

/-!
# The odd signature operator in a frame of the opposite orientation

Let `e` be an orthonormal frame of `g` that is positive for `-o`.  A pair `(γ, b)` gives the
one-form with the components `b` and the three-form `⋆γ` for `o`.  Under this the odd signature
operator of `g`, `o` and a connection is minus the extended Hessian in `e`, so the eigenvectors
for `μ` are those of the extended Hessian for `-μ`.

## Main definitions

* `FarTopology.InstantonClosed.signatureForms`: the forms of a pair.

## Main results

* `FarTopology.InstantonClosed.mem_eigenspace_oddSignatureOperator_iff`: the eigenvectors.
-/

open Module Set InstantonFloer.Closed
open scoped Manifold ContDiff Bundle Quaternion Matrix.Norms.L2Operator
open Matrix (specialUnitaryGroup)
open Quaternion (toMatrix toMatrixCLM ofMatrixCLM)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

section Star

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The star of an inner product space changes sign with the orientation. -/
theorem orientationStar_neg (o : Orientation ℝ W (Fin n)) {k l : ℕ} (α : W [⋀^Fin k]→L[ℝ] V) :
    (-o).hodgeStar l α = -o.hodgeStar l α := by
  by_cases h : l + k = n
  · ext v
    simp [Orientation.hodgeStar, dif_pos h, Orientation.iteratedCurryLeft_apply_append,
      Orientation.volumeFormL, Orientation.volumeForm_neg_orientation, Finset.sum_neg_distrib]
  · simp [Orientation.hodgeStar, dif_neg h]

/-- The star keeps the values in a subspace. -/
theorem orientationStar_apply_mem (o : Orientation ℝ W (Fin n)) {k l : ℕ} (S : Submodule ℝ V)
    {α : W [⋀^Fin k]→L[ℝ] V} (hα : ∀ v, α v ∈ S) (v : Fin l → W) : o.hodgeStar l α v ∈ S := by
  by_cases h : l + k = n
  · simp only [Orientation.hodgeStar, LinearMap.coe_mk, AddHom.coe_mk, dif_pos h,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply]
    exact S.smul_mem _ (S.sum_mem fun f _ => S.smul_mem _ (hα _))
  · simp [Orientation.hodgeStar, dif_neg h]

end Star

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Manifold.Orientation I M} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The star of a manifold changes sign with the orientation. -/
theorem hodgeStar_eq_neg_star_neg (l : ℕ) (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    Manifold.hodgeStar g o l η = -Manifold.hodgeStar g (-o) l η := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
  funext x
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  exact orientationStar_neg (o.toFun x) (η x)

/-- The star keeps the values in a subspace. -/
theorem hodgeStar_apply_mem (l : ℕ) (S : Submodule ℝ V)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (hη : ∀ x v, η x v ∈ S) (x : M)
    (v : Fin l → TangentSpace I x) : Manifold.hodgeStar g o l η x v ∈ S := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  exact orientationStar_apply_mem (o.toFun x) S (hη x) v

end Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (g) (e : OrientedFrame (-o))

/-- The frame is a positive orthonormal basis of the opposite orientation at every point. -/
theorem toBasisAt_orthonormal
    (hg : ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0) (x : M) :
    ∀ i j, g.inner x (e.isFrame.toBasisAt (mem_univ x) i) (e.isFrame.toBasisAt (mem_univ x) j) =
      if i = j then 1 else 0 := fun i j => by
  rw [e.isFrame.toBasisAt_coe, e.isFrame.toBasisAt_coe]
  exact hg x i j

variable {g} {e} (hg : ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0)

include hg

/-- The star of a one-form on the pairs of the frame. -/
theorem hodgeStar_oneForm_opposite (a : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] V) (x : M)
    (i : Fin 3) :
    Manifold.hodgeStar g o 2 a x ![e.toFun (i + 1) x, e.toFun (i + 2) x] =
      -a x ![e.toFun i x] := by
  rw [hodgeStar_eq_neg_star_neg]
  exact congrArg Neg.neg (Manifold.hodgeStar_one_form_apply_frame g (-o)
    finrank_euclideanSpace_fin e.isFrame hg e.positive a x i)

/-- The star of a two-form on the frame. -/
theorem hodgeStar_twoForm_opposite (a : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] V) (x : M)
    (i : Fin 3) :
    Manifold.hodgeStar g o 1 a x ![e.toFun i x] =
      -a x ![e.toFun (i + 1) x, e.toFun (i + 2) x] := by
  rw [hodgeStar_eq_neg_star_neg]
  have h := Manifold.hodgeStar_two_form_apply_orthonormal_basis g (-o) finrank_euclideanSpace_fin
    (e.isFrame.toBasisAt (mem_univ x)) (toBasisAt_orthonormal g e hg x) (e.positive x) a i
  simp only [e.isFrame.toBasisAt_coe] at h
  exact congrArg Neg.neg h

/-- The star of a function on the frame. -/
theorem hodgeStar_function_opposite (f : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] V) (x : M) :
    Manifold.hodgeStar g o 3 f x ![e.toFun 0 x, e.toFun 1 x, e.toFun 2 x] = -f x ![] := by
  rw [hodgeStar_eq_neg_star_neg]
  have h := Manifold.hodgeStar_function_apply g (-o) finrank_euclideanSpace_fin f x
    (e.isFrame.toBasisAt (mem_univ x)) (toBasisAt_orthonormal g e hg x) (e.positive x)
  simp only [e.isFrame.toBasisAt_coe] at h
  exact congrArg Neg.neg h

/-- Three-forms with the same value on the frame are equal. -/
theorem threeForm_eq_of_frame {a a' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] V}
    (h : ∀ x, a x ![e.toFun 0 x, e.toFun 1 x, e.toFun 2 x] =
      a' x ![e.toFun 0 x, e.toFun 1 x, e.toFun 2 x]) : a = a' := by
  refine sub_eq_zero.1 (Manifold.eq_zero_of_hodgeStar_volume_eq_zero g (-o)
    finrank_euclideanSpace_fin (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
  have h3 := Manifold.hodgeStar_three_form_apply_orthonormal_basis g (-o)
    finrank_euclideanSpace_fin (e.isFrame.toBasisAt (mem_univ x)) (toBasisAt_orthonormal g e hg x)
    (e.positive x) (a - a')
  simp only [e.isFrame.toBasisAt_coe] at h3
  rw [Subsingleton.elim v ![]]
  exact h3.trans (sub_eq_zero.2 (h x))

omit hg

variable (g e) in
/-- The forms of a pair: the one-form with the components of the form and the star of the
function. -/
def signatureForms : Pair M →ₗ[ℝ]
    ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
      ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) where
  toFun u := (Manifold.ofFrame e.isFrame fun a y => toMatrix (u.2 a y),
    Manifold.hodgeStar g o 3 fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 3) y) (Fin 0) (toMatrix (u.1 y)))
  map_add' u v := by
    refine Prod.ext (funext fun x => oneForm_eq_of_frame (e := e) _ _ fun a => ?_) ?_
    · simp [map_add]
    · rw [Prod.snd_add]
      refine Eq.trans (congrArg (Manifold.hodgeStar g o 3) (funext fun x => ?_))
        (map_add (Manifold.hodgeStar g o 3) _ _)
      exact ContinuousAlternatingMap.ext fun w => by simp [map_add]
  map_smul' c u := by
    refine Prod.ext (funext fun x => oneForm_eq_of_frame (e := e) _ _ fun a => ?_) ?_
    · simp [map_smul]
    · rw [RingHom.id_apply, Prod.smul_snd]
      refine Eq.trans (congrArg (Manifold.hodgeStar g o 3) (funext fun x => ?_))
        (map_smul (Manifold.hodgeStar g o 3) _ _)
      exact ContinuousAlternatingMap.ext fun w => by simp [map_smul]

/-- The forms determine the pair. -/
theorem signatureForms_injective : Function.Injective (signatureForms g e) := fun u v h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext (funext fun x => Quaternion.toMatrix_injective ?_)
    (funext fun a => funext fun x => Quaternion.toMatrix_injective ?_)
  · have h3 := congrArg (fun β => Manifold.hodgeStar g o 0 β x ![]) h2
    simpa [signatureForms,
      Manifold.hodgeStar_hodgeStar_function g o finrank_euclideanSpace_fin] using h3
  · simpa [signatureForms] using congrArg (fun η => η x ![e.toFun a x]) h1

/-- The forms of a smooth pair are in the domain of the operator. -/
theorem signatureForms_mem_domain {A : Form M} (hA : IsConnection A) {u : Pair M}
    (hu : IsSmoothPair u) :
    signatureForms g e u ∈ (Gauge.IsSpectralFlow.oddSignatureOperator
      (gaugeConnection e hA) g o).domain := by
  have hS : ∀ q : ℍ[ℝ], q.re = 0 →
      toMatrix q ∈ Submodule.span ℝ (Gauge.lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) :=
    fun q hq => Submodule.subset_span (Quaternion.toMatrix_mem_lieAlgebra hq)
  have hf : Manifold.IsSmoothForm (𝓡 3) fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 3) y) (Fin 0) (toMatrix (u.1 y)) :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 (toMatrixCLM.contDiff.comp_contMDiff hu.1)
  have ha : (gaugeConnection e hu.2.2).toFun ∈
      Gauge.lieAlgebraForms (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ) 1 :=
    ⟨(gaugeConnection e hu.2.2).smooth',
      fun x v => Submodule.subset_span ((gaugeConnection e hu.2.2).mem_lieAlgebra' x v)⟩
  have hs := Gauge.hasSmoothStar g o (Matrix (Fin 2) (Fin 2) ℂ)
  refine ⟨⟨ha, hs 0 3 _ hf, hodgeStar_apply_mem 3 _ fun x v => ?_⟩,
    ⟨hs 1 2 _ ha.1, hodgeStar_apply_mem 2 _ ha.2⟩, ?_⟩
  · exact hS _ (hu.2.1 x)
  · show Manifold.hodgeStar g o 0 (Manifold.hodgeStar g o 3 _) ∈ _
    rw [Manifold.hodgeStar_hodgeStar_function g o finrank_euclideanSpace_fin]
    exact ⟨hf, fun x v => hS _ (hu.2.1 x)⟩

include hg

/-- **The operator on the forms of a smooth pair** gives the forms of minus the Hessian. -/
theorem oddSignatureOperator_signatureForms {A : Form M} (hA : IsConnection A) {u : Pair M}
    (hu : IsSmoothPair u) :
    Gauge.IsSpectralFlow.oddSignatureOperator (gaugeConnection e hA) g o
        ⟨signatureForms g e u, signatureForms_mem_domain hA hu⟩ =
      signatureForms g e (-extendedHessian e A u) := by
  have hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u.2 a) := fun a => (hu.2.2 a).1
  have hs := Gauge.hasSmoothStar g o (Matrix (Fin 2) (Fin 2) ℂ)
  set a₁ := Manifold.ofFrame e.isFrame fun a y => toMatrix (u.2 a y)
  set f : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) y) (Fin 0)
      (toMatrix (u.1 y))
  change (Manifold.hodgeStar g o 1 ((gaugeConnection e hA).covariantExtDeriv a₁) -
      (gaugeConnection e hA).covariantExtDeriv
        (Manifold.hodgeStar g o 0 (Manifold.hodgeStar g o 3 f)),
    (gaugeConnection e hA).covariantExtDeriv (Manifold.hodgeStar g o 2 a₁)) = _
  rw [Manifold.hodgeStar_hodgeStar_function g o finrank_euclideanSpace_fin]
  refine Prod.ext (funext fun x => oneForm_eq_of_frame (e := e) _ _ fun a => ?_)
    (threeForm_eq_of_frame hg fun x => ?_)
  · simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
    rw [hodgeStar_twoForm_opposite hg, covariantExtDeriv_oneForm_frame hA hb,
      covariantExtDeriv_function_frame hA hu.1]
    simp [signatureForms, extendedHessian, sub_eq_add_neg, add_comm]
  · have hsm : Manifold.IsSmoothForm (𝓡 3) (Manifold.hodgeStar g o 2 a₁) :=
      hs 1 2 _ (Manifold.isSmoothForm_ofFrame e.isFrame fun a =>
        toMatrixCLM.contDiff.comp_contMDiff (hb a))
    have hval : ∀ a y, Manifold.hodgeStar g o 2 a₁ y ![e.toFun (a + 1) y, e.toFun (a + 2) y] =
        toMatrix ((-u.2) a y) := fun a y => by
      rw [hodgeStar_oneForm_opposite hg]
      simp [a₁]
    rw [covariantExtDeriv_twoForm_frame hA (b := -u.2) (fun a => (hb a).neg) hsm hval]
    simp only [signatureForms, LinearMap.coe_mk, AddHom.coe_mk, hodgeStar_function_opposite hg]
    have hneg : covAdjoint e A (-u.2) x = -covAdjoint e A u.2 x := by
      have hd : ∀ k, e.deriv k ((-u.2) k) x = -e.deriv k (u.2 k) x := fun k => by
        rw [show (-u.2) k = (-1 : ℝ) • u.2 k from (neg_one_smul ℝ (u.2 k)).symm,
          e.deriv_const_smul k _ ((hb k x).mdifferentiableAt (by simp)), neg_one_smul]
      simp only [covAdjoint, hd]
      simp only [Pi.neg_apply, Ring.lie_def, mul_neg, neg_mul, smul_neg, Fin.sum_univ_three]
      abel
    simp [extendedHessian, hneg]

/-- **The eigenvectors of the odd signature operator** for `μ` are the forms of those of the
extended Hessian for `-μ`. -/
theorem mem_eigenspace_oddSignatureOperator_iff {A : Form M} (hA : IsConnection A) (μ : ℝ)
    (q : ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
      ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) :
    q ∈ SpectralFlow.eigenspace
        (Gauge.IsSpectralFlow.oddSignatureOperator (gaugeConnection e hA) g o) μ ↔
      ∃ u, IsSmoothPair u ∧ extendedHessian e A u = (-μ) • u ∧ signatureForms g e u = q := by
  constructor
  · intro hq
    obtain ⟨hq, h⟩ := SpectralFlow.mem_eigenspace.1 hq
    obtain ⟨⟨h1, -⟩, -, h0⟩ := id hq
    have hre : ∀ {X : Matrix (Fin 2) (Fin 2) ℂ},
        X ∈ Submodule.span ℝ (Gauge.lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) →
        (ofMatrixCLM X).re = 0 ∧ toMatrix (ofMatrixCLM X) = X := fun {X} hX => by
      obtain ⟨p, hp, rfl⟩ := Quaternion.exists_toMatrix_eq_of_mem_span_lieAlgebra hX
      rw [Quaternion.ofMatrixCLM_toMatrix]
      exact ⟨hp, rfl⟩
    have h0' : Manifold.hodgeStar g o 0 q.2 ∈
        Gauge.lieAlgebraForms (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ) 0 := h0
    set u : Pair M := (fun x => ofMatrixCLM (Manifold.hodgeStar g o 0 q.2 x ![]),
      fun a x => ofMatrixCLM (q.1 x ![e.toFun a x]))
    have hu : IsSmoothPair u := by
      refine ⟨ofMatrixCLM.contDiff.comp_contMDiff ?_, fun x => (hre (h0'.2 x _)).1,
        fun a => ⟨ofMatrixCLM.contDiff.comp_contMDiff
          (h1.1.contMDiff_apply_vectorField (e.contMDiff_toFun a)),
          fun x => (hre (h1.2 x _)).1⟩⟩
      refine (Manifold.isSmoothForm_constOfIsEmpty_iff _).1 ?_
      rw [← Manifold.eq_constOfIsEmpty]
      exact h0'.1
    have huq : signatureForms g e u = q := by
      refine Prod.ext (funext fun x => oneForm_eq_of_frame (e := e) _ _ fun a => ?_) ?_
      · simpa [signatureForms, u] using (hre (h1.2 x _)).2
      · refine Eq.trans (congrArg (Manifold.hodgeStar g o 3) (funext fun x =>
          ContinuousAlternatingMap.ext fun v => ?_))
          (Manifold.hodgeStar_hodgeStar_volume g o finrank_euclideanSpace_fin q.2)
        rw [Subsingleton.elim v ![]]
        simpa [u] using (hre (h0'.2 x ![])).2
    refine ⟨u, hu, ?_, huq⟩
    have h' := oddSignatureOperator_signatureForms hg hA hu
    rw [show (⟨_, signatureForms_mem_domain hA hu⟩ :
      (Gauge.IsSpectralFlow.oddSignatureOperator (gaugeConnection e hA) g o).domain) = ⟨q, hq⟩
      from Subtype.ext huq, h, ← huq, ← map_smul] at h'
    rw [neg_smul, signatureForms_injective h', neg_neg]
  · rintro ⟨u, hu, h, rfl⟩
    refine SpectralFlow.mem_eigenspace.2 ⟨signatureForms_mem_domain hA hu, ?_⟩
    rw [oddSignatureOperator_signatureForms hg hA hu, h, neg_smul, neg_neg, map_smul]

end FarTopology.InstantonClosed

end
