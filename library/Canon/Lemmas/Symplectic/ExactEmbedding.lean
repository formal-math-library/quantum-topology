/-
Exact symplectic manifolds as submanifolds of a Hermitian vector space.
-/
import Canon.Lemmas.Bordism.Higher.EmbeddedImage
import Canon.Lemmas.Checks.Manifold.WhitneyEmbedding
import Canon.Lemmas.Manifold.BoundarylessImmersion
import Canon.Lemmas.Symplectic.EmbeddedForm
import Canon.Lemmas.Symplectic.FiniteHomology

/-!
# Exact symplectic manifolds as submanifolds of a Hermitian vector space

Every one-form on a manifold is the restriction of the Liouville form of a Hermitian vector space
for some closed embedding.  Hence the exact symplectic manifolds are the closed symplectic
submanifolds of Hermitian vector spaces with the restricted forms.

## Main results

* `EmbeddedKahler.exists_isSmoothEmbedding_liouvilleForm`
* `EmbeddedKahler.exists_isSmoothEmbedding_symplecticForm`
-/

open Function Manifold Set
open scoped ContDiff

namespace EmbeddedKahler

/-- Every one-form of a Euclidean space is the pullback of the Liouville form along a smooth map to
a Hermitian space with a linear left inverse. -/
private theorem exists_liouvilleForm_fderiv_eq {N : ℕ}
    {η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : ContDiff ℝ ∞ η) :
    ∃ (J : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℂ (Fin (N + 1)))
      (L : EuclideanSpace ℂ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N)), ContDiff ℝ ∞ J ∧
      LeftInverse L J ∧ ∀ y v, liouvilleForm (J y) (fderiv ℝ J y v) = η y ![v] := by
  let T (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N)) (F := ℝ)
      (0 : Fin 1)).symm (η y)
  have hT : ContDiff ℝ ∞ T := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin N)) (F := ℝ) (0 : Fin 1)).symm.contDiff.comp hη
  have hTη (y v) : T y v = η y ![v] := by
    refine congrArg (η y) (funext fun i => ?_)
    fin_cases i
    rfl
  have hsum (L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (y : EuclideanSpace ℝ (Fin N)) :
      ∑ i, y i * L (EuclideanSpace.single i 1) = L y := by
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr y]
    simp
  let p : Fin (N + 1) → EuclideanSpace ℝ (Fin N) → ℝ :=
    Fin.cons (fun _ => 1) fun i y => T y (EuclideanSpace.single i 1)
  let q : Fin (N + 1) → EuclideanSpace ℝ (Fin N) → ℝ := Fin.cons (fun y => T y y) fun i y => y i
  have hp (j) : ContDiff ℝ ∞ (p j) :=
    j.cases contDiff_const fun i => hT.clm_apply contDiff_const
  have hq (j) : ContDiff ℝ ∞ (q j) :=
    j.cases (hT.clm_apply contDiff_id) fun i => (contDiff_piLp_apply (𝕜 := ℝ) 2)
  let J (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℂ (Fin (N + 1)) :=
    WithLp.toLp 2 fun j => (p j y : ℂ) + (q j y : ℂ) * Complex.I
  have hJj (j) : ContDiff ℝ ∞ fun y => J y j :=
    (Complex.ofRealCLM.contDiff.comp (hp j)).add
      ((Complex.ofRealCLM.contDiff.comp (hq j)).mul contDiff_const)
  have hJ : ContDiff ℝ ∞ J := (contDiff_piLp 2).2 hJj
  have hd (y v : EuclideanSpace ℝ (Fin N)) (j) :
      fderiv ℝ J y v j = (fderiv ℝ (p j) y v : ℂ) + (fderiv ℝ (q j) y v : ℂ) * Complex.I := by
    have h1 : HasFDerivAt (fun y => J y j) (Complex.ofRealCLM.comp (fderiv ℝ (p j) y) +
        (Complex.ofRealCLM.comp (fderiv ℝ (q j) y)).smulRight Complex.I) y := 
      (Complex.ofRealCLM.hasFDerivAt.comp y ((hp j).differentiable (by simp) y).hasFDerivAt).add
        ((Complex.ofRealCLM.hasFDerivAt.comp y
          ((hq j).differentiable (by simp) y).hasFDerivAt).smul_const Complex.I)
    have h2 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (N + 1) => ℂ) j).hasFDerivAt.comp y
      (hJ.differentiable (by simp) y).hasFDerivAt
    exact DFunLike.congr_fun (h2.unique h1) v
  refine ⟨J, (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Complex.imCLM.comp (PiLp.proj 2 (fun _ => ℂ) i.succ)), hJ,
    fun y => ?_, fun y v => ?_⟩
  · ext i
    simp [J, q]
  · have hTd := (hT.differentiable (by simp) y).hasFDerivAt
    have h0 : fderiv ℝ (q 0) y v = T y v + fderiv ℝ T y v y :=
      DFunLike.congr_fun (hTd.clm_apply (hasFDerivAt_id y)).fderiv v
    have h1 (i : Fin N) : fderiv ℝ (p i.succ) y v = fderiv ℝ T y v (EuclideanSpace.single i 1) :=
      (DFunLike.congr_fun (hTd.clm_apply
        (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) y)).fderiv v).trans (by simp)
    have h2 (i : Fin N) : fderiv ℝ (q i.succ) y v = v i :=
      DFunLike.congr_fun (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y i).fderiv v
    have h3 : fderiv ℝ (p 0) y v = 0 := DFunLike.congr_fun (hasFDerivAt_const (1 : ℝ) y).fderiv v
    rw [liouvilleForm, symplecticForm, PiLp.inner_apply, ← hTη]
    simp only [RCLike.inner_apply, hd, Fin.sum_univ_succ, h0, h1, h2, h3]
    have h4 : ∑ i, fderiv ℝ T y v (EuclideanSpace.single i 1) * y i = fderiv ℝ T y v y :=
      (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans (hsum _ y)
    simp [J, p, q, Finset.sum_add_distrib, h4, hsum]

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E₀ H₀} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Every one-form is the restriction of a Liouville form.**  For each smooth one-form `θ` on a
manifold there is a closed embedding in a Hermitian space whose Liouville form restricts to `θ`. -/
theorem exists_isSmoothEmbedding_liouvilleForm {θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hθ : IsSmoothForm I θ) :
    ∃ (n : ℕ) (ι : M → EuclideanSpace ℂ (Fin n)),
      IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ ι ∧ IsClosed (range ι) ∧
      HigherBord.IsSubmanifold (Module.finrank ℝ E₀) (range ι) ∧
        ∀ x v, θ x ![v] =
          liouvilleForm (ι x) (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ι x v) := by
  obtain ⟨N, e, he, hec, hei⟩ :=
    Checks.WhitneyEmbedding.exists_embedding_euclidean_of_sigmaCompact I M
  obtain ⟨η, hη, rfl⟩ := IsSmoothEmbedding.exists_contDiff_pullback_eq
    ⟨Boundaryless.isImmersion_of_injective_mfderiv (by simp) he hei, hec.isEmbedding⟩
    hec.isClosed_range hθ
  obtain ⟨J, L, hJ, hL, hJη⟩ := exists_liouvilleForm_fderiv_eq hη
  have hd (x : M) (v : TangentSpace I x) :
      mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin (N + 1))) (J ∘ e) x v =
        fderiv ℝ J (e x) (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x v) := by
    rw [mfderiv_comp x (hJ.contMDiff.mdifferentiable (by simp) (e x))
      (he.mdifferentiable (by simp) x), mfderiv_eq_fderiv]
    rfl
  have hL' (y v) : L (fderiv ℝ J y v) = v := by
    have h1 := L.hasFDerivAt.comp y (hJ.differentiable (by simp) y).hasFDerivAt
    exact DFunLike.congr_fun (h1.unique ((hasFDerivAt_id y).congr_of_eventuallyEq
      (.of_forall hL))) v
  have hc := (hL.isClosedEmbedding L.continuous hJ.continuous).comp hec
  have hs : ContMDiff I 𝓘(ℝ, EuclideanSpace ℂ (Fin (N + 1))) ∞ (J ∘ e) := hJ.contMDiff.comp he
  have hi (x : M) : Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin (N + 1))) (J ∘ e) x) :=
    fun v w h => hei x ((hL' (e x) _).symm.trans
      ((congrArg L ((hd x v).symm.trans (h.trans (hd x w)))).trans (hL' (e x) _)))
  refine ⟨N + 1, J ∘ e, ⟨Boundaryless.isImmersion_of_injective_mfderiv (by simp) hs hi,
    hc.isEmbedding⟩, hc.isClosed_range,
    HigherBord.isSubmanifold_range_of_isClosedEmbedding hs hc hi, fun x v => ?_⟩
  have h : (fun i => mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x (![v] i)) =
      ![mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x v] := by
    funext i
    fin_cases i
    rfl
  rw [hd]
  exact (congrArg (η (e x)) h).trans (hJη (e x) _).symm

/-- **Exact symplectic manifolds are submanifolds of Hermitian spaces.**  Every symplectic manifold
whose form `σ` is the exterior derivative of a one-form `θ` has a closed embedding in a Hermitian
space as a symplectic submanifold, to which the symplectic form of the space restricts as `σ` and
its Liouville form as `θ`. -/
theorem exists_isSmoothEmbedding_symplecticForm (σ : SymplecticForm I M)
    {θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hθ : IsSmoothForm I θ)
    (hσ : Manifold.extDeriv I θ = σ.toFun) :
    ∃ (n : ℕ) (ι : M → EuclideanSpace ℂ (Fin n)),
      IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ ι ∧ IsClosed (range ι) ∧
      IsSymplecticSubmanifold (range ι) ∧
      (∀ x v, θ x ![v] =
        liouvilleForm (ι x) (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ι x v)) ∧
      ∀ x v w, σ.toFun x ![v, w] = @symplecticForm (EuclideanSpace ℂ (Fin n)) _ _
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ι x v)
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ι x w) := by
  obtain ⟨n, ι, hι, hc, hd, h⟩ := exists_isSmoothEmbedding_liouvilleForm hθ
  suffices h2 : ∀ x v w, σ.toFun x ![v, w] = symplecticForm (E := EuclideanSpace ℂ (Fin n))
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ι x v)
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ι x w) from
    ⟨n, ι, hι, hc, (isSymplecticSubmanifold_range_iff hι hd).2 ⟨σ, h2⟩, h, h2⟩
  obtain ⟨T, hT⟩ := exists_bilinear_eq_liouvilleForm (EuclideanSpace ℂ (Fin n))
  let α : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun y => .ofSubsingletonLIE (0 : Fin 1) (T y)
  have hα : IsSmoothForm 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (M := EuclideanSpace ℂ (Fin n)) α :=
    (isSmoothForm_self_iff α).2
      ((ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).contDiff.comp T.contDiff)
  have hdα (y u v : EuclideanSpace ℂ (Fin n)) :
      extDeriv 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) α y ![u, v] = symplecticForm u v := by
    refine (extDeriv_apply_of_forall_apply_eq_add (L := 0) (T := T) (fun y v => by
      rw [zero_apply, zero_add]
      rfl) y u v).trans ?_
    rw [hT, hT, liouvilleForm, liouvilleForm, symplecticForm, symplecticForm,
      ← inner_conj_symm v u, Complex.conj_im]
    ring
  have hθα : pullback I 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ι α = θ := by
    refine funext fun x => ContinuousAlternatingMap.ext fun w => ?_
    have h1 : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    rw [h1, h]
    exact hT _ _
  intro x v w
  have h1 : (fun i => mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ι x (![v, w] i)) =
      ![mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ι x v,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ι x w] := by
    funext i
    fin_cases i <;> rfl
  rw [← hσ, ← hθα, extDeriv_pullback hα hι.contMDiff]
  exact (congrArg (extDeriv 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) α (ι x)) h1).trans (hdα _ _ _)

end EmbeddedKahler
