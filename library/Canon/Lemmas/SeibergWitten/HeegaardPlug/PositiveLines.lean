/-
The sign of the product of a one-form and a two-form along positive lines.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Skeleton

/-!
# Positive lines

The differential of the time times an area form of the surface is positive in the direction of
positive lines.  The same product is positive at a saddle.

## Main definitions

* `SeibergWitten.HeegaardPlug.lineBasis`: the vectors `1`, `i` of the plane and `1` of the line.
* `SeibergWitten.HeegaardPlug.lineOrientation`: their orientation.
* `SeibergWitten.HeegaardPlug.saddleForm`: the one-form near a saddle.

## Main results

* `SeibergWitten.HeegaardPlug.IsPositiveLine.sum_pos`: the product is positive on lines.
* `SeibergWitten.HeegaardPlug.preservesAt_of_sum_pos`: coordinates in which a product is positive
  preserve the orientation.
* `SeibergWitten.HeegaardPlug.sum_pos_of_saddle`: the product is positive near a saddle.
-/

open Complex Filter HeegaardFloer Manifold Metric Module Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The product of a one-form and a two-form on three vectors. -/
theorem sum_mul_eq_det_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Basis (Fin 3) ℝ E) (τ : E →L[ℝ] ℝ) (σ : E [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 3 → E) :
    ∑ k, τ (v k) * σ ![v (k + 1), v (k + 2)] =
      w.det v * ∑ k, τ (w k) * σ ![w (k + 1), w (k + 2)] := by
  have h0 : ∀ x y : E, σ ![x, y] = -σ ![y, x] := fun x y =>
    (congrArg σ (funext fun i => by fin_cases i <;> rfl)).trans
      (σ.toAlternatingMap.map_swap ![y, x] (zero_ne_one (α := Fin 2)))
  have h1 : ∀ v : Fin 3 → E, wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) τ) σ v =
      ∑ k, τ (v k) * σ ![v (k + 1), v (k + 2)] := by
    intro v
    have h2 : Fin.removeNth 0 v = ![v 1, v 2] := funext fun i => by fin_cases i <;> rfl
    have h3 : Fin.removeNth 1 v = ![v 0, v 2] := funext fun i => by fin_cases i <;> rfl
    have h4 : Fin.removeNth 2 v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
    rw [wedgeOneAt_apply, Fin.sum_univ_three, Fin.sum_univ_three, h2, h3, h4, h0 (v 0) (v 2)]
    simp [Fin.reduceAdd]
  have h2 := AlternatingMap.eq_smul_basis_det (e := w) (wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) τ) σ).toAlternatingMap
  rw [← h1, ← h1, mul_comm]
  exact congrArg (fun f : E [⋀^Fin 3]→ₗ[ℝ] ℝ => f v) h2

/-- The vectors `1`, `i` of the plane and `1` of the line. -/
def lineBasis : Basis (Fin 3) ℝ (ℂ × ℝ) :=
  (Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv

/-- The vectors of the basis. -/
theorem coe_lineBasis : ⇑lineBasis = ![((1 : ℂ), (0 : ℝ)), (I, 0), (0, 1)] := by
  funext k
  fin_cases k <;> simp [lineBasis, finSumFinEquiv, Fin.addCases]

/-- Two bases have the same orientation if and only if their determinant is positive. -/
theorem orientation_reindex_eq_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (h : Fin 3 ≃ Fin n) (v w : Basis (Fin 3) ℝ E) :
    (v.reindex h).orientation = (w.reindex h).orientation ↔ 0 < w.det v := by
  rw [Basis.orientation_reindex, Basis.orientation_reindex,
    (_root_.Orientation.reindex ℝ E h).injective.eq_iff, eq_comm, Basis.orientation_eq_iff_det_pos]

/-- The determinant of a linear map in the image of the basis. -/
theorem det_map_lineBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (ℂ × ℝ) ≃L[ℝ] E) (A : ℂ × ℝ →L[ℝ] ℂ × ℝ) {v : Fin 3 → E}
    (hv : ∀ k, v k = L (A (lineBasis k))) : (lineBasis.map L.toLinearEquiv).det v = A.det := by
  have h1 : (L.toLinearEquiv.symm ∘ v) = (A : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) ∘ lineBasis := by
    funext k
    exact (congrArg L.toLinearEquiv.symm (hv k)).trans (L.toLinearEquiv.symm_apply_apply _)
  rw [Basis.det_map, h1, Basis.det_comp, Basis.det_self, mul_one]

/-- The one-form near a saddle. -/
def saddleForm (q : ℂ × ℝ) : (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℝ) ℝ (0 : Fin 1)
    (-(q.2 • (imCLM ∘L ContinuousLinearMap.mul ℝ ℂ (conj q.1) ∘L .fst ℝ ℂ ℝ)))

/-- The one-form near a saddle on a vector. -/
theorem saddleForm_apply (q v : ℂ × ℝ) (w : Fin 1 → ℂ × ℝ) (h : w 0 = v):
    saddleForm q w = -(q.2 * (conj q.1 * v.1).im) := by
  subst h
  rfl

/-- The one-form near a saddle is smooth. -/
theorem contDiff_saddleForm : ContDiff ℝ ∞ saddleForm := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℝ => -(q.2 • (imCLM ∘L ContinuousLinearMap.mul ℝ ℂ (conj q.1)
      ∘L .fst ℝ ℂ ℝ)) := by
    have h2 : ContDiff ℝ ∞ fun q : ℂ × ℝ => ContinuousLinearMap.mul ℝ ℂ (conj q.1) :=
      (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp (conjCLE.contDiff.comp contDiff_fst)
    exact (contDiff_snd.smul (contDiff_const.clm_comp (h2.clm_comp contDiff_const))).neg
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℝ) (F := ℝ)
    (0 : Fin 1)).contDiff.comp h1

/-- The one-form near a saddle is smooth, as a form. -/
theorem isSmoothForm_saddleForm : IsSmoothForm 𝓘(ℝ, ℂ × ℝ) (M := ℂ × ℝ) saddleForm :=
  (isSmoothForm_modelSpace_iff (I := 𝓘(ℝ, ℂ × ℝ)) saddleForm).2 contDiff_saddleForm.contDiffOn

/-- The differential of the one-form near a saddle. -/
theorem extDeriv_saddleForm (q u v : ℂ × ℝ) :
    extDeriv 𝓘(ℝ, ℂ × ℝ) (M := ℂ × ℝ) saddleForm q ![u, v] =
      v.2 * (conj q.1 * u.1).im - u.2 * (conj q.1 * v.1).im - 2 * q.2 * (conj u.1 * v.1).im := by
  have h1 : ∀ u v : ℂ × ℝ, fderiv ℝ (fun q => saddleForm q ![v]) q u =
      -(u.2 * (conj q.1 * v.1).im + q.2 * (conj u.1 * v.1).im) := by
    intro u v
    let B : ℂ →L[ℝ] ℝ := imCLM ∘L ((ContinuousLinearMap.mul ℝ ℂ).flip v.1 ∘L (conjCLE : ℂ →L[ℝ] ℂ))
    have h2 : HasFDerivAt (fun q : ℂ × ℝ => -(q.2 * (conj q.1 * v.1).im))
        (-(q.2 • (B ∘L .fst ℝ ℂ ℝ) + B q.1 • .snd ℝ ℂ ℝ)) q :=
      (hasFDerivAt_snd.fun_mul (B.hasFDerivAt.comp q hasFDerivAt_fst)).neg
    refine (congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L u) h2.fderiv).trans ?_
    change -(q.2 * (conj u.1 * v.1).im + (conj q.1 * v.1).im * u.2) = _
    ring
  refine (extDeriv_oneForm_apply (contDiff_saddleForm.differentiable (by simp) q) u v).trans ?_
  rw [h1, h1]
  have h2 : (conj v.1 * u.1).im = -(conj u.1 * v.1).im := by
    simp
    ring
  rw [h2]
  ring

/-- The differential of the time near a saddle. -/
theorem fderiv_saddleTime (q v : ℂ × ℝ) : fderiv ℝ (fun q : ℂ × ℝ => 1 + ‖q.1‖ ^ 2 - q.2 ^ 2) q v =
    2 * (conj q.1 * v.1).re - 2 * (q.2 * v.2) := by
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => ‖q.1‖ ^ 2) _ q :=
    (hasStrictFDerivAt_norm_sq q.1).hasFDerivAt.comp q hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℝ => q.2 ^ 2) _ q :=
    HasFDerivAt.pow (hasFDerivAt_snd (𝕜 := ℝ) (p := q)) 2
  have h3 := ((h1.const_add 1).sub h2).fderiv
  refine (congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L v) h3).trans ?_
  simp [Complex.inner]
  ring

/-- The product of the differentials of the time and of the one-form near a saddle. -/
theorem sum_saddle (q : ℂ × ℝ) :
    ∑ k, fderiv ℝ (fun q : ℂ × ℝ => 1 + ‖q.1‖ ^ 2 - q.2 ^ 2) q (lineBasis k) *
      extDeriv 𝓘(ℝ, ℂ × ℝ) (M := ℂ × ℝ) saddleForm q ![lineBasis (k + 1), lineBasis (k + 2)] =
      2 * ‖q.1‖ ^ 2 + 4 * q.2 ^ 2 := by
  simp only [fderiv_saddleTime, extDeriv_saddleForm, coe_lineBasis, Fin.sum_univ_three]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {o : Manifold.Orientation (𝓡 3) M}
  {line : OpenPartialHomeomorph (S × ℝ) M}

/-- Lines remain positive under changes that preserve the orientation. -/
theorem IsPositiveLine.trans (ho : IsPositiveLine o line)
    (hl : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line)
    {B : OpenPartialHomeomorph (S × ℝ) (S × ℝ)}
    (hB : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) B)
    (hd : ∀ q ∈ B.source, 0 < (show ℂ × ℝ →L[ℝ] ℂ × ℝ from
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) B q).det) :
    IsPositiveLine o (B.trans line) := by
  intro q hq v hv
  have hq2 : B q ∈ line.source := hq.2
  let L := (hl.isLocalDiffeomorphAt hq2).mfderivToContinuousLinearEquiv (by simp)
  let A : ℂ × ℝ →L[ℝ] ℂ × ℝ := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) B q
  have h1 := ho (B q) hq2 (lineBasis.map L.toLinearEquiv) (fun k => by
    rw [← coe_lineBasis]
    rfl)
  have h2 : ∀ k, v k = L (A (lineBasis k)) := by
    intro k
    rw [hv, ← coe_lineBasis]
    exact mfderiv_comp_apply (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      (I'' := 𝓡 3) q ((hl.isLocalDiffeomorphAt hq2).mdifferentiableAt (by simp))
      ((hB.isLocalDiffeomorphAt hq.1).mdifferentiableAt (by simp)) (lineBasis k)
  exact ((orientation_reindex_eq_iff (E := EuclideanSpace ℝ (Fin 3)) _ v _).2
    ((det_map_lineBasis (E := EuclideanSpace ℝ (Fin 3)) L A h2) ▸ hd q hq.1)).trans h1

omit [IsManifold (𝓡 3) ∞ M] in
/-- The product of a one-form and a two-form in coordinates. -/
theorem sum_mul_pullback {A H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (ℂ × ℝ) H}
    [TopologicalSpace A] [ChartedSpace H A] {f : A → M} {q : A}
    (hf : MDifferentiableAt J (𝓡 3) f q) {time : M → ℝ}
    (ht : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) time (f q)) {T : A → ℝ} (hT : time ∘ f =ᶠ[𝓝 q] T)
    (θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) (b : Fin 3 → TangentSpace J q) :
    ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time (f q) (mfderiv J (𝓡 3) f q (b k))) *
      θ (f q) ![mfderiv J (𝓡 3) f q (b (k + 1)), mfderiv J (𝓡 3) f q (b (k + 2))] =
    ∑ k, (show ℝ from mfderiv J 𝓘(ℝ, ℝ) T q (b k)) *
      pullback J (𝓡 3) f θ q ![b (k + 1), b (k + 2)] := by
  refine Finset.sum_congr rfl fun k _ => congrArg₂ (fun x y : ℝ => x * y) ?_ ?_
  · refine (mfderiv_comp_apply q ht hf (b k)).symm.trans ?_
    exact congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L (b k)) hT.mfderiv_eq
  · rw [pullback_apply]
    refine congrArg (θ (f q)) (funext fun i => ?_)
    fin_cases i <;> rfl

/-- The differential of the time times an area form of the surface is positive. -/
theorem IsPositiveLine.sum_pos (ho : IsPositiveLine o line)
    (hl : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line) {q : S × ℝ} (hq : q ∈ line.source)
    {time : M → ℝ} (hT : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) time (line q))
    (ht : time ∘ line =ᶠ[𝓝 q] Prod.snd) {θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    {σ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line θ q =
      pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) Prod.fst σ q) (hσ : 0 < σ q.1 ![(1 : ℂ), I])
    (v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (line q)))
    (hv : (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (line q)) :
    0 < ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time (line q) (v k)) *
      θ (line q) ![v (k + 1), v (k + 2)] := by
  let L := (hl.isLocalDiffeomorphAt hq).mfderivToContinuousLinearEquiv (by simp)
  let w : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (line q)) := lineBasis.map L.toLinearEquiv
  have h1 := ho q hq w (fun k => by
    rw [← coe_lineBasis]
    rfl)
  have h2 : 0 < w.det v := (orientation_reindex_eq_iff _ v w).1 (hv.trans h1.symm)
  have h3 := sum_mul_eq_det_mul (E := EuclideanSpace ℝ (Fin 3)) w
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time (line q)) (θ (line q)) v
  refine (mul_pos h2 ?_).trans_eq h3.symm
  have h4 := sum_mul_pullback ((hl.isLocalDiffeomorphAt hq).mdifferentiableAt (by simp)) hT ht θ
    lineBasis
  refine lt_of_lt_of_eq ?_ h4.symm
  have h5 : ∀ u v : ℂ × ℝ, pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line θ q ![u, v] =
      σ q.1 ![u.1, v.1] := fun u v => by
    rw [hθ, pullback_apply, mfderiv_fst]
    refine congrArg (σ q.1) (funext fun i => ?_)
    fin_cases i <;> rfl
  have h6 : ∀ u : ℂ × ℝ, mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (Prod.snd : S × ℝ → ℝ) q u = u.2 :=
    fun u => by
      rw [mfderiv_snd]
      rfl
  refine hσ.trans_eq ?_
  have h7 : ∀ k : Fin 3, (show ℝ from mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (Prod.snd : S × ℝ → ℝ) q (lineBasis k)) * pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line θ q
        ![lineBasis (k + 1), lineBasis (k + 2)] =
      (lineBasis k).2 * σ q.1 ![(lineBasis (k + 1)).1, (lineBasis (k + 2)).1] := fun k =>
    congrArg₂ (fun x y : ℝ => x * y) (h6 _) (h5 _ _)
  refine Eq.trans ?_ (Finset.sum_congr rfl fun k _ => (h7 k).symm)
  rw [Fin.sum_univ_three]
  simp [coe_lineBasis]

/-- Every orientation of the space is that of a basis. -/
theorem exists_basis_orientation_eq (ν : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
    ∃ w : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      (w.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = ν := by
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := ⟨⟨0, by simp⟩⟩
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  refine ⟨(e.adjustToOrientation ν).reindex (finCongr finrank_euclideanSpace_fin), ?_⟩
  refine Eq.trans (congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_))
    (e.orientation_adjustToOrientation ν)
  rw [Basis.reindex_apply, Basis.reindex_apply]
  rfl

/-- The orientation of the product of the plane and the line. -/
def lineOrientation : Manifold.Orientation 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℝ)
    (lineBasis.reindex (finCongr (show 3 = finrank ℝ (ℂ × ℝ) by simp))).orientation

section Sign

variable {q : ℂ × ℝ} (τ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
  (θ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ)

/-- The sign of a product in coordinates that preserve the orientation. -/
theorem sum_pos_iff_of_preservesAt {σ : ℂ × ℝ → M} (h : lineOrientation.PreservesAt o σ q)
    (v : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hv : (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (σ q)) :
    (0 < ∑ k, τ (v k) * θ ![v (k + 1), v (k + 2)]) ↔
      0 < ∑ k, τ (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) σ q (lineBasis k)) *
        θ ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) σ q (lineBasis (k + 1)),
          mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) σ q (lineBasis (k + 2))] := by
  obtain ⟨A, hA, h1⟩ := h
  have h2 := (reindex_map_orientation_eq_iff (show finrank ℝ (ℂ × ℝ) = 3 by simp)
    finrank_euclideanSpace_fin A.finrank_eq lineBasis v A).1 (h1.trans hv.symm)
  have h3 : (A : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) σ q := funext hA
  have h4 := congrArg (fun f : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) => ∑ k,
    τ (f (lineBasis k)) * θ ![f (lineBasis (k + 1)), f (lineBasis (k + 2))]) h3
  exact (mul_pos_iff_of_pos_left h2).symm.trans (iff_of_eq (congrArg (0 < ·)
    ((sum_mul_eq_det_mul v τ θ fun k => A (lineBasis k)).symm.trans h4)))

/-- Coordinates on a connected set preserve the orientation if at one point a product is positive
both in the coordinates and in positive bases. -/
theorem preservesAt_of_sum_pos {σ : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hσ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) σ) {V : Set (ℂ × ℝ)} (hVs : V ⊆ σ.source)
    (hV : IsPreconnected V) {q₀ : ℂ × ℝ} (hq₀ : q₀ ∈ V) (hq : q ∈ V)
    (h : 0 < ∑ k, τ (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) σ q₀ (lineBasis k)) *
      θ ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) σ q₀ (lineBasis (k + 1)),
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) σ q₀ (lineBasis (k + 2))])
    (hw : ∀ w : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      (w.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (σ q₀) →
        0 < ∑ k, τ (w k) * θ ![w (k + 1), w (k + 2)]) : lineOrientation.PreservesAt o σ q := by
  refine (lineOrientation.forall_preservesAt_or_forall_neg o (n := ∞) (by simp) hV
    fun q hq => hσ.isLocalDiffeomorphAt (hVs hq)).elim (fun h1 => h1 q hq) fun h1 => ?_
  obtain ⟨v, hv⟩ := exists_basis_orientation_eq ((-o).toFun (σ q₀))
  obtain ⟨w, hw1⟩ := exists_basis_orientation_eq (o.toFun (σ q₀))
  have h2 := (sum_pos_iff_of_preservesAt τ θ (h1 q₀ hq₀) v hv).2 h
  rw [sum_mul_eq_det_mul w, mul_pos_iff_of_pos_right (hw w hw1), ← orientation_reindex_eq_iff
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm), hv, hw1] at h2
  exact absurd h2.symm (Module.Ray.ne_neg_self _)

end Sign

/-- The product is positive near a saddle if it is positive at one point. -/
theorem sum_pos_of_saddle {σ : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hσ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) σ) {V : Set (ℂ × ℝ)} (hVs : V ⊆ σ.source)
    (hV : IsPreconnected V) {time : M → ℝ} (hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ time)
    (ht : ∀ q ∈ σ.source, time (σ q) = 1 + ‖q.1‖ ^ 2 - q.2 ^ 2)
    {θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : ∀ q ∈ V, pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) σ θ q =
      extDeriv 𝓘(ℝ, ℂ × ℝ) (M := ℂ × ℝ) saddleForm q)
    {q₀ q : ℂ × ℝ} (hq₀ : q₀ ∈ V) (h₀ : q₀ ≠ 0) (hq : q ∈ V) (h0 : q ≠ 0)
    (hw : ∀ w : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (σ q₀)),
      (w.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (σ q₀) →
      0 < ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time (σ q₀) (w k)) *
        θ (σ q₀) ![w (k + 1), w (k + 2)])
    (v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (σ q)))
    (hv : (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (σ q)) :
    0 < ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time (σ q) (v k)) *
      θ (σ q) ![v (k + 1), v (k + 2)] := by
  -- the sum in coordinates
  have h1 : ∀ q ∈ V, q ≠ 0 → 0 < ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time (σ q)
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) σ q (lineBasis k))) * θ (σ q)
        ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) σ q (lineBasis (k + 1)),
          mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) σ q (lineBasis (k + 2))] := by
    intro q hq h0
    have h2 : time ∘ σ =ᶠ[𝓝 q] fun q => 1 + ‖q.1‖ ^ 2 - q.2 ^ 2 := by
      filter_upwards [σ.open_source.mem_nhds (hVs hq)] with q' hq' using ht q' hq'
    have h3 := sum_mul_pullback ((hσ.isLocalDiffeomorphAt (hVs hq)).mdifferentiableAt (by simp))
      (hT.mdifferentiable (by simp) _) h2 θ lineBasis
    refine lt_of_lt_of_eq ?_ h3.symm
    rw [hθ q hq]
    refine lt_of_lt_of_eq ?_ ((sum_saddle q).symm.trans (Finset.sum_congr rfl fun k _ =>
      congrArg₂ (fun x y : ℝ => x * y) (congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L (lineBasis k))
        mfderiv_eq_fderiv.symm) rfl))
    rcases eq_or_ne q.1 0 with h4 | h4
    · have h5 : q.2 ≠ 0 := fun h => h0 (Prod.ext h4 h)
      positivity
    · positivity
  exact (sum_pos_iff_of_preservesAt (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time (σ q)) (θ (σ q))
    (preservesAt_of_sum_pos (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time (σ q₀)) (θ (σ q₀)) hσ hVs hV hq₀ hq
      (h1 q₀ hq₀ h₀) hw) v hv).2 (h1 q hq h0)

end SeibergWitten.HeegaardPlug
