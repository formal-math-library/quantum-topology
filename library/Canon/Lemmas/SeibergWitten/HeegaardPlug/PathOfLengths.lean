/-
Paths from a frame of a three-manifold to frames with given lengths.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GivenLengths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UnitFrames

/-!
# Paths to frames with given lengths

In each metric on an oriented three-manifold the differential of a one-form is the area of the
planes orthogonal to a field.  A frame is joined to one whose lengths are given on a closed set and
in which the field has length one off a smaller set. Where the given lengths are multiples of those
of the frame, the path consists of multiples of the frame.

## Main result

* `SeibergWitten.HeegaardPlug.IsPositiveFrame.exists_path_of_lengths`
-/

open Manifold Matrix Module Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The areas of the parallelograms between the rows of a matrix. -/
theorem sum_sq_dotProduct_cross (A : Matrix (Fin 3) (Fin 3) ℝ) (w : Fin 3 → ℝ) :
    ∑ k, (w ⬝ᵥ (A (k + 1) ⨯₃ A (k + 2))) ^ 2 = w ⬝ᵥ ((Aᵀ * A).adjugate *ᵥ w) := by
  have h1 (k : Fin 3) : w ⬝ᵥ (A (k + 1) ⨯₃ A (k + 2)) = (w ᵥ* A.adjugate) k := by
    fin_cases k <;> simp [adjugate_fin_three, cross_apply, vecMul, dotProduct, Fin.sum_univ_three,
      -mul_eq_mul_left_iff] <;> ring
  rw [adjugate_mul_distrib, ← mulVec_mulVec, dotProduct_mulVec, ← adjugate_transpose,
    mulVec_transpose]
  exact Finset.sum_congr rfl fun k _ => (congrArg (· ^ 2) (h1 k)).trans (sq _)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- The length of the field of a two-form in the metric of a frame. -/
theorem sum_extDeriv_sq (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (x : M) :
    let w (k : Fin 3) := extDeriv (𝓡 3) α x ![e (k + 1) x, e (k + 2) x]
    ∑ k, extDeriv (𝓡 3) α x ![f (k + 1) x, f (k + 2) x] ^ 2 =
      w ⬝ᵥ (((frameMatrix he f x)ᵀ * frameMatrix he f x).adjugate *ᵥ w) := by
  intro w
  rw [← sum_sq_dotProduct_cross]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sum_frameMatrix_smul he f, ← sum_frameMatrix_smul he f]
  exact congrArg (· ^ 2) (twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) _ (fun k => e k x) _ _)

/-- **A path to a frame with given lengths** on a closed set, in which the field of a one-form has
length one. -/
theorem IsPositiveFrame.exists_path_of_lengths [T2Space M] [SigmaCompactSpace M]
    (he : IsPositiveFrame o e)
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 3) α)
    {κ : Type*} {U : κ → Set M} (hU : ∀ i, IsOpen (U i))
    {f : κ → Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hf : ∀ i, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f i) (U i))
    (hff : ∀ i j, ∀ x ∈ U i ∩ U j, HasSameLengths (f i) (f j) x) {K V : Set M} (hK : IsClosed K)
    (hKU : K ⊆ ⋃ i, U i) (hV : IsClosed V) (hVK : V ⊆ interior K)
    (hu : ∀ i, ∀ x ∈ U i, x ∉ V →
      ∑ k, extDeriv (𝓡 3) α x ![f i (k + 1) x, f i (k + 2) x] ^ 2 = 1)
    (h0 : ∀ x ∉ V, extDeriv (𝓡 3) α x ≠ 0) :
    ∃ Q : ℝ × M → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => Q p i j) ∧ (∀ p, 0 < (Q p).det) ∧
        (∀ x, Q (0, x) = 1) ∧
        (∀ i, ∀ x ∈ K ∩ U i, HasSameLengths (fun k x => ∑ j, Q (1, x) k j • e j x) (f i) x) ∧
        (∀ i, ∀ x ∈ K ∩ U i, ∀ r : ℝ, 0 < r → HasSameLengths (f i) (fun k x => r • e k x) x →
          ∀ s, Q (s, x) = √(1 - s.smoothTransition + s.smoothTransition * r ^ 2) • 1) ∧
        ∀ x ∉ V, ∑ k, extDeriv (𝓡 3) α x ![∑ j, Q (1, x) (k + 1) j • e j x,
          ∑ j, Q (1, x) (k + 2) j • e j x] ^ 2 = 1 := by
  classical
  have heF := he.isFrame
  let w (x : M) (k : Fin 3) : ℝ := extDeriv (𝓡 3) α x ![e (k + 1) x, e (k + 2) x]
  have hes (i : Fin 3) (x : M) : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, e i x⟩ : TangentBundle (𝓡 3) M)) x :=
    contMDiffOn_univ.1 (heF.contMDiffOn i) x
  have hw (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => w x k := fun x =>
    hα.extDeriv.contMDiffAt_along (f := id)
      (v := fun x => ![e (k + 1) x, e (k + 2) x]) contMDiffAt_id fun j => by
        fin_cases j
        exacts [hes _ x, hes _ x]
  have hw0 (x : M) (hx : x ∉ V) : w x ≠ 0 := fun h => h0 x hx <|
    ContinuousAlternatingMap.ext fun v => by
      obtain ⟨a, ha⟩ := exists_eq_sum_smul heF (mem_univ x) (v 0)
      obtain ⟨b, hb⟩ := exists_eq_sum_smul heF (mem_univ x) (v 1)
      have hv : v = ![∑ k, a k • e k x, ∑ k, b k • e k x] := by
        rw [← ha, ← hb]
        exact funext fun i => by fin_cases i <;> rfl
      rw [hv]
      refine (twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) _ (fun k => e k x) a b).trans ?_
      exact (congrArg (· ⬝ᵥ (a ⨯₃ b)) h).trans (zero_dotProduct _)
  obtain ⟨S, hS, hSp, hSA⟩ := exists_metric heF hU hf hff hK hKU
  -- the square of the length of the field
  let N (x : M) : ℝ := w x ⬝ᵥ ((S x).adjugate *ᵥ w x)
  have hadj (i j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => (S x).adjugate i j := by
    simp only [adjugate_apply, det_apply']
    refine contMDiff_finsetSum fun σ _ => contMDiff_const.mul (contMDiff_finsetProd fun k _ => ?_)
    simp only [updateRow_apply]
    split_ifs
    exacts [contMDiff_const, hS _ _]
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ N := contMDiff_finsetSum fun i _ =>
    (hw i).mul (g := fun x => ∑ j, (S x).adjugate i j * w x j)
      (contMDiff_finsetSum fun j _ => (hadj i j).mul (hw j))
  have hN0 (x : M) (hx : x ∉ V) : 0 < N x := by
    have h1 : (S x).adjugate = (S x).det • (S x)⁻¹ := by
      rw [inv_def, smul_smul, Ring.mul_inverse_cancel _ (hSp x).det_pos.ne'.isUnit, one_smul]
    have h2 := (hSp x).inv.dotProduct_mulVec_pos (hw0 x hx)
    rw [star_trivial] at h2
    show 0 < w x ⬝ᵥ ((S x).adjugate *ᵥ w x)
    rw [h1, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (hSp x).det_pos h2
  have hN1 (i : κ) (x : M) (hx : x ∈ K ∩ U i) (hxV : x ∉ V) : N x = 1 := by
    have h1 := hu i x hx.2 hxV
    rwa [sum_extDeriv_sq heF α, ← hSA i x hx] at h1
  let G (x : M) : Matrix (Fin 3) (Fin 3) ℝ := if x ∈ V then S x else (√(N x))⁻¹ • S x
  have hGK (x : M) (hx : x ∈ K) : G x = S x := by
    by_cases hxV : x ∈ V
    · exact if_pos hxV
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hKU hx)
      rw [show G x = _ from if_neg hxV, hN1 i x ⟨hx, hi⟩ hxV, Real.sqrt_one, inv_one, one_smul]
  have hG (i j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => G x i j := fun x => by
    by_cases hxV : x ∈ V
    · refine (hS i j x).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_interior.mem_nhds (hVK hxV)] with y hy
      rw [hGK y (interior_subset hy)]
    · have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun x => (√(N x))⁻¹ * S x i j) x :=
        (((Real.contDiffAt_sqrt (hN0 x hxV).ne').contMDiffAt.comp x (hN x)).inv₀
          (Real.sqrt_pos.2 (hN0 x hxV)).ne').mul (hS i j x)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hV.isOpen_compl.mem_nhds hxV] with y hy
      rw [show G y = _ from if_neg hy]
      rfl
  have hGp (x : M) : (G x).PosDef := by
    by_cases hxV : x ∈ V
    · rw [show G x = _ from if_pos hxV]
      exact hSp x
    · rw [show G x = _ from if_neg hxV]
      exact (hSp x).smul (inv_pos.2 (Real.sqrt_pos.2 (hN0 x hxV)))
  obtain ⟨Q, hQ, hQG⟩ := exists_sqrt_path hG hGp
  have hM (x : M) : frameMatrix heF (fun k x => ∑ j, Q (1, x) k j • e j x) x = Q (1, x) :=
    frameMatrix_eq_of_forall_eq_sum_smul heF fun _ => rfl
  have hQ1 (x : M) : (Q (1, x))ᵀ * Q (1, x) = G x := by
    have h1 : (Q (1, x))ᵀ = Q (1, x) := by simpa using (hQG 1 x).1.isHermitian.eq
    rw [h1, (hQG 1 x).2, Real.smoothTransition.one_of_one_le le_rfl, sub_self, zero_smul, zero_add,
      one_smul]
  refine ⟨Q, hQ, fun p => (hQG p.1 p.2).1.det_pos, fun x => ?_, fun i x hx => ?_,
    fun i x hx r hr h s => ?_, fun x hx => ?_⟩
  · refine eq_of_mul_self_eq (hQG 0 x).1 PosDef.one ?_
    rw [(hQG 0 x).2, Real.smoothTransition.zero_of_nonpos le_rfl, sub_zero, one_smul, zero_smul,
      add_zero, one_mul]
  · rw [hasSameLengths_iff heF ((hM x).symm ▸ (hQG 1 x).1.det_pos.ne')
      (det_frameMatrix_ne_zero heF (hf i) hx.2), hM, hQ1, hGK x hx.1, hSA i x hx]
  · have h1 : frameMatrix heF (fun k x => r • e k x) x = r • 1 :=
      frameMatrix_eq_of_forall_eq_sum_smul heF fun i => by simp [Matrix.one_apply]
    have h2 := (hasSameLengths_iff heF (det_frameMatrix_ne_zero heF (hf i) hx.2)
      (by simp [h1, hr.ne'])).1 h
    rw [h1, transpose_smul, transpose_one, smul_mul_smul_comm, one_mul, ← hSA i x hx,
      ← hGK x hx.1] at h2
    have h3 : 0 < 1 - s.smoothTransition + s.smoothTransition * r ^ 2 := by
      obtain h3 | h3 := (Real.smoothTransition.nonneg s).eq_or_lt
      · simp [← h3]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 (Real.smoothTransition.le_one s))
          (mul_pos h3 (pow_pos hr 2))
    refine eq_of_mul_self_eq (hQG s x).1 (PosDef.one.smul (Real.sqrt_pos.2 h3)) ?_
    rw [(hQG s x).2, h2, smul_mul_smul_comm, Real.mul_self_sqrt h3.le, one_mul, smul_smul,
      ← add_smul, sq]
  · refine (sum_extDeriv_sq heF α (fun k x => ∑ j, Q (1, x) k j • e j x) x).trans ?_
    rw [hM, hQ1, show G x = _ from if_neg hx, adjugate_smul, smul_mulVec, dotProduct_smul,
      smul_eq_mul, inv_pow]
    show (√(N x) ^ 2)⁻¹ * N x = 1
    rw [Real.sq_sqrt (hN0 x hx).le, inv_mul_cancel₀ (hN0 x hx).ne']

end SeibergWitten.HeegaardPlug
