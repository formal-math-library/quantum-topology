/-
Frames of a three-manifold with given lengths on a part of it.
-/
import Canon.Lemmas.Manifold.FormAlongMap
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PolarFrame

/-!
# Frames with given lengths

If an oriented three-manifold has a smooth positive frame, it has one with given lengths on a closed
set, if the lengths are given near this set by frames that agree.  If these frames fit to a two-form
and a one-form whose product is positive, the new frame fits on the whole manifold.

## Main results

* `SeibergWitten.HeegaardPlug.exists_contMDiff_posDef`: fields of metrics with given values.
* `SeibergWitten.HeegaardPlug.exists_metric`: metrics with given lengths.
* `SeibergWitten.HeegaardPlug.IsPositiveFrame.exists_frame`: the frame.
-/

open Manifold Matrix Module Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Smooth fields of positive matrices** with given values exist if they exist locally. -/
theorem exists_contMDiff_posDef {T : M → Set (Matrix (Fin 3) (Fin 3) ℝ)}
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∃ G : M → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun x => G x i j) U) ∧
        ∀ y ∈ U, (G y).PosDef ∧ ∀ S ∈ T y, G y = S) :
    ∃ G : M → Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => G x i j) ∧
      ∀ x, (G x).PosDef ∧ ∀ S ∈ T x, G x = S := by
  let t (x : M) : Set (Fin 3 → Fin 3 → ℝ) := {A | (of A).PosDef ∧ ∀ S ∈ T x, of A = S}
  have ht (x : M) : Convex ℝ (t x) := by
    refine convex_iff_forall_pos.2 fun A hA B hB a b ha hb hab => ?_
    refine ⟨(hA.1.smul ha).add (hB.1.smul hb), fun S hS => ?_⟩
    have h1 : of (a • A + b • B) = a • of A + b • of B := rfl
    rw [h1, hA.2 S hS, hB.2 S hS, ← add_smul, hab, one_smul]
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡 3) (n := ⊤) ht fun x =>
    let ⟨U, hU, G, hG, h1⟩ := h x
    ⟨U, hU, G, contMDiffOn_pi_space.2 fun i => contMDiffOn_pi_space.2 fun j => hG i j, h1⟩
  exact ⟨fun x => of (G x),
    fun i j => contMDiff_pi_space.1 (contMDiff_pi_space.1 G.contMDiff i) j, hG⟩

variable {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

omit [T2Space M] [SigmaCompactSpace M] in
/-- The matrix of a frame on a part of the manifold is invertible there. -/
theorem det_frameMatrix_ne_zero {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {U : Set M}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f U) {x : M} (hx : x ∈ U) :
    (frameMatrix he f x).det ≠ 0 := by
  have h1 : frameMatrix he f x =
      ((he.toBasisAt (mem_univ x)).toMatrix (hf.toBasisAt hx))ᵀ := by
    ext j k
    rw [transpose_apply, Basis.toMatrix_apply, IsLocalFrameOn.toBasisAt_coe]
    exact he.coeff_apply_of_mem (mem_univ x) (f j) k
  rw [h1, det_transpose, ← Basis.det_apply]
  exact (Basis.isUnit_det _ _).ne_zero

/-- **Metrics with given lengths** on a closed set. -/
theorem exists_metric {κ : Type*} {U : κ → Set M} (hU : ∀ i, IsOpen (U i))
    {f : κ → Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hf : ∀ i, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f i) (U i))
    (hff : ∀ i j, ∀ x ∈ U i ∩ U j, HasSameLengths (f i) (f j) x) {K : Set M} (hK : IsClosed K)
    (hKU : K ⊆ ⋃ i, U i) :
    ∃ S : M → Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => S x i j) ∧
      (∀ x, (S x).PosDef) ∧ ∀ i, ∀ x ∈ K ∩ U i,
        S x = (frameMatrix he (f i) x)ᵀ * frameMatrix he (f i) x := by
  let A (i : κ) (x : M) : Matrix (Fin 3) (Fin 3) ℝ := frameMatrix he (f i) x
  have hA (i : κ) (x : M) (hx : x ∈ U i) : (A i x).det ≠ 0 := det_frameMatrix_ne_zero he (hf i) hx
  have hAs (i : κ) (j k : Fin 3) : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun x => A i x j k) (U i) :=
    contMDiffOn_pi_space.1
      ((contMDiff_frame_coeff_totalSpace he).comp_contMDiffOn ((hf i).contMDiffOn j)) k
  have hAA (i : κ) (j k : Fin 3) :
      ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun x => ((A i x)ᵀ * A i x) j k) (U i) :=
    contMDiffOn_mul_apply (fun j k => hAs i k j) (hAs i) j k
  obtain ⟨S, hS, hS'⟩ := exists_contMDiff_posDef
    (T := fun x => {S | ∃ i, x ∈ K ∩ U i ∧ S = (A i x)ᵀ * A i x}) fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hKU hx)
      refine ⟨U i, (hU i).mem_nhds hi, _, hAA i, fun y hy => ⟨?_, ?_⟩⟩
      · simpa [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self (A i y)
          (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (hA i y hy).isUnit))
      · rintro _ ⟨j, hj, rfl⟩
        exact (hasSameLengths_iff he (hA i y hy) (hA j y hj.2)).1 (hff i j y ⟨hy, hj.2⟩)
    · refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds hx, fun _ => 1, fun i j => contMDiffOn_const,
        fun y hy => ⟨PosDef.one, ?_⟩⟩
      rintro _ ⟨j, hj, rfl⟩
      exact absurd hj.1 hy
  exact ⟨S, hS, fun x => (hS' x).1, fun i x hx => (hS' x).2 _ ⟨i, hx, rfl⟩⟩

/-- **Frames with given lengths** near a closed set, which fit to a two-form and a one-form. The
frame agrees with a given one at the points where they have the same lengths. -/
theorem IsPositiveFrame.exists_frame {o : Manifold.Orientation (𝓡 3) M}
    {e₀ : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he₀ : IsPositiveFrame o e₀)
    {α η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 3) α)
    (hη : IsSmoothForm (𝓡 3) η) {κ : Type*} {U : κ → Set M} (hU : ∀ i, IsOpen (U i))
    {f : κ → Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hf : ∀ i, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f i) (U i))
    (hff : ∀ i j, ∀ x ∈ U i ∩ U j, HasSameLengths (f i) (f j) x) {K V H : Set M} (hK : IsClosed K)
    (hKU : K ⊆ ⋃ i, U i) (hV : IsClosed V) (hVH : V ⊆ interior H)
    (hu : ∀ i, ∀ x ∈ U i, x ∉ V → IsUnitAt α η (f i) x)
    (hpos : ∀ x ∉ V, 0 < ∑ k, η x (fun _ => e₀ k x) *
      extDeriv (𝓡 3) α x ![e₀ (k + 1) x, e₀ (k + 2) x]) :
    ∃ e, IsPositiveFrame o e ∧ (∀ i, ∀ x ∈ K ∩ U i, HasSameLengths e (f i) x) ∧
      (∀ x ∉ H, IsUnitAt α η e x) ∧ ∀ x, HasSameLengths e e₀ x → ∀ j, e j x = e₀ j x := by
  have he := he₀.isFrame
  let h (x : M) (k : Fin 3) : ℝ := η x fun _ => e₀ k x
  let w (x : M) (k : Fin 3) : ℝ := extDeriv (𝓡 3) α x ![e₀ (k + 1) x, e₀ (k + 2) x]
  have hes (i : Fin 3) (x : M) : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, e₀ i x⟩ : TangentBundle (𝓡 3) M)) x :=
    contMDiffOn_univ.1 (he.contMDiffOn i) x
  have hh (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => h x k := fun x =>
    hη.contMDiffAt_along (f := id) contMDiffAt_id fun _ => hes k x
  have hw (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => w x k := fun x =>
    hα.extDeriv.contMDiffAt_along (f := id)
      (v := fun x => ![e₀ (k + 1) x, e₀ (k + 2) x]) contMDiffAt_id fun j => by
        fin_cases j
        exacts [hes _ x, hes _ x]
  have hhw (x : M) (hx : x ∉ V) : 0 < h x ⬝ᵥ w x := hpos x hx
  let A (i : κ) (x : M) : Matrix (Fin 3) (Fin 3) ℝ := frameMatrix he (f i) x
  have hA (i : κ) (x : M) (hx : x ∈ U i) : (A i x).det ≠ 0 := det_frameMatrix_ne_zero he (hf i) hx
  -- a metric with the given lengths
  obtain ⟨S, hS, hSp, hSA⟩ := exists_metric he hU hf hff hK hKU
  have hfit (x : M) (i : κ) (hi : x ∈ K ∩ U i) (hx : x ∉ V) :
      fitted (h x) (w x) (S x) = (A i x)ᵀ * A i x := by
    have hAp := hSA i x hi ▸ hSp x
    rw [hSA i x hi]
    have h1 := (isUnitAt_iff he (hA i x hi.2) α η).1 (hu i x hi.2 hx)
    refine Fits.fitted_eq ⟨?_, h1.2⟩ (hhw x hx) hAp
    rw [det_mul, det_transpose, ← sq, ← mul_pow]
    exact (congrArg (· ^ 2) h1.1).trans (one_pow 2)
  -- a metric with the given lengths that fits
  obtain ⟨G, hG, hG'⟩ := exists_contMDiff_posDef
    (T := fun x => {S | ∃ i, x ∈ K ∩ U i ∧ S = (A i x)ᵀ * A i x} ∪
      {S' | x ∉ H ∧ S' = fitted (h x) (w x) (S x)}) fun x => by
    by_cases hx : x ∈ V
    · refine ⟨interior H, isOpen_interior.mem_nhds (hVH hx), S, fun i j => (hS i j).contMDiffOn,
        fun y hy => ⟨hSp y, ?_⟩⟩
      rintro T (⟨i, hi, rfl⟩ | hT)
      · exact hSA i y hi
      · exact absurd (interior_subset hy) hT.1
    · refine ⟨Vᶜ, hV.isOpen_compl.mem_nhds hx, _, contMDiffOn_fitted (fun i => (hh i).contMDiffOn)
        (fun i => (hw i).contMDiffOn) (fun i j => (hS i j).contMDiffOn) hhw fun x _ => hSp x,
        fun y hy => ⟨posDef_fitted (hhw y hy) (hSp y), ?_⟩⟩
      rintro T (⟨i, hi, rfl⟩ | hT)
      · exact hfit y i hi hy
      · exact hT.2.symm
  -- its orthonormal frame
  obtain ⟨P, hP, hPG⟩ := exists_contMDiffOn_sqrt (fun i j => (hG i j).contMDiffOn)
    fun x (_ : x ∈ univ) => (hG' x).1
  have hP0 (x : M) : 0 < (P x).det := (hPG x (mem_univ x)).1.det_pos
  have hPP (x : M) : (P x)ᵀ * P x = G x := by
    have h1 : (P x)ᵀ = P x := by simpa using (hPG x (mem_univ x)).1.isHermitian.eq
    rw [h1, (hPG x (mem_univ x)).2]
  have he' := isLocalFrameOn_sum_smul he (fun i j => contMDiffOn_univ.1 (hP i j))
    fun x => (hP0 x).ne'.isUnit
  set e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x := fun i x => ∑ j, P x i j • e₀ j x with he'def
  have hM (x : M) : frameMatrix he e' x = P x :=
    frameMatrix_eq_of_forall_eq_sum_smul he fun i => rfl
  refine ⟨e', ⟨he', fun x => ?_⟩, fun i x hx => ?_, fun x hx => ?_, fun x hx j => ?_⟩
  · exact (orientation_eq_of_det_frameMatrix_pos _ he he' ((hM x).symm ▸ hP0 x)).trans
      (he₀.orientation x)
  · rw [hasSameLengths_iff he ((hM x).symm ▸ (hP0 x).ne') (hA i x hx.2), hM, hPP]
    exact (hG' x).2 _ (Or.inl ⟨i, hx, rfl⟩)
  · have hxV : x ∉ V := fun h => hx (interior_subset (hVH h))
    refine (isUnitAt_iff he ((hM x).symm ▸ (hP0 x).ne') α η).2 ?_
    rw [hM, hPP, (hG' x).2 _ (Or.inr ⟨hx, rfl⟩)]
    obtain ⟨h1, h2⟩ := fits_fitted (hhw x hxV) (hSp x)
    refine ⟨?_, h2⟩
    rw [← (hG' x).2 _ (Or.inr ⟨hx, rfl⟩), ← hPP, det_mul, det_transpose, ← sq, ← mul_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (mul_pos (hP0 x) (hhw x hxV)).le two_ne_zero).1 h1
  · have h1 : frameMatrix he e₀ x = 1 :=
      frameMatrix_eq_of_forall_eq_sum_smul he fun i => by simp [Matrix.one_apply]
    rw [hasSameLengths_iff he ((hM x).symm ▸ (hP0 x).ne') (by simp [h1]), hM, hPP, h1,
      ← (hPG x (mem_univ x)).2, transpose_one] at hx
    simp [he'def, eq_of_mul_self_eq (hPG x (mem_univ x)).1 PosDef.one hx, Matrix.one_apply]

end SeibergWitten.HeegaardPlug
