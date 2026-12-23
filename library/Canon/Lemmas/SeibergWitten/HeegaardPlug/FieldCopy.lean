/-
Isometric copies of an exact field along an isotopy.
-/
import Canon.Lemmas.Manifold.DifferentialForm.DiffeomorphDeriv
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CarriedFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.IsometricCopy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PolarFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledChart
import Canon.Manifold.CompactIsotopy

/-!
# Isometric copies of an exact field

An isotopy carries an exact field of a three-manifold to exact fields. Their frames can be chosen to
be those of the first field, multiplied by symmetric and positive matrices.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.exists_copies`: the copies along an isotopy.
-/

open Manifold Matrix Module Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The vector that belongs to a two-form and a frame depends on the volume of the frame only. -/
theorem sum_twoForm_smul {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ)
    (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (x : M) :
    ∑ k, η x ![f (k + 1) x, f (k + 2) x] • f k x = (frameMatrix he f x).det •
      ∑ k, η x ![e (k + 1) x, e (k + 2) x] • e k x := by
  let A := frameMatrix he f x
  let w (k : Fin 3) : ℝ := η x ![e (k + 1) x, e (k + 2) x]
  have h1 (k : Fin 3) : η x ![f (k + 1) x, f (k + 2) x] = w ⬝ᵥ (A (k + 1) ⨯₃ A (k + 2)) := by
    rw [← sum_frameMatrix_smul he f, ← sum_frameMatrix_smul he f]
    exact twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (η x) (fun k => e k x) _ _
  have h2 (j : Fin 3) : ∑ k, (w ⬝ᵥ (A (k + 1) ⨯₃ A (k + 2))) * A k j = A.det * w j := by
    fin_cases j <;> simp only [Fin.sum_univ_three, cross_apply, det_fin_three, vec3_dotProduct,
      cons_val_zero, cons_val_one, cons_val, Fin.isValue, Fin.reduceAdd, Fin.reduceFinMk,
      Fin.zero_eta, Fin.mk_one, zero_add] <;> ring
  have h3 (k : Fin 3) : f k x = ∑ j, A k j • e j x := (sum_frameMatrix_smul he f k x).symm
  rw [Finset.smul_sum]
  refine (Finset.sum_congr rfl fun k _ => by rw [h1, h3, Finset.smul_sum]).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_))
  simp only [smul_smul, ← Finset.sum_smul, h2, A, w]

/-- **Isometries carry exact fields to exact fields.** Here `f` is the frame of `G`, carried by the
diffeomorphism `Φ`. -/
theorem ExactField.isCopy_of_pullback_eq {G K : ExactField o} {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (hf : IsPositiveFrame o f)
    (hΦ : ∀ y k, mfderiv (𝓡 3) (𝓡 3) Φ y (G.frame k y) = f k (Φ y))
    (hl : ∀ x, HasSameLengths f K.frame x) (h : pullback (𝓡 3) (𝓡 3) Φ K.form = G.form) :
    G.IsCopy K Φ := by
  have h1 (y : M) (u : Fin 3 → ℝ) :
      mfderiv (𝓡 3) (𝓡 3) Φ y (G.vector u y) = ∑ k, u k • f k (Φ y) := by
    simp only [← hΦ]
    exact (map_sum (mfderiv (𝓡 3) (𝓡 3) Φ y) _ _).trans
      (Finset.sum_congr rfl fun k _ => map_smul _ _ _)
  refine ⟨fun y u v huv => hl _ u v ((h1 y u).symm.trans huv),
    fun y u => congrArg (fun η => η y fun _ => u) h, fun y => ?_⟩
  have h2 (k : Fin 3) : G.field y k = extDeriv (𝓡 3) K.form (Φ y)
      ![f (k + 1) (Φ y), f (k + 2) (Φ y)] := by
    rw [G.field_apply, ← h, extDeriv_pullback_diffeomorph, pullback_apply, ← hΦ, ← hΦ]
    exact congrArg (extDeriv (𝓡 3) K.form (Φ y)) (funext fun i => by fin_cases i <;> rfl)
  have h3 : frameMatrix K.isFrame K.frame (Φ y) = 1 :=
    frameMatrix_eq_of_forall_eq_sum_smul K.isFrame fun i => by simp [Matrix.one_apply]
  have h4 := K.isPositiveFrame.det_frameMatrix_pos hf (Φ y)
  have h5 := congrArg det ((hasSameLengths_iff K.isFrame h4.ne' (by simp [h3])).1 (hl (Φ y)))
  rw [h3, det_mul, det_transpose, transpose_one, one_mul, det_one] at h5
  have h6 : (frameMatrix K.isFrame f (Φ y)).det = 1 := by nlinarith
  refine (h1 y _).trans ?_
  simp only [h2]
  refine (sum_twoForm_smul K.isFrame _ f _).trans ?_
  rw [h6, one_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [K.field_apply]

/-- **Isometric copies** of an exact field along an isotopy. The frames are the roots of the
metrics, so they rest where the metric is that of `G`. -/
theorem ExactField.exists_copies [T2Space M] (G : ExactField o) {Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΦ : IsCompactlySupportedIsotopy (𝓡 3) Φ) :
    ∃ (K : ℝ → ExactField o) (P : ℝ × M → Matrix (Fin 3) (Fin 3) ℝ), K 0 = G ∧
      (∀ s, G.IsCopy (K s) (Φ s)) ∧ (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => P p i j) ∧
      (∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M =>
        (K p.1).form p.2 fun _ => G.frame i p.2) ∧
      ∀ s x, (P (s, x)).PosDef ∧ (∀ k, (K s).frame k x = ∑ i, P (s, x) k i • G.frame i x) ∧
        ((∀ y, Φ s y = x → ∀ u v, mfderiv (𝓡 3) (𝓡 3) (Φ s) y (G.vector u y) = G.vector v x →
          u ⬝ᵥ u = v ⬝ᵥ v) → P (s, x) = 1) := by
  obtain ⟨hs, h0, -⟩ := hΦ
  have he := G.isFrame
  have h1 (i : Fin 3) (x : M) : ∑ j, (1 : Matrix (Fin 3) (Fin 3) ℝ) i j • G.frame j x =
      G.frame i x := by simp [Matrix.one_apply]
  have hev (i : Fin 3) := contMDiffOn_univ.1 (he.contMDiffOn i)
  have hs' : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => (Φ p.1).symm p.2 := fun p =>
    contMDiffAt_symm_family hs BoundarylessManifold.isInteriorPoint
  -- the frames that are carried by the isotopy, and their matrices
  obtain ⟨f, hQ, hfp, hfk⟩ := G.isPositiveFrame.exists_carriedFrame hs
    (o.preserves_of_diffeomorph_family Φ hs h0)
  have hf (s : ℝ) (y : M) (u : Fin 3 → ℝ) :
      mfderiv (𝓡 3) (𝓡 3) (Φ s) y (G.vector u y) = ∑ k, u k • f s k (Φ s y) := by
    simp only [← hfk]
    exact (map_sum (mfderiv (𝓡 3) (𝓡 3) (Φ s) y) _ _).trans
      (Finset.sum_congr rfl fun k _ => map_smul _ _ _)
  let Q (p : ℝ × M) : Matrix (Fin 3) (Fin 3) ℝ := frameMatrix he (f p.1) p.2
  have hQp (s : ℝ) (x : M) : 0 < (Q (s, x)).det :=
    G.isPositiveFrame.det_frameMatrix_pos (hfp s) x
  have hQ0 (s : ℝ) (x : M) : (Q (s, x)).det ≠ 0 := (hQp s x).ne'
  have hQ1 (x : M) : Q (0, x) = 1 := frameMatrix_eq_of_forall_eq_sum_smul he fun i => by
    have h2 := hfk 0 x i
    rw [h0] at h2
    rw [h1]
    exact h2.symm.trans (DFunLike.congr_fun mfderiv_id (G.frame i x))
  obtain ⟨P, hP, hPQ⟩ := exists_contMDiff_polarFactor (M := ℝ × M) hQ fun p => (hQ0 p.1 p.2).isUnit
  have hP1 {s : ℝ} {x : M} (h : (Q (s, x))ᵀ * Q (s, x) = 1) : P (s, x) = 1 :=
    eq_of_mul_self_eq (hPQ _).1 PosDef.one (by rw [(hPQ _).2, h, Matrix.one_mul])
  have hK (s : ℝ) := exists_exactField
    (G.isPositiveFrame.sum_smul (R := fun x => P (s, x)) (fun i j =>
      (hP i j).comp (contMDiff_const.prodMk contMDiff_id)) fun x => (hPQ _).1.det_pos)
    (G.isSmoothForm.pullback (Φ s).symm.contMDiff)
  choose K hKe hKf using hK
  have hKP (s : ℝ) (x : M) : frameMatrix he (K s).frame x = P (s, x) :=
    frameMatrix_eq_of_forall_eq_sum_smul he fun i => by rw [hKe]
  have hG (s : ℝ) : pullback (𝓡 3) (𝓡 3) (Φ s) (K s).form = G.form := by
    rw [hKf]
    exact pullback_symm_pullback (Φ s).symm G.form
  have hl (s : ℝ) (x : M) : HasSameLengths (f s) (K s).frame x := by
    have h2 : (P (s, x))ᵀ = P (s, x) := by simpa using (hPQ (s, x)).1.isHermitian.eq
    rw [hasSameLengths_iff he (hQ0 s x) (hKP s x ▸ (hPQ _).1.det_pos.ne'), hKP, h2]
    exact (hPQ (s, x)).2.symm
  have hKk (s : ℝ) (x : M) (k : Fin 3) : (K s).frame k x = ∑ i, P (s, x) k i • G.frame i x := by
    rw [hKe]
  refine ⟨K, P, ?_, fun s => isCopy_of_pullback_eq (hfp s) (hfk s) (hl s) (hG s), hP, fun i => ?_,
    fun s x => ⟨(hPQ _).1, hKk s x, fun h => hP1 ?_⟩⟩
  · refine eq_of_form_eq (funext fun i => funext fun x => ?_) ((hKf 0).trans ?_)
    · rw [hKk, hP1 (by rw [hQ1, transpose_one, Matrix.one_mul]), h1]
    · rw [h0]
      funext x
      ext v
      exact congrArg (G.form x) (funext fun i => DFunLike.congr_fun mfderiv_id (v i))
  · exact (contMDiff_pullback_family G.isSmoothForm (θ := fun s => (Φ s).symm) hs' (hev i)).congr
      fun p => by rw [hKf]
  · have h2 : HasSameLengths (f s) G.frame x := fun u v huv => by
      obtain ⟨y, rfl⟩ := (Φ s).surjective x
      exact h y rfl u v ((hf s y u).trans huv)
    have h3 : frameMatrix he G.frame x = 1 :=
      frameMatrix_eq_of_forall_eq_sum_smul he fun i => (h1 i x).symm
    rw [hasSameLengths_iff he (hQ0 s x) (by simp [h3]), h3] at h2
    simpa using h2

end SeibergWitten.HeegaardPlug
