/-
An orienting form along an orbit of SL₂(ℂ).
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Kappa.SquareRoot
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.Orientation
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Orienting forms along orbits

Let `M` be the matrix of the form between frames of the two tangent spaces, with kernels spanned
by the columns of `V₀` and `V₁`, and `W₀`, `W₁` their left inverses.  Then
`G = det (M + W₀ᵀ * W₁)` does not vanish and turns determinants of completed frames into
determinants of the pairing, so the quotient of volumes by the form is the quotient of the two
Jacobians by `G`.  Along an orbit of `SL₂(ℂ)` it has a continuous square root invariant under the
stabiliser, whence an orienting form.

## Main results

* `FarTopology.SkeinFloer.det_add_pairing_mul_det_cols`: the identity.
* `FarTopology.SkeinFloer.exists_isOrientingForm_orbit`: the orienting form.
-/

open Matrix Set Topology
open scoped MatrixGroups ComplexOrder

noncomputable section

namespace FarTopology.SkeinFloer

section Pairing

variable {K : Type*} [Field K] {n m k : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] [Fintype k] [DecidableEq k] {M : Matrix n n K} {V₀ V₁ : Matrix n k K}
  {W₀ W₁ : Matrix k n K}

/-- **Determinants of completed frames.** -/
theorem det_add_pairing_mul_det_cols (e : n ≃ m ⊕ k) (hM₀ : V₀ᵀ * M = 0) (hM₁ : M * V₁ = 0)
    (h₀ : W₀ * V₀ = 1) (h₁ : W₁ * V₁ = 1) (U₀ U₁ : Matrix n m K) :
    (M + W₀ᵀ * W₁).det * ((fromCols U₀ V₀).submatrix id e).det *
        ((fromCols U₁ V₁).submatrix id e).det = (U₀ᵀ * M * U₁).det := by
  have hN₁ : (M + W₀ᵀ * W₁) * V₁ = W₀ᵀ := by
    rw [Matrix.add_mul, hM₁, Matrix.mul_assoc, h₁, Matrix.mul_one, zero_add]
  have hN₀ : V₀ᵀ * (M + W₀ᵀ * W₁) = W₁ := by
    rw [Matrix.mul_add, hM₀, ← Matrix.mul_assoc, ← transpose_mul, h₀, transpose_one,
      Matrix.one_mul, zero_add]
  have hsub : ((fromCols U₀ V₀).submatrix id e)ᵀ * (M + W₀ᵀ * W₁) *
      (fromCols U₁ V₁).submatrix id e =
      ((fromCols U₀ V₀)ᵀ * (M + W₀ᵀ * W₁) * fromCols U₁ V₁).submatrix e e := rfl
  have h := congrArg det hsub
  rw [det_mul, det_mul, det_transpose, det_submatrix_equiv_self, transpose_fromCols, fromRows_mul,
    fromRows_mul_fromCols, Matrix.mul_assoc V₀ᵀ _ V₁, hN₁, ← transpose_mul, h₀, transpose_one,
    det_fromBlocks_one₂₂, Matrix.mul_assoc U₀ᵀ _ V₁, hN₁, hN₀] at h
  rw [mul_comm (M + W₀ᵀ * W₁).det, h]
  congr 1
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_sub_cancel_right]

omit [Fintype m] [DecidableEq m] in
/-- A change of the left inverses multiplies the number by a determinant. -/
theorem det_add_pairing_change (hM₁ : M * V₁ = 0) (h₁ : W₁ * V₁ = 1) (S : Matrix k k K) :
    (M + W₀ᵀ * S * W₁).det = S.det * (M + W₀ᵀ * W₁).det := by
  have h : M + W₀ᵀ * S * W₁ = (M + W₀ᵀ * W₁) * (1 + V₁ * ((S - 1) * W₁)) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc _ V₁, Matrix.add_mul M, hM₁, zero_add,
      Matrix.mul_assoc W₀ᵀ W₁, h₁, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      ← Matrix.mul_assoc]
    abel
  rw [h, det_mul, det_one_add_mul_comm, Matrix.mul_assoc, h₁, Matrix.mul_one, add_sub_cancel,
    mul_comm]

omit [Fintype m] [DecidableEq m] in
/-- The number does not vanish. -/
theorem det_add_pairing_ne_zero (hM₀ : V₀ᵀ * M = 0) (h₀ : W₀ * V₀ = 1) (h₁ : W₁ * V₁ = 1)
    (hker : ∀ b, M *ᵥ b = 0 → ∃ c, V₁ *ᵥ c = b) : (M + W₀ᵀ * W₁).det ≠ 0 := by
  intro h
  obtain ⟨b, hb, hb0⟩ := exists_mulVec_eq_zero_iff.2 h
  have hW : W₁ *ᵥ b = 0 := by
    have := congrArg (V₀ᵀ *ᵥ ·) hb0
    simpa [mulVec_mulVec, Matrix.mul_add, hM₀, ← Matrix.mul_assoc, ← transpose_mul, h₀] using this
  rw [add_mulVec, ← mulVec_mulVec, hW, mulVec_zero, add_zero] at hb0
  obtain ⟨c, rfl⟩ := hker b hb0
  rw [mulVec_mulVec, h₁, one_mulVec] at hW
  exact hb (by rw [hW, mulVec_zero])

end Pairing

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {L : PairData V} {k m : ℕ}

/-- A continuous frame has a continuous left inverse, which a change of the frame changes by the
inverse matrix: the one which vanishes on the orthogonal complement. -/
theorem exists_leftInverse_frame {S : Type*} [TopologicalSpace S]
    {F : S → (Fin k → ℂ) →L[ℂ] V} (hF : Continuous F) (hFinj : ∀ g, Function.Injective (F g)) :
    ∃ Φ : S → V →ₗ[ℂ] Fin k → ℂ,
      (∀ {Z : Type} [TopologicalSpace Z] {a : Z → S} {v : Z → V}, Continuous a → Continuous v →
        Continuous fun z => Φ (a z) (v z)) ∧
      (∀ g c, Φ g (F g c) = c) ∧
      ∀ {g g' : S} (R : Matrix (Fin k) (Fin k) ℂ), IsUnit R.det →
        (∀ c, F g' c = F g (R *ᵥ c)) → ∀ v, Φ g' v = R⁻¹ *ᵥ Φ g v := by
  let β : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFun
  let A : S → Matrix (Fin (Module.finrank ℂ V)) (Fin k) ℂ := fun g =>
    LinearMap.toMatrix' (β.toLinearMap ∘ₗ (F g).toLinearMap)
  let P : S → Matrix (Fin k) (Fin (Module.finrank ℂ V)) ℂ := fun g =>
    ((A g)ᴴ * A g)⁻¹ * (A g)ᴴ
  have hAc : Continuous A := continuous_matrix fun i j => (continuous_apply i).comp
    (β.toLinearMap.continuous_of_finiteDimensional.comp (hF.clm_apply continuous_const))
  have hAF : ∀ g c, β (F g c) = A g *ᵥ c := fun g c =>
    (LinearMap.toMatrix'_mulVec (β.toLinearMap ∘ₗ (F g).toLinearMap) c).symm
  have hgram : ∀ g, IsUnit ((A g)ᴴ * A g).det := fun g =>
    (Matrix.isUnit_iff_isUnit_det _).1 <| Matrix.mulVec_injective_iff_isUnit.1 fun a b hab => by
      rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_mulVec] at hab
      have h0 : A g *ᵥ (a - b) = 0 := by
        have := congrArg (star (a - b) ⬝ᵥ ·) hab
        rw [dotProduct_mulVec, ← star_mulVec, dotProduct_zero] at this
        exact dotProduct_star_self_eq_zero.1 this
      rw [← hAF, β.map_eq_zero_iff, ← map_zero (F g)] at h0
      exact sub_eq_zero.1 (hFinj g h0)
  have hPc : Continuous P := (continuous_iff_continuousAt.2 fun g =>
    ContinuousAt.comp (f := fun g => (A g)ᴴ * A g)
      (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (hgram g).unit))
      (hAc.matrix_conjTranspose.matrix_mul hAc).continuousAt).matrix_mul hAc.matrix_conjTranspose
  refine ⟨fun g => (P g).mulVecLin ∘ₗ β.toLinearMap,
    fun ha hv => (hPc.comp ha).matrix_mulVec
      (β.toLinearMap.continuous_of_finiteDimensional.comp hv), fun g c => ?_,
    fun {g g'} R hR hFR v => ?_⟩
  · change P g *ᵥ β (F g c) = c
    rw [hAF, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (hgram g), one_mulVec]
  · have hA' : A g' = A g * R := Matrix.toLin'.injective (LinearMap.ext fun c => by
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← hAF, hFR, hAF, mulVec_mulVec])
    have hu : IsUnit (Rᴴ).det := by rw [det_conjTranspose]; exact hR.star
    have hP' : P g' = R⁻¹ * P g := by
      simp only [P, hA', conjTranspose_mul]
      rw [show Rᴴ * (A g)ᴴ * (A g * R) = Rᴴ * ((A g)ᴴ * A g) * R by
        simp only [Matrix.mul_assoc], Matrix.mul_inv_rev, Matrix.mul_inv_rev]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Rᴴ)⁻¹, nonsing_inv_mul _ hu, Matrix.one_mul]
    change P g' *ᵥ β v = R⁻¹ *ᵥ (P g *ᵥ β v)
    rw [hP', mulVec_mulVec]

/-- **The orienting form along an orbit.**  The tangent spaces are the images of `T₀` and `T₁`,
their intersection is framed by `F`, which the stabiliser changes by unimodular matrices. -/
theorem exists_isOrientingForm_orbit (e : Fin L.halfDim ≃ Fin m ⊕ Fin k) {X : Set V}
    {q : SL(2, ℂ) → X} (hq : IsOpenQuotientMap q) (hX : X ⊆ L.fst ∩ L.snd)
    {T₀ T₁ : V → (Fin L.halfDim → ℂ) →L[ℂ] V} (hT₀ : ContinuousOn T₀ X)
    (hT₁ : ContinuousOn T₁ X)
    (hfst : ∀ x ∈ X, tangentConeAt ℂ L.fst x ⊆ range (T₀ x))
    (hsnd : ∀ x ∈ X, tangentConeAt ℂ L.snd x ⊆ range (T₁ x))
    (hJ₀ : ∀ x ∈ X, L.fstVolume x (fun i => T₀ x (Pi.single i 1)) ≠ 0)
    (hJ₁ : ∀ x ∈ X, L.sndVolume x (fun i => T₁ x (Pi.single i 1)) ≠ 0)
    (hB : ∀ i j, ContinuousOn
      (fun x => L.form x (T₀ x (Pi.single i 1)) (T₁ x (Pi.single j 1))) X)
    (hiso₀ : ∀ x ∈ X, ∀ a b, L.form x (T₀ x a) (T₀ x b) = 0)
    (hiso₁ : ∀ x ∈ X, ∀ a b, L.form x (T₁ x a) (T₁ x b) = 0)
    (hnd : ∀ x ∈ X, ∀ b, (∀ a, L.form x (T₀ x a) (T₁ x b) = 0) → T₁ x b ∈ range (T₀ x))
    {F : SL(2, ℂ) → (Fin k → ℂ) →L[ℂ] V} (hF : Continuous F)
    (hFinj : ∀ g, Function.Injective (F g))
    (hFT : ∀ g c, F g c ∈ range (T₀ (q g)) ∩ range (T₁ (q g)))
    (hcommon : ∀ g, range (T₀ (q g)) ∩ range (T₁ (q g)) ⊆ range (F g))
    {H : Set SL(2, ℂ)} (hH : IsPreconnected H ∧ 1 ∈ H ∨ ∀ h ∈ H, IsOfFinOrder h)
    (hfib : ∀ g g', q g = q g' ↔ g⁻¹ * g' ∈ H)
    {R : SL(2, ℂ) → Matrix (Fin k) (Fin k) ℂ} (hR : ∀ h ∈ H, (R h).det = 1)
    (hFR : ∀ g, ∀ h ∈ H, ∀ c, F (g * h) c = F g (R h *ᵥ c)) :
    ∃ ν, IsOrientingForm L e X ν := by
  classical
  have hqv : Continuous fun g => (q g).1 := continuous_subtype_val.comp hq.continuous
  have hT₀c := hT₀.comp_continuous hqv fun g => (q g).2
  have hT₁c := hT₁.comp_continuous hqv fun g => (q g).2
  have hqH : ∀ g, ∀ h ∈ H, q (g * h) = q g := fun g h hh =>
    ((hfib g (g * h)).2 (by simpa using hh)).symm
  obtain ⟨Φ, hΦc, hΦF, hΦR⟩ := exists_leftInverse_frame hF hFinj
  have hΦH : ∀ g, ∀ h ∈ H, ∀ v, Φ (g * h) v = (R h)⁻¹ *ᵥ Φ g v := fun g h hh =>
    hΦR (R h) (hR h hh ▸ isUnit_one) (hFR g h hh)
  -- the pairing and the left inverses read on the tangent spaces
  let M : SL(2, ℂ) → Matrix (Fin L.halfDim) (Fin L.halfDim) ℂ := fun g => Matrix.of fun i j =>
    L.form (q g) (T₀ (q g) (Pi.single i 1)) (T₁ (q g) (Pi.single j 1))
  have hMB : ∀ g a b, a ⬝ᵥ M g *ᵥ b = L.form (q g) (T₀ (q g) a) (T₁ (q g) b) := fun g a b => by
    have h : M g = LinearMap.toMatrix₂' ℂ
        ((L.form (q g)).compl₁₂ (T₀ (q g)).toLinearMap (T₁ (q g)).toLinearMap) := by
      ext i j
      simp [M, LinearMap.toMatrix₂'_apply]
    rw [h, ← Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix']
    rfl
  let W₀ : SL(2, ℂ) → Matrix (Fin k) (Fin L.halfDim) ℂ := fun g =>
    LinearMap.toMatrix' (Φ g ∘ₗ (T₀ (q g)).toLinearMap)
  let W₁ : SL(2, ℂ) → Matrix (Fin k) (Fin L.halfDim) ℂ := fun g =>
    LinearMap.toMatrix' (Φ g ∘ₗ (T₁ (q g)).toLinearMap)
  let J₀ : SL(2, ℂ) → ℂ := fun g => L.fstVolume (q g) fun i => T₀ (q g) (Pi.single i 1)
  let J₁ : SL(2, ℂ) → ℂ := fun g => L.sndVolume (q g) fun i => T₁ (q g) (Pi.single i 1)
  let G : SL(2, ℂ) → ℂ := fun g => (M g + (W₀ g)ᵀ * W₁ g).det
  have hframe : ∀ g, ∃ V₀ V₁ : Matrix (Fin L.halfDim) (Fin k) ℂ,
      (∀ c, T₀ (q g) (V₀ *ᵥ c) = F g c) ∧ (∀ c, T₁ (q g) (V₁ *ᵥ c) = F g c) ∧
      V₀ᵀ * M g = 0 ∧ M g * V₁ = 0 ∧ W₀ g * V₀ = 1 ∧ W₁ g * V₁ = 1 := by
    intro g
    choose a₀ ha₀ using fun l => (hFT g (Pi.single l 1)).1
    choose a₁ ha₁ using fun l => (hFT g (Pi.single l 1)).2
    let V₀ : Matrix (Fin L.halfDim) (Fin k) ℂ := Matrix.of fun i l => a₀ l i
    let V₁ : Matrix (Fin L.halfDim) (Fin k) ℂ := Matrix.of fun i l => a₁ l i
    have hV₀ : ∀ c, T₀ (q g) (V₀ *ᵥ c) = F g c := fun c =>
      LinearMap.congr_fun (LinearMap.pi_ext'
        (f := (T₀ (q g)).toLinearMap ∘ₗ V₀.mulVecLin) (g := (F g).toLinearMap) fun l =>
          LinearMap.ext_ring (by
            change T₀ (q g) (V₀ *ᵥ Pi.single l 1) = F g (Pi.single l 1)
            rw [mulVec_single_one]
            exact ha₀ l)) c
    have hV₁ : ∀ c, T₁ (q g) (V₁ *ᵥ c) = F g c := fun c =>
      LinearMap.congr_fun (LinearMap.pi_ext'
        (f := (T₁ (q g)).toLinearMap ∘ₗ V₁.mulVecLin) (g := (F g).toLinearMap) fun l =>
          LinearMap.ext_ring (by
            change T₁ (q g) (V₁ *ᵥ Pi.single l 1) = F g (Pi.single l 1)
            rw [mulVec_single_one]
            exact ha₁ l)) c
    refine ⟨V₀, V₁, hV₀, hV₁, ?_, ?_, ?_, ?_⟩
    · refine Matrix.ext_iff_mulVec.2 fun b =>
        (dotProduct_eq_zero_iff.1 fun c => ?_).trans (zero_mulVec b).symm
      rw [← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, vecMul_transpose, hMB, hV₀]
      obtain ⟨b', hb'⟩ := (hFT g c).2
      rw [← hb', hiso₁ _ (q g).2]
    · refine Matrix.ext_iff_mulVec.2 fun c =>
        (dotProduct_eq_zero_iff.1 fun a => ?_).trans (zero_mulVec c).symm
      rw [← mulVec_mulVec, dotProduct_comm, hMB, hV₁]
      obtain ⟨c', hc'⟩ := (hFT g c).1
      rw [← hc', hiso₀ _ (q g).2]
    · refine Matrix.ext_iff_mulVec.2 fun c => ?_
      rw [← mulVec_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec]
      change Φ g (T₀ (q g) (V₀ *ᵥ c)) = c
      rw [hV₀, hΦF]
    · refine Matrix.ext_iff_mulVec.2 fun c => ?_
      rw [← mulVec_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec]
      change Φ g (T₁ (q g) (V₁ *ᵥ c)) = c
      rw [hV₁, hΦF]
  choose V₀ V₁ hV₀ hV₁ hM₀ hM₁ hW₀ hW₁ using hframe
  have hinj₁ : ∀ g, Function.Injective (T₁ (q g)) := fun g => by
    refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
    by_contra hne
    refine hJ₁ _ (q g).2 (AlternatingMap.map_linearDependent _ _ fun hli => hne ?_)
    have h := Fintype.linearIndependent_iff.1 hli b (by
      rw [← hb]
      conv_rhs => rw [← Finset.univ_sum_single b]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← map_smul, ← Pi.single_smul]
        simp)
    exact funext h
  have hG₀ : ∀ g, G g ≠ 0 := fun g =>
    det_add_pairing_ne_zero (hM₀ g) (hW₀ g) (hW₁ g) fun b hb => by
      obtain ⟨c, hc⟩ := hcommon g ⟨hnd _ (q g).2 b fun a => by
        rw [← hMB, hb, dotProduct_zero], b, rfl⟩
      exact ⟨c, hinj₁ g ((hV₁ g c).trans hc)⟩
  let Q : SL(2, ℂ) → ℂ := fun g => J₀ g * J₁ g / G g
  have hGc : Continuous G := by
    have hW : ∀ {T : V → (Fin L.halfDim → ℂ) →L[ℂ] V}, Continuous (fun g => T (q g)) →
        Continuous fun g => LinearMap.toMatrix' (Φ g ∘ₗ (T (q g)).toLinearMap) := fun hT =>
      continuous_matrix fun i j =>
        (continuous_apply i).comp (hΦc continuous_id (hT.clm_apply continuous_const))
    exact ((continuous_matrix fun i j => (hB i j).comp_continuous hqv fun g => (q g).2).add
      ((hW hT₀c).matrix_transpose.matrix_mul (hW hT₁c))).matrix_det
  have hQc : Continuous Q :=
    ((L.fstVolume_continuousOn.comp_continuous
        (hqv.prodMk (continuous_pi fun i => hT₀c.clm_apply continuous_const))
        fun g => ⟨(hX (q g).2).1, trivial⟩).mul
      (L.sndVolume_continuousOn.comp_continuous
        (hqv.prodMk (continuous_pi fun i => hT₁c.clm_apply continuous_const))
        fun g => ⟨(hX (q g).2).2, trivial⟩)).div hGc hG₀
  have hQH : ∀ g, ∀ h ∈ H, Q (g * h) = Q g := fun g h hh => by
    have hW : ∀ (T : V → (Fin L.halfDim → ℂ) →L[ℂ] V),
        LinearMap.toMatrix' (Φ (g * h) ∘ₗ (T (q g)).toLinearMap) =
          (R h)⁻¹ * LinearMap.toMatrix' (Φ g ∘ₗ (T (q g)).toLinearMap) := fun T =>
      Matrix.toLin'.injective (LinearMap.ext fun c => by
        rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec,
          LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
        exact hΦH g h hh _)
    simp only [Q, J₀, J₁, G, M, W₀, W₁, hqH g h hh, hW]
    congr 1
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R h)⁻¹ᵀ, ← Matrix.mul_assoc]
    refine (det_add_pairing_change (hM₁ g) (hW₁ g) _).trans ?_
    rw [det_mul, det_transpose, det_nonsing_inv, hR h hh]
    simp
    rfl
  obtain ⟨s, hsc, hs, hsfin, hsconn⟩ := exists_sqrt_sl hQc fun g =>
    div_ne_zero (mul_ne_zero (hJ₀ _ (q g).2) (hJ₁ _ (q g).2)) (hG₀ g)
  have hsH : ∀ g, ∀ h ∈ H, s (g * h) = s g := fun g h hh => by
    rcases hH with ⟨hc, h1⟩ | hf
    · exact hsconn H hc h1 hQH g h hh
    · exact hsfin h (hf h hh) (fun x => hQH x h hh) g
  -- the form at a matrix, constant on the fibres
  let ν₀ : SL(2, ℂ) → V [⋀^Fin k]→ₗ[ℂ] ℂ := fun g =>
    s g • Matrix.detRowAlternating.compLinearMap (Φ g)
  have hνH : ∀ g g', q g = q g' → ∀ v, ν₀ g v = ν₀ g' v := fun g g' hgg v => by
    obtain ⟨h, hh, rfl⟩ : ∃ h ∈ H, g * h = g' :=
      ⟨_, (hfib g g').1 hgg, mul_inv_cancel_left g g'⟩
    simp only [ν₀, AlternatingMap.smul_apply, AlternatingMap.compLinearMap_apply, hsH g h hh]
    refine congrArg (s g • ·) ?_
    change (Matrix.of fun j => Φ g (v j)).det = (Matrix.of fun j => Φ (g * h) (v j)).det
    rw [show (Matrix.of fun j => Φ (g * h) (v j)) =
      (Matrix.of fun j => Φ g (v j)) * ((R h)⁻¹)ᵀ from Matrix.ext fun j i => by
        simp [hΦH g h hh, Matrix.mul_apply, mulVec, dotProduct, mul_comm],
      det_mul, det_transpose, det_nonsing_inv, hR h hh]
    simp
  let ν : V → V [⋀^Fin k]→ₗ[ℂ] ℂ := fun x =>
    if hx : x ∈ X then ν₀ (hq.surjective ⟨x, hx⟩).choose else 0
  have hν : ∀ g v, ν (q g) v = ν₀ g v := fun g v => by
    simp only [ν, dif_pos (q g).2]
    exact hνH _ _ (hq.surjective ⟨_, (q g).2⟩).choose_spec v
  refine ⟨ν, ?_, fun x hx v u w hv hu hw => ?_⟩
  · -- continuity
    rw [continuousOn_iff_continuous_domRestrict]
    let ι : ↥(X ×ˢ (univ : Set (Fin k → V))) → X × (Fin k → V) := fun p =>
      (⟨p.1.1, p.2.1⟩, p.1.2)
    have hc : Continuous fun p : X × (Fin k → V) => ν p.1.1 p.2 := by
      rw [← (hq.prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff.symm.trans Iff.rfl]
      refine Continuous.congr ?_ fun p => (hν p.1 p.2).symm
      simp only [ν₀, AlternatingMap.smul_apply, AlternatingMap.compLinearMap_apply, smul_eq_mul]
      exact (hsc.comp continuous_fst).mul (Continuous.matrix_det (continuous_pi fun j =>
        hΦc continuous_fst ((continuous_apply j).comp continuous_snd)))
    exact hc.comp (f := ι) (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val))
  · -- the square
    obtain ⟨g, hg⟩ := hq.surjective ⟨x, hx⟩
    obtain rfl : (q g).1 = x := congrArg Subtype.val hg
    choose c hc using fun i => hcommon g ⟨hfst _ hx (hv i).1, hsnd _ hx (hv i).2⟩
    choose p hp using fun i => hfst _ hx (hu i)
    choose p' hp' using fun i => hsnd _ hx (hw i)
    let a : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun l i => c i l
    let U₀ : Matrix (Fin L.halfDim) (Fin m) ℂ := Matrix.of fun l i => p i l
    let U₁ : Matrix (Fin L.halfDim) (Fin m) ℂ := Matrix.of fun l i => p' i l
    have hνv : ν (q g) v = s g * a.det := by
      rw [hν]
      simp only [ν₀, AlternatingMap.smul_apply, AlternatingMap.compLinearMap_apply, smul_eq_mul]
      refine congrArg (s g * ·) (Eq.trans ?_ a.det_transpose)
      exact congrArg Matrix.det (funext fun j => by rw [← hc j, hΦF]; rfl)
    have hvol : ∀ (T : (Fin L.halfDim → ℂ) →L[ℂ] V) (f : V [⋀^Fin L.halfDim]→ₗ[ℂ] ℂ)
        (U : Matrix (Fin L.halfDim) (Fin m) ℂ) (V' : Matrix (Fin L.halfDim) (Fin k) ℂ)
        (z : Fin m → V), (∀ i, T (U.col i) = z i) → (∀ b, T (V' *ᵥ b) = F g b) →
        f (fun i => Sum.elim z v (e i)) = ((fromCols U V').submatrix id e).det * a.det *
          f fun i => T (Pi.single i 1) := by
      intro T f U V' z hz hV'
      have hmat : (fromCols U (V' * a)).submatrix id e =
          (fromCols U V').submatrix id e * (fromBlocks 1 0 0 a).submatrix e e := by
        rw [submatrix_mul_equiv, fromCols_mul_fromBlocks]
        simp
      have hval : (fun i => Sum.elim z v (e i)) =
          fun i => T.toLinearMap (((fromCols U (V' * a)).submatrix id e).col i) :=
        funext fun i => by
        change _ = T fun l => fromCols U (V' * a) l (e i)
        rcases e i with j | j
        · exact (hz j).symm
        · refine ((hV' (c j)).trans (hc j)).symm
      rw [hval, alternatingMap_apply_matrix, hmat, det_mul, det_submatrix_equiv_self,
        det_fromBlocks_zero₂₁, det_one, one_mul]
      rfl
    have hform : (Matrix.of fun i j => L.form (q g) (u i) (w j)) = U₀ᵀ * M g * U₁ := by
      ext i j
      rw [of_apply, ← hp i, ← hp' j, ← hMB, Matrix.mul_assoc]
      simp [U₀, U₁, Matrix.mul_apply, dotProduct, mulVec]
    have hs' : s g ^ 2 * G g = J₀ g * J₁ g := by rw [hs, div_mul_cancel₀ _ (hG₀ g)]
    rw [hνv, hform, ← det_add_pairing_mul_det_cols e (hM₀ g) (hM₁ g) (hW₀ g) (hW₁ g) U₀ U₁,
      hvol (T₀ (q g)) _ U₀ (V₀ g) u hp (hV₀ g), hvol (T₁ (q g)) _ U₁ (V₁ g) w hp' (hV₁ g)]
    simp only [G, J₀, J₁] at hs'
    linear_combination (a.det ^ 2 * ((fromCols U₀ (V₀ g)).submatrix id e).det *
      ((fromCols U₁ (V₁ g)).submatrix id e).det) * hs'

end FarTopology.SkeinFloer

end
