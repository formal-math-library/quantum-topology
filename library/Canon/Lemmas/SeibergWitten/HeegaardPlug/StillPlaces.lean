/-
The static fields at the ends of the closed way.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedSlides
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MiddleWay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckRise

/-!
# Static fields at the ends of the slides

The first slide of the closed way begins with the static field where the way begins, in another
frame. The second slide ends with a field that agrees with the last static field near its lines.

## Main results

* `SeibergWitten.HeegaardPlug.IsCopyWay.isStillAt_out`
* `SeibergWitten.HeegaardPlug.IsCopyWay.isStillAt_back`
-/

open Filter HeegaardFloer Manifold Matrix Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Fields of one two-form in frames whose matrix is positive are nowhere opposite. -/
theorem ExactField.field_eq_zero_of_posDef {G K : ExactField o} {z : M}
    (hQ : (frameMatrix G.isFrame K.frame z).PosDef)
    (h : extDeriv (𝓡 3) K.form = extDeriv (𝓡 3) G.form) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h0 : (1 - t) • G.field z + t • K.field z = 0) : G.field z = 0 := by
  set A := frameMatrix G.isFrame K.frame z
  have h1 : K.vector (K.field z) z = A.det • G.vector (G.field z) z := by
    simp only [vector, K.field_apply, G.field_apply, h]
    exact sum_twoForm_smul G.isFrame (extDeriv (𝓡 3) G.form) K.frame z
  have h2 : K.vector (K.field z) z = G.vector (K.field z ᵥ* A) z := by
    simp only [vector, ← sum_frameMatrix_smul G.isFrame K.frame, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    rfl
  have h3 : K.field z ᵥ* A = A.det • G.field z := by
    rw [← G.coord_vector z (K.field z ᵥ* A), ← h2, h1, map_smul, coord_vector]
  by_contra h4
  have h5 : K.field z ≠ 0 := fun h5 => by
    rw [h5, zero_vecMul] at h3
    exact h4 ((smul_eq_zero.1 h3.symm).resolve_left hQ.det_pos.ne')
  have h6 : 0 < A.det * (G.field z ⬝ᵥ K.field z) := by
    have h6 := hQ.dotProduct_mulVec_pos h5
    rwa [star_trivial, dotProduct_mulVec, h3, smul_dotProduct] at h6
  have h7 := pos_of_mul_pos_right h6 hQ.det_pos.le
  have h8 : 0 < K.field z ⬝ᵥ K.field z := by
    simpa using dotProduct_star_self_pos_iff.2 h5
  have h9 := congrArg (· ⬝ᵥ K.field z) h0
  simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at h9
  obtain rfl | h10 := ht.1.eq_or_lt
  · linarith
  · linarith [mul_pos h10 h8, mul_nonneg (sub_nonneg.2 ht.2) h7.le]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g}
  {Φ Θ Θ' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K K' : ℝ × ℝ → ExactField o} {G G₀ G₁ : ExactField o}

/-- The matrix of the frames of the way in the frame of `N`. -/
private theorem IsCopyWay.posDef_frameMatrix {L : Set M} (h : IsCopyWay G₁ L Φ Θ Θ' K)
    (hG : G₁.frame = N.frame) (p : ℝ × ℝ) (z : M) :
    (frameMatrix N.isFrame (K p).frame z).PosDef := by
  refine (frameMatrix_eq_of_forall_eq_sum_smul N.isFrame fun i => ?_).symm ▸ h.posDef p z
  rw [← hG, sum_frameMatrix_smul]

/-- **The first slide begins with the still field** `G₁`. -/
theorem IsCopyWay.isStillAt_out (h : IsCopyWay G₁ (N.calm y x j) Φ Θ Θ' K)
    (hG : G₁.frame = N.frame) {x₁ : ℝ} (hx : x j = x₁) : N.IsStillAt j (outSlide w d x₁)
      (fun s => K (1 + projIcc (0 : ℝ) 1 zero_le_one s, 0)) y x G₁ 0 := by
  subst hx
  have h1 : (K (0, 0)).frame = G₁.frame := (h.start 0).1
  have h2 : extDeriv (𝓡 3) (K (1, 0)).form = extDeriv (𝓡 3) G₁.form := by
    rw [h.form_first 1 le_rfl]
    exact (ExactField.field_eq_iff h1).1 (h.start 0).2
  have h3 : (1 + projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ) = 1 := by simp
  refine ⟨fun t _ => ?_, ?_, fun z => h.posDef_frameMatrix hG _ z, fun z t ht => ?_⟩
  · simp [outSlide, neckCurve, mul_comm]
  · filter_upwards [h.eventually_frame_first] with z hz
    simp only [h3]
    refine ⟨funext fun k => ?_, fun k => (hz 1 le_rfl k).trans (by rw [hG])⟩
    rw [ExactField.field_apply, ExactField.field_apply, h2, hz 1 le_rfl, hz 1 le_rfl]
  · simp only [h3]
    exact ExactField.field_eq_zero_of_posDef (h.posDef (1, 0) z) h2 ht

/-- **The second slide ends with the still field** `G₀`. -/
theorem IsCopyWay.isStillAt_back {L' : Set M} (h : IsCopyWay G₁ L' Φ Θ Θ' K)
    (hG : G₁.frame = N.frame) (h' : IsStraightWay G G₀ G₁ (N.calm y x j) K K') {E μ' : ℝ}
    (hK' : F.IsVariantFamily A E μ' K') (hw : w ≠ 0) : N.IsStillAt j (backSlide w d (x j + w))
      (fun s => K (4 + projIcc (0 : ℝ) 1 zero_le_one s, 0)) y x G₀ 1 := by
  have h1 : (4 + projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ) = 4 := by simp
  have h2 : (4 + projIcc (0 : ℝ) 1 zero_le_one 1 : ℝ) = 5 := by norm_num
  have h3 : (K (5, 0)).field = (K' (6, 1)).field :=
    (h.finish 1).2.symm.trans (h'.field_eq 6 le_rfl).symm
  refine ⟨fun t _ => ?_, ?_, fun z => h.posDef_frameMatrix hG _ z, fun z t ht h0 => ?_⟩
  · have h4 : (((backSlide w d (x j + w)).curve (1, t) : ℂ), t) =
        (((x j * Real.smoothTransition ((t - 1) / (d - 2)) : ℝ) : ℂ), t) +
          (((((1 : ℤ) : ℝ) * w : ℝ) : ℂ), 0) := by
      refine Prod.ext ?_ (add_zero t).symm
      simp [backSlide, neckCurve, mul_comm]
    rw [AlignedField.neck, AlignedField.neck, h4, neckPoint_add_period hw]
  · filter_upwards [h'.eventually_field_eq] with z hz
    simp only [h1, h2]
    refine ⟨(congrFun h3 z).trans (hz 6 le_rfl), fun k => ?_⟩
    rw [h.frame_slide' 4 le_rfl, hG]
  · simp only [h2] at h0
    obtain ⟨u, hu, h4⟩ := intermediate_value_Icc' (show (6 : ℝ) ≤ 7 by norm_num)
      (f := fun u => 1 - Real.smoothTransition (u - 6)) (by fun_prop) (by norm_num; exact ht)
    have h5 : (K' (u, 1)).field z = 0 := by
      have h6 : Real.smoothTransition (u - 6) = 1 - t := by linarith
      rw [h'.field_last u hu.1, (h.finish 1).2, ← h0, h6, add_comm]
      simp
    rw [← h'.field_finish 1]
    exact (hK'.isVariant (u, 1)).field_eq_zero (hK'.isVariant (7, 1)) h5

end SeibergWitten.HeegaardPlug
