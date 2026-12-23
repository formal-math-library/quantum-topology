/-
The sides of two copies of the plug, for other fields, and along copies.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedHandles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeSquare
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedBox
import Canon.Lemmas.SeibergWitten.VortexSurface.CopiedSides
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedSides

/-!
# Exchanges of copies of the plug in the directions of other fields

The complex structure which exchanges two copies of the plug reads the direction of the aligned
field. We show that it may read the directions of other fields, too, if these agree in the handles
that are exchanged. If a handle turns, then the isometries along the copies carry the exchange to
that in a turned box.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.areSides_boxSide_withUnit`: the directions of other
  fields.
* `SeibergWitten.HeegaardPlug.AlignedField.IsFullTurn.isCarried`: **the sides are carried** along
  copies.
-/

open Function Manifold Metric FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open HeegaardFloer SeibergWitten.VortexSurface Set
open scoped ContDiff Matrix Quaternion Real

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

open private zeroCutoff_eq_one_of_box from Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSides

variable {Y : Type} {S : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ} {o : Manifold.Orientation (𝓡 3) Y}
  {ι : S → Y} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}
  {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g} {V V' : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- **The field of a copy** is the first field, turned with the frames. -/
private theorem ExactField.IsCopy.field_eq_mulVec {K K' : ExactField o} {Ψ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    (h : K.IsCopy K' Ψ) {y : Y} {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R * Rᵀ = 1)
    (hd : ∀ i, mfderiv (𝓡 3) (𝓡 3) Ψ.symm y (K'.frame i y) =
      ∑ k, R i k • K.frame k (Ψ.symm y)) : K'.field y = R *ᵥ K.field (Ψ.symm y) := by
  have h1 (v : Fin 3 → ℝ) : mfderiv (𝓡 3) (𝓡 3) Ψ.symm y (K'.vector v y) =
      K.vector (Rᵀ *ᵥ v) (Ψ.symm y) := by
    refine (map_sum (mfderiv (𝓡 3) (𝓡 3) Ψ.symm y) _ _).trans ?_
    simp only [map_smul, hd, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
    exact congrArg (· • K.frame k (Ψ.symm y)) (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have h2 := congrArg (K.coord (Ψ.symm y)) ((h1 _).symm.trans (h.symm.mfderiv_field y))
  rw [K.coord_vector, K.coord_vector] at h2
  rw [← h2, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

/-- **The sides are carried**: if a handle turns, then the isometries of pairs along the copies
carry the exchange for the first field to that in the turned box. -/
theorem AlignedField.IsFullTurn.isCarried {j : Fin g ⊕ Fin g} {Φ Θ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    (h : N.IsFullTurn j Φ Θ) (hs : s.right + s.room ≤ H.radius 0) (hB : H.radius 0 ≤ B)
    {m₀ : Y → Fin 3 → ℝ} {e : ℝ → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ψ : ℝ → ℝ}
    {ξ : ℝ → Y → ℝ} {I : ℝ → PairIso Y Y} (hI : IsPhasedFamily m₀ e (copyTurn Φ ψ) ξ I) {v : ℝ}
    {K K' : ExactField o} (hK : K.IsCopy K' (copyTurn Φ ψ v))
    (he : e 0 = fun k y => -K.frame k y) (he' : e v = fun k y => -K'.frame k y)
    (m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (τ : ℝ) (G G' : ExactField o) :
    ExchangeSide.IsCarried (I v)
      { N.exchangeSide s m τ G 0 0 with v := N.exchangeUnit K.field }
      { N.turnedSide s m τ G' j (2 * π * Real.smoothTransition (ψ v), 1) with
        v := N.exchangeUnit K'.field } := by
  obtain ⟨R, hR, hd, hf, -⟩ := hI.exists_rotation
  have h0 (p) (hp : p ∉ ball 0 (H.radius 0)) : s.exchangeBox p = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hp (ball_subset_ball hs
      (s.tsupport_exchangeBox_subset h))
  have h1 (y : Y) : N.coreFunction (update (fun _ => s.exchangeBox) j (turnedBox s.exchangeBox
      (2 * π * Real.smoothTransition (ψ v), 1))) y = N.coreFunction (fun _ => s.exchangeBox)
        ((I v).map y) := by
    have h2 := h.coreFunction_turnedBox hB h0 (1 - ψ v) ((Φ (1 - ψ v)).symm y)
    have h3 := h.coreFunction_turnedBox hB h0 1 ((Φ (1 - ψ v)).symm y)
    have h4 : update (fun _ : Fin g ⊕ Fin g => s.exchangeBox) j s.exchangeBox =
        fun _ => s.exchangeBox := update_eq_self j _
    rw [sub_self, Real.smoothTransition.zero, mul_zero, turnedBox_eq_self (.inl rfl), h4] at h3
    rw [sub_sub_cancel, (Φ (1 - ψ v)).apply_symm_apply] at h2
    rw [h2, hI.map_eq]
    exact h3.symm
  have h2 (i) : s.IsBox (update (fun _ => s.exchangeBox) j (turnedBox s.exchangeBox
      (2 * π * Real.smoothTransition (ψ v), 1)) i) := by
    obtain rfl | hk := eq_or_ne i j
    · rw [update_self]
      exact s.isBox_exchangeBox.turnedBox _
    · rw [update_of_ne hk]
      exact s.isBox_exchangeBox
  refine ⟨fun y => ?_, fun y => ?_, fun {y} hy => ?_,
    fun y => ⟨R v y, (hR v y).1, (hR v y).2, hf v y⟩⟩
  · exact congrArg (fun u => τ * Real.cos (π / 2 * (1 - u))) (h1 y)
  · exact congrArg (fun u => τ * Real.sin (π / 2 * (1 - u))) (h1 y)
  · have h3 {u : ℝ} (hu : u = 1) : τ * Real.sin (π / 2 * (1 - u)) = 0 := by
      rw [hu, sub_self, mul_zero, Real.sin_zero, mul_zero]
    have h4 : N.zeroCutoff y = 1 := zeroCutoff_eq_one_of_box N (hs.trans hB) h2 fun h => hy (h3 h)
    have h5 : N.zeroCutoff ((I v).map y) = 1 := zeroCutoff_eq_one_of_box N (hs.trans hB)
      (fun _ => s.isBox_exchangeBox) fun h => hy (h3 ((h1 y).trans h))
    have h6 : K'.field y = R v y *ᵥ K.field ((I v).map y) := by
      rw [hI.map_eq]
      refine hK.field_eq_mulVec (hR v y).1 fun i => ?_
      have h7 := hd v y i
      simp only [he, he'] at h7
      rw [map_neg] at h7
      simpa [Finset.sum_neg_distrib] using h7
    have h7 : K'.field y ⬝ᵥ K'.field y = K.field ((I v).map y) ⬝ᵥ K.field ((I v).map y) := by
      rw [h6, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        mul_eq_one_comm.1 (hR v y).1, Matrix.one_mulVec]
    change N.exchangeUnit K'.field y = (I v).form y (N.exchangeUnit K.field ((I v).map y))
    rw [hf, exchangeUnit, exchangeUnit, h4, h5, h7, h6, Matrix.mulVec_smul]

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- **The sides with the directions of other fields**, which agree in the handles that are
exchanged. -/
theorem AlignedField.areSides_boxSide_withUnit {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    (hr : s.right + s.room ≤ H.core) (hH : H.core < B)
    {G G' K K' : ExactField o} {f f' : Fin g ⊕ Fin g → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ∀ j, s.IsBox (f j)) (hf' : ∀ j, s.IsBox (f' j))
    {Q : DataPath Y V} {Q' : DataPath Y V'} {z : V} {z' : V'}
    (h : ExchangeSide.AreSides (Q.datum z) (Q'.datum z') Z
      (fun e i j => m (edgeHandle i e) (edgeHandle j e)) (N.boxSide s m (-1) G f 0 0)
        (N.boxSide s m 1 G' f' 0 0))
    (hK : ∀ x, K.field x = 0 → N.field x = 0) (hK' : ∀ x, K'.field x = 0 → N.field x = 0)
    (heq : ∀ k l, m k l ≠ 0 → ∀ p ∈ ball 0 (H.radius 0),
      K'.field (N.handle l p) = K.field (N.handle k p)) :
    ExchangeSide.AreSides (Q.datum z) (Q'.datum z') Z
      (fun e i j => m (edgeHandle i e) (edgeHandle j e))
        { N.boxSide s m (-1) G f 0 0 with v := N.exchangeUnit K.field }
        { N.boxSide s m 1 G' f' 0 0 with v := N.exchangeUnit K'.field } := by
  have hB := hr.trans hH.le
  have h1 : 1 / 10 < B := by linarith [s.right_pos, s.nine_le_room]
  have h2 {f : Fin g ⊕ Fin g → EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ∀ j, s.IsBox (f j)) {τ : ℝ}
      {K : ExactField o} (hK : ∀ x, K.field x = 0 → N.field x = 0) {y : Y}
      (hy : τ * Real.sin (π / 2 * (1 - N.coreFunction f y)) ≠ 0) :
      N.exchangeUnit K.field y ⬝ᵥ N.exchangeUnit K.field y = 1 := by
    have h2 : N.zeroCutoff y = 1 := zeroCutoff_eq_one_of_box N hB hf fun h => hy <| by
      rw [h, sub_self, mul_zero, Real.sin_zero, mul_zero]
    refine dotProduct_exchangeUnit h2 fun h => ?_
    obtain ⟨j, rfl⟩ := N.exists_handle_eq hH (hK _ h)
    rw [zeroCutoff_handle (mem_ball_self (by linarith)) (by norm_num)] at h2
    exact zero_ne_one h2
  refine h.withUnit (contMDiff_exchangeUnit h1 hH K.contMDiff hK)
    (contMDiff_exchangeUnit h1 hH K'.contMDiff hK') (fun hy => h2 hf hK hy)
    (fun hy => h2 hf' hK' hy) fun {e i j} hij {p} hp _ => ?_
  have h3 : p ∈ ball 0 (s.right + s.room) := (N.source_core hB _).le hp
  have h4 := ball_subset_ball hB h3
  change N.exchangeUnit K'.field (N.handle _ p) = N.exchangeUnit K.field (N.handle _ p)
  rw [exchangeUnit, exchangeUnit, zeroCutoff, zeroCutoff, N.coreFunction_handle h4,
    N.coreFunction_handle h4,
    heq _ _ hij p (ball_subset_ball (hr.trans (H.le_radius 0 le_rfl)) h3)]

end SeibergWitten.HeegaardPlug
