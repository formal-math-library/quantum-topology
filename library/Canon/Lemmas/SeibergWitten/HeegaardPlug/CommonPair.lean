/-
One pair for all surfaces where two copies of a manifold exchange their fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleErrors
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlacedPairs

/-!
# The common pair in an exchange

Near the rays of the handles the approximate solutions along all surfaces are close to each other.
We take the late pairs of one surface in one handle, for each kind of handles and each direction of
the spinors. These pairs may take the place of those of all other surfaces in all handles of this
kind, where two copies exchange their fields.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_isExchangePair`
-/

open Filter Manifold Metric FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {f : ℂ → ℝ} {ε₁ : ℝ}

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The cut-off function near the exchange is zero off boxes about the rays. -/
private theorem AlignedField.exists_of_mem_tsupport (hB : s.right + s.room ≤ B) {y : M}
    (hy : y ∈ tsupport (N.roomCutoff s)) : ∃ j, ∃ p ∈ s.roomBox, N.handle j p = y := by
  have h0 (j) : s.roomBox ⊆ (N.handle j).source := by
    rw [(N.isScaled j).source_eq]
    exact s.roomBox_subset.trans (ball_subset_ball hB)
  have h1 : IsClosed s.roomBox :=
    (isClosed_Icc.preimage (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0)).inter
      (isClosed_Iic.preimage
        (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1 ^ 2 + p 2 ^ 2))
  have h2 : IsCompact s.roomBox :=
    isCompact_of_isClosed_isBounded h1 (isBounded_ball.subset s.roomBox_subset)
  have h3 : IsClosed (⋃ j, N.handle j '' s.roomBox) := isClosed_iUnion_of_finite fun j =>
    (h2.image_of_continuousOn ((N.handle j).continuousOn.mono (h0 j))).isClosed
  refine mem_iUnion.1 (closure_minimal (fun z hz => ?_) h3 hy)
  obtain ⟨j, p, -, hp, rfl⟩ := N.exists_of_roomCutoff_ne_zero s hz
  exact mem_iUnion.2 ⟨j, p, s.tsupport_roomPart_subset (subset_tsupport _ hp), rfl⟩

/-- **The late pairs of other surfaces** may take the place of approximate solutions near the rays
of the handles. -/
private theorem AlignedField.RoomStart.exists_isPlaced (Λ : N.RoomStart s f ε₁) (hμ : 0 < μ)
    (hB : s.right + s.room ≤ B) (hH : s.handle.IsRaised H s.left s.right)
    (hA : Disjoint A (F.short.image F.short.radius)) (hf : IsProfile (1 / 2) f)
    {Λ' : Fin g ⊕ Fin g → N.RoomStart s f ε₁} {i : Fin g ⊕ Fin g → Fin g ⊕ Fin g}
    (hi : ∀ j, (i j).isLeft = j.isLeft) (hn : ∀ j,
      direction (Λ' j).he (Λ' j).u (N.handle (i j) 0) = direction Λ.he Λ.u (N.handle j 0)) :
    ∃ (Y ψ : ℝ → M → ℍ[ℝ]) (C : ℝ), (∀ ρ j, ∀ p ∈ s.roomBox,
        Y ρ (N.handle j p) = (Λ' j).A ρ (ρ ^ (Λ' j).τ) (N.handle (i j) p) ∧
        ψ ρ (N.handle j p) = (Λ' j).φ ρ (ρ ^ (Λ' j).τ) (N.handle (i j) p)) ∧
      ∀ᶠ ρ in atTop, Λ.surface.IsPlaced (N.roomCutoff s) ε₁ ρ C (Λ.A ρ) (Λ.φ ρ) (Y ρ) (ψ ρ) := by
  obtain ⟨Y, ψ, C₁, hY, h1⟩ := exists_extension hμ hB Λ' i
  obtain ⟨C₂, h2⟩ := Λ.exists_error_le hμ hB hi hn
  choose C₃ h3 using fun j => (Λ' j).exists_norm_sub_le Λ (hi j) (hn j) hf hμ hB hH hA
  have h4 (j) := Λ.exists_isNearSlices (Λ' j) (hi j).symm (hn j).symm hμ hB
  obtain ⟨C, hC₁, hC₂, hC₃⟩ : ∃ C, C₁ ≤ C ∧ C₂ ≤ C ∧ ∀ j, C₃ j ≤ C :=
    ⟨|C₁| + |C₂| + ∑ j, |C₃ j|, by
      linarith [le_abs_self C₁, abs_nonneg C₂, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        abs_nonneg (C₃ j)], by
      linarith [le_abs_self C₂, abs_nonneg C₁, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        abs_nonneg (C₃ j)], fun j => by
      linarith [le_abs_self (C₃ j), abs_nonneg C₁, abs_nonneg C₂,
        Finset.single_le_sum (f := fun j => |C₃ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)]⟩
  refine ⟨Y, ψ, C, hY, ?_⟩
  filter_upwards [h1, h2, eventually_all.2 h3, eventually_all.2 h4, eventually_gt_atTop 0]
    with ρ ⟨h5, h6, h7⟩ h8 h9 h10 hρ
  obtain ⟨h11, h12⟩ := h8 h5 h6 (hY ρ)
  refine ⟨h5, h6, fun j => h10 j (hY ρ j), fun t y hy hy' => ?_,
    fun y _ => (h7 y).imp (·.trans (by gcongr)) (·.trans (by gcongr)),
    fun y => (h11 0 y).trans hC₂, ?_⟩
  · obtain ⟨j, p, hp, rfl⟩ := exists_of_mem_tsupport hB hy
    rw [Λ.hasRoom.interior_sdiff_core hμ, mem_iUnion, not_exists] at hy'
    have h13 := h9 j (ρ ^ (Λ' j).τ) t p hp fun h => hy' j ⟨p, h, rfl⟩
    have h14 : C₃ j / ρ ≤ C / ρ := by
      gcongr
      exact hC₃ j
    rw [(hY ρ j p hp).1, (hY ρ j p hp).2]
    exact h13.imp (·.trans h14) (·.trans h14)
  · refine le_trans (le_of_eq ?_) ((h12 0).trans (by gcongr))
    congr 1
    funext t y
    rw [congrFun (VortexSurface.pathError_const_apply t) y]

/-- **There is a pair that serves for all surfaces** where two copies exchange their fields. -/
theorem AlignedField.exists_isExchangePair (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ)
    (hB : s.right + s.room ≤ B) (hH : s.handle.IsRaised H s.left s.right)
    (hA : Disjoint A (F.short.image F.short.radius)) (hf : IsProfile (1 / 2) f) :
    ∃ E, N.IsExchangePair s f E := by
  classical
  let Q (k : Bool) (n : Fin 3 → ℝ) (x : N.RoomStart s f (pairBound M g f) × (Fin g ⊕ Fin g)) :
      Prop := x.2.isLeft = k ∧ direction x.1.he x.1.u (N.handle x.2 0) = n
  refine ⟨fun k n ρ p => if h : ∃ x, Q k n x then
    (h.choose.1.A ρ (ρ ^ h.choose.1.τ) (N.handle h.choose.2 p),
      h.choose.1.φ ρ (ρ ^ h.choose.1.τ) (N.handle h.choose.2 p)) else 0, ?_⟩
  intro e he u G₁ G₂ k m n δ₁ η₁ R hR hframe hfit l ε' S r b K τ C d σ P B' foot D A' φ' hε' hr hσ
    hray hst
  let Λ : N.RoomStart s f (pairBound M g f) :=
    { surface := R
      A := A'
      φ := φ'
      hasRoom := hR
      frame_eq := hframe
      isFitting := hfit
      four_mul_lt := hr
      ε'_pos := hε'
      isSection := hσ
      isRaySection := hray
      areStarts := hst }
  have h1 (j : Fin g ⊕ Fin g) : ∃ x, Q j.isLeft (direction he u (N.handle j 0)) x :=
    ⟨(Λ, j), rfl, rfl⟩
  obtain ⟨Y, ψ, C₀, hY, h2⟩ := Λ.exists_isPlaced hμ hB hH hA hf (fun j => (h1 j).choose_spec.1)
    fun j => (h1 j).choose_spec.2
  obtain ⟨C', h3⟩ := hst.exists_placed_room hσ.isCurveSetting.contMDiff_field
    hσ.isCurveSetting.field_ne_zero hμ hB hR (by linarith [R.radius_pos]) h2
  refine ⟨_, _, C', h3, fun ρ t t' h => by simp only [h], fun ρ t t' h => by simp only [h],
    fun j p hp ρ t => ?_⟩
  have h4 : p ∈ s.roomBox :=
    s.tsupport_roomPart_subset (subset_tsupport _ (by simp [Function.mem_support, hp]))
  simp only [N.roomCutoff_handle s j (ball_subset_ball hB (s.roomBox_subset h4)), hp, one_smul,
    add_sub_cancel]
  rw [dif_pos (h1 j)]
  exact Prod.ext (hY ρ j p h4).1 (hY ρ j p h4).2

end SeibergWitten.HeegaardPlug
