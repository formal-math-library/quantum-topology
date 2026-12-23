/-
Open sets over which the fields of a sequence do not change.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UnitField
import Canon.Lemmas.SeibergWitten.LargeField.SameStructure
import Canon.Lemmas.SeibergWitten.LargeField.SmallerSets

/-!
# Open sets over which the fields do not change

Near a steady point of a sequence of solutions the fields do not depend on the index from some index
on. There they are a part of a global unit field, and the estimates over open sets apply.

## Main definitions

* `SeibergWitten.HeegaardPlug.PathSequence.IsSteadyOn`: the fields do not change over an open set.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.exists_isSteadyOn`: they do not change near a compact set
  of steady points.
* `SeibergWitten.HeegaardPlug.PathSequence.IsSteadyAt.exists_unit_field`: near a steady point they
  are a part of a unit field.
-/

open EmbeddedContact Filter Manifold MeasureTheory Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

namespace PathSequence

variable {P : PathSequence o} {D D' : ℝ} {x : M}

/-- The direction of the unit field to which the spinors belong. -/
theorem direction_eq (P : PathSequence o) (n : ℕ) :
    SeibergWitten.direction (P.field n).isFrame (fun x => (P.field n).vector (P.direction x) x) =
      P.direction := funext fun x => direction_sum_smul _ <| by
  simpa only [dotProduct, ← sq] using P.direction_self x

theorem contMDiff_direction_field (P : PathSequence o) (n : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (SeibergWitten.direction (P.field n).isFrame fun x => (P.field n).vector (P.direction x) x) :=
  (P.direction_eq n).symm ▸ P.contMDiff_direction

theorem direction_field_self (P : PathSequence o) (n : ℕ) (x : M) :
    SeibergWitten.direction (P.field n).isFrame (fun x => (P.field n).vector (P.direction x) x) x ⬝ᵥ
      SeibergWitten.direction (P.field n).isFrame
        (fun x => (P.field n).vector (P.direction x) x) x = 1 := by
  rw [P.direction_eq, P.direction_self]

/-- The fields do not change over the open set `O` from the index `N` on, where the paths are
solutions on longer and longer intervals. -/
structure IsSteadyOn [MeasurableSpace M] [BorelSpace M] (P : PathSequence o) (D : ℝ) (N : ℕ)
    (O : Set M) : Prop where
  isOpen : IsOpen O
  frame_eq (n : ℕ) (hn : N ≤ n) (y : M) (hy : y ∈ O) (k : Fin 3) :
    (P.field n).frame k y = (P.field N).frame k y
  field_eq (n : ℕ) (hn : N ≤ n) (y : M) (hy : y ∈ O) : (P.field n).field y = (P.field N).field y
  dotProduct_self (y : M) (hy : y ∈ O) : (P.field N).field y ⬝ᵥ (P.field N).field y = 1
  isPathOn (S : ℝ) : ∀ᶠ n in atTop, IsPathOn (P.field n).isFrame
    (fun x => (P.field n).vector (P.direction x) x) (P.field n).field 0 (P.strength n) D S O
    (P.path n)

variable [MeasurableSpace M] [BorelSpace M] {N N' : ℕ} {O O' : Set M} {v : M → Fin 3 → ℝ}

namespace IsSteadyOn

/-- The structure of a late path is a fixed one over the open set. -/
theorem isSameOn (h : P.IsSteadyOn D N O) (hv : ∀ y ∈ O, v y = (P.field N).field y) {n : ℕ}
    (hn : N ≤ n) : IsSameOn (P.field n).isFrame (P.field N).isFrame
      (fun x => (P.field n).vector (P.direction x) x)
      (fun x => (P.field N).vector (P.direction x) x) (P.field n).field v O where
  isOpen := h.isOpen
  frame_eq := h.frame_eq n hn
  direction_eq y _ := by rw [P.direction_eq, P.direction_eq]
  field_eq y hy := (h.field_eq n hn y hy).trans (hv y hy).symm

variable [CompactSpace M]

theorem codifferential_eq_zero [T2Space M] (h : P.IsSteadyOn D N O)
    (hv : ∀ y ∈ O, v y = (P.field N).field y) (y : M) (hy : y ∈ O) :
    FrameHodge.codifferential (P.field N).isFrame (fun k x => v x k) y = 0 :=
  ((h.isSameOn hv le_rfl).codifferential_eq hy).symm.trans ((P.field N).codifferential_eq_zero y)

theorem mono (h : P.IsSteadyOn D N O) (hO : IsOpen O') (hOO : O' ⊆ O) : P.IsSteadyOn D N O' where
  isOpen := hO
  frame_eq n hn y hy := h.frame_eq n hn y (hOO hy)
  field_eq n hn y hy := h.field_eq n hn y (hOO hy)
  dotProduct_self y hy := h.dotProduct_self y (hOO hy)
  isPathOn S := by
    filter_upwards [h.isPathOn (max S 1), P.tendsto_strength.eventually_ge_atTop 0] with n h1 h2
    exact h1.mono h2 le_rfl hOO (le_max_left _ _) (by simp)

theorem union (h : P.IsSteadyOn D N O) (h' : P.IsSteadyOn D' N' O') :
    P.IsSteadyOn (D + D') (max N N') (O ∪ O') where
  isOpen := h.isOpen.union h'.isOpen
  frame_eq n hn y hy k := by
    obtain ⟨h1, h2⟩ := max_le_iff.1 hn
    obtain hy | hy := hy
    · rw [h.frame_eq n h1 y hy, h.frame_eq _ (le_max_left N N') y hy]
    · rw [h'.frame_eq n h2 y hy, h'.frame_eq _ (le_max_right N N') y hy]
  field_eq n hn y hy := by
    obtain ⟨h1, h2⟩ := max_le_iff.1 hn
    obtain hy | hy := hy
    · rw [h.field_eq n h1 y hy, h.field_eq _ (le_max_left N N') y hy]
    · rw [h'.field_eq n h2 y hy, h'.field_eq _ (le_max_right N N') y hy]
  dotProduct_self y hy := by
    obtain hy | hy := hy
    · rw [h.field_eq _ (le_max_left N N') y hy, h.dotProduct_self y hy]
    · rw [h'.field_eq _ (le_max_right N N') y hy, h'.dotProduct_self y hy]
  isPathOn S := by
    filter_upwards [h.isPathOn (max S 1), h'.isPathOn (max S 1),
      P.tendsto_strength.eventually_ge_atTop 0] with n h1 h2 h3
    exact (h1.union h2 h3 (by simp)).mono h3 le_rfl subset_rfl (le_max_left _ _) (by simp)

end IsSteadyOn

variable [CompactSpace M]

/-- The fields do not change near a steady point. -/
theorem IsSteadyAt.exists_isSteadyOn (h : P.IsSteadyAt D x) :
    ∃ N O, P.IsSteadyOn D N O ∧ x ∈ O := by
  obtain ⟨N, h1⟩ := h.exists_eq
  obtain ⟨U, hU, h2⟩ := h.exists_isPathOn
  obtain ⟨O, hO, hOo, hx⟩ := mem_nhds_iff.1 (h1.and hU)
  refine ⟨N, O, ⟨hOo, fun n hn y hy => ((hO hy).1 n hn).1, fun n hn y hy => ((hO hy).1 n hn).2.1,
    fun y hy => ((hO hy).1 N le_rfl).2.2, fun S => ?_⟩, hx⟩
  filter_upwards [h2 (max S 1), P.tendsto_strength.eventually_ge_atTop 0] with n h1 h3
  exact h1.mono h3 le_rfl (fun y hy => (hO hy).2) (le_max_left _ _) (by simp)

/-- The fields do not change near a compact set of steady points. -/
theorem exists_isSteadyOn {A : Set M} (hA : IsCompact A) (h : ∀ x ∈ A, P.IsSteadyAt D x) :
    ∃ D' N O, P.IsSteadyOn D' N O ∧ A ⊆ O := by
  refine hA.induction_on (p := fun A => ∃ D' N O, P.IsSteadyOn D' N O ∧ A ⊆ O) ?_
    (fun s t hst ⟨D', N, O, h1, h2⟩ => ⟨D', N, O, h1, hst.trans h2⟩)
    (fun s t ⟨D₁, N₁, O₁, h1, h2⟩ ⟨D₂, N₂, O₂, h3, h4⟩ =>
      ⟨D₁ + D₂, max N₁ N₂, O₁ ∪ O₂, h1.union h3, union_subset_union h2 h4⟩) fun x hx => ?_
  · exact ⟨0, 0, ∅, ⟨isOpen_empty, by simp, by simp, by simp,
      fun S => .of_forall fun n => ⟨by simp, by simp, by simp⟩⟩, subset_rfl⟩
  · obtain ⟨N, O, h1, h2⟩ := (h x hx).exists_isSteadyOn
    exact ⟨O, mem_nhdsWithin_of_mem_nhds (h1.isOpen.mem_nhds h2), D, N, O, h1, subset_rfl⟩

/-- The mass of the late paths grows with the set and the time. -/
theorem IsSteadyOn.eventually_mass_le (h : P.IsSteadyOn D N O) (hx : x ∈ O) : ∀ᶠ n in atTop,
    ∀ (S S' : ℝ) (K U : Set M), K ⊆ U → S ≤ S' → 0 ≤ S' → P.mass n S K ≤ P.mass n S' U := by
  filter_upwards [h.isPathOn 1, P.tendsto_strength.eventually_ge_atTop 0] with n h1 hr S S' K U hK
    hS hS'
  exact mass_mono (P.contMDiff_direction_field n) (P.field n).contMDiff
    (h1.isPathAt 0 (by simp) x hx).smooth hr hK hS hS'

variable [T2Space M]

/-- Near a steady point the fields are a part of a global unit field. -/
theorem IsSteadyAt.exists_unit_field (h : P.IsSteadyAt D x) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ N O v, P.IsSteadyOn D N O ∧ x ∈ O ∧ O ⊆ U ∧ ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v ∧
      (∀ y, v y ⬝ᵥ v y = 1) ∧ ∀ y ∈ O, v y = (P.field N).field y := by
  obtain ⟨N, O, hO, hx⟩ := h.exists_isSteadyOn
  obtain ⟨v, hv, hv1, hvN⟩ := exists_unit_field_eventuallyEq (P.field N).contMDiff
    (eventually_of_mem (hO.isOpen.mem_nhds hx) hO.dotProduct_self)
  obtain ⟨O', hO', hOo, hx'⟩ := mem_nhds_iff.1 ((eventually_mem_set.2 (hO.isOpen.mem_nhds hx)).and
    ((eventually_mem_set.2 hU).and hvN))
  exact ⟨N, O', v, hO.mono hOo fun y hy => (hO' hy).1, hx', fun y hy => (hO' hy).2.1, hv, hv1,
    fun y hy => (hO' hy).2.2⟩

end PathSequence

end SeibergWitten.HeegaardPlug
