/-
The cores of the handles of aligned fields.
-/
import Canon.Lemmas.MonopoleFloer.Signs.ExchangedCores
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleExchange

/-!
# The cores of the handles

Balls about the zeros of an aligned field have the same coordinates in all handles. So two slices
can exchange the fields in these balls, as soon as their frames agree there. Functions of the
coordinates say how far the fields are exchanged.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.core`: the balls.
* `SeibergWitten.HeegaardPlug.AlignedField.coreFunction`: functions of the coordinates.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.areCores`: **the balls are the cores of two slices.**
-/

open Manifold Metric FurtherProofs.MonopoleKnot Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B)

/-- **The core of a handle**: the ball of radius `r`. -/
def core (r : ℝ) (j : Fin g ⊕ Fin g) : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M :=
  (N.handle j).restrOpen (ball 0 r) isOpen_ball

theorem source_core {r : ℝ} (hr : r ≤ B) (j : Fin g ⊕ Fin g) : (N.core r j).source = ball 0 r := by
  rw [core, OpenPartialHomeomorph.restrOpen_source, (N.isScaled j).source_eq,
    inter_eq_right.2 (ball_subset_ball hr)]

/-- **A function in the handles**: it is `f j` in the coordinates of the handle `j`, and zero
elsewhere. -/
def coreFunction (f : Fin g ⊕ Fin g → EuclideanSpace ℝ (Fin 3) → ℝ) (x : M) : ℝ :=
  ∑ j, (N.handle j).target.indicator (f j ∘ (N.handle j).symm) x

variable {f : Fin g ⊕ Fin g → EuclideanSpace ℝ (Fin 3) → ℝ}

theorem coreFunction_handle {j : Fin g ⊕ Fin g} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) :
    N.coreFunction f (N.handle j p) = f j p := by
  have h1 : p ∈ (N.handle j).source := (N.isScaled j).source_eq ▸ hp
  have h2 := (N.handle j).map_source h1
  refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij =>
    indicator_of_notMem (fun h3 => ?_) _).trans ?_
  · exact disjoint_left.1 (N.disjoint hij) (.inl h3) (.inl h2)
  · rw [indicator_of_mem h2, Function.comp_apply, (N.handle j).left_inv h1]

theorem coreFunction_eq_zero {x : M} (hx : ∀ j, x ∉ (N.handle j).target) : N.coreFunction f x = 0 :=
  Finset.sum_eq_zero fun j _ => indicator_of_notMem (hx j) _

/-- Functions of functions in the handles. -/
theorem coreFunction_comp {φ : ℝ → ℝ} (h0 : φ 0 = 0) (x : M) :
    N.coreFunction (fun j p => φ (f j p)) x = φ (N.coreFunction f x) := by
  by_cases hx : ∃ j, x ∈ (N.handle j).target
  · obtain ⟨j, hx⟩ := hx
    have h1 : (N.handle j).symm x ∈ ball 0 B :=
      (N.isScaled j).source_eq ▸ (N.handle j).map_target hx
    rw [← (N.handle j).right_inv hx, N.coreFunction_handle h1, N.coreFunction_handle h1]
  · push Not at hx
    rw [N.coreFunction_eq_zero hx, N.coreFunction_eq_zero hx, h0]

variable {r : ℝ} (hr : r ≤ B) (hf : ∀ j, tsupport (f j) ⊆ ball 0 r)
include hr hf

private theorem isCompact_tsupport (j : Fin g ⊕ Fin g) :
    IsCompact (tsupport (f j)) ∧ tsupport (f j) ⊆ (N.handle j).source := by
  refine ⟨isCompact_of_isClosed_isBounded (isClosed_tsupport _) (isBounded_ball.subset (hf j)), ?_⟩
  rw [(N.isScaled j).source_eq]
  exact (hf j).trans (ball_subset_ball hr)

variable [T2Space M]

theorem contMDiff_coreFunction (hfs : ∀ j, ContDiff ℝ ∞ (f j)) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (N.coreFunction f) :=
  contMDiff_finsetSum fun j _ => (N.isScaled j).isSmoothChart.contMDiff_indicator (hfs j).contDiffOn
    (N.isCompact_tsupport hr hf j).1 (N.isCompact_tsupport hr hf j).2 fun _ _ hp =>
      image_eq_zero_of_notMem_tsupport hp

theorem tsupport_coreFunction_subset :
    tsupport (N.coreFunction f) ⊆ ⋃ j, (N.core r j).target := by
  have h1 (j) := N.isCompact_tsupport hr hf j
  have h2 : IsClosed (⋃ j, N.handle j '' tsupport (f j)) := isClosed_iUnion_of_finite fun j =>
    ((h1 j).1.image_of_continuousOn ((N.handle j).continuousOn.mono (h1 j).2)).isClosed
  refine (closure_minimal (fun x hx => ?_) h2).trans (iUnion_mono fun j => ?_)
  · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.1 hx)
    have h3 := mem_of_indicator_ne_zero hj
    rw [indicator_of_mem h3] at hj
    exact mem_iUnion.2 ⟨j, _, subset_tsupport _ hj, (N.handle j).right_inv h3⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (N.core r j).map_source (N.source_core hr j ▸ hf j hp)

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S : Type*}
  {o : Manifold.Orientation (𝓡 3) M} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **Two slices exchange the cores of the handles** of `N`, if the coordinates carry their frames
to each other where the matrix `C` is not zero. -/
theorem areCores (N : AlignedField F A H P ν ε δ μ B) {V V' : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {Q : DataPath M V}
    {Q' : DataPath M V'} {z : V} {z' : V'} {r : ℝ} (hr : r ≤ B)
    {C : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    (hC : ∀ i j, C i j ≠ 0 → IsFrameIdentification (Q'.frame z') (Q.frame z) (N.exchange i j r))
    {f : Fin g ⊕ Fin g → EuclideanSpace ℝ (Fin 3) → ℝ} (hfs : ∀ j, ContDiff ℝ ∞ (f j))
    (hf : ∀ j, tsupport (f j) ⊆ ball 0 r) (hfC : ∀ i j, C i j ≠ 0 → f i = f j) :
    (Q.datum z).AreCores (Q'.datum z') (N.core r) (N.core r) C (N.coreFunction f)
      (N.coreFunction f) := by
  have h1 : Pairwise fun i j => Disjoint (N.core r i).target (N.core r j).target := fun i j hij =>
    (N.disjoint hij).mono (inter_subset_left.trans subset_union_left)
      (inter_subset_left.trans subset_union_left)
  have h2 := N.contMDiff_coreFunction hr hf hfs
  have h3 := N.tsupport_coreFunction_subset hr hf
  refine ⟨fun h i => ?_, h1, h1, fun {h i} hB => ?_, h2, h2, h3, h3, fun {h i} hB p hp => ?_⟩
  · rw [N.source_core hr, N.source_core hr]
  · have h4 : (N.core r h).symm.trans (N.core r i) = N.exchange h i r := by
      refine OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) (ext fun x => ?_)
      refine and_congr_right fun hx => ?_
      have h5 := (N.core r h).map_target hx
      rw [N.source_core hr] at h5
      exact iff_of_true ((N.source_core hr i).ge h5)
        ((N.isScaled i).source_eq.ge (ball_subset_ball hr h5))
    exact h4 ▸ hC h i hB
  · rw [N.source_core hr] at hp
    exact (N.coreFunction_handle (ball_subset_ball hr hp)).trans <|
      (congrFun (hfC h i hB) p).trans (N.coreFunction_handle (ball_subset_ball hr hp)).symm

end SeibergWitten.HeegaardPlug.AlignedField
