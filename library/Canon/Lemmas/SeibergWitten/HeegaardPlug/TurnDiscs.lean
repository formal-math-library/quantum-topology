/-
Discs of frames for two turns of fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LegDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnStars

/-!
# Discs of frames for two turns

The frames of a turn move in three parts of its way, and between them they rest. For two turns about
handles of the same kind these parts run through a disc of data without one-forms, in which the
frames of both turns are exchanged near the handles.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.IsLegDisc`: the disc for two turns.

## Main results

* `SeibergWitten.HeegaardPlug.HoldsForTurns.finite_forall`: finitely many properties of turns.
* `SeibergWitten.HeegaardPlug.holdsForTurns_isLegDisc`: **there is such a disc.**
-/

open Filter HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Disc

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {ι : S → Y} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **A disc of data for two turns** about the handles `j 0` and `j 1`, without one-forms. The ways
`K` of both turns lead through it where their frames move, from one of the points `p` to the next
one. The frames of both data are exchanged near the handles. -/
structure AlignedField.IsLegDisc (N : AlignedField F A H P ν ε δ μ B) (m : Y → Fin 3 → ℝ)
    (j : Fin 2 → Fin g ⊕ Fin g) (K : Fin 2 → ℝ × ℝ → ExactField o) (Q : Fin 2 → DataPath Y ℂ)
    (p : Fin 3 → closedBall (0 : ℂ) 1) : Prop where
  direction_eq (i : Fin 2) : (Q i).direction = m
  form_eq (i : Fin 2) (z : ℂ) : (Q i).form z = 0
  frame_eq (i : Fin 2) (k : Fin 3) (x : Y) : (Q i).frame (p 0) k x = -N.frame k x
  isFrameIdentification (z : ℂ) (k : Fin g ⊕ Fin g) : IsFrameIdentification ((Q 0).frame z)
    ((Q 1).frame z) (N.exchange k (Equiv.swap (j 0) (j 1) k) (H.radius 0))
  exists_way (k : Fin 3) : ∃ (γ : ℝ → ℂ) (ψ : ℝ → ℝ), ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ ψ ∧
    (∀ t, ‖γ t‖ ≤ 1 ∧ ψ t ∈ Icc 0 1) ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧ γ 0 = p k ∧ γ 1 = p (k + 1) ∧
      ∀ t i, (Q i).frame (γ t) = fun l x => -(K i ((![0, 2, 3] k : ℝ) + ψ t, 0)).frame l x

end Disc

section Turns

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ}
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {a : ℝ}
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  {m : Y → Fin 3 → ℝ} {I : Type*} {y : I → E.spinGenerators s}
  {x : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  {k : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)}

/-- **Finitely many properties** of turns hold at once. -/
theorem HoldsForTurns.finite_forall {J : Type*} [Finite J]
    {Φ : J → ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, FineScale w d → ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → DataPath Y → ℝ → ExactField (-o) →
      (I → ExactField (-o)) → (I → ExactField (-o)) → (I → ℝ × ℝ → ExactField (-o)) →
      (I → ℝ × ℝ → ExactField (-o)) → (I → DataPath Y (ℝ × ℝ)) → (I → DataPath Y (ℝ × ℝ)) →
      ((GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
        Set (MonopoleFloer.Field Y)) → Prop}
    (h : ∀ j, HoldsForTurns F w A P ν ε δ a x' m y x k (Φ j)) :
    HoldsForTurns F w A P ν ε δ a x' m y x k fun σ η N Q r G₀ Z₀ Z₁ K K' X X' lab =>
      ∀ j, Φ j σ η N Q r G₀ Z₀ Z₁ K K' X X' lab := by
  choose ζ₀ hζ₀ ε₀ hε₀ h using h
  obtain ⟨z, hz, hz0⟩ := ((eventually_all.2 fun j => (eventually_le_nhds (hζ₀ j)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨e, he, he0⟩ := ((eventually_all.2 fun j => (eventually_le_nhds (hε₀ j)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨z, hz0, e, he0, fun ζ hζ ε₁ hε₁ hf C hC hC1 hC2 hC3 => (HoldsWithScale.finite_forall
    fun j => h j ζ ⟨hζ.1, hζ.2.trans (hz j)⟩ ε₁ (hε₁.trans_le (he j)) hf C hC hC1 hC2 hC3).mono ?_⟩
  exact fun σ η N h G G₀ Q hG hm hG₀ hs Z₀ Z₁ K K' hK => (eventually_all.2 fun j =>
    h j G G₀ Q hG hm hG₀ hs Z₀ Z₁ K K' hK).mono fun r h D hD X X' hX j => h j D hD X X' hX

/-- **A disc of frames for two turns.** -/
theorem holdsForTurns_isLegDisc (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm1 : ∀ y, m y ⬝ᵥ m y = 1) (y : Fin 2 → E.spinGenerators s)
    (x : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
    (j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) :
    HoldsForTurns F w A P ν ε δ a x' m y x j
      fun {_ _ _ _ _} _ _ N _ _ _ _ _ K _ _ _ _ => ∃ Q p, N.IsLegDisc m j K Q p := by
  have h1 : HoldsForFineFields F w A P ν ε δ fun {_ _ H μ B} _ _ => 0 < μ ∧ H.radius 0 < B :=
    .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => .of_forall fun _ =>
      .of_forall fun _ H' _ _ => (eventually_gt_atTop (H'.radius 0)).mono fun _ hB =>
        .of_forall fun _ => eventually_mem_nhdsWithin.mono fun _ hμ _ _ => ⟨hμ, hB⟩⟩
  refine ⟨1, one_pos, 1, one_pos, fun ζ _ ε₁ _ _ C _ _ _ _ => h1.holdsWithScale.mono ?_⟩
  rintro n d H μ B σ η N ⟨hμ, hB⟩ G G₀ Q hG hQ _ _ Z₀ Z₁ K K' hK
  refine .of_forall fun r D _ X X' _ => ?_
  choose hZ₀ hZ₁ Θ hK using hK
  have hs (k) : ball 0 (H.radius 0) ⊆ (N.handle k).source :=
    (ball_subset_ball hB.le).trans (N.isScaled k).source_eq.ge
  have hL (i k) : N.handle k '' ball 0 (H.radius 0) ⊆
      N.calm (y i).1.1 (Function.update (x i) (j i) (x i (j i) + w)) (j i) := by
    obtain rfl | h := eq_or_ne k (j i)
    · exact (image_mono ball_subset_closedBall).trans
        (subset_union_right.trans subset_union_left)
    · rintro _ ⟨q, hq, rfl⟩
      exact .inr fun h2 => disjoint_left.1 (N.disjoint h) (.inl ((N.handle k).map_source (hs k hq)))
        (.inl h2)
  obtain ⟨Q₀, Q₁, p, h2, h3, h4, h5, h6, h7⟩ := IsCopyWay.exists_dataPath_legs N hμ.ne' hB.le
    (hK 0).isCopyWay (hK 1).isCopyWay (hK 0).isVariantFamily (hK 1).isVariantFamily
    (hZ₁ 0).frame_eq (hZ₁ 1).frame_eq (fun k => subset_inter (hL 0 k) (hL 1 k)) (hK 0).isFullTurn
    (hK 1).isFullTurn hm fun y hy => by simpa [hy] using hm1 y
  choose γ ψ h8 h9 h10 h11 h12 h13 h14 h15 using h7
  have h16 (k) : p k ∈ closedBall (0 : ℂ) 1 := by
    rw [← h13 k, mem_closedBall_zero_iff]
    exact (h10 k 0).1
  refine ⟨![Q₀, Q₁], fun k => ⟨p k, h16 k⟩, ?_, ?_, ?_, h6, fun k => ?_⟩
  · exact Fin.forall_fin_two.2 ⟨h2, h3⟩
  · exact Fin.forall_fin_two.2 ⟨fun z => (h4 z).1, fun z => (h4 z).2⟩
  · exact Fin.forall_fin_two.2 ⟨fun k x => (h5 k x).1, fun k x => (h5 k x).2⟩
  · exact ⟨γ k, ψ k, h8 k, h9 k, h10 k, h11 k, h12 k, h13 k, h14 k, fun t =>
      Fin.forall_fin_two.2 ⟨funext₂ fun l x => (h15 k t l x).1, funext₂ fun l x => (h15 k t l x).2⟩⟩

end Turns

end SeibergWitten.HeegaardPlug
