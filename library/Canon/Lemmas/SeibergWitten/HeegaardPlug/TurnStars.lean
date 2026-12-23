/-
Properties of the turns of fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineStars
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnWay

/-!
# Turns of fine fields

Still fields of a fine field, whose lifts differ by one turn about a handle, are joined by a closed
way of fields and by a way through the field of the plug. These ways are chosen before the strength
of the fields. Then a property of the monopoles may speak of the data of both ways, and of several
turns at once.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsFieldFamily`: the data for multiples of fields.
* `SeibergWitten.HeegaardPlug.HoldsForTurns F w A P ν ε δ a x' m y x k Φ`: the property `Φ` holds
  for turns about the handles `k i`.

## Main results

* `SeibergWitten.HeegaardPlug.HoldsForTurns.and`: two properties.
* `SeibergWitten.HeegaardPlug.HoldsForTurns.of_forall`: properties of one turn at a time.
* `SeibergWitten.HeegaardPlug.HoldsForTurns.mono_of_isTurnWay`: consequences of a property.
* `SeibergWitten.HeegaardPlug.HoldsForStars.holdsForTurns`: properties of the still fields.
-/

open ContinuousLog Filter HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot
open Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}

/-- The data `X` are those of the fields `r • K p`, in the opposite frames. -/
structure IsFieldFamily (m : Y → Fin 3 → ℝ) (r : ℝ) (K : ℝ × ℝ → ExactField o)
    (X : DataPath Y (ℝ × ℝ)) : Prop where
  direction_eq : X.direction = m
  eq (p : ℝ × ℝ) : X.frame p = (fun k y => -(K p).frame k y) ∧ X.form p = r • (K p).field

/-- The property `Φ` holds for turns of fine fields. The turn `i` leads from one turn about the
handle `k i` more than the lift `x i` to this lift, and `Z₁ i` and `Z₀ i` are the still fields. The
ways `K i` and `K' i` between them are chosen before the strength `r`, and `X i` and `X' i` are
their data. -/
def HoldsForTurns (F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L) (w : ℝ)
    (A : ℕ → Set Y) (P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface)
    (ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ) (ε δ : ℕ → ℝ) (a : ℝ)
    (x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
    (m : Y → Fin 3 → ℝ) {I : Type*} (y : I → E.spinGenerators s)
    (x : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
    (k : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
    (Φ : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, FineScale w d → ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → DataPath Y → ℝ → ExactField (-o) →
      (I → ExactField (-o)) → (I → ExactField (-o)) → (I → ℝ × ℝ → ExactField (-o)) →
      (I → ℝ × ℝ → ExactField (-o)) → (I → DataPath Y (ℝ × ℝ)) → (I → DataPath Y (ℝ × ℝ)) →
      ((GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
        Set (MonopoleFloer.Field Y)) → Prop) : Prop :=
  ∃ ζ₀ > 0, ∃ ε₀ > 0, ∀ ζ ∈ Ioc 0 ζ₀, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ → ∀ C : Set E.Surface,
    IsClosed C → Disjoint C (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint C (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f C → HasLogOn f univ) →
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} σ η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
      Q.direction = m → G₀.HasMildZeros → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ Z₀ Z₁ K K', (∀ i, N.IsStill η (x i) (Z₀ i) ∧
          N.IsStill η (Function.update (x i) (k i) (x i (k i) + w)) (Z₁ i) ∧
          ∃ Θ, N.IsTurnWay (y i).1.1 (x i) (k i) ζ G₀ (Z₀ i) (Z₁ i) Θ (K i) (K' i)) →
        ∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
          (fun x => (G x).field) ε₁ r C D → ∀ X X', (∀ i, IsFieldFamily m r (K i) (X i) ∧
            IsFieldFamily m r (K' i) (X' i)) → Φ σ η N Q r G₀ Z₀ Z₁ K K' X X'
              ((F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1)

namespace HoldsForTurns

variable {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ}
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {a : ℝ}
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  {m : Y → Fin 3 → ℝ} {I : Type*} {y : I → E.spinGenerators s}
  {x : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  {k : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)}
  {Φ Φ' : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, FineScale w d → ℝ →
    AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → DataPath Y → ℝ → ExactField (-o) →
    (I → ExactField (-o)) → (I → ExactField (-o)) → (I → ℝ × ℝ → ExactField (-o)) →
    (I → ℝ × ℝ → ExactField (-o)) → (I → DataPath Y (ℝ × ℝ)) → (I → DataPath Y (ℝ × ℝ)) →
    ((GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
      Set (MonopoleFloer.Field Y)) → Prop}

/-- Weaker properties. -/
theorem mono (h : HoldsForTurns F w A P ν ε δ a x' m y x k Φ)
    (hΦ : ∀ {n d} {H : Handle w d} {μ B : ℝ} {σ : FineScale w d} {η}
      {N : AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B} {Q r G₀ Z₀ Z₁ K K' X X' lab},
        Φ σ η N Q r G₀ Z₀ Z₁ K K' X X' lab → Φ' σ η N Q r G₀ Z₀ Z₁ K K' X X' lab) :
    HoldsForTurns F w A P ν ε δ a x' m y x k Φ' := by
  obtain ⟨ζ₀, hζ₀, ε₀, hε₀, h⟩ := h
  exact ⟨ζ₀, hζ₀, ε₀, hε₀, fun ζ hζ ε₁ hε₁ hf C hC hC1 hC2 hC3 =>
    (h ζ hζ ε₁ hε₁ hf C hC hC1 hC2 hC3).mono fun σ η N h G G₀ Q hG hm hG₀ hs Z₀ Z₁ K K' hK =>
      (h G G₀ Q hG hm hG₀ hs Z₀ Z₁ K K' hK).mono fun r h D hD X X' hX => hΦ (h D hD X X' hX)⟩

/-- **Consequences** of a property for the fields and ways of turns. -/
theorem mono_of_isTurnWay (h : HoldsForTurns F w A P ν ε δ a x' m y x k Φ)
    (hΦ : ∀ {n d} {H : Handle w d} {μ B : ℝ} {σ : FineScale w d} {η}
      {N : AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B} {G Q r G₀ Z₀ Z₁ K K' X X' lab ζ},
        N.IsStar η x' G G₀ Q → Q.direction = m → (∀ i, N.IsStill η (x i) (Z₀ i) ∧
          N.IsStill η (Function.update (x i) (k i) (x i (k i) + w)) (Z₁ i) ∧
          ∃ Θ, N.IsTurnWay (y i).1.1 (x i) (k i) ζ G₀ (Z₀ i) (Z₁ i) Θ (K i) (K' i)) →
        (∀ i, IsFieldFamily m r (K i) (X i) ∧ IsFieldFamily m r (K' i) (X' i)) →
          Φ σ η N Q r G₀ Z₀ Z₁ K K' X X' lab → Φ' σ η N Q r G₀ Z₀ Z₁ K K' X X' lab) :
    HoldsForTurns F w A P ν ε δ a x' m y x k Φ' := by
  obtain ⟨ζ₀, hζ₀, ε₀, hε₀, h⟩ := h
  exact ⟨ζ₀, hζ₀, ε₀, hε₀, fun ζ hζ ε₁ hε₁ hf C hC hC1 hC2 hC3 =>
    (h ζ hζ ε₁ hε₁ hf C hC hC1 hC2 hC3).mono fun σ η N h G G₀ Q hG hm hG₀ hs Z₀ Z₁ K K' hK =>
      (h G G₀ Q hG hm hG₀ hs Z₀ Z₁ K K' hK).mono fun r h D hD X X' hX =>
        hΦ hG hm hK hX (h D hD X X' hX)⟩

/-- **Two properties** hold at once. -/
theorem and (h : HoldsForTurns F w A P ν ε δ a x' m y x k Φ)
    (h' : HoldsForTurns F w A P ν ε δ a x' m y x k Φ') :
    HoldsForTurns F w A P ν ε δ a x' m y x k fun σ η N Q r G₀ Z₀ Z₁ K K' X X' lab =>
      Φ σ η N Q r G₀ Z₀ Z₁ K K' X X' lab ∧ Φ' σ η N Q r G₀ Z₀ Z₁ K K' X X' lab := by
  obtain ⟨ζ₀, hζ₀, ε₀, hε₀, h⟩ := h
  obtain ⟨ζ₁, hζ₁, ε₁, hε₁, h'⟩ := h'
  refine ⟨min ζ₀ ζ₁, lt_min hζ₀ hζ₁, min ε₀ ε₁, lt_min hε₀ hε₁,
    fun ζ hζ ε₂ hε₂ hf C hC hC1 hC2 hC3 => ?_⟩
  have h1 := h ζ ⟨hζ.1, hζ.2.trans (min_le_left ..)⟩ ε₂ (hε₂.trans_le (min_le_left ..)) hf C hC hC1
    hC2 hC3
  have h2 := h' ζ ⟨hζ.1, hζ.2.trans (min_le_right ..)⟩ ε₂ (hε₂.trans_le (min_le_right ..)) hf C hC
    hC1 hC2 hC3
  exact (h1.and h2).mono fun σ η N h G G₀ Q hG hm hG₀ hs Z₀ Z₁ K K' hK =>
    ((h.1 G G₀ Q hG hm hG₀ hs Z₀ Z₁ K K' hK).and (h.2 G G₀ Q hG hm hG₀ hs Z₀ Z₁ K K' hK)).mono
      fun r h D hD X X' hX => ⟨h.1 D hD X X' hX, h.2 D hD X X' hX⟩

/-- **Finitely many turns**: properties of one turn at a time. -/
theorem of_forall [Finite I]
    {Ψ : I → ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, FineScale w d → ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → DataPath Y → ℝ → ExactField (-o) →
      ExactField (-o) → ExactField (-o) → (ℝ × ℝ → ExactField (-o)) →
      (ℝ × ℝ → ExactField (-o)) → DataPath Y (ℝ × ℝ) → DataPath Y (ℝ × ℝ) →
      ((GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
        Set (MonopoleFloer.Field Y)) → Prop}
    (h : ∀ i, HoldsForTurns F w A P ν ε δ a x' m (fun _ : Unit => y i) (fun _ => x i) (fun _ => k i)
      fun σ η N Q r G₀ Z₀ Z₁ K K' X X' lab =>
        Ψ i σ η N Q r G₀ (Z₀ ()) (Z₁ ()) (K ()) (K' ()) (X ()) (X' ()) lab) :
    HoldsForTurns F w A P ν ε δ a x' m y x k fun σ η N Q r G₀ Z₀ Z₁ K K' X X' lab =>
      ∀ i, Ψ i σ η N Q r G₀ (Z₀ i) (Z₁ i) (K i) (K' i) (X i) (X' i) lab := by
  choose ζ₀ hζ₀ ε₀ hε₀ h using h
  obtain ⟨z, hz, hz0⟩ := ((eventually_all.2 fun i => (eventually_le_nhds (hζ₀ i)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨e, he, he0⟩ := ((eventually_all.2 fun i => (eventually_le_nhds (hε₀ i)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨z, hz0, e, he0, fun ζ hζ ε₁ hε₁ hf C hC hC1 hC2 hC3 => (HoldsWithScale.finite_forall
    fun i => h i ζ ⟨hζ.1, hζ.2.trans (hz i)⟩ ε₁ (hε₁.trans_le (he i)) hf C hC hC1 hC2 hC3).mono ?_⟩
  exact fun σ η N h G G₀ Q hG hm hG₀ hs Z₀ Z₁ K K' hK => (eventually_all.2 fun i =>
    h i G G₀ Q hG hm hG₀ hs (fun _ => Z₀ i) (fun _ => Z₁ i) (fun _ => K i) (fun _ => K' i)
      fun _ => hK i).mono fun r h D hD X X' hX i =>
        h i D hD (fun _ => X i) (fun _ => X' i) fun _ => hX i

end HoldsForTurns

/-- **Properties of the still fields** are properties of turns. -/
theorem HoldsForStars.holdsForTurns
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ} {A : ℕ → Set Y}
    {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {a : ℝ}
    {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    {m : Y → Fin 3 → ℝ} {I : Type*} {x : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    {k : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)}
    {Φ : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, FineScale w d → ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → DataPath Y → ℝ → ExactField (-o) →
      (I ⊕ I → ExactField (-o)) →
      ((GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
        Set (MonopoleFloer.Field Y)) → Prop}
    (h : HoldsForStars F w A P ν ε δ a x' m
      (Sum.elim x fun i => Function.update (x i) (k i) (x i (k i) + w))
      fun σ η N Q r G₀ _ Z lab => Φ σ η N Q r G₀ Z lab) (y : I → E.spinGenerators s) :
    HoldsForTurns F w A P ν ε δ a x' m y x k fun σ η N Q r G₀ Z₀ Z₁ _ _ _ _ lab =>
      Φ σ η N Q r G₀ (Sum.elim Z₀ Z₁) lab := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  exact ⟨1, one_pos, ε₀, hε₀, fun _ _ ε₁ hε₁ hf C hC hC1 hC2 hC3 =>
    (h ε₁ hε₁ hf C hC hC1 hC2 hC3).mono fun σ η N h G G₀ Q hG hm hG₀ hs Z₀ Z₁ K K' hK =>
      (h G G₀ Q hG hm hG₀ hs (Sum.elim Z₀ Z₁) (Sum.rec (fun i => (hK i).1)
        fun i => (hK i).2.1)).mono fun r h D hD _ _ _ => h D hD⟩

end SeibergWitten.HeegaardPlug
