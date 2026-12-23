/-
Properties of a fine field with its still fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineScale

/-!
# Stars of fine fields

Around the field of the plug stand the still fields which lead the lines of the generators to the
handles, and further ones for other lifts of the generators. A property of the monopoles near these
fields may speak of all of them.

## Main definition

* `SeibergWitten.HeegaardPlug.HoldsForStars F w A P ν ε δ a x' m b Φ`: the property `Φ` holds for
  fine fields with still fields for the lifts `b`.

## Main results

* `SeibergWitten.HeegaardPlug.HoldsForStars.finite_forall`: finitely many properties.
* `SeibergWitten.HeegaardPlug.HoldsForStars.and`: two properties.
* `SeibergWitten.HeegaardPlug.HoldsForStars.comp`: more still fields.
* `SeibergWitten.HeegaardPlug.HoldsForStars.exists_still`: further still fields for the proof.
* `SeibergWitten.HeegaardPlug.HoldsWithScale.holdsForStars`: properties of the fine fields.
* `SeibergWitten.HeegaardPlug.HoldsForStars.holdsForLabels`: properties of the labels.
-/

open ContinuousLog Filter HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot
open Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}

/-- The property `Φ` holds for the labels of the monopoles near the generators, for large multiples
`r` of fine fields, as in `HoldsForLabels`. It may speak of the aligned field with its scale, and of
still fields for further lifts `b`. -/
def HoldsForStars (F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L) (w : ℝ)
    (A : ℕ → Set Y) (P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface)
    (ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ) (ε δ : ℕ → ℝ) (a : ℝ)
    (x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
    (m : Y → Fin 3 → ℝ) {J : Type*} (b : J → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
    (Φ : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, FineScale w d → ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → DataPath Y → ℝ → ExactField (-o) →
      (E.spinGenerators s → ExactField (-o)) → (J → ExactField (-o)) →
      ((GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
        Set (MonopoleFloer.Field Y)) → Prop) : Prop :=
  ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ → ∀ K : Set E.Surface, IsClosed K →
    Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} σ η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
      Q.direction = m → G₀.HasMildZeros → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ G', (∀ j, N.IsStill η (b j) (G' j)) → ∀ᶠ r in atTop, ∀ D,
          (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁ r
            K D → Φ σ η N Q r G₀ G G'
              ((F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1)

namespace HoldsForStars

variable {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ}
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {a : ℝ}
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  {m : Y → Fin 3 → ℝ} {J : Type*} {b : J → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  {Φ Φ' : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, FineScale w d → ℝ →
    AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → DataPath Y → ℝ → ExactField (-o) →
    (E.spinGenerators s → ExactField (-o)) → (J → ExactField (-o)) →
    ((GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
      Set (MonopoleFloer.Field Y)) → Prop}

/-- Weaker properties. -/
theorem mono (h : HoldsForStars F w A P ν ε δ a x' m b Φ)
    (hΦ : ∀ {n d} {H : Handle w d} {μ B : ℝ} {σ : FineScale w d} {η}
      {N : AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B} {Q r G₀ G G' lab},
        Φ σ η N Q r G₀ G G' lab → Φ' σ η N Q r G₀ G G' lab) :
    HoldsForStars F w A P ν ε δ a x' m b Φ' := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  exact ⟨ε₀, hε₀, fun ε₁ hε₁ hf K hK hK1 hK2 hK3 => (h ε₁ hε₁ hf K hK hK1 hK2 hK3).mono
    fun σ η N h G G₀ Q hG hm hG₀ hs G' hG' => (h G G₀ Q hG hm hG₀ hs G' hG').mono
      fun r h D hD => hΦ (h D hD)⟩

/-- **Properties of fine fields** hold for their stars. -/
theorem _root_.SeibergWitten.HeegaardPlug.HoldsWithScale.holdsForStars
    {Φ : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, FineScale w d → ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop}
    (h : HoldsWithScale F w A P ν ε δ Φ) :
    HoldsForStars F w A P ν ε δ a x' m b fun σ η N _ _ _ _ _ _ => Φ σ η N :=
  ⟨1, one_pos, fun _ _ _ _ _ _ _ _ => h.mono fun _ _ _ h _ _ _ _ _ _ _ _ _ =>
    .of_forall fun _ _ _ => h⟩

/-- **More still fields** than the property speaks of. -/
theorem comp {J' : Type*} {b' : J' → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (h : HoldsForStars F w A P ν ε δ a x' m b Φ) (f : J → J') (hf : ∀ j, b' (f j) = b j) :
    HoldsForStars F w A P ν ε δ a x' m b' fun σ η N Q r G₀ G G' lab =>
      Φ σ η N Q r G₀ G (fun j => G' (f j)) lab := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  exact ⟨ε₀, hε₀, fun ε₁ hε₁ hF K hK hK1 hK2 hK3 => (h ε₁ hε₁ hF K hK hK1 hK2 hK3).mono
    fun σ η N h G G₀ Q hG hm hG₀ hs G' hG' => h G G₀ Q hG hm hG₀ hs _ fun j => hf j ▸ hG' (f j)⟩

/-- **Further still fields** for the proof of a property. -/
theorem exists_still {J' : Type*} {b' : J' → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    {Φ : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, FineScale w d → ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → DataPath Y → ℝ → ExactField (-o) →
      (E.spinGenerators s → ExactField (-o)) → (J' → ExactField (-o)) →
      ((GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
        Set (MonopoleFloer.Field Y)) → Prop}
    (h : HoldsForStars F w A P ν ε δ a x' m b' Φ)
    (hb : HoldsForFineFields F w A P ν ε δ fun η N =>
      ∃ G : J' → ExactField (-o), ∀ j, N.IsStill η (b' j) (G j))
    (hu : HoldsForFineFields F w A P ν ε δ fun η N =>
      ∀ y G G', N.IsStill η y G → N.IsStill η y G' → G.field = G'.field) :
    HoldsForStars F w A P ν ε δ a x' m b fun σ η N Q r G₀ G G₁ lab => ∃ G' : J' → ExactField (-o),
      (∀ x j, b' j = x' x → (G' j).field = (G x).field) ∧
        (∀ i j, b' j = b i → (G' j).field = (G₁ i).field) ∧ Φ σ η N Q r G₀ G G' lab := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hf K hK hK1 hK2 hK3 =>
    ((h ε₁ hε₁ hf K hK hK1 hK2 hK3).and (hb.and hu).holdsWithScale).mono ?_⟩
  rintro n _ _ _ _ σ η N ⟨h, ⟨G', hG'⟩, hu⟩ G G₀ Q hG hm hG₀ hs G₁ hG₁
  exact (h G G₀ Q hG hm hG₀ hs G' hG').mono fun r h D hD =>
    ⟨G', fun x j hj => hu _ _ _ (hj ▸ hG' j) (hG.isStill x), fun i j hj =>
      hu _ _ _ (hj ▸ hG' j) (hG₁ i), h D hD⟩

/-- **Finitely many properties** hold at once. -/
theorem finite_forall {I : Type*} [Finite I]
    {Φ : I → ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, FineScale w d → ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → DataPath Y → ℝ → ExactField (-o) →
      (E.spinGenerators s → ExactField (-o)) → (J → ExactField (-o)) →
      ((GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
        Set (MonopoleFloer.Field Y)) → Prop}
    (h : ∀ i, HoldsForStars F w A P ν ε δ a x' m b (Φ i)) :
    HoldsForStars F w A P ν ε δ a x' m b fun σ η N Q r G₀ G G' lab =>
      ∀ i, Φ i σ η N Q r G₀ G G' lab := by
  choose ε₀ hε₀ h using h
  obtain ⟨e, he, he0⟩ := ((eventually_all.2 fun i => (eventually_le_nhds (hε₀ i)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨e, he0, fun ε₁ hε₁ hf K hK hK1 hK2 hK3 => (HoldsWithScale.finite_forall fun i =>
    h i ε₁ (hε₁.trans_le (he i)) hf K hK hK1 hK2 hK3).mono ?_⟩
  exact fun σ η N h G G₀ Q hG hm hG₀ hs G' hG' => (eventually_all.2 fun i =>
    h i G G₀ Q hG hm hG₀ hs G' hG').mono fun r h D hD i => h i D hD

/-- **Two properties** hold at once. -/
theorem and (h : HoldsForStars F w A P ν ε δ a x' m b Φ)
    (h' : HoldsForStars F w A P ν ε δ a x' m b Φ') :
    HoldsForStars F w A P ν ε δ a x' m b fun σ η N Q r G₀ G G' lab =>
      Φ σ η N Q r G₀ G G' lab ∧ Φ' σ η N Q r G₀ G G' lab :=
  (finite_forall (I := Bool) (Φ := fun i => Bool.rec Φ' Φ i) (Bool.rec h' h)).mono
    fun h => ⟨h true, h false⟩

/-- **Properties of the labels** follow from those of stars with still fields for all lifts. -/
theorem holdsForLabels {Φ : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, FineScale w d → ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → DataPath Y → ℝ → ExactField (-o) →
      (E.spinGenerators s → ExactField (-o)) → (E.spinGenerators s ⊕ J → ExactField (-o)) →
      ((GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
        Set (MonopoleFloer.Field Y)) → Prop}
    {Φ' Ψ : (n : ℕ) → DataPath Y → ℝ → ExactField (-o) → (E.spinGenerators s → ExactField (-o)) →
      {N : ℕ} → (E.spinGenerators s × ℕ → ZMod N) →
      ((GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
        Set (MonopoleFloer.Field Y)) → Prop}
    (h : HoldsForStars F w A P ν ε δ a x' m (Sum.elim x' b) Φ)
    (hb : HoldsForFineFields F w A P ν ε δ fun η N =>
      ∃ G : J → ExactField (-o), ∀ j, N.IsStill η (b j) (G j))
    (h' : HoldsForLabels F w A P ν ε δ a x' m Φ')
    (hΨ : ∀ {n d} {H : Handle w d} {μ B : ℝ} {σ : FineScale w d} {η}
      {N : AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B} {Q r G₀ G G' N₀}
      {d : E.spinGenerators s × ℕ → ZMod N₀} {lab},
        (∀ l, ∀ z ∈ lab l, IsSmoothField z → (l.degree : ZMod N₀) = d l.label) →
        (∀ x, ∃ b, (Q.opposite.datum r).IsClusterLabelling lab
          (fun t => r • (G₀.field + t • ((G x).field - G₀.field))) (Real.pi * r)⁻¹ b a 1 0) →
        Φ σ η N Q r G₀ G (Sum.elim G G') lab → Φ' n Q r G₀ G d lab → Ψ n Q r G₀ G d lab) :
    HoldsForLabels F w A P ν ε δ a x' m Ψ := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  obtain ⟨ε₀', hε₀', h'⟩ := h'
  refine ⟨min ε₀ ε₀', lt_min hε₀ hε₀', fun ε₁ hε₁ hf K hK hK1 hK2 hK3 => ?_⟩
  obtain ⟨η₀, hη₀, C, h'⟩ := h' ε₁ (hε₁.trans_le (min_le_right _ _)) hf K hK hK1 hK2 hK3
  refine ⟨min η₀ 1, lt_min hη₀ one_pos, max C 0, ((h ε₁ (hε₁.trans_le (min_le_left _ _)) hf K hK hK1
    hK2 hK3).exists_scale.and (h'.and hb)).mono ?_⟩
  rintro n _ _ _ _ η N - ⟨⟨σ, h⟩, h', G', hG'⟩ G G₀ Q hG hm hG₀ hs b hb N₀ hN₀ d b' hd hb'
  filter_upwards [h G G₀ Q hG hm hG₀ hs (Sum.elim G G') (Sum.rec hG.isStill hG'),
    h' G G₀ Q hG hm hG₀ hs b hb N₀ hN₀ d b' hd hb', eventually_ge_atTop 0]
    with r h h' hr D hD _ hdeg hlab
  exact hΨ hdeg (fun x => ⟨b' x, (hlab x).mono le_rfl (min_le_right _ _)
    (mul_nonneg (le_max_right _ _) hr)⟩) (h D hD) (h' D hD hdeg fun x => (hlab x).mono le_rfl
      (min_le_left _ _) (mul_le_mul_of_nonneg_right (le_max_left _ _) hr))

end HoldsForStars

end SeibergWitten.HeegaardPlug
