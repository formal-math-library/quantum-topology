/-
Whole turns of static ends, and the signs of pairs of ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LabelledTurns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StopSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedLabels
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangeTurns

/-!
# Turns and the signs of static ends

Each pair of static ends in a plug has a sign. The frame of the first end may have a number of whole
turns, and each turn changes all signs in the same way. So the signs of pairs without turns
determine all of them.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_areStopSigns_endSign`: **signs of pairs**, which
  turns change by the signs for the strip.
-/

open ContinuousLinearMap FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FloerAnalysis.Orientation FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface UniformSpace
open scoped BoundedContinuousFunction ContDiff Manifold
open private IsThick isThick IsThick.greenSum from
  Canon.Lemmas.SeibergWitten.HeegaardPlug.UniqueExchange

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d} {n₀ : ℕ}
  {r : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q Q' : DataPath Y V} {v : V}
  {m : Y → Fin 3 → ℝ} {Z : StripSize (E.genus + 1 - 1)} {G G' : ExactField (-o)}
  {C₀ : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
    (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ}

variable (N Ω s n₀ r Q v m Z) in
/-- The path `p` of limits belongs to the static end `x` with `k` turns. -/
private def IsPathOf (x : StopEnd E) (k : ℤ) (p : LimitPath ((Q.datum v).besideLimit Z
    (Q.datum v).massTerm fun l : N.StripLabel Ω s n₀ m => l.term Z)) : Prop :=
  ∃ (b : StripBounds) (l : N.StripLabel Ω s n₀ m) (t : (Q.datum v).Limit) (a : MovedEnd _ _),
    l.1 = (x, k) ∧ l.IsPath Q v { Z with toStripBounds := b } r (Q.datum v).massTerm t a ∧
      p.1 = ((l, t), ⇑(a.path (Z.M / Z.r)))

private theorem IsPathOf.unique {x k p p'} (h : IsPathOf N Ω s n₀ r Q v m Z x k p)
    (h' : IsPathOf N Ω s n₀ r Q v m Z x k p') (hZ : N.IsStripSize s Z)
    (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η) : p = p' := by
  obtain ⟨b, l, t, a, h1, hl, hp⟩ := h
  obtain ⟨b', l', t', a', h2, hl', hp'⟩ := h'
  obtain rfl : l = l' := Subtype.ext (h1.trans h2.symm)
  have h3 := hl.eq hl' hZ hη (Q.isInvertible_massTerm v)
  refine Subtype.ext (hp.trans (Eq.trans ?_ hp'.symm))
  rw [h3.1, h3.2]

private theorem IsPathOf.label_eq {x k p} (h : IsPathOf N Ω s n₀ r Q v m Z x k p) :
    p.1.1.1.1 = (x, k) := by
  obtain ⟨b, l, t, a, h1, -, hp⟩ := h
  exact (congrArg (fun x => x.1.1.1) hp).trans h1

private theorem IsPathOf.abs_le {x k p} (h : IsPathOf N Ω s n₀ r Q v m Z x k p) : |k| ≤ n₀ := by
  have h1 := p.1.1.1.2.1
  rwa [h.label_eq] at h1

private theorem IsPathOf.label_turned {x k j p q} (h : IsPathOf N Ω s n₀ r Q v m Z x k p)
    (h' : IsPathOf N Ω s n₀ r Q v m Z x (j + k) q) :
    q.1.1.1.1 = (p.1.1.1.1.1, j + p.1.1.1.1.2) :=
  h'.label_eq.trans (congrArg (fun y => (y.1, j + y.2)) h.label_eq.symm)

private theorem eq_mul_of_eq {a b : ℤ} {u v w : ℤˣ} (h : a = u * b) (h' : b = (v * w : ℤˣ)) :
    a = (v * (u * w) : ℤˣ) := by
  rw [h, h']
  push_cast
  ring

private theorem comp_eq_of_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g x c y y' : H →L[ℝ] H} (h : g ∘L x = c + y ∘L g) (hy : y' = y) : g ∘L x = c + y' ∘L g :=
  hy ▸ h

/-- The path of a label begins at the limit with this label. -/
private theorem path_zero {β : (Q.datum v).ZeroTerm} {l : N.StripLabel Ω s n₀ m} {t a}
    (h : l.IsPath Q v Z r β t a) (κ : ℝ) :
    a.path κ 0 = (Q.datum v).besideLimit Z β (fun l : N.StripLabel Ω s n₀ m => l.term Z) (l, t) :=
  (a.path κ).source.trans (congrArg₂ (fun x y => termSum x (adjoint y))
    (h.2.isStaticEnd.stripTerm_eq 0).symm h.2.start_eq)

/-- The path of a label with more turns, for other bounds of the strip. -/
private theorem exists_turned_bounds {b : StripBounds} {β : (Q.datum v).ZeroTerm}
    {l : N.StripLabel Ω s n₀ m} {t a} (h : l.IsPath Q v { Z with toStripBounds := b } r β t a)
    (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) (hμ : μ ∈ Icc (0 : ℝ) 1) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hX : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      l.curve.curve.m j (s, t) = 0 ∧ l.curve.curve.c j (s, t) = 0)
    (hη : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, Z.cutoff j s = 1) {j : ℤ} (hj : |j + l.1.2| ≤ n₀)
    {g c' : IntervalFunctions (E.genus + 1 - 1) Z.α Z.β →L[ℝ] _}
    (hg : IsFrameTurn (N.wholeTurn j) g c') :
    let l' : N.StripLabel Ω s n₀ m := ⟨(l.1.1, j + l.1.2), hj, l.2.2⟩
    ∃ a', l'.IsPath Q v { Z with toStripBounds := b } r β t a' ∧
      g ∘L l'.term Z = c' + l.term Z ∘L g ∧ ∀ κ z, termSum g (.id ℝ _) ∘L a'.path κ z =
        termSum c' 0 + a.path κ z ∘L termSum g (.id ℝ _) :=
  AlignedField.StripLabel.IsPath.exists_turned (Z := { Z with toStripBounds := b }) h hε hμ hα hβ hX
    hη hj hg

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Turns between the edges commute with the exchange. -/
private theorem exchange_comp {J K}
    (hJ : N.IsExchange s Z G G' C₀ (Q.datum v).massTerm (Q'.datum v).massTerm J K)
    {l : ℝ → (Fin (E.genus + 1 - 1) → ℂ) →L[ℝ] (Fin (E.genus + 1 - 1) → ℂ)} (hl : IsUnitaryFrame l)
    (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) {g c' : IntervalFunctions (E.genus + 1 - 1) Z.α Z.β →L[ℝ] _}
    (hg : IsFrameTurn l g c') : J ∘L termSum (termSum g (.id ℝ _)) (.id ℝ _) =
      termSum (termSum g (.id ℝ _)) (.id ℝ _) ∘L J := by
  obtain ⟨h, rfl, -⟩ := hJ
  exact h.exchange_comp hl hα hβ hg

variable (N Ω s n₀ r Q Q' v m Z) in
/-- Each whole turn of the first end changes the numbers `E'` by the sign `χ`. -/
private def IsTurnSign (J K : Copies (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection (Q.datum v).pairs)) (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection (Q'.datum v).pairs)) →L[ℝ]
      Copies (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection (Q.datum v).pairs)) (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection (Q'.datum v).pairs)))
    (E' : LimitPath ((Q.datum v).besideLimit Z (Q.datum v).massTerm
        fun l : N.StripLabel Ω s n₀ m => l.term Z) →
      LimitPath ((Q'.datum v).besideLimit Z (Q'.datum v).massTerm
        fun l : N.StripLabel Ω s n₀ m => l.term Z) → ℤ) (χ : ℤˣ) : Prop :=
  ∀ {x k p₀ p i}, IsPathOf N Ω s n₀ r Q v m Z x 0 p₀ → IsPathOf N Ω s n₀ r Q v m Z x k p →
    ArePartnerPaths ((Q.datum v).besideStrip Z (Q.datum v).massTerm)
      ((Q'.datum v).besideStrip Z (Q'.datum v).massTerm) J K p.1.2 i.1.2 →
    ArePartnerPaths ((Q.datum v).besideStrip Z (Q.datum v).massTerm)
      ((Q'.datum v).besideStrip Z (Q'.datum v).massTerm) J K p₀.1.2 i.1.2 ∧
        E' p i = (χ ^ k : ℤˣ) * E' p₀ i

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem isThick_besideStrip (hZ : Z.α < Z.β) :
    IsThick ((Q.datum v).besideStrip Z (Q.datum v).massTerm) := by
  have h1 := isThick hZ Q v
  rwa [← Q.adjoint_oppositeOperator_massTerm v] at h1

section Turns

variable (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) (hμ : μ ∈ Icc (0 : ℝ) 1) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
  (hX : ∀ (l : N.StripLabel Ω s n₀ m) j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
    l.curve.curve.m j (s, t) = 0 ∧ l.curve.curve.c j (s, t) = 0)
  (hη : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, Z.cutoff j s = 1)
include hε hμ hα hβ hX hη

private theorem IsPathOf.exists_turned {x k p} (h : IsPathOf N Ω s n₀ r Q v m Z x k p) {j : ℤ}
    (hj : |j + k| ≤ n₀) {g c' : IntervalFunctions (E.genus + 1 - 1) Z.α Z.β →L[ℝ] _}
    (hg : IsFrameTurn (N.wholeTurn j) g c') :
    ∃ q, IsPathOf N Ω s n₀ r Q v m Z x (j + k) q ∧ q.1.1.2 = p.1.1.2 ∧
      g ∘L q.1.1.1.term Z = c' + p.1.1.1.term Z ∘L g ∧ ∀ z, termSum g (.id ℝ _) ∘L q.1.2 z =
        termSum c' 0 + p.1.2 z ∘L termSum g (.id ℝ _) := by
  obtain ⟨b, l, t, a, h1, hl, hp⟩ := h
  have hk : j + l.1.2 = j + k := congrArg (fun x => j + x.2) h1
  have hj' : |j + l.1.2| ≤ n₀ := hk ▸ hj
  refine (exists_turned_bounds hl hε hμ hα hβ (hX l) hη hj' hg).elim fun a' h3 => ?_
  refine ⟨⟨((⟨(l.1.1, j + l.1.2), hj', l.2.2⟩, t), ⇑(a'.path (Z.M / Z.r))), path_zero h3.1 _⟩,
    ⟨b, ⟨(l.1.1, j + l.1.2), hj', l.2.2⟩, t, a', Prod.ext (congrArg Prod.fst h1 :) hk, h3.1, rfl⟩,
      ?_, ?_, ?_⟩
  · exact congrArg (fun x => x.1.2) hp.symm
  · exact h3.2.1.trans (congrArg (fun x => c' + x.1.1.term Z ∘L g) hp.symm)
  · exact fun z => comp_eq_of_eq (h3.2.2 _ z) (congrFun (congrArg Prod.snd hp) z)

variable {ρ : (Q.datum v).Limit → (Q.datum v).Limit → BorderFunction (Q.datum v).spinc.pairs.jets
    (Lp PairSpace 2 (Q.datum v).metric.cylinder.volume)}
  {σ₁ : N.StripLabel Ω s n₀ m → N.StripLabel Ω s n₀ m → BorderFunction
    (SquarePaths (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β))
      (SquarePaths (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β))}

/-- **One sign for each whole turn** of the first end. -/
private theorem exists_turnSign {J K τ₀ τ₀' τ E'}
    (hJ : N.IsExchange s Z G G' C₀ (Q.datum v).massTerm (Q'.datum v).massTerm J K)
    (hs : (Q.datum v).AreEndSigns (Q.datum v).massTerm ρ Z.green
      (fun l : N.StripLabel Ω s n₀ m => l.term Z) σ₁ τ₀)
    (hE : FurtherProofs.InstantonKnot.ArePairSigns (one_mul (1 : ℝ))
      ((Q.datum v).besideStrip Z (Q.datum v).massTerm)
      ((Q'.datum v).besideStrip Z (Q'.datum v).massTerm) J K
      ((Q.datum v).besideLimit Z (Q.datum v).massTerm fun l : N.StripLabel Ω s n₀ m => l.term Z)
      ((Q'.datum v).besideLimit Z (Q'.datum v).massTerm fun l : N.StripLabel Ω s n₀ m => l.term Z)
      τ₀ τ₀' τ E') (hη' : ∃ η, IsEdgeCutoff Z.p₁ Z.q η) (hZ : N.IsStripSize s Z)
    (hgJ : ∀ {j} {g c' : IntervalFunctions (E.genus + 1 - 1) Z.α Z.β →L[ℝ] _},
      IsFrameTurn (N.wholeTurn j) g c' → J ∘L termSum (termSum g (.id ℝ _)) (.id ℝ _) =
        termSum (termSum g (.id ℝ _)) (.id ℝ _) ∘L J)
    (hσ : ∀ {l l' k k' : N.StripLabel Ω s n₀ m}
      {g c' : IntervalFunctions (E.genus + 1 - 1) Z.α Z.β →L[ℝ] _},
      l'.1 = (l.1.1, 1 + l.1.2) → k'.1 = (k.1.1, 1 + k.1.2) → IsFrameTurn (N.wholeTurn 1) g c' →
      g ∘L l'.term Z = c' + l.term Z ∘L g → g ∘L k'.term Z = c' + k.term Z ∘L g →
        KeepsGreenSigns 1 Z.green g c' (l'.term Z) (k'.term Z) (σ₁ l' k') (σ₁ l k)) :
    ∃ χ, IsTurnSign N Ω s n₀ r Q Q' v m Z J K E' χ := by
  have h0 (j : ℤ) : IsInnerFrame Z.α Z.β (N.wholeTurn j) :=
    (isUnitaryFrame_wholeTurn j hε hμ).isInnerFrame hα hβ
  choose g c' hg using fun j => (h0 j).exists_isFrameTurn hJ.1.lt
  have hR := IsThick.greenSum (isThick_besideStrip (Q := Q) (v := v) hJ.1.lt)
    (isThick_besideStrip (Q := Q') (v := v) hJ.1.lt)
  obtain ⟨-, σ, -, hs⟩ := hs
  refine ArePairSigns.exists_forall_labelled (R₁ := Z.green)
    (R₂ := oppositeOperator ((Q.datum v).green (Q.datum v).massTerm))
    (β₁ := fun l : N.StripLabel Ω s n₀ m => l.term Z)
    (β₂ := fun t : (Q.datum v).Limit => (Q.datum v).massTerm - t.term) (σ₁ := σ₁)
    (σ₂ := SliceDatum.oppositeSigns σ) (p := IsPathOf N Ω s n₀ r Q v m Z) (n₀ := n₀) hE hs hR.1 hR.2
    (fun j => (h0 j).isTurn hJ.1.lt (hg j) Z.c_pos) (fun j => hgJ (hg j)) ?_ ?_ ?_ ?_
  · exact fun h => h.abs_le
  · exact fun h h' => h.unique h' hZ hη'
  · exact fun j h hj => h.exists_turned hε hμ hα hβ hX hη hj (hg j)
  · exact fun h₁ h₂ h₃ h₄ => hσ (h₁.label_turned h₂) (h₃.label_turned h₄) (hg 1)

/-- The signs of ends without turns, and those of turns. -/
private theorem areEndNumbers_turned {J K E' χ} (hχ : IsTurnSign N Ω s n₀ r Q Q' v m Z J K E' χ)
    {S : StopEnd E × ℤ → StopEnd E → ℤˣ} {b : StripBounds}
    (hS : N.AreEndNumbers Ω n₀ s m r { Z with toStripBounds := b } Q Q' v (Q.datum v).massTerm
      (Q'.datum v).massTerm J K E' S) :
    N.AreEndNumbers Ω n₀ s m r { Z with toStripBounds := b } Q Q' v (Q.datum v).massTerm
      (Q'.datum v).massTerm J K E' fun l e => χ ^ l.2 * S (l.1, 0) e := by
  intro l l' t t' a a' p p' i h0 hi hl hl' hp hp' hpp'
  have hj : |-l.1.2 + l.1.2| ≤ n₀ := by simp
  obtain ⟨g, c', hg⟩ := ((isUnitaryFrame_wholeTurn (d := E.genus + 1 - 1) (-l.1.2) hε
    hμ).isInnerFrame hα hβ).exists_isFrameTurn (by linarith : Z.α < Z.β)
  refine (exists_turned_bounds hl hε hμ hα hβ (hX l) hη hj hg).elim fun a₀ h3 => ?_
  have h4 := hχ (p₀ := ⟨((⟨(l.1.1, -l.1.2 + l.1.2), hj, l.2.2⟩, t), ⇑(a₀.path (Z.M / Z.r))),
    path_zero h3.1 _⟩) ⟨b, ⟨(l.1.1, -l.1.2 + l.1.2), hj, l.2.2⟩, t, a₀,
      Prod.ext rfl (neg_add_cancel _), h3.1, rfl⟩ ⟨b, l, t, a, rfl, hl, hp⟩ hpp'
  have h5 := hS ⟨(l.1.1, -l.1.2 + l.1.2), hj, l.2.2⟩ l' t t' a₀ a' _ p' i h0 hi h3.1 hl' rfl hp'
    h4.1
  exact eq_mul_of_eq h4.2 (h5.trans (congrArg
    (fun j => (((i / 2).negOnePow * S (l.1.1, j) l'.1.1 : ℤˣ) : ℤ)) (neg_add_cancel l.1.2)))

end Turns

omit [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem endSign_neg_mul (Ω : StripSigns E or P ν δ₀) (χ : ℤˣ) (x : E.Generator) (k : ℤ) :
    Ω.endSign (-χ) (x, k) * Ω.endSign (-χ) (x, 0) = χ ^ k := by
  rw [StripSigns.endSign, StripSigns.endSign, neg_neg, zero_add, zpow_add, mul_mul_mul_comm,
    Int.units_mul_self, one_mul, mul_assoc, Int.units_mul_self, mul_one]

section Exists

variable {ρ : (Q.datum v).Limit → (Q.datum v).Limit → BorderFunction (Q.datum v).spinc.pairs.jets
    (Lp PairSpace 2 (Q.datum v).metric.cylinder.volume)}
  {ρ' : (Q'.datum v).Limit → (Q'.datum v).Limit → BorderFunction (Q'.datum v).spinc.pairs.jets
    (Lp PairSpace 2 (Q'.datum v).metric.cylinder.volume)}

/-- **Signs of all pairs of static ends**, which turns of the first end change by the signs
of `Ω`. -/
theorem AlignedField.exists_areStopSigns_endSign
    (hρ : (Q.datum v).IsLimitLine ρ) (hρ' : (Q'.datum v).IsLimitLine ρ')
    (hS : ∀ Z, N.IsStripSize s Z → ∃ σ, N.AreStripSigns Ω s n₀ Q.direction Z σ)
    (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hη : ∀ Z, N.IsStripSize s Z → ∃ η, IsEdgeCutoff Z.p₁ Z.q η)
    (hη' : ∀ Z, N.IsStripSize s Z → ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, Z.cutoff j s = 1)
    (hσ : ∀ Z, N.IsStripSize s Z → ∀ {l l' k k' : N.StripLabel Ω s n₀ Q.direction}
      {g c' : IntervalFunctions (E.genus + 1 - 1) Z.α Z.β →L[ℝ] _},
      l'.1 = (l.1.1, 1 + l.1.2) → k'.1 = (k.1.1, 1 + k.1.2) → IsFrameTurn (N.wholeTurn 1) g c' →
      g ∘L l'.term Z = c' + l.term Z ∘L g → g ∘L k'.term Z = c' + k.term Z ∘L g →
        KeepsGreenSigns 1 Z.green g c' (l'.term Z) (k'.term Z)
          (N.stripSigns Ω s n₀ Q.direction Z l' k') (N.stripSigns Ω s n₀ Q.direction Z l k)) :
    ∃ σ₀, ∃ f : StopEnd E → StopEnd E → ℤˣ, N.AreStopSigns Ω n₀ s r Q Q' v ρ ρ' C₀ fun l e =>
      Ω.endSign σ₀ (l.1.2.1, l.2) * f l.1 e := by
  by_cases h0 : ∃ (Z : _) (G G' : ExactField (-o)) (J : _) (K : _), N.IsStripSize s Z ∧
    G.form = N.form ∧ G'.form = N.form ∧ (Q.frame v = fun k y => -G.frame k y) ∧
      (Q'.frame v = fun k y => -G'.frame k y) ∧
        N.IsExchange s Z G G' C₀ (Q.datum v).massTerm (Q'.datum v).massTerm J K
  · obtain ⟨Z, G, G', J, K, hZ, hG, hG', hQ, hQ', hJ⟩ := h0
    have h1 := areEndSigns_endSigns hS hZ hρ
    obtain ⟨τ, E', hE⟩ := IsGreenLine.exists_arePairSigns h1.isGreenLine
      (areEndSigns_endSigns hS hZ hρ').isGreenLine hJ.isComplexFor
    obtain ⟨S, h2⟩ := hZ.exists_forall_areEndNumbers (r := r) (hη Z hZ) (Q.isInvertible_massTerm v)
      (Q'.isInvertible_massTerm v) hE.mul_self
    have h3 : Z.α ≤ 0 ∧ 1 ≤ Z.β := by
      have h4 : 0 < μ := by linarith [hZ.r_eq, Z.r_pos]
      have h5 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        abs_nonneg (N.rayPlace s s.strip j)
      rw [hZ.β_eq, hZ.α_eq]
      exact ⟨by linarith, by linarith⟩
    have hX (l : N.StripLabel Ω s n₀ Q.direction) (j) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (t : ℝ) :=
      AlignedField.StripLabel.wall_eq_zero (F := fun _ => F) (A := fun _ => A) (ε := fun _ => ε)
        (δ := fun _ => δ) (n := 0) hZ l j hx t
    obtain ⟨χ, hχ⟩ := exists_turnSign (r := r) hε hμ h3.1 h3.2 hX (hη' Z hZ) hJ h1 hE (hη Z hZ) hZ
      (fun hg => exchange_comp hJ (isUnitaryFrame_wholeTurn _ hε hμ) h3.1 h3.2 hg) (hσ Z hZ)
    refine ⟨-χ, fun x y => Ω.endSign (-χ) (x.2.1, 0) * S (x, 0) y,
      AlignedField.areStopSigns_of_forall hρ hρ' hS hZ hG hG' hQ hQ' hJ hE fun b => ?_⟩
    have h5 := areEndNumbers_turned hε hμ h3.1 h3.2 hX (hη' Z hZ) hχ (h2 b J K)
    simp only [← mul_assoc, endSign_neg_mul]
    exact h5
  · exact ⟨1, 1, fun Z hZ => ⟨areStripSigns_stripSigns hS hZ, areEndSigns_endSigns hS hZ hρ,
      areEndSigns_endSigns hS hZ hρ', fun G G' hG hG' hQ hQ' J K hJ =>
        (h0 ⟨Z, G, G', J, K, hZ, hG, hG', hQ, hQ', hJ⟩).elim⟩⟩

end Exists

end SeibergWitten.HeegaardPlug
