/-
The entries of a leg of two turns are the numbers of static ends.
-/
import Canon.Lemmas.MonopoleFloer.Lines.CarriedCopies
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LegSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RepresentedEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripGreen
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Logic.Destructure
import Canon.Lemmas.MonopoleFloer.Lines.AgreeingLegEnds

/-!
# Ends that are carried along a leg

Two copies of a plug move along a part of a way, a leg, on which no line slides. Static ends of both
copies are carried along it, and at the beginning and at the end they represent known static ends.
Then the product of the entries of both copies is the product of two signs of pairs of static ends.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.HasLegEnds`: ends that are carried along a leg.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.AreDiscSigns.exists_hasEntry`: **the entries of a leg**.
-/

open FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Manifold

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

section Definition

variable (N : AlignedField F A H P ν ε δ μ B) (Ω : StripSigns E or P ν δ₀) (n₀ : ℕ)
  (s : FineScale w d) (m : Y → Fin 3 → ℝ) (r : ℝ) (Z : StripSize (E.genus + 1 - 1))

/-- **Static ends that are carried along a leg** of the data `X 0` and `X 1`, the way `τ`. The data
`Q` and `Q'` have the same frames along the way `ℓ`, with the references `t` and `t'`. The ends
represent the pair `e₀` at the beginning of the leg, and the pair `e₁` at its end. -/
def AlignedField.HasLegEnds {V Λ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Λ → ℝ}
    (lab : GradedLabel A → Set (MonopoleFloer.Field Y)) (l : Fin 2 → Λ) (X : Fin 2 → DataPath Y V)
    (τ : ℝ → V) (Q Q' : DataPath Y ℂ) (ℓ : unitInterval → closedBall (0 : ℂ) 1)
    (t : ∀ z : closedBall (0 : ℂ) 1, (Q.datum z).Limit)
    (t' : ∀ z : closedBall (0 : ℂ) 1, (Q'.datum z).Limit)
    (J K : ∀ z : closedBall (0 : ℂ) 1,
      DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' z →L[ℝ]
        DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' z)
    (e₀ e₁ : Fin 2 → StopEnd E) : Prop :=
  ∃ (z : Fin 2 → ℝ → MonopoleFloer.Field Y) (x : ∀ v, (Q.datum (ℓ v)).Limit)
    (x' : ∀ v, (Q'.datum (ℓ v)).Limit) (q : _) (q' : _) (k k' : N.StripLabel Ω s n₀ m) (i : ℤ),
    (∀ i, (X i).IsMonopolePath τ (⋃ d, lab ⟨l i, d⟩) (z i)) ∧
    (∀ v : unitInterval, (Q.datum (ℓ v)).IsLimitAt ((X 0).form (τ v)) (z 0 v) (x v)) ∧
    (∀ v : unitInterval, (Q'.datum (ℓ v)).IsLimitAt ((X 1).form (τ v)) (z 1 v) (x' v)) ∧
    DataPath.AreCarriedEnds Z.green t t' J K ℓ (k.term Z) (k'.term Z) x x' q q' ∧
    N.RepresentEnds Ω n₀ s m r Z (t (ℓ 0)).term (t' (ℓ 0)).term (J (ℓ 0)) (K (ℓ 0)) (e₀ 0) (e₀ 1) i
      k k' (x 0) (x' 0) (q 0) (q' 0) ∧
    N.RepresentEnds Ω n₀ s m r Z (t (ℓ 1)).term (t' (ℓ 1)).term (J (ℓ 1)) (K (ℓ 1)) (e₁ 0) (e₁ 1) i
      k k' (x 1) (x' 1) (q 1) (q' 1)

end Definition

variable {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ}
  {s : FineScale w d} {m : Y → Fin 3 → ℝ} {r : ℝ} {O : OfficialLines}
  {Z : StripSize (E.genus + 1 - 1)} {j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)}
  {Q : Fin 2 → DataPath Y ℂ} {p : Fin 3 → closedBall (0 : ℂ) 1}
  {S : Fin 3 → StopEnd E × ℤ → StopEnd E → ℤˣ}

private theorem mul_eq_of_negOnePow {i : ℤ} {a b c c' : ℤˣ}
    (h : (c * c' : ℤ) = (i.negOnePow * a : ℤˣ) * (i.negOnePow * b : ℤˣ)) : c * c' = a * b := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, h, ← Units.val_mul, ← Units.val_mul, mul_mul_mul_comm,
    Int.units_mul_self, one_mul]

/-- The entries of a leg, for given signs over the disc. -/
private theorem exists_hasEntry_of_hasLegEnds {V Λ : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {A : Λ → ℝ} {a : ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}
    {l : Fin 2 → Λ} {X : Fin 2 → DataPath Y V} {C : Set V} {i : ℝ} {τ : ℝ → V}
    (hX : ∀ n, (X n).HasLegEntry C i lab a (l n) O τ) (hτ : ContDiff ℝ ∞ τ) {γ : ℝ → ℂ}
    (hγ : ContDiff ℝ ∞ γ) {ℓ : unitInterval → closedBall (0 : ℂ) 1} (hℓ : ∀ v, (ℓ v : ℂ) = γ v)
    (hf : ∀ n t, (X n).frame (τ t) = (Q n).frame (γ t))
    (hd : ∀ n, (X n).direction = (Q n).direction) {e₀ e₁ : Fin 2 → StopEnd E} {t t' u u' J K f υ}
    (h : (Q 0).AreSignsOver (Q 1) (closedBall 0 1) Z.green t t' u u' J K f)
    (hZ : IsStatic (1 / Z.c) Z.green)
    (hυ : IsGreenLine (one_mul (1 : ℝ)) Z.green
      (fun l : Option (N.StripLabel Ω s n₀ m) => l.elim 0 fun l => l.term Z) υ)
    (he : N.HasLegEnds Ω n₀ s m r Z lab l X τ (Q 0) (Q 1) ℓ t t' J K e₀ e₁) {S₀ S₁}
    (h₀ : N.AreDiscNumbers Ω n₀ s m r O Z υ (t (ℓ 0)) (t' (ℓ 0))
      (u (ℓ 0) (O.line _) * O.path _ (.const (t (ℓ 0))) *
        (u' (ℓ 0) (O.line _) * O.path _ (.const (t' (ℓ 0))))) (J (ℓ 0)) (K (ℓ 0)) (f (ℓ 0)) S₀)
    (h₁ : N.AreDiscNumbers Ω n₀ s m r O Z υ (t (ℓ 1)) (t' (ℓ 1))
      (u (ℓ 1) (O.line _) * O.path _ (.const (t (ℓ 1))) *
        (u' (ℓ 1) (O.line _) * O.path _ (.const (t' (ℓ 1))))) (J (ℓ 1)) (K (ℓ 1)) (f (ℓ 1)) S₁) :
    ∃ r₁ > 0, ∃ c : Fin 2 → ℤˣ,
      (∀ n, (X n).HasEntry C i lab (l n) (O.signs r₁ A a) (τ 0) (τ 1) (c n)) ∧
        c 0 * c 1 = S₀ (e₀ 0, 0) (e₀ 1) * S₁ (e₁ 0, 0) (e₁ 1) := by
  obtain ⟨z, x, x', q, q', k, k', d, hz, hx, hx', hq, hn₀, hn₁⟩ := he
  obtain ⟨τ₀, τ₀', τ₁, E₀, e1, e2, e3, e4, e5⟩ := h₀
  obtain ⟨σ₀, σ₀', σ₁, E₁, f1, f2, f3, f4, f5⟩ := h₁
  obtain ⟨r₁, hr₁, c, c', h8, h9, h10⟩ := h.exists_hasEntry_of_areCarriedEnds
    (one_div_pos.2 Z.c_pos).ne' hZ (hX 0) (hX 1) hτ hγ hℓ (hf 0) (hf 1) (hd 0) (hd 1) (hz 0)
    (hz 1) hx hx' hυ hq e4 f4
    (hn₀ O τ₀ τ₀' τ₁ E₀ _ e1 e2 e3 e5) (hn₁ O σ₀ σ₀' σ₁ E₁ _ f1 f2 f3 f5)
  exact ⟨r₁, hr₁, ![c, c'], Fin.forall_fin_two.2 ⟨h8, h9⟩, mul_eq_of_negOnePow h10⟩

set_option maxHeartbeats 400000 in
/-- **The entries of a leg** in both copies: their product is that of the signs of the pairs of
static ends which are carried along it. -/
theorem AlignedField.AreDiscSigns.exists_hasEntry
    (h : N.AreDiscSigns Ω n₀ s m r O Z j (Q 0) (Q 1) p S) {V Λ : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {A : Λ → ℝ} {a : ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}
    {l : Fin 2 → Λ} {X : Fin 2 → DataPath Y V} {C : Set V} {i : ℝ} {τ : ℝ → V}
    (hX : ∀ n, (X n).HasLegEntry C i lab a (l n) O τ) (hτ : ContDiff ℝ ∞ τ) {γ : ℝ → ℂ}
    (hγ : ContDiff ℝ ∞ γ) {ℓ : unitInterval → closedBall (0 : ℂ) 1} (hℓ : ∀ v, (ℓ v : ℂ) = γ v)
    (hf : ∀ n t, (X n).frame (τ t) = (Q n).frame (γ t))
    (hd : ∀ n, (X n).direction = (Q n).direction) {k₀ k₁ : Fin 3} (h₀ : ℓ 0 = p k₀)
    (h₁ : ℓ 1 = p k₁) {e₀ e₁ : Fin 2 → StopEnd E} (he : ∀ {t t' u u' J K f},
      (Q 0).AreSignsOver (Q 1) (closedBall 0 1) Z.green t t' u u' J K f →
      (∀ z : closedBall (0 : ℂ) 1, ∃ G G' : ExactField (-o), G.form = N.form ∧ G'.form = N.form ∧
        ((Q 0).frame z = fun k y => -G.frame k y) ∧ ((Q 1).frame z = fun k y => -G'.frame k y) ∧
          N.IsExchange s Z G G' (swapMatrix (j 0) (j 1)) (t z).term (t' z).term (J z) (K z)) →
        N.HasLegEnds Ω n₀ s m r Z lab l X τ (Q 0) (Q 1) ℓ t t' J K e₀ e₁) :
    ∃ r₁ > 0, ∃ c : Fin 2 → ℤˣ,
      (∀ n, (X n).HasEntry C i lab (l n) (O.signs r₁ A a) (τ 0) (τ 1) (c n)) ∧
        c 0 * c 1 = S k₀ (e₀ 0, 0) (e₀ 1) * S k₁ (e₁ 0, 0) (e₁ 1) := by
  obtain ⟨t, t', u, u', J, K, f, υ, h1, h2, h3, h4, h5⟩ := h
  have h6 := h5 k₀
  have h7 := h5 k₁
  rw [← h₀] at h6
  rw [← h₁] at h7
  obtain ⟨_, _, -, -, -, -, h8⟩ := h4 (ℓ 0)
  exact exists_hasEntry_of_hasLegEnds hX hτ hγ hℓ hf hd h1 h8.isStatic_green h2 (he h1 h4) h6 h7

end SeibergWitten.HeegaardPlug
