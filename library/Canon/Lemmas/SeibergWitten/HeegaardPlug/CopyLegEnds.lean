/-
The entries of two legs in both copies, where ends go on from the first leg to the second.
-/
import Canon.Lemmas.MonopoleFloer.Lines.AgreeingLegEnds
import Canon.Lemmas.MonopoleFloer.Lines.CarriedCopies
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LegSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RepresentedEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripGreen

/-!
# Two legs in both copies

A way through fields of a Heegaard plug has two resting parts, the legs, one after the other. Ends
of both copies are carried along the first leg, and they go on along the second one. They represent
static ends at the beginning and at the end, but none between the legs. The entries of both copies
are products of numbers of these ends, and the number between the legs is the same for both legs.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.HasCopyLegEnds`: ends of both copies along two legs.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.AreDiscSigns.exists_hasEntry_copy`: **the entries of both
  legs**.
-/

open FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Set UniformSpace
open scoped ContDiff

open private isOfficialRatio_of_areOfficialRatios from
  Canon.Lemmas.MonopoleFloer.Lines.CarriedCopies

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
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ} {s : FineScale w d}
  {m : Y → Fin 3 → ℝ} {r : ℝ} {Z : StripSize (E.genus + 1 - 1)}

variable (N Ω n₀ s m r Z) in
/-- **Ends of both copies which are carried along a leg `ℓ` and then along a leg `ℓ'`**, with the
references `t` and `t'`. They represent the static ends `e₀` at the beginning and `e₁` at the end.
Between the legs they are no static ends. -/
def AlignedField.HasCopyLegEnds {V Λ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Λ → ℝ}
    (lab : GradedLabel A → Set (MonopoleFloer.Field Y)) (l : Fin 2 → Λ) (X : Fin 2 → DataPath Y V)
    (τ τ' : ℝ → V) (Q Q' : DataPath Y ℂ) (ℓ ℓ' : unitInterval → closedBall (0 : ℂ) 1)
    (t : ∀ z : closedBall (0 : ℂ) 1, (Q.datum z).Limit)
    (t' : ∀ z : closedBall (0 : ℂ) 1, (Q'.datum z).Limit)
    (J C : ∀ z : closedBall (0 : ℂ) 1,
      DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' z →L[ℝ]
        DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' z)
    (f : ∀ z : closedBall (0 : ℂ) 1, (unitInterval →
      DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' z →L[ℝ]
        DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' z) → BorderFunction
        (SquarePaths (DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' z))
        (SquarePaths (DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' z)))
    (e₀ e₁ : Fin 2 → StopEnd E) : Prop :=
  let B (Q : DataPath Y ℂ) (v : ℂ) : Type _ :=
    DataPath.BesidePath (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q v
  ∃ (z z' : Fin 2 → ℝ → MonopoleFloer.Field Y) (x : ∀ v, (Q.datum (ℓ v)).Limit)
    (x' : ∀ v, (Q'.datum (ℓ v)).Limit) (q : ∀ v, B Q (ℓ v)) (q' : ∀ v, B Q' (ℓ v))
    (y : ∀ v, (Q.datum (ℓ' v)).Limit) (y' : ∀ v, (Q'.datum (ℓ' v)).Limit) (q₀ : B Q (ℓ' 0))
    (q₀' : B Q' (ℓ' 0)) (q₁ : B Q (ℓ' 1)) (q₁' : B Q' (ℓ' 1)) (k k' : N.StripLabel Ω s n₀ m)
    (i : ℤ),
    -- the first leg
    (∀ n, (X n).IsMonopolePath τ (⋃ d, lab ⟨l n, d⟩) (z n)) ∧
    (∀ v : unitInterval, (Q.datum (ℓ v)).IsLimitAt ((X 0).form (τ v)) (z 0 v) (x v)) ∧
    (∀ v : unitInterval, (Q'.datum (ℓ v)).IsLimitAt ((X 1).form (τ v)) (z 1 v) (x' v)) ∧
    DataPath.AreCarriedEnds Z.green t t' J C ℓ (k.term Z) (k'.term Z) x x' q q' ∧
    N.RepresentEnds Ω n₀ s m r Z (t (ℓ 0)).term (t' (ℓ 0)).term (J (ℓ 0)) (C (ℓ 0)) (e₀ 0) (e₀ 1) i
      k k' (x 0) (x' 0) (q 0) (q' 0) ∧
    -- its ends go on along the second leg
    (∀ Φ : ∀ z : closedBall (0 : ℂ) 1, (Q.datum z).Limit → (Q'.datum z).Limit → B Q z → B Q' z →
      Prop, Φ (ℓ 1) (x 1) (x' 1) (q 1) (q' 1) → Φ (ℓ' 0) (y 0) (y' 0) q₀ q₀') ∧
    (∀ n, (X n).IsMonopolePath τ' (⋃ d, lab ⟨l n, d⟩) (z' n)) ∧
    (∀ v : unitInterval, (Q.datum (ℓ' v)).IsLimitAt ((X 0).form (τ' v)) (z' 0 v) (y v)) ∧
    (∀ v : unitInterval, (Q'.datum (ℓ' v)).IsLimitAt ((X 1).form (τ' v)) (z' 1 v) (y' v)) ∧
    Q.IsMovingLimit (fun v => ℓ' v) y ∧ Q'.IsMovingLimit (fun v => ℓ' v) y' ∧
    DataPath.AreAgreeingEnds Z.green t t' J C f ℓ' (k.term Z) (k'.term Z) y y' q₀ q₀' q₁ q₁' ∧
    N.RepresentEnds Ω n₀ s m r Z (t (ℓ' 1)).term (t' (ℓ' 1)).term (J (ℓ' 1)) (C (ℓ' 1)) (e₁ 0)
      (e₁ 1) i k k' (y 1) (y' 1) q₁ q₁'

/-- The number between two legs is a sign. -/
private theorem exists_mul_eq_of_negOnePow {i n : ℤ} {a b c c' d d' : ℤˣ}
    (h : (c * c' : ℤ) = (i.negOnePow * a : ℤˣ) * n)
    (h' : (d * d' : ℤ) = n * (i.negOnePow * b : ℤˣ)) :
    ∃ e : ℤˣ, c * c' = a * e ∧ d * d' = e * b := by
  refine ⟨a * (c * c'), by rw [← mul_assoc, Int.units_mul_self, one_mul], Units.ext ?_⟩
  have h1 : n = (i.negOnePow * a : ℤˣ) * (c * c' : ℤ) := by
    rw [h, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  have h2 : i.negOnePow * a * (c * c') * (i.negOnePow * b) = a * (c * c') * b :=
    calc i.negOnePow * a * (c * c') * (i.negOnePow * b)
        = i.negOnePow * i.negOnePow * (a * (c * c') * b) := by
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ = a * (c * c') * b := by rw [Int.units_mul_self, one_mul]
  rw [Units.val_mul, h', h1, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, h2]

variable {O : OfficialLines} {j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)}
  {Q : Fin 2 → DataPath Y ℂ} {p : Fin 3 → closedBall (0 : ℂ) 1}
  {S : Fin 3 → StopEnd E × ℤ → StopEnd E → ℤˣ}

set_option maxHeartbeats 1000000 in -- the types of both copies are compared
/-- **The entries of two legs in both copies** are the numbers of the static ends at the beginning
and at the end, up to a number `e` between the legs. -/
theorem AlignedField.AreDiscSigns.exists_hasEntry_copy
    (h : N.AreDiscSigns Ω n₀ s m r O Z j (Q 0) (Q 1) p S) {V Λ : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {A : Λ → ℝ} {a : ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}
    {l : Fin 2 → Λ} {X : Fin 2 → DataPath Y V} {C₀ : Set V} {i : ℝ} {τ τ' : ℝ → V}
    (hX : ∀ n, (X n).HasLegEntry C₀ i lab a (l n) O τ)
    (hX' : ∀ n, (X n).HasLegEntry C₀ i lab a (l n) O τ') (hτ : ContDiff ℝ ∞ τ)
    (hτ' : ContDiff ℝ ∞ τ') {γ γ' : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (hγ' : ContDiff ℝ ∞ γ')
    {ℓ ℓ' : unitInterval → closedBall (0 : ℂ) 1} (hℓ : ∀ v, (ℓ v : ℂ) = γ v)
    (hℓ' : ∀ v, (ℓ' v : ℂ) = γ' v) (hf : ∀ n t, (X n).frame (τ t) = (Q n).frame (γ t))
    (hf' : ∀ n t, (X n).frame (τ' t) = (Q n).frame (γ' t))
    (hd : ∀ n, (X n).direction = (Q n).direction) {k₀ k₁ k₂ : Fin 3} (h₀ : ℓ 0 = p k₀)
    (h₁ : ℓ 1 = p k₁) (h₂ : ℓ' 1 = p k₂) {e₀ e₁ : Fin 2 → StopEnd E} (he : ∀ {t t' u u' J C f},
      (Q 0).AreSignsOver (Q 1) (closedBall 0 1) Z.green t t' u u' J C f →
      (∀ z : closedBall (0 : ℂ) 1, ∃ G G' : ExactField (-o), G.form = N.form ∧ G'.form = N.form ∧
        ((Q 0).frame z = fun k y => -G.frame k y) ∧ ((Q 1).frame z = fun k y => -G'.frame k y) ∧
          N.IsExchange s Z G G' (swapMatrix (j 0) (j 1)) (t z).term (t' z).term (J z) (C z)) →
        N.HasCopyLegEnds Ω n₀ s m r Z lab l X τ τ' (Q 0) (Q 1) ℓ ℓ' t t' J C f e₀ e₁) :
    ∃ r₁ > 0, ∃ (c c' : Fin 2 → ℤˣ) (e : ℤˣ),
      (∀ n, (X n).HasEntry C₀ i lab (l n) (O.signs r₁ A a) (τ 0) (τ 1) (c n) ∧
        (X n).HasEntry C₀ i lab (l n) (O.signs r₁ A a) (τ' 0) (τ' 1) (c' n)) ∧
        c 0 * c 1 = S k₀ (e₀ 0, 0) (e₀ 1) * e ∧ c' 0 * c' 1 = e * S k₂ (e₁ 0, 0) (e₁ 1) := by
  obtain ⟨t, t', u, u', J, C, f, υ, h1, h2, -, h4, h5⟩ := h
  obtain ⟨z, z', x, x', q, q', y, y', q₀, q₀', q₁, q₁', k, k', d, hz, hx, hx', hq, hn₀, hΦ, hz', hy,
    hy', hm, hm', ⟨ha, ha', hpp, hag⟩, hn₂⟩ := he h1 h4
  obtain ⟨_, _, -, -, -, -, h6⟩ := h4 (ℓ 0)
  have hs := h1.isSymmetric
  have hs' := h1.isSymmetric'
  obtain ⟨τ₀, τ₀', τ₁, E₀, e1, e2, e3, e4, e5⟩ := h₀ ▸ h5 k₀
  obtain ⟨-, -, -, E₁, -, -, -, f4, -⟩ := h₁ ▸ h5 k₁
  obtain ⟨ς₀, ς₀', ς₁, E₂, g1, g2, g3, g4, g5⟩ := h₂ ▸ h5 k₂
  -- the number between the legs
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ a a', a.1 = ((k, x 1), q 1) → a'.1 = ((k', x' 1), q' 1) →
      E₁ a a' = n :=
    ⟨E₁ ⟨_, hq.apply_zero 1⟩ ⟨_, hq.apply_zero' 1⟩, fun a a' h h' =>
      congrArg₂ E₁ (Subtype.ext h) (Subtype.ext h')⟩
  have h7 := hΦ (fun w x x' q q' => SliceDatum.IsOfficialRatio O Z.green (k.term Z) (k'.term Z)
    (υ none (some k)) (υ none (some k')) (t w) x (t' w) x' (f w (besidePath (J w) (C w) q q'))
      (u w (O.line _) * O.path _ (.const (t w)) * (u' w (O.line _) * O.path _ (.const (t' w))) * n))
    (isOfficialRatio_of_areOfficialRatios (q := ⟨((k, x 1), q 1), hq.apply_zero 1⟩)
      (q' := ⟨((k', x' 1), q' 1), hq.apply_zero' 1⟩) f4 (hs _) (hs' _) (hq.arePartnerPaths 1)
        (hn _ _ rfl rfl))
  have h8 := isOfficialRatio_of_areOfficialRatios (q := ⟨((k, y 1), q₁), ha⟩)
    (q' := ⟨((k', y' 1), q₁'), ha'⟩) g4 (hs _) (hs' _) hpp
      (hn₂ O ς₀ ς₀' ς₁ E₂ _ g1 g2 g3 g5 _ _ rfl rfl)
  -- the entries
  obtain ⟨r₁, hr₁, c, c', hc, hc', h9⟩ := h1.exists_hasEntry_of_areCarriedEnds
    (one_div_pos.2 Z.c_pos).ne' h6.isStatic_green (hX 0) (hX 1) hτ hγ hℓ (hf 0) (hf 1) (hd 0) (hd 1)
    (hz 0) (hz 1) hx hx' h2 hq e4 f4 (hn₀ O τ₀ τ₀' τ₁ E₀ _ e1 e2 e3 e5) hn
  obtain ⟨r₂, hr₂, b, b', hb, hb', h10⟩ := h1.exists_hasEntry_mul_eq h2.isGreen (hX' 0) (hX' 1) hτ'
    hγ' hℓ' (hf' 0) (hf' 1) (hd 0) (hd 1) (hz' 0) (hz' 1) hy hy' hm hm' (h2.isInvertible (some k))
    (h2.isInvertible (some k')) (h2.isSignedLine.orients none (some k))
    (h2.isSignedLine.orients none (some k')) hag h7 h8
  obtain ⟨e, he, he'⟩ := exists_mul_eq_of_negOnePow h9 h10
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, ![c, c'], ![b, b'], e, Fin.forall_fin_two.2
    ⟨⟨hc.of_signs_le (min_le_left _ _), hb.of_signs_le (min_le_right _ _)⟩,
      hc'.of_signs_le (min_le_left _ _), hb'.of_signs_le (min_le_right _ _)⟩, he, he'⟩

end SeibergWitten.HeegaardPlug
