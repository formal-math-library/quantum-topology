/-
Counting the Reidemeister moves along an isotopy with finitely many events.
-/
import Canon.Lemmas.Diagram.EventBigon
import Canon.Lemmas.Diagram.EventFreeze
import Canon.Lemmas.Diagram.EventKink
import Canon.Lemmas.Diagram.EventTriangle
import Canon.Lemmas.Diagram.TripleOrder
import Canon.Lemmas.Diagram.PlaneMoveRelations
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# One move for each event of an isotopy

An isotopy of links whose vertical projection is in general position except at finitely many
event times gives a sequence of Reidemeister moves with at most one move for each event.

* `LowDimensionalTopology.Moves.exists_bump`, `LowDimensionalTopology.Moves.exists_diagram_of_isGeneric`: bumps, and
  diagrams of links with generic projection.
* `LowDimensionalTopology.Moves.rel_card_of_finite_events`: the induction over event times for a family of
  relations indexed by an upper bound on a count.
* `LowDimensionalTopology.Moves.exists_forall_reidemeisterStep_of_isEventTimeAt`: the diagrams shortly before
  and shortly after an event differ by one move up to isotopy of the plane.
* `LowDimensionalTopology.Moves.rel_card_of_isotopy_events`: the count for an isotopy of links.
-/

open Set
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Moves

/-- Smooth bumps of every radius exist.  This and the next lemma restate `Diagram.exists_isBumpAt`
and `Diagram.exists_isProjectionOf_of_isGeneric` over the files of the events alone, without the
proof of Reidemeister's theorem that comes with these. -/
theorem exists_bump (x : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ χ, Diagram.IsBumpAt χ x ρ :=
  let f : ContDiffBump x := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  ⟨f, f.contDiff, fun _ => ⟨f.nonneg, f.le_one⟩, fun _ hy => f.one_of_mem_closedBall hy,
    fun _ hy => f.zero_of_le_dist (not_lt.1 hy)⟩

/-- A link with generic vertical projection has a diagram. -/
theorem exists_diagram_of_isGeneric
    {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : Reidemeister.IsGeneric (2 * Real.pi) fun i t => Diagram.vertProj (L i t)) :
    ∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf L := by
  obtain ⟨L', D, hL', hD⟩ := Diagram.exists_isProjectionOf_of_isGenericOn (c := fun i => L i)
    (fun i => L.contDiff i) (fun i => L.periodic i) (fun i τ => L.deriv_ne_zero i τ)
    (fun i j σ τ hστ => L.injective hστ) (h.isGenericOn _)
  exact ⟨D, Knot.Link.ext hL' ▸ hD⟩

/-- **Counting along finitely many events.**  Let `r m` be relations, `r m d d'` meaning that `d'`
is reached from `d` in at most `m` steps: `r` composes additively and grows with `m`.  If between
events objects are related with count `0` and across one event with count `1`, then the objects at
the two ends are related with count the number of events. -/
theorem rel_card_of_finite_events {α : Type*} {r : ℕ → α → α → Prop}
    (htrans : ∀ {m m' x y z}, r m x y → r m' y z → r (m + m') x z)
    (hmono : ∀ {m m' x y}, m ≤ m' → r m x y → r m' x y)
    (D : ℝ → α → Prop) {E : Set ℝ} (hE : E.Finite) {a b : ℝ}
    (hex : ∀ t, a ≤ t → t ≤ b → t ∉ E → ∃ d, D t d)
    (hstable : ∀ s t, a ≤ s → s ≤ t → t ≤ b → (∀ u, s ≤ u → u ≤ t → u ∉ E) →
      ∀ d d', D s d → D t d' → r 0 d d')
    (hevent : ∀ e ∈ E, a < e → e < b → ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
      ∀ d d', D s d → D t d' → r 1 d d')
    (hab : a ≤ b) (ha : a ∉ E) (hb : b ∉ E) :
    ∀ d d', D a d → D b d' → r hE.toFinset.card d d' := by
  classical
  let ev : ℝ → Finset ℝ := fun s => hE.toFinset.filter fun e => s < e ∧ e < b
  have hev : ∀ s e, e ∈ ev s ↔ e ∈ E ∧ s < e ∧ e < b := by
    intro s e
    simp [ev]
  suffices key : ∀ n : ℕ, ∀ s, a ≤ s → s ≤ b → s ∉ E → (ev s).card = n →
      ∀ d d', D s d → D b d' → r n d d' by
    exact fun d d' hd hd' =>
      hmono (Finset.card_filter_le _ _) (key _ a le_rfl hab ha rfl d d' hd hd')
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s has hsb hs hn d d' hd hd'
  rcases (ev s).eq_empty_or_nonempty with hempty | hne
  · refine hmono (Nat.zero_le n) (hstable s b has hsb le_rfl (fun u hu₁ hu₂ huE => ?_) d d' hd hd')
    rcases hu₁.eq_or_lt with rfl | hu₁
    · exact hs huE
    rcases hu₂.eq_or_lt with rfl | hu₂
    · exact hb huE
    have := (hev s u).2 ⟨huE, hu₁, hu₂⟩
    simp [hempty] at this
  · set e := (ev s).min' hne with he
    have heev : e ∈ ev s := Finset.min'_mem _ hne
    obtain ⟨heE, hse, heb⟩ := (hev s e).1 heev
    have hmin : ∀ u ∈ E, s < u → u < b → e ≤ u := fun u hu h₁ h₂ =>
      Finset.min'_le _ u ((hev s u).2 ⟨hu, h₁, h₂⟩)
    obtain ⟨δ, hδ, hδe⟩ := hevent e heE (has.trans_lt hse) heb
    -- the times next to `e` are taken before the next event and inside the window of `e`
    obtain ⟨s₁, hs₁, hs₁e⟩ := exists_between (max_lt hse (show e - δ < e by linarith))
    obtain ⟨hss₁, hs₁δ⟩ := max_lt_iff.1 hs₁
    have hwin : ∃ t₁, e < t₁ ∧ t₁ < e + δ ∧ t₁ < b ∧ t₁ ∉ E := by
      obtain ⟨t, ht, htE⟩ :=
          (Ioo_infinite (lt_min heb (show e < e + δ by linarith))).exists_notMem_finset
        hE.toFinset
      obtain ⟨h₁, h₂⟩ := ht
      exact ⟨t, h₁, h₂.trans_le (min_le_right _ _), h₂.trans_le (min_le_left _ _),
        fun h => htE (hE.mem_toFinset.2 h)⟩
    obtain ⟨t₁, het₁, ht₁δ, ht₁b, ht₁E⟩ := hwin
    have hfree : ∀ u, s ≤ u → u ≤ s₁ → u ∉ E := by
      intro u hu₁ hu₂ huE
      rcases hu₁.eq_or_lt with rfl | hu₁
      · exact hs huE
      have := hmin u huE hu₁ (hu₂.trans_lt (hs₁e.trans heb))
      linarith
    obtain ⟨d₁, hd₁⟩ := hex s₁ (has.trans hss₁.le) (hs₁e.trans heb).le (hfree s₁ hss₁.le le_rfl)
    obtain ⟨d₂, hd₂⟩ := hex t₁ (has.trans (hse.trans het₁).le) ht₁b.le ht₁E
    have h₁ := hstable s s₁ has hss₁.le (hs₁e.trans heb).le hfree d d₁ hd hd₁
    have h₂ := hδe s₁ t₁ hs₁δ hs₁e het₁ ht₁δ d₁ d₂ hd₁ hd₂
    have hlt : (ev t₁).card < n := hn ▸ Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset fun u hu => by
          obtain ⟨q₁, q₂, q₃⟩ := (hev t₁ u).1 hu
          exact (hev s u).2 ⟨q₁, (hse.trans het₁).trans q₂, q₃⟩).2
        ⟨e, heev, fun h => (((hev t₁ e).1 h).2.1.trans het₁).false⟩)
    have h₃ := ih _ hlt t₁ (has.trans (hse.trans het₁).le) ht₁b.le ht₁E rfl d₂ d' hd₂ hd'
    exact hmono (by omega) (htrans h₁ (htrans h₂ h₃))

variable {n : ℕ}

/-- **One event, one move.**  Let the vertical projection of a jointly smooth family of links have
an event at the time `e`: a nondegenerate cusp, tangency or triple point.  Then the diagrams
shortly before and shortly after `e` differ by one Reidemeister move up to isotopy of the
plane. -/
theorem exists_forall_reidemeisterStep_of_isEventTimeAt
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (he : Diagram.IsEventTimeAt (fun u i t => Diagram.vertProj (F u i t)) e x) :
    ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
      ∀ D D' : Diagram.PlaneDiagram n, D.IsProjectionOf (F s) → D'.IsProjectionOf (F t) →
        D.ReidemeisterStep D' := by
  -- the move between the diagram before the event and the hybrid diagram
  have hmove : ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, Diagram.IsBumpAt χ x ρ → ∃ δ > 0, ∀ s t,
      e - δ < s → s < e → e < t → t < e + δ →
      ∀ (G : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D H : Diagram.PlaneDiagram n),
        (∀ j τ, G j τ = F (s + (t - s) * χ (Diagram.vertProj (F e j τ))) j τ) →
        D.IsProjectionOf (F s) → H.IsProjectionOf G →
        (∀ j τ, Diagram.vertProj (F e j τ) ∉ Metric.ball x ρ → (H.IsOver j τ ↔ D.IsOver j τ)) →
        D.IsReidemeisterMove H := by
    rcases id he with ⟨i, t₀, hc, rfl⟩ | ⟨i, j, s₀, t₀, ht, rfl⟩ |
      ⟨i, j, k, s₀, t₀, r₀, ht, rfl⟩
    · obtain ⟨ρ₀, hρ₀, h⟩ := hc.exists_isOmega1 F hF
      refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' χ hχ => ?_⟩
      obtain ⟨δ, hδ, h⟩ := h ρ hρ hρ' χ hχ
      exact ⟨δ, hδ, fun s t h₁ h₂ h₃ h₄ G D H hG hD hH ho =>
        Or.inl (h s t h₁ h₂ h₃ h₄ G D H hG hD hH ho)⟩
    · obtain ⟨ρ₀, hρ₀, h⟩ := ht.exists_isOmega2 F hF
      refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' χ hχ => ?_⟩
      obtain ⟨δ, hδ, h⟩ := h ρ hρ hρ' χ hχ
      exact ⟨δ, hδ, fun s t h₁ h₂ h₃ h₄ G D H hG hD hH ho =>
        Or.inr (Or.inl (h s t h₁ h₂ h₃ h₄ G D H hG hD hH ho))⟩
    · obtain ⟨i', j', k', s', t', r', ht', h12, h23, hpt⟩ := ht.exists_height_lt
      obtain ⟨ρ₀, hρ₀, h⟩ := ht'.exists_isForwardMove F hF h12 h23
      refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' χ hχ => ?_⟩
      beta_reduce at hχ ⊢
      rw [← hpt] at hχ ⊢
      obtain ⟨δ, hδ, h⟩ := h ρ hρ hρ' χ hχ
      exact ⟨δ, hδ, fun s t h₁ h₂ h₃ h₄ G D H hG hD hH ho =>
        (h s t h₁ h₂ h₃ h₄ G D H hG hD hH ho).isReidemeisterMove⟩
  obtain ⟨ρ₁, hρ₁, hmove⟩ := hmove
  obtain ⟨ρ₂, hρ₂, hhyb⟩ := Diagram.exists_hybrid_numberedIsotopic F hF he
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  obtain ⟨χ, hχ⟩ := exists_bump x hρ
  obtain ⟨δ₁, hδ₁, hmove⟩ := hmove _ hρ (min_le_left _ _) χ hχ
  obtain ⟨δ₂, hδ₂, hhyb⟩ := hhyb _ hρ (min_le_right _ _) χ hχ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s t hs hse het ht D D' hD hD' => ?_⟩
  have h₁ := min_le_left δ₁ δ₂
  have h₂ := min_le_right δ₁ δ₂
  obtain ⟨G, hG, hGD⟩ := hhyb s t (by linarith) hse het (by linarith)
  obtain ⟨H, hH, hHD', hover⟩ := hGD D D' hD hD'
  exact ⟨D, H, Diagram.PlaneDiagram.PlaneIsotopic.refl D,
    hmove s t (by linarith) hse het (by linarith) G D H hG hD hH hover,
    Diagram.PlaneDiagram.NumberedIsotopic.planeIsotopic hHD'⟩

/-- **An isotopy with `N` events gives at most `N` moves.**  Let `F u` be a jointly smooth family
of links whose vertical projection is in general position on `[a, b]` outside a finite set of
times, each of which carries one event.  Let `r m` be relations on diagrams which compose
additively, grow with `m`, contain the plane isotopies at `0` and the single moves at `1`.  Then
the diagrams at the two ends are related with `m` the number of event times. -/
theorem rel_card_of_isotopy_events {r : ℕ → Diagram.PlaneDiagram n → Diagram.PlaneDiagram n → Prop}
    (htrans : ∀ {m m'} {x y z : Diagram.PlaneDiagram n}, r m x y → r m' y z → r (m + m') x z)
    (hmono : ∀ {m m'} {x y : Diagram.PlaneDiagram n}, m ≤ m' → r m x y → r m' x y)
    (hiso : ∀ {x y : Diagram.PlaneDiagram n}, x.PlaneIsotopic y → r 0 x y)
    (hstep : ∀ {x y : Diagram.PlaneDiagram n}, x.ReidemeisterStep y → r 1 x y)
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {T : Set ℝ} (hT : T.Finite)
    {a b : ℝ} (hab : a ≤ b) (ha : a ∉ T) (hb : b ∉ T)
    (hgen : ∀ u, a ≤ u → u ≤ b → u ∉ T →
      Reidemeister.IsGeneric (2 * Real.pi) fun i t => Diagram.vertProj (F u i t))
    (hev : ∀ e ∈ T, a < e → e < b →
      ∃ x, Diagram.IsEventTimeAt (fun u i t => Diagram.vertProj (F u i t)) e x)
    (D D' : Diagram.PlaneDiagram n) (hD : D.IsProjectionOf (F a))
    (hD' : D'.IsProjectionOf (F b)) :
    r hT.toFinset.card D D' := by
  refine rel_card_of_finite_events (r := r) htrans hmono (fun t d => d.IsProjectionOf (F t)) hT
    (fun t hat htb ht => exists_diagram_of_isGeneric (F t) (hgen t hat htb ht))
    ?_ ?_ hab ha hb D D' hD hD'
  · intro s t has hst htb hfree d d' hd hd'
    have hex : ∀ u, ∃ E : Diagram.PlaneDiagram n, u ∈ Icc s t → E.IsProjectionOf (F u) := by
      intro u
      by_cases hu : u ∈ Icc s t
      · obtain ⟨E, hE⟩ := exists_diagram_of_isGeneric (F u)
          (hgen u (has.trans hu.1) (hu.2.trans htb) (hfree u hu.1 hu.2))
        exact ⟨E, fun _ => hE⟩
      · exact ⟨d, fun h => absurd h hu⟩
    choose E hE using hex
    have h₁ := Diagram.numberedIsotopic_of_family F hF hst E hE
    rw [(hE s (left_mem_Icc.2 hst)).diagram_eq hd,
      (hE t (right_mem_Icc.2 hst)).diagram_eq hd'] at h₁
    exact hiso (Diagram.PlaneDiagram.NumberedIsotopic.planeIsotopic h₁)
  · intro e he hae heb
    obtain ⟨x, hx⟩ := hev e he hae heb
    obtain ⟨δ, hδ, h⟩ := exists_forall_reidemeisterStep_of_isEventTimeAt F hF hx
    exact ⟨δ, hδ, fun s t h₁ h₂ h₃ h₄ d d' hd hd' => hstep (h s t h₁ h₂ h₃ h₄ d d' hd hd')⟩

end LowDimensionalTopology.Moves
