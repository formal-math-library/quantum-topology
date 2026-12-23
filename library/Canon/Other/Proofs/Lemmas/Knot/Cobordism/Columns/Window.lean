import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Chart

/-!
# Windows: columns seen over their disc alone

A window is a round disc of the plane times an interval of time whose rim the slices cross
transversally, at no two points over one, and over whose closed disc the surface is regular at
the two ends. Nothing is asked outside the disc, so that windows of every point survive
coincidences in time over different places, and nothing that a small displacement could destroy:
the tangles at the ends are steadily descending, a cusp opening only upwards.

## Main definitions

* `LinkCobordism.IsSteadilyDescendingOver`: descending, and stably so;
* `LinkCobordism.Bends`: the time, with a sign, bends upwards in some direction at a point;
* `LinkCobordism.IsWindow`, with the kinds `IsIsotopyWindow`, `IsMorseWindow`, `IsFlatWindow`;
* `LinkCobordism.IsLayeredWindow`: a Morse window with its sheets in layers of height;
* `LinkCobordism.HasSmallWindows`.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- No horizontal tangent vector but zero keeps the height at the point. -/
def HasNoLevelTangent (p : SpaceTime) : Prop :=
  ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 → v.1 2 = 0 → v = 0

/-- A descending listing that stays one under small changes: near each of its points either the
projection is an immersion or the height is one and grows along the piece; at the base point of a
circle the projection is one. -/
abbrev IsSteadyListing (t : ℝ) (centre : ℝ × ℝ) (radius : ℝ) {m : ℕ} (closed : Finset (Fin m))
    (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  T.IsDescendingListing t centre radius closed γ ∧
    ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, T.HasNoVerticalTangent (γ i s, t) ∨
      (i ∈ closed → s ∈ Ioo (0 : ℝ) 1) ∧ T.HasNoLevelTangent (γ i s, t) ∧
        ∃ δ > 0, StrictMonoOn (fun u => γ i u 2) (Icc 0 1 ∩ Icc (s - δ) (s + δ))

/-- A descending tangle that stays one under small changes: it has a steady listing. -/
def IsSteadilyDescendingOver (t : ℝ) (centre : ℝ × ℝ) (radius : ℝ) (n : ℕ) : Prop :=
  ∃ (m : ℕ) (closed : Finset (Fin m)) (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)),
    closed.card = n ∧ T.IsSteadyListing t centre radius closed γ

/-- The layer of a height between finitely many levels: the number of levels below it. -/
def layer (ℓ : Finset ℝ) (z : ℝ) : ℕ := (ℓ.filter (· < z)).card

/-- A level between two heights puts the higher in a higher layer. -/
theorem layer_lt_layer {ℓ : Finset ℝ} {y z z' : ℝ} (hy : y ∈ ℓ) (h : z ≤ y) (h' : y < z') :
    layer ℓ z < layer ℓ z' :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.monotone_filter_right _
    fun _ _ hx => lt_of_lt_of_le hx (h.trans h'.le))).2
      ⟨y, Finset.mem_filter.2 ⟨hy, h'⟩, fun hm => (Finset.mem_filter.1 hm).2.not_ge h⟩)

/-- A steady listing with `n` circles of pieces each alone in its layer, from the lowest up. -/
def HasSeparateLayers (t : ℝ) (centre : ℝ × ℝ) (radius : ℝ) (n : ℕ) (ℓ : Finset ℝ) : Prop :=
  ∃ (m : ℕ) (closed : Finset (Fin m)) (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)),
    closed.card = n ∧ T.IsSteadyListing t centre radius closed γ ∧
      StrictMono fun i => layer ℓ (γ i 0 2)

/-- A steady listing of arcs in the order of their layers, two arcs, `i₀` and `i₁`, in the layer
`k` and every other alone in its own. -/
structure IsPairListing (t : ℝ) (centre : ℝ × ℝ) (radius : ℝ) (ℓ : Finset ℝ) (k : ℕ) {m : ℕ}
    (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) (i₀ i₁ : Fin m) : Prop where
  /-- They are a steady listing. -/
  steady : T.IsSteadyListing t centre radius ∅ γ
  /-- The pair are two arcs. -/
  ne : i₀ ≠ i₁
  /-- The first is in the layer. -/
  layer_fst : layer ℓ (γ i₀ 0 2) = k
  /-- The second is in the layer. -/
  layer_snd : layer ℓ (γ i₁ 0 2) = k
  /-- The listing follows the layers. -/
  layer_lt : ∀ i j, i < j →
    layer ℓ (γ i 0 2) < layer ℓ (γ j 0 2) ∨ i = i₀ ∧ j = i₁ ∨ i = i₁ ∧ j = i₀

/-- The layers at the two times about a saddle: a line of the plane misses the rim in the layer of
the saddle; at one time it separates the two arcs there, at the other each of them crosses it from
rim to rim and projects injectively. -/
def HasPairLayers (centre : ℝ × ℝ) (radius a b : ℝ) (ℓ : Finset ℝ) : Prop :=
  ∃ (k : ℕ) (v : ℝ × ℝ →L[ℝ] ℝ) (h : ℝ),
    (∀ q ∈ T.columnPiece centre radius a b,
      ((q.1 0 - centre.1) ^ 2 + (q.1 1 - centre.2) ^ 2 = radius ^ 2) →
      layer ℓ (q.1 2) = k → v (shadowPoint q) ≠ h) ∧
    ∃ τ τ', (τ = a ∧ τ' = b ∨ τ = b ∧ τ' = a) ∧
      (∃ (m : ℕ) (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) (i₀ i₁ : Fin m),
        T.IsPairListing τ centre radius ℓ k γ i₀ i₁ ∧
          (∀ s ∈ Icc (0 : ℝ) 1, h < v (γ i₀ s 0, γ i₀ s 1)) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, v (γ i₁ s 0, γ i₁ s 1) < h) ∧
      ∃ (m : ℕ) (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) (i₀ i₁ : Fin m),
        T.IsPairListing τ' centre radius ℓ k γ i₀ i₁ ∧
          ∀ i, i = i₀ ∨ i = i₁ → InjOn (fun s => (γ i s 0, γ i s 1)) (Icc 0 1) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, T.HasNoVerticalTangent (γ i s, τ')) ∧
            (v (γ i 0 0, γ i 0 1) - h) * (v (γ i 1 0, γ i 1 1) - h) < 0

/-- A window: the slices cross the rim transversally, at no two points over one, and at the two
ends the surface is regular over the closed disc. -/
structure IsWindow (centre : ℝ × ℝ) (radius a b : ℝ) : Prop where
  /-- The disc is not empty. -/
  radius_pos : 0 < radius
  /-- The time advances. -/
  lt : a < b
  /-- The interval is inside the slab. -/
  subset : Icc a b ⊆ Icc 0 1
  /-- The surface over the disc at the first time. -/
  regular_start : ∀ p ∈ T.carrier, p.2 = a → shadowPoint p ∈ roundDisc centre radius →
    ¬ T.IsCriticalPoint p
  /-- The surface over the disc at the last time. -/
  regular_end : ∀ p ∈ T.carrier, p.2 = b → shadowPoint p ∈ roundDisc centre radius →
    ¬ T.IsCriticalPoint p
  /-- The rim is crossed transversally. -/
  rim_transverse : ∀ p ∈ T.carrier, p.2 ∈ Icc a b →
    ((p.1 0 - centre.1) ^ 2 + (p.1 1 - centre.2) ^ 2 = radius ^ 2) →
    ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
      (p.1 0 - centre.1) * v.1 0 + (p.1 1 - centre.2) * v.1 1 = 0 → v = 0
  /-- No crossing lies on the rim. -/
  rim_injective : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 ∈ Icc a b →
    ((p.1 0 - centre.1) ^ 2 + (p.1 1 - centre.2) ^ 2 = radius ^ 2) →
    p.2 = q.2 → shadowPoint p = shadowPoint q → p = q

variable {T} in
/-- A steadily descending tangle is descending. -/
theorem IsSteadilyDescendingOver.isDescendingOver {t : ℝ} {centre : ℝ × ℝ} {radius : ℝ} {n : ℕ}
    (h : T.IsSteadilyDescendingOver t centre radius n) : T.IsDescendingOver t centre radius n :=
  let ⟨m, closed, γ, hn, hγ, _⟩ := h
  ⟨m, closed, γ, hn, hγ⟩

variable {T} in
/-- Pieces in separate layers descend steadily. -/
theorem HasSeparateLayers.isSteadilyDescendingOver {t : ℝ} {centre : ℝ × ℝ} {radius : ℝ} {n : ℕ}
    {ℓ : Finset ℝ} (h : T.HasSeparateLayers t centre radius n ℓ) :
    T.IsSteadilyDescendingOver t centre radius n :=
  let ⟨m, closed, γ, hn, hγ, _⟩ := h
  ⟨m, closed, γ, hn, hγ⟩

variable {T} in
/-- About a saddle the tangles at the two times descend steadily. -/
theorem HasPairLayers.isSteadilyDescendingOver {centre : ℝ × ℝ} {radius a b : ℝ} {ℓ : Finset ℝ}
    (h : T.HasPairLayers centre radius a b ℓ) : T.IsSteadilyDescendingOver a centre radius 0 ∧
      T.IsSteadilyDescendingOver b centre radius 0 := by
  obtain ⟨_, _, _, -, τ, τ', hτ, ⟨m, γ, i₀, i₁, hγ, -⟩, m', γ', j₀, j₁, hγ', -⟩ := h
  rcases hτ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨⟨m, ∅, γ, rfl, hγ.steady⟩, m', ∅, γ', rfl, hγ'.steady⟩,
    ⟨⟨m', ∅, γ', rfl, hγ'.steady⟩, m, ∅, γ, rfl, hγ.steady⟩]

/-- A window without critical points over the disc, between descending tangles of arcs. -/
structure IsIsotopyWindow (centre : ℝ × ℝ) (radius a b : ℝ) : Prop
    extends T.IsWindow centre radius a b where
  /-- The surface is regular over the disc. -/
  regular : ∀ p ∈ T.columnPiece centre radius a b, ¬ T.IsCriticalPoint p
  /-- The tangle at the first time. -/
  descending_start : T.IsSteadilyDescendingOver a centre radius 0
  /-- The tangle at the last time. -/
  descending_end : T.IsSteadilyDescendingOver b centre radius 0

/-- A window with one critical point over the disc, non-degenerate, between descending tangles,
with a circle after a minimum or before a maximum. -/
structure IsMorseWindow (centre : ℝ × ℝ) (radius a b : ℝ) : Prop
    extends T.IsWindow centre radius a b where
  /-- The critical point, with the descending tangles at the two times. -/
  exists_critical : ∃ p ∈ T.columnPiece centre radius a b, T.IsNondegenerateCriticalPoint p ∧
    (∀ q ∈ T.columnPiece centre radius a b, T.IsCriticalPoint q → q = p) ∧
    (IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
        T.IsSteadilyDescendingOver a centre radius 0 ∧
          T.IsSteadilyDescendingOver b centre radius 1 ∨
      IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p ∧
        T.IsSteadilyDescendingOver a centre radius 1 ∧
          T.IsSteadilyDescendingOver b centre radius 0 ∨
      ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
        ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p ∧
        T.IsSteadilyDescendingOver a centre radius 0 ∧ T.IsSteadilyDescendingOver b centre radius 0)

/-- A Morse window whose sheets lie in layers of height: at the two times each piece is alone in
its layer, save the two arcs of a saddle. -/
structure IsLayeredWindow (centre : ℝ × ℝ) (radius a b : ℝ) : Prop
    extends T.IsMorseWindow centre radius a b where
  /-- The levels between the sheets, and the pieces at the two times. -/
  exists_layers : ∃ ℓ : Finset ℝ, (∀ q ∈ T.columnPiece centre radius a b, q.1 2 ∉ ℓ) ∧
    ∀ p ∈ T.columnPiece centre radius a b, T.IsCriticalPoint p →
      IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
          T.HasSeparateLayers a centre radius 0 ℓ ∧ T.HasSeparateLayers b centre radius 1 ℓ ∨
        IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p ∧
          T.HasSeparateLayers a centre radius 1 ℓ ∧ T.HasSeparateLayers b centre radius 0 ℓ ∨
        ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
          ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p ∧
          T.HasPairLayers centre radius a b ℓ

/-- In a chart at the point the Hessian of `σ` times the time is positive in some direction. -/
def Bends (σ : ℝ) (p : SpaceTime) : Prop :=
  ∃ θ : SurfaceChart T.carrier, p ∈ θ.source ∧
    ∃ v, 0 < σ * fderiv ℝ (fderiv ℝ fun y => (θ.toFun y).2) (θ.inv p) v v

/-- A window inside the slab over whose disc the surface projects to the plane and the time as an
embedded surface, one arc at both times, and bends in one sense at its critical points. -/
structure IsFlatWindow (centre : ℝ × ℝ) (radius a b : ℝ) : Prop
    extends T.IsWindow centre radius a b where
  /-- The interval keeps away from the ends. -/
  inner : Icc a b ⊆ Ioo 0 1
  /-- The projection is injective. -/
  injOn : InjOn (fun p : SpaceTime => (shadowPoint p, p.2)) (T.columnPiece centre radius a b)
  /-- The projection is immersive. -/
  immersed : ∀ p ∈ T.columnPiece centre radius a b, ∀ v ∈ tangentSpan T.carrier p,
    shadowPoint v = 0 → v.2 = 0 → v = 0
  /-- At both times the slice over the disc is one arc. -/
  arc : ∀ τ ∈ ({a, b} : Set ℝ),
    Nonempty ({p ∈ T.carrier | p.2 = τ ∧ shadowPoint p ∈ roundDisc centre radius} ≃ₜ
      Icc (0 : ℝ) 1)
  /-- The time bends in one sense at all critical points: there is no death, or no birth. -/
  bends : ∃ σ : ℝ, σ ≠ 0 ∧
    ∀ p ∈ T.columnPiece centre radius a b, T.IsCriticalPoint p → T.Bends σ p

/-- Every point of the plane and time has arbitrarily small windows of one of the three kinds. -/
def HasSmallWindows : Prop :=
  ∀ x : ℝ × ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ δ > 0, ∃ (radius a b : ℝ),
    radius < δ ∧ t - δ < a ∧ b < t + δ ∧ (a < t ∨ a = 0) ∧ (t < b ∨ b = 1) ∧ t ∈ Icc a b ∧
      (T.IsIsotopyWindow x radius a b ∨ T.IsLayeredWindow x radius a b ∨
        T.IsFlatWindow x radius a b)

end Canon.LinkCobordism
