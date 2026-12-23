/-
Properties of fine fields with numbers that are chosen before the barriers.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields

/-!
# Fine fields with a scale

The barriers of fine fields may have to be high, depending on bounds that are the same for all
heights. So we choose a large number after the neck, the ray and the field of the plug, but before
the barrier. This number and the ray are the scale of the fine fields.

## Main definitions

* `SeibergWitten.HeegaardPlug.FineScale`: what is fixed before the height of the barriers.
* `SeibergWitten.HeegaardPlug.HoldsWithScale F w A P ν ε δ Q`: the property `Q s` holds for all fine
  fields with the scale `s`, if the bound of the scale is large.

## Main results

* `SeibergWitten.HeegaardPlug.HoldsWithScale.of_isFlat`: properties that need no barriers.
* `SeibergWitten.HeegaardPlug.HoldsWithScale.finite_forall`: finitely many properties.
* `SeibergWitten.HeegaardPlug.HoldsWithScale.and`: two properties.
* `SeibergWitten.HeegaardPlug.HoldsForFineFields.holdsWithScale`: properties without the scale.
* `SeibergWitten.HeegaardPlug.HoldsWithScale.exists_scale`: each fine field has a scale.
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- What is fixed before the height of the barriers: a handle with a long ray, and a bound. -/
structure FineScale (w d : ℝ) where
  /-- The handle without a barrier. -/
  handle : Handle w d
  /-- The room on its ray. -/
  room : ℝ
  /-- The place where the field on the ray has length one. -/
  start : ℝ
  /-- The place where the barrier begins. -/
  left : ℝ
  /-- The place where the barrier ends. -/
  right : ℝ
  hasLongRay : handle.HasLongRay room start left right
  /-- A bound that is the same for all heights. -/
  bound : ℝ

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w : ℝ}

/-- The property `Q s` holds for all fine fields with the scale `s`, as in `HoldsForFineFields`, if
the bound of `s` is large. It is chosen after the field of the plug and before the barriers. -/
def HoldsWithScale (F : ∀ n, PlugField o ι a b c (thin n) T L) (w : ℝ) (A : ℕ → Set M)
    (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ : ℕ → ℝ)
    (Q : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, FineScale w d → ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop) : Prop :=
  ∀ᶠ r in 𝓝[>] 0, ∀ᶠ δ₁ in 𝓝[>] 0, ∃ l₀ d₀ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (l d : ℝ) (H : Handle w d) (a₀ a₁ b₁ : ℝ), l₀ ≤ l → d₀ ≤ d →
      ∀ hH : H.HasLongRay l a₀ a₁ b₁, H.tubeWidth = 1 / 2 →
      (∀ t, deriv H.speed t ≤ ε₀ * H.rate t) → ∀ᶠ n in atTop,
        ∀ᶠ K in atTop, ∀ᶠ α in atTop, ∀ H' : Handle w d, H.IsRaised H' a₁ b₁ →
          α ≤ ∫ t in a₁..b₁, H'.rate t → ∀ᶠ B in atTop, ∀ ℓ > 0, ∀ κ > 0, ∀ k > 0,
            ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ C in atTop, ∀ᶠ μ in 𝓝[>] 0,
              ∀ N : AlignedField (F n) (A n) H' P ν (ε n) (δ n) μ B,
                N.HasBarrier r δ₁ ℓ (F 0).scale (Sum.elim (F 0).lower (F 0).upper) κ (k * μ) C →
                  Q ⟨H, l, a₀, a₁, b₁, hH, K⟩ η N

variable {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}
  {Q Q' : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, FineScale w d → ℝ →
    AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop}

/-- **Properties that need no barriers**. -/
theorem HoldsWithScale.of_isFlat (h : ∃ l₀ d₀ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (l d : ℝ) (H : Handle w d) (a₀ a₁ b₁ : ℝ), l₀ ≤ l → d₀ ≤ d →
        ∀ hH : H.HasLongRay l a₀ a₁ b₁, H.tubeWidth = 1 / 2 →
        (∀ t, deriv H.speed t ≤ ε₀ * H.rate t) → ∀ᶠ n in atTop,
          ∀ᶠ K in atTop, ∀ᶠ α in atTop, ∀ H' : Handle w d, H.IsRaised H' a₁ b₁ →
            α ≤ ∫ t in a₁..b₁, H'.rate t → ∀ᶠ B in atTop, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ μ in 𝓝[>] 0,
              ∀ N : AlignedField (F n) (A n) H' P ν (ε n) (δ n) μ B,
                N.IsFlat (F 0).scale (Sum.elim (F 0).lower (F 0).upper) →
                  Q ⟨H, l, a₀, a₁, b₁, hH, K⟩ η N) :
    HoldsWithScale F w A P ν ε δ Q := by
  obtain ⟨l₀, d₀, ε₀, hε₀, h⟩ := h
  refine .of_forall fun r => .of_forall fun δ₁ => ⟨l₀, d₀, ε₀, hε₀, ?_⟩
  intro l d H a₀ a₁ b₁ hl hd hH hw hs
  filter_upwards [h l d H a₀ a₁ b₁ hl hd hH hw hs] with n h
  filter_upwards [h] with K h
  filter_upwards [h] with α h H' hH' hα
  filter_upwards [h H' hH' hα] with B h ℓ _ κ _ k _
  filter_upwards [h] with η h
  exact .of_forall fun C => h.mono fun μ h N hN => h N hN.1

/-- Weaker properties. -/
theorem HoldsWithScale.mono (h : HoldsWithScale F w A P ν ε δ Q)
    (hQ : ∀ {n d} {H : Handle w d} {μ B : ℝ} (s η)
      (N : AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B), Q s η N → Q' s η N) :
    HoldsWithScale F w A P ν ε δ Q' := by
  filter_upwards [h] with r h
  filter_upwards [h] with δ₁ ⟨l, d, e, he, h⟩
  refine ⟨l, d, e, he, fun L D H a₀ a₁ b₁ hL hD hH hw hs => ?_⟩
  filter_upwards [h L D H a₀ a₁ b₁ hL hD hH hw hs] with n h
  filter_upwards [h] with K h
  filter_upwards [h] with α h H' hH' hα
  filter_upwards [h H' hH' hα] with B h ℓ hℓ κ hκ k hk
  filter_upwards [h ℓ hℓ κ hκ k hk] with η h
  filter_upwards [h] with C h
  filter_upwards [h] with μ h N hN using hQ _ η N (h N hN)

/-- **Finitely many properties of fine fields** hold at once, with the same scale. -/
theorem HoldsWithScale.finite_forall {J : Type*} [Finite J]
    {Q : J → ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, FineScale w d → ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop}
    (h : ∀ j, HoldsWithScale F w A P ν ε δ (Q j)) :
    HoldsWithScale F w A P ν ε δ fun {_ _ _ _ _} s η N => ∀ j, Q j s η N := by
  filter_upwards [eventually_all.2 h] with r h
  filter_upwards [eventually_all.2 h] with δ₁ h
  choose l d e he h using h
  obtain ⟨l₀, hl⟩ := Finite.exists_le l
  obtain ⟨d₀, hd⟩ := Finite.exists_le d
  obtain ⟨e₀, he₀, he0⟩ := ((eventually_all.2 fun j => (eventually_le_nhds (he j)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨l₀, d₀, e₀, he0, fun L D H a₀ a₁ b₁ hL hD hH hw hs => ?_⟩
  have hs' (j : J) (t : ℝ) : deriv H.speed t ≤ e j * H.rate t :=
    (hs t).trans (mul_le_mul_of_nonneg_right (he₀ j)
      (by linarith [(H.isRayProfile.deriv_mem_Icc t).1, (H.isRayProfile.deriv_mem_Icc t).2]))
  filter_upwards [eventually_all.2 fun j => h j L D H a₀ a₁ b₁ ((hl j).trans hL) ((hd j).trans hD)
    hH hw (hs' j)] with n h
  filter_upwards [eventually_all.2 h] with K h
  filter_upwards [eventually_all.2 h] with α h H' hH' hα
  filter_upwards [eventually_all.2 fun j => h j H' hH' hα] with B h ℓ hℓ κ hκ k hk
  filter_upwards [eventually_all.2 fun j => h j ℓ hℓ κ hκ k hk] with η h
  filter_upwards [eventually_all.2 h] with C h
  filter_upwards [eventually_all.2 h] with μ h N hN j using h j N hN

/-- **Two properties of fine fields** hold at once, with the same scale. -/
theorem HoldsWithScale.and (h : HoldsWithScale F w A P ν ε δ Q)
    (h' : HoldsWithScale F w A P ν ε δ Q') :
    HoldsWithScale F w A P ν ε δ fun {_ _ _ _ _} s η N => Q s η N ∧ Q' s η N :=
  (finite_forall (J := Bool) (Q := fun j => Bool.rec Q' Q j) (Bool.rec h' h)).mono
    fun _ _ _ h => ⟨h true, h false⟩

/-- **Properties of fine fields** that do not depend on the scale. -/
theorem HoldsForFineFields.holdsWithScale
    {Q : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop}
    (h : HoldsForFineFields F w A P ν ε δ Q) :
    HoldsWithScale F w A P ν ε δ fun {_ _ _ _ _} _ => Q := by
  filter_upwards [h] with r h
  filter_upwards [h] with δ₁ ⟨l, d, e, he, h⟩
  exact ⟨l, d, e, he, fun L D H a₀ a₁ b₁ hL hD hH hw hs =>
    (h L D H a₀ a₁ b₁ hL hD hH hw hs).mono fun n h => .of_forall fun _ => h⟩

/-- **Each fine field has a scale**. -/
theorem HoldsWithScale.exists_scale (h : HoldsWithScale F w A P ν ε δ Q) :
    HoldsForFineFields F w A P ν ε δ fun {_ _ _ _ _} η N => ∃ s, Q s η N := by
  filter_upwards [h] with r h
  filter_upwards [h] with δ₁ ⟨l, d, e, he, h⟩
  refine ⟨l, d, e, he, fun L D H a₀ a₁ b₁ hL hD hH hw hs => ?_⟩
  filter_upwards [h L D H a₀ a₁ b₁ hL hD hH hw hs] with n h
  obtain ⟨K, h⟩ := h.exists
  filter_upwards [h] with α h H' hH' hα
  filter_upwards [h H' hH' hα] with B h ℓ hℓ κ hκ k hk
  filter_upwards [h ℓ hℓ κ hκ k hk] with η h
  filter_upwards [h] with C h
  filter_upwards [h] with μ h N hN using ⟨_, h N hN⟩

end SeibergWitten.HeegaardPlug
