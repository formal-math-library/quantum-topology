/-
The code of the diagram of a half twist of a tangle collared at the bottom is the code of the
old diagram with one more crossing.
-/
import Canon.Lemmas.Tangle.ClosureCode
import Canon.Lemmas.Tangle.Raw.Presents
import Canon.Lemmas.Tangle.EndWord
import Canon.Lemmas.Tangle.HalfTwist

/-!
# The diagram of a half twist

A half twist of a tangle that is collared at the bottom face turns the two vertical segments over
two neighbouring places of the bottom line around each other.  The code of the diagram of the
twisted tangle is the code of the old diagram with one crossing added at the two bottom end
points.  This is shown in five parts.

* *A crossing added below a tangle.*  The relation `TangleB.IsSwapOf` between two tangles holds
  what is needed of the new tangle to read off its diagram code: the two tangles agree from a
  collar height on, and below it two strands are exchanged and cross once.
* *The half twist adds one crossing.*  The half twist of a bottom-collared tangle is such an
  exchange of two strands.
* *The marking of a diagram with one more crossing.*  A code placed on the old tangle gives the
  code with one more crossing, placed on the new tangle.
* *Exchanging two strands keeps a tangle in generic position.*
* *The diagram of a half twist.*  The two bottom end points at which the crossing is added to the
  code are the end points of the tangle at the two places that the half twist exchanges.

## Main definitions

* `TangleB.IsSwapOf`: the tangle `T'` agrees with `T` from the height `ζ` on, and below that height
  the strands of two end points are exchanged and cross once.

## Main results

* `TangleB.IsTwistOf.isSwapOf`: the half twist of a bottom-collared tangle is an exchange of the
  strands of the two end points at the places `k + 1` and `k + 2`.
* `TangleB.IsSwapOf.isMarking`: the code with one more crossing is placed on the new tangle.
* `TangleB.IsSwapOf.hasGenericProjection`: the new tangle is in generic position.
* `TangleB.RawPD.Presents.swap_of_isTwistOf`: the code of the diagram of a half twist.
-/

section SwapOf

/-!
## A crossing added below a tangle

Let `T` be a tangle all of whose end points lie on the bottom face.  Near the bottom face the
strands that end at two end points `E₀` and `E₁` may be exchanged, so that they cross once.  This
part fixes what is needed of the new tangle `T'` to read off its diagram code from the code of
`T`: the relation `TangleB.IsSwapOf`.  It is stated without reference to the way in which `T'` is
made; the half twist of `Canon.Lemmas.Tangle.ClosureGeometry` is shown to produce such a tangle in
the next part.

Main definitions of this part:

* `TangleB.IsSwapOf`: the tangle `T'` agrees with `T` from the height `ζ` on, and below that height
  the strands of the end points `E₀` and `E₁` are exchanged and cross once, over the point `X`.
-/

open Set

namespace TangleB

variable {N l : ℕ}

/-- The tangle `T'` is obtained from the tangle `T`, all of whose end points lie on the bottom
face, by exchanging the strands that end at the end points `E₀` and `E₁` below the height `ζ`.
The parametrisations are kept: the two tangles have the same height at the same parameter, they
agree to first order wherever the height is at least `ζ`, and below that height `T` moves
vertically and has no crossing.  The new tangle has one more crossing, over the point `X` of the
plane, below the height `ζ`: there the strand of `E₀`, at its parameter `τ₀`, meets the strand of
`E₁`, at its parameter `τ₁`, and it passes in front if `front` is true.  Between its end point and
the new crossing each of the two strands stays below the height `ζ`. -/
structure IsSwapOf (T' T : TangleB N l) (ζ : ℝ) (X : ℝ × ℝ) (E₀ E₁ : Fin N × Bool) (τ₀ τ₁ : ℝ)
    (front : Bool) : Prop where
  /-- The two tangles have the same height at the same parameter. -/
  height_eq : ∀ x t, (T'.curve x t).2.2 = (T.curve x t).2.2
  /-- The two tangles have the same vertical velocity at the same parameter. -/
  deriv_height_eq : ∀ x t, (deriv (T'.curve x) t).2.2 = (deriv (T.curve x) t).2.2
  /-- From the height `ζ` on the two tangles have the same points. -/
  curve_eq : ∀ x t, ζ ≤ (T.curve x t).2.2 → T'.curve x t = T.curve x t
  /-- From the height `ζ` on the two tangles have the same velocities. -/
  deriv_eq : ∀ x t, ζ ≤ (T.curve x t).2.2 → deriv (T'.curve x) t = deriv (T.curve x) t
  /-- Below the height `ζ` the arcs of `T` are nowhere horizontal. -/
  low_deriv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 < ζ → (deriv (T.arc i) t).2.2 ≠ 0
  /-- The closed components stay above the height `ζ`. -/
  circle_high : ∀ j t, ζ ≤ (T.circle j t).2.2
  /-- All end points lie on the bottom face. -/
  ends_bottom : ∀ e, (T.endPoint e).2.2 = 0
  /-- The crossings of `T` lie at the height `ζ` or above. -/
  crossings_high : ∀ q ∈ T.crossings, ζ ≤ q.2
  /-- The new tangle has exactly one more crossing. -/
  crossings_eq : T'.crossings = insert X T.crossings
  /-- The new crossing lies below the height `ζ`. -/
  X_low : X.2 < ζ
  /-- The two end points are different. -/
  ne : E₀ ≠ E₁
  /-- The strand of `E₀` now ends where the strand of `E₁` ended. -/
  endPoint_left : T'.endPoint E₀ = T.endPoint E₁
  /-- The strand of `E₁` now ends where the strand of `E₀` ended. -/
  endPoint_right : T'.endPoint E₁ = T.endPoint E₀
  /-- The other end points are not moved. -/
  endPoint_of_ne : ∀ e, e ≠ E₀ → e ≠ E₁ → T'.endPoint e = T.endPoint e
  /-- The parameter of the new crossing on the strand of `E₀`. -/
  mem₀ : τ₀ ∈ Ioo (0 : ℝ) 1
  /-- The parameter of the new crossing on the strand of `E₁`. -/
  mem₁ : τ₁ ∈ Ioo (0 : ℝ) 1
  /-- The strand of `E₀` passes over `X` at the parameter `τ₀`. -/
  proj₀ : proj (T'.arc E₀.1 τ₀) = X
  /-- The strand of `E₁` passes over `X` at the parameter `τ₁`. -/
  proj₁ : proj (T'.arc E₁.1 τ₁) = X
  /-- The new tangle passes over `X` at these two parameters only. -/
  over_X : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, proj (T'.arc i t) = X →
    (i = E₀.1 ∧ t = τ₀) ∨ (i = E₁.1 ∧ t = τ₁)
  /-- The two branches over `X` have different depths. -/
  depth_ne : (T'.arc E₀.1 τ₀).2.1 ≠ (T'.arc E₁.1 τ₁).2.1
  /-- The strand of `E₀` is in front at the new crossing exactly when `front` is true. -/
  depth_lt : (T'.arc E₀.1 τ₀).2.1 < (T'.arc E₁.1 τ₁).2.1 ↔ front = true
  /-- The two branches over `X` are transversal in the projection. -/
  det_ne : det2 (proj (deriv (T'.arc E₁.1) τ₁)) (proj (deriv (T'.arc E₀.1) τ₀)) ≠ 0
  /-- The projected velocity of the strand of `E₀` at the new crossing points to the left of that
  of the strand of `E₁` exactly when the two strands are directed alike with respect to their end
  points: both start there or both end there. -/
  det_pos : 0 < det2 (proj (deriv (T'.arc E₁.1) τ₁)) (proj (deriv (T'.arc E₀.1) τ₀)) ↔
    E₀.2 = E₁.2
  /-- Between its end point and the new crossing the strand of `E₀` stays below the height `ζ`. -/
  low₀ : ∀ t ∈ Icc (0 : ℝ) 1, (E₀.2 = false ∧ t ≤ τ₀) ∨ (E₀.2 = true ∧ τ₀ ≤ t) →
    (T.arc E₀.1 t).2.2 < ζ
  /-- Between its end point and the new crossing the strand of `E₁` stays below the height `ζ`. -/
  low₁ : ∀ t ∈ Icc (0 : ℝ) 1, (E₁.2 = false ∧ t ≤ τ₁) ∨ (E₁.2 = true ∧ τ₁ ≤ t) →
    (T.arc E₁.1 t).2.2 < ζ
  /-- The new crossing lies in the half of the arc of `E₀` that contains `E₀`. -/
  side₀ : (E₀.2 = false ∧ τ₀ < 1 / 2) ∨ (E₀.2 = true ∧ 1 / 2 < τ₀)
  /-- The new crossing lies in the half of the arc of `E₁` that contains `E₁`. -/
  side₁ : (E₁.2 = false ∧ τ₁ < 1 / 2) ∨ (E₁.2 = true ∧ 1 / 2 < τ₁)

variable {T T' : TangleB N l} {ζ : ℝ} {X : ℝ × ℝ} {E₀ E₁ : Fin N × Bool} {τ₀ τ₁ : ℝ} {front : Bool}

/-- A point of the new tangle over a crossing of its diagram lies over a crossing of the diagram
of the old tangle, at the same parameter, or it is one of the two points over the new crossing. -/
theorem IsSwapOf.cross (h : T'.IsSwapOf T ζ X E₀ E₁ τ₀ τ₁ front) (x : Fin N ⊕ Fin l) (t : ℝ)
    (ht : ∀ i, x = Sum.inl i → t ∈ Icc (0 : ℝ) 1) (hx : proj (T'.curve x t) ∈ T'.crossings) :
    proj (T.curve x t) ∈ T.crossings ∨ (x = Sum.inl E₀.1 ∧ t = τ₀) ∨
      (x = Sum.inl E₁.1 ∧ t = τ₁) := by
  rw [h.crossings_eq] at hx
  by_cases hz : ζ ≤ (T.curve x t).2.2
  · left
    rw [h.curve_eq x t hz] at hx
    rcases hx with hx | hx
    · exfalso
      have h1 : (proj (T.curve x t)).2 = X.2 := by rw [hx]
      have h2 : (proj (T.curve x t)).2 = (T.curve x t).2.2 := rfl
      linarith [h.X_low]
    · exact hx
  · right
    rw [not_le] at hz
    rcases hx with hx | hx
    · rcases x with i | j
      · rcases h.over_X i t (ht i rfl) hx with h1 | h1
        · exact Or.inl ⟨by rw [h1.1], h1.2⟩
        · exact Or.inr ⟨by rw [h1.1], h1.2⟩
      · exact absurd (h.circle_high j t) (not_le.2 hz)
    · exfalso
      have h1 := h.crossings_high _ hx
      have h2 : (proj (T'.curve x t)).2 = (T.curve x t).2.2 := h.height_eq x t
      linarith

/-- The crossings of the old tangle are crossings of the new one. -/
theorem IsSwapOf.crossings_subset (h : T'.IsSwapOf T ζ X E₀ E₁ τ₀ τ₁ front) :
    T.crossings ⊆ T'.crossings := by
  rw [h.crossings_eq]
  exact subset_insert _ _

/-- The new crossing is not a crossing of the old tangle. -/
theorem IsSwapOf.X_notMem (h : T'.IsSwapOf T ζ X E₀ E₁ τ₀ τ₁ front) : X ∉ T.crossings :=
  fun hX => absurd (h.crossings_high X hX) (not_le.2 h.X_low)

end TangleB


end SwapOf

section TwistSwapOf

/-!
## The half twist adds one crossing

A tangle that is collared at the bottom face consists, below the collar height `ζ`, of vertical
segments over the places `1, …, 2 N`.  The half twist about the vertical axis through the point
`k + 3 / 2` turns the two segments over the places `k + 1` and `k + 2` around each other, and
leaves the others alone.  In the projection the two turned pieces cross once, at the height
`3 ζ / 4`, where the plane has been turned by a right angle.  This part shows that the twisted
tangle is obtained from the given one by an exchange of two strands in the sense of
`TangleB.IsSwapOf`.

Main results of this part:

* `TangleB.IsBottomCollared.exists_param`: the parameter at which the strand of an end point
  reaches the height `3 ζ / 4`.
* `TangleB.twistMap_place_fst_eq`: the half twist carries two vertical lines over places over one
  point of the plane only at the height `3 ζ / 4`, and then they are the two lines it exchanges.
* `TangleB.IsTwistOf.isSwapOf`: the half twist of a bottom-collared tangle is an exchange of the
  strands of the two end points at the places `k + 1` and `k + 2`.
-/

open Set Filter
open scoped Topology

namespace TangleB

variable {N l : ℕ} {T T' : TangleB N l} {η ζ : ℝ} {k : ℕ} {front : Bool}

/-! ### The slab below the collar height -/

/-- A point of an arc of a bottom-collared tangle below the collar height lies in the plane
`y = 0`, on the vertical line over one of the places. -/
theorem IsBottomCollared.arc_eq_of_lt (hT : T.IsBottomCollared η ζ) (i : Fin N) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : (T.arc i t).2.2 < ζ) :
    ∃ m : ℕ, m < 2 * N ∧ T.arc i t = ((m : ℝ) + 1, 0, (T.arc i t).2.2) := by
  obtain ⟨-, -, -, -, hends, hmid, -, hstart, hend⟩ := hT
  obtain ⟨p, q, hp, hq, h0, h1⟩ := hends i
  rcases lt_or_ge t η with h | h
  · obtain ⟨hx, hy, -⟩ := hstart i t ⟨ht.1, h.le⟩ hz.le
    refine ⟨p, hp, Prod.ext ?_ (Prod.ext hy rfl)⟩
    rw [hx, h0]
  · rcases lt_or_ge (1 - η) t with h' | h'
    · obtain ⟨hx, hy, -⟩ := hend i t ⟨h'.le, ht.2⟩ hz.le
      refine ⟨q, hq, Prod.ext ?_ (Prod.ext hy rfl)⟩
      rw [hx, h1]
    · exact absurd (hmid i t ⟨h, h'⟩) (not_le.2 hz)

/-- A point of a bottom-collared tangle below the collar height lies in the plane `y = 0`, on
the vertical line over one of the places. -/
theorem IsBottomCollared.eq_of_mem_carrier_of_lt (hT : T.IsBottomCollared η ζ) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ T.carrier) (hz : p.2.2 < ζ) :
    ∃ m : ℕ, m < 2 * N ∧ p = ((m : ℝ) + 1, 0, p.2.2) := by
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    exact hT.arc_eq_of_lt i ht hz
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact absurd (hT.2.2.2.2.2.2.1 j t) (not_le.2 hz)

/-- Below the collar height the arcs of a bottom-collared tangle are nowhere horizontal. -/
theorem IsBottomCollared.deriv_ne_zero_of_lt (hT : T.IsBottomCollared η ζ) (i : Fin N) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : (T.arc i t).2.2 < ζ) : (deriv (T.arc i) t).2.2 ≠ 0 := by
  obtain ⟨-, -, -, -, -, hmid, -, hstart, hend⟩ := hT
  rcases lt_or_ge t η with h | h
  · exact (hstart i t ⟨ht.1, h.le⟩ hz.le).2.2.ne'
  · rcases lt_or_ge (1 - η) t with h' | h'
    · exact (hend i t ⟨h'.le, ht.2⟩ hz.le).2.2.ne
    · exact absurd (hmid i t ⟨h, h'⟩) (not_le.2 hz)

/-- The diagram of a bottom-collared tangle has no crossing below the collar height. -/
theorem IsBottomCollared.le_snd_of_mem_crossings (hT : T.IsBottomCollared η ζ) {q : ℝ × ℝ}
    (hq : q ∈ T.crossings) : ζ ≤ q.2 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨p, hp, p', hp', hne, h1, h2⟩ := hq
  have hz : p.2.2 = q.2 := by rw [← h1]; rfl
  have hz' : p'.2.2 = q.2 := by rw [← h2]; rfl
  have hx : p.1 = q.1 := by rw [← h1]; rfl
  have hx' : p'.1 = q.1 := by rw [← h2]; rfl
  obtain ⟨m, -, hm⟩ := hT.eq_of_mem_carrier_of_lt hp (hz.trans_lt hlt)
  obtain ⟨m', -, hm'⟩ := hT.eq_of_mem_carrier_of_lt hp' (hz'.trans_lt hlt)
  have hy : p.2.1 = 0 := congrArg (fun x => x.2.1) hm
  have hy' : p'.2.1 = 0 := congrArg (fun x => x.2.1) hm'
  exact hne (Prod.ext (hx.trans hx'.symm) (Prod.ext (hy.trans hy'.symm) (hz.trans hz'.symm)))

/-! ### The parameter of the new crossing on a strand -/

/-- On the initial piece of an arc of a bottom-collared tangle the height `3 ζ / 4` is reached at
a parameter `τ`; up to `τ` the arc stays below the collar height, and near `τ` it runs up the
vertical line over its initial point. -/
theorem IsBottomCollared.exists_param_start (hT : T.IsBottomCollared η ζ) (i : Fin N) :
    ∃ τ ∈ Ioo (0 : ℝ) η, T.arc i τ = ((T.arc i 0).1, 0, 3 * ζ / 4) ∧
      (∀ t ∈ Icc (0 : ℝ) τ, (T.arc i t).2.2 < ζ) ∧ 0 < (deriv (T.arc i) τ).2.2 ∧
      ∀ᶠ t in 𝓝 τ, T.arc i t = ((T.arc i 0).1, 0, (T.arc i t).2.2) := by
  obtain ⟨hη, hη', hζ, -, hends, hmid, -, hstart, -⟩ := hT
  obtain ⟨p, q, -, -, h0, -⟩ := hends i
  have hc : Continuous fun t => (T.arc i t).2.2 :=
    continuous_snd.comp (continuous_snd.comp (T.arc_contDiff i).continuous)
  have hz0 : (T.arc i 0).2.2 = 0 := by rw [h0]
  have hzη : ζ ≤ (T.arc i η).2.2 := hmid i η ⟨le_rfl, by linarith⟩
  have key : ∀ t ∈ Icc (0 : ℝ) η, (T.arc i t).2.2 = 3 * ζ / 4 →
      T.arc i t = ((T.arc i 0).1, 0, 3 * ζ / 4) := by
    intro t ht hz
    obtain ⟨hx, hy, -⟩ := hstart i t ht (by linarith)
    exact Prod.ext hx (Prod.ext hy hz)
  obtain ⟨τ, hτ, hzτ⟩ := intermediate_value_Icc hη.le hc.continuousOn
    (show 3 * ζ / 4 ∈ Icc ((T.arc i 0).2.2) ((T.arc i η).2.2) from
      ⟨by linarith, by linarith⟩)
  have hzτ : (T.arc i τ).2.2 = 3 * ζ / 4 := hzτ
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    linarith
  have hτη : τ ≠ η := by
    rintro rfl
    linarith
  have hτ' : τ ∈ Ioo (0 : ℝ) η := ⟨lt_of_le_of_ne hτ.1 (Ne.symm hτ0), lt_of_le_of_ne hτ.2 hτη⟩
  refine ⟨τ, hτ', key τ hτ hzτ, ?_, (hstart i τ hτ (by linarith)).2.2, ?_⟩
  · intro t ht
    by_contra hge
    rw [not_lt] at hge
    obtain ⟨τ', hτ'', hzτ'⟩ := intermediate_value_Icc ht.1 hc.continuousOn
      (show 3 * ζ / 4 ∈ Icc ((T.arc i 0).2.2) ((T.arc i t).2.2) from
        ⟨by linarith, by linarith⟩)
    have hm : τ' ∈ Icc (0 : ℝ) η := ⟨hτ''.1, by linarith [hτ''.2, ht.2, hτ.2]⟩
    have h3 := (T.arc_injective i i τ' ⟨hm.1, by linarith [hm.2]⟩ τ ⟨hτ.1, by linarith [hτ.2]⟩
      ((key τ' hm hzτ').trans (key τ hτ hzτ).symm)).2
    have h4 : t = τ := le_antisymm ht.2 (h3 ▸ hτ''.2)
    rw [h4] at hge
    linarith
  · have h1 : ∀ᶠ t in 𝓝 τ, t ∈ Ioo (0 : ℝ) η := Ioo_mem_nhds hτ'.1 hτ'.2
    have h2 : ∀ᶠ t in 𝓝 τ, (T.arc i t).2.2 < ζ :=
      hc.continuousAt.eventually_lt continuousAt_const
        (show (T.arc i τ).2.2 < ζ by rw [hzτ]; linarith)
    filter_upwards [h1, h2] with t ht hz
    obtain ⟨hx, hy, -⟩ := hstart i t ⟨ht.1.le, ht.2.le⟩ hz.le
    exact Prod.ext hx (Prod.ext hy rfl)

/-- On the final piece of an arc of a bottom-collared tangle the height `3 ζ / 4` is reached at
a parameter `τ`; from `τ` on the arc stays below the collar height, and near `τ` it runs down the
vertical line over its final point. -/
theorem IsBottomCollared.exists_param_end (hT : T.IsBottomCollared η ζ) (i : Fin N) :
    ∃ τ ∈ Ioo (1 - η) (1 : ℝ), T.arc i τ = ((T.arc i 1).1, 0, 3 * ζ / 4) ∧
      (∀ t ∈ Icc τ (1 : ℝ), (T.arc i t).2.2 < ζ) ∧ (deriv (T.arc i) τ).2.2 < 0 ∧
      ∀ᶠ t in 𝓝 τ, T.arc i t = ((T.arc i 1).1, 0, (T.arc i t).2.2) := by
  obtain ⟨hη, hη', hζ, -, hends, hmid, -, -, hend⟩ := hT
  obtain ⟨p, q, -, -, -, h1⟩ := hends i
  have hc : Continuous fun t => (T.arc i t).2.2 :=
    continuous_snd.comp (continuous_snd.comp (T.arc_contDiff i).continuous)
  have hz1 : (T.arc i 1).2.2 = 0 := by rw [h1]
  have hzη : ζ ≤ (T.arc i (1 - η)).2.2 := hmid i (1 - η) ⟨by linarith, le_rfl⟩
  have key : ∀ t ∈ Icc (1 - η) (1 : ℝ), (T.arc i t).2.2 = 3 * ζ / 4 →
      T.arc i t = ((T.arc i 1).1, 0, 3 * ζ / 4) := by
    intro t ht hz
    obtain ⟨hx, hy, -⟩ := hend i t ht (by linarith)
    exact Prod.ext hx (Prod.ext hy hz)
  obtain ⟨τ, hτ, hzτ⟩ := intermediate_value_Icc' (by linarith : 1 - η ≤ 1) hc.continuousOn
    (show 3 * ζ / 4 ∈ Icc ((T.arc i 1).2.2) ((T.arc i (1 - η)).2.2) from
      ⟨by linarith, by linarith⟩)
  have hzτ : (T.arc i τ).2.2 = 3 * ζ / 4 := hzτ
  have hτ1 : τ ≠ 1 := by
    rintro rfl
    linarith
  have hτη : τ ≠ 1 - η := by
    rintro rfl
    linarith
  have hτ' : τ ∈ Ioo (1 - η) (1 : ℝ) :=
    ⟨lt_of_le_of_ne hτ.1 (Ne.symm hτη), lt_of_le_of_ne hτ.2 hτ1⟩
  refine ⟨τ, hτ', key τ hτ hzτ, ?_, (hend i τ hτ (by linarith)).2.2, ?_⟩
  · intro t ht
    by_contra hge
    rw [not_lt] at hge
    obtain ⟨τ', hτ'', hzτ'⟩ := intermediate_value_Icc' ht.2 hc.continuousOn
      (show 3 * ζ / 4 ∈ Icc ((T.arc i 1).2.2) ((T.arc i t).2.2) from
        ⟨by linarith, by linarith⟩)
    have hm : τ' ∈ Icc (1 - η) (1 : ℝ) := ⟨by linarith [hτ''.1, ht.1, hτ.1], hτ''.2⟩
    have h3 := (T.arc_injective i i τ' ⟨by linarith [hm.1], hm.2⟩ τ ⟨by linarith [hτ.1], hτ.2⟩
      ((key τ' hm hzτ').trans (key τ hτ hzτ).symm)).2
    have h4 : t = τ := le_antisymm (h3 ▸ hτ''.1) ht.1
    rw [h4] at hge
    linarith
  · have h1 : ∀ᶠ t in 𝓝 τ, t ∈ Ioo (1 - η) (1 : ℝ) := Ioo_mem_nhds hτ'.1 hτ'.2
    have h2 : ∀ᶠ t in 𝓝 τ, (T.arc i t).2.2 < ζ :=
      hc.continuousAt.eventually_lt continuousAt_const
        (show (T.arc i τ).2.2 < ζ by rw [hzτ]; linarith)
    filter_upwards [h1, h2] with t ht hz
    obtain ⟨hx, hy, -⟩ := hend i t ⟨ht.1.le, ht.2.le⟩ hz.le
    exact Prod.ext hx (Prod.ext hy rfl)

/-- The strand of an end point of a bottom-collared tangle reaches the height `3 ζ / 4` at a
parameter `τ` in the half of its arc that contains the end point.  Between the end point and `τ`
the arc stays below the collar height; at `τ` the height increases if the arc starts at the end
point and decreases if it ends there, and near `τ` the arc runs on the vertical line over the end
point. -/
theorem IsBottomCollared.exists_param (hT : T.IsBottomCollared η ζ) (E : Fin N × Bool) :
    ∃ τ ∈ Ioo (0 : ℝ) 1, ((E.2 = false ∧ τ < 1 / 2) ∨ (E.2 = true ∧ 1 / 2 < τ)) ∧
      T.arc E.1 τ = ((T.endPoint E).1, 0, 3 * ζ / 4) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (E.2 = false ∧ t ≤ τ) ∨ (E.2 = true ∧ τ ≤ t) →
        (T.arc E.1 t).2.2 < ζ) ∧
      ((E.2 = false ∧ 0 < (deriv (T.arc E.1) τ).2.2) ∨
        (E.2 = true ∧ (deriv (T.arc E.1) τ).2.2 < 0)) ∧
      ∀ᶠ t in 𝓝 τ, T.arc E.1 t = ((T.endPoint E).1, 0, (T.arc E.1 t).2.2) := by
  obtain ⟨i, b⟩ := E
  have hη := hT.1
  have hη' := hT.2.1
  cases b
  · obtain ⟨τ, hτ, h1, h2, h3, h4⟩ := hT.exists_param_start i
    refine ⟨τ, ⟨hτ.1, by linarith [hτ.2]⟩, Or.inl ⟨rfl, by linarith [hτ.2]⟩, h1, ?_,
      Or.inl ⟨rfl, h3⟩, h4⟩
    rintro t ht (⟨-, h⟩ | ⟨h, -⟩)
    · exact h2 t ⟨ht.1, h⟩
    · exact absurd h (by simp)
  · obtain ⟨τ, hτ, h1, h2, h3, h4⟩ := hT.exists_param_end i
    refine ⟨τ, ⟨by linarith [hτ.1], hτ.2⟩, Or.inr ⟨rfl, by linarith [hτ.1]⟩, h1, ?_,
      Or.inr ⟨rfl, h3⟩, h4⟩
    rintro t ht (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by simp)
    · exact h2 t ⟨h, ht.2⟩

/-! ### The half twist on the vertical lines over the places -/

/-- The half twist at the places `k + 1` and `k + 2` fixes the vertical lines over the other
places. -/
theorem twistMap_place_of_ne (ζ s z : ℝ) {k m : ℕ} (h0 : m ≠ k) (h1 : m ≠ k + 1) :
    twistMap ((k : ℝ) + 3 / 2) ζ s ((m : ℝ) + 1, 0, z) = ((m : ℝ) + 1, 0, z) := by
  apply twistMap_of_far
  show 16 / 25 ≤ ((m : ℝ) + 1 - ((k : ℝ) + 3 / 2)) ^ 2 + (0 : ℝ) ^ 2
  rcases lt_or_gt_of_ne h0 with h | h
  · have h' : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
    nlinarith
  · have h2 : k + 2 ≤ m := by omega
    have h' : (k : ℝ) + 2 ≤ m := by exact_mod_cast h2
    nlinarith

/-- The image under the half twist of a point of the vertical line over the place `k + 1`. -/
theorem twistMap_place_left (ζ s z : ℝ) (k : ℕ) :
    twistMap ((k : ℝ) + 3 / 2) ζ s ((k : ℝ) + 1, 0, z) =
      ((k : ℝ) + 3 / 2 - Real.cos (s * Real.pi * twistProfile ζ z) / 2,
        -Real.sin (s * Real.pi * twistProfile ζ z) / 2, z) := by
  have h := twistMap_left ((k : ℝ) + 3 / 2) ζ s z
  have e : (k : ℝ) + 3 / 2 - 1 / 2 = (k : ℝ) + 1 := by ring
  rwa [e] at h

/-- The image under the half twist of a point of the vertical line over the place `k + 2`. -/
theorem twistMap_place_right (ζ s z : ℝ) (k : ℕ) :
    twistMap ((k : ℝ) + 3 / 2) ζ s ((k : ℝ) + 2, 0, z) =
      ((k : ℝ) + 3 / 2 + Real.cos (s * Real.pi * twistProfile ζ z) / 2,
        Real.sin (s * Real.pi * twistProfile ζ z) / 2, z) := by
  have h := twistMap_right ((k : ℝ) + 3 / 2) ζ s z
  have e : (k : ℝ) + 3 / 2 + 1 / 2 = (k : ℝ) + 2 := by ring
  rwa [e] at h

/-- The half twist has turned the horizontal plane by a right angle exactly at the height
`3 ζ / 4`. -/
theorem cos_twist_eq_zero_iff (hζ : 0 < ζ) {s : ℝ} (hs : s = 1 ∨ s = -1) {z : ℝ} :
    Real.cos (s * Real.pi * twistProfile ζ z) = 0 ↔ z = 3 * ζ / 4 := by
  rw [← twistProfile_eq_half_iff hζ]
  have hc : Real.cos (s * Real.pi * twistProfile ζ z) =
      Real.cos (Real.pi * twistProfile ζ z) := by
    rcases hs with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, neg_mul, Real.cos_neg]
  rw [hc]
  have hπ := Real.pi_pos
  constructor
  · intro h
    have h0 := twistProfile_nonneg ζ z
    have h1 := twistProfile_le_one ζ z
    have hm1 : Real.pi * twistProfile ζ z ∈ Icc (0 : ℝ) Real.pi :=
      ⟨by positivity, by nlinarith⟩
    have hm2 : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith⟩
    have h2 := Real.injOn_cos hm1 hm2 (by rw [h, Real.cos_pi_div_two])
    have h3 : Real.pi * (twistProfile ζ z - 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 hπ.ne'
    · linarith
  · intro h
    have e : Real.pi * (1 / 2) = Real.pi / 2 := by ring
    rw [h, e, Real.cos_pi_div_two]

/-- The cosine of the angle of the half twist at the height `3 ζ / 4`. -/
theorem cos_twist_cross (hζ : 0 < ζ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Real.cos (s * Real.pi * twistProfile ζ (3 * ζ / 4)) = 0 :=
  (cos_twist_eq_zero_iff hζ hs).2 rfl

/-- The sine of the angle of the half twist at the height `3 ζ / 4` is the sign of the twist. -/
theorem sin_twist_cross (hζ : 0 < ζ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Real.sin (s * Real.pi * twistProfile ζ (3 * ζ / 4)) = s := by
  rw [(twistProfile_eq_half_iff hζ).2 rfl]
  rcases hs with rfl | rfl
  · have e : 1 * Real.pi * (1 / 2) = Real.pi / 2 := by ring
    rw [e, Real.sin_pi_div_two]
  · have e : -1 * Real.pi * (1 / 2) = -(Real.pi / 2) := by ring
    rw [e, Real.sin_neg, Real.sin_pi_div_two]

/-- At the height `3 ζ / 4` the half twist carries the vertical line over the place `k + 1` to
the point over the axis at the depth `-s / 2`. -/
theorem twistMap_place_left_cross (hζ : 0 < ζ) {s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℕ) :
    twistMap ((k : ℝ) + 3 / 2) ζ s ((k : ℝ) + 1, 0, 3 * ζ / 4) =
      ((k : ℝ) + 3 / 2, -s / 2, 3 * ζ / 4) := by
  rw [twistMap_place_left, cos_twist_cross hζ hs, sin_twist_cross hζ hs, zero_div, sub_zero]

/-- At the height `3 ζ / 4` the half twist carries the vertical line over the place `k + 2` to
the point over the axis at the depth `s / 2`. -/
theorem twistMap_place_right_cross (hζ : 0 < ζ) {s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℕ) :
    twistMap ((k : ℝ) + 3 / 2) ζ s ((k : ℝ) + 2, 0, 3 * ζ / 4) =
      ((k : ℝ) + 3 / 2, s / 2, 3 * ζ / 4) := by
  rw [twistMap_place_right, cos_twist_cross hζ hs, sin_twist_cross hζ hs, zero_div, add_zero]

/-- The first coordinate of the image under the half twist of a point of the vertical line over
a place: the three cases of the place `k + 1`, the place `k + 2` and the other places, which are
at least `3 / 2` away from the axis. -/
theorem twistMap_place_fst (ζ s z : ℝ) (k m : ℕ) :
    (m = k ∧ (twistMap ((k : ℝ) + 3 / 2) ζ s ((m : ℝ) + 1, 0, z)).1 =
        (k : ℝ) + 3 / 2 - Real.cos (s * Real.pi * twistProfile ζ z) / 2) ∨
    (m = k + 1 ∧ (twistMap ((k : ℝ) + 3 / 2) ζ s ((m : ℝ) + 1, 0, z)).1 =
        (k : ℝ) + 3 / 2 + Real.cos (s * Real.pi * twistProfile ζ z) / 2) ∨
    (((m : ℝ) + 1 ≤ k ∨ (k : ℝ) + 2 ≤ m) ∧
      (twistMap ((k : ℝ) + 3 / 2) ζ s ((m : ℝ) + 1, 0, z)).1 = (m : ℝ) + 1) := by
  by_cases h0 : m = k
  · subst h0
    exact Or.inl ⟨rfl, by rw [twistMap_place_left]⟩
  by_cases h1 : m = k + 1
  · subst h1
    have e : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by
      push_cast
      ring
    exact Or.inr (Or.inl ⟨rfl, by rw [e, twistMap_place_right]⟩)
  refine Or.inr (Or.inr ⟨?_, by rw [twistMap_place_of_ne ζ s z h0 h1]⟩)
  rcases lt_or_gt_of_ne h0 with h | h
  · exact Or.inl (by exact_mod_cast h)
  · have h2 : k + 2 ≤ m := by omega
    exact Or.inr (by exact_mod_cast h2)

/-- A vertical line over a place that the half twist carries over the axis at some height is one
of the two lines that it exchanges. -/
theorem eq_or_eq_of_twistMap_place_fst (ζ s z : ℝ) {k m : ℕ}
    (h : (twistMap ((k : ℝ) + 3 / 2) ζ s ((m : ℝ) + 1, 0, z)).1 = (k : ℝ) + 3 / 2) :
    m = k ∨ m = k + 1 := by
  rcases twistMap_place_fst ζ s z k m with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨h2, h3⟩
  · exact Or.inl h0
  · exact Or.inr h1
  · rw [h3] at h
    rcases h2 with h2 | h2 <;> linarith

/-- The half twist carries two different vertical lines over places over one point of the plane
only at the height `3 ζ / 4`, and then they are the two lines that it exchanges. -/
theorem twistMap_place_fst_eq (hζ : 0 < ζ) {s : ℝ} (hs : s = 1 ∨ s = -1) {k m m' : ℕ} {z : ℝ}
    (hne : m ≠ m')
    (h : (twistMap ((k : ℝ) + 3 / 2) ζ s ((m : ℝ) + 1, 0, z)).1 =
      (twistMap ((k : ℝ) + 3 / 2) ζ s ((m' : ℝ) + 1, 0, z)).1) :
    z = 3 * ζ / 4 ∧ ((m = k ∧ m' = k + 1) ∨ (m = k + 1 ∧ m' = k)) := by
  have hc1 := Real.cos_le_one (s * Real.pi * twistProfile ζ z)
  have hc2 := Real.neg_one_le_cos (s * Real.pi * twistProfile ζ z)
  rcases twistMap_place_fst ζ s z k m with ⟨h0, e⟩ | ⟨h0, e⟩ | ⟨h0, e⟩ <;>
    rcases twistMap_place_fst ζ s z k m' with ⟨h0', e'⟩ | ⟨h0', e'⟩ | ⟨h0', e'⟩ <;>
    rw [e, e'] at h
  · exact absurd (h0.trans h0'.symm) hne
  · exact ⟨(cos_twist_eq_zero_iff hζ hs).1 (by linarith), Or.inl ⟨h0, h0'⟩⟩
  · rcases h0' with h0' | h0' <;> linarith
  · exact ⟨(cos_twist_eq_zero_iff hζ hs).1 (by linarith), Or.inr ⟨h0, h0'⟩⟩
  · exact absurd (h0.trans h0'.symm) hne
  · rcases h0' with h0' | h0' <;> linarith
  · rcases h0 with h0 | h0 <;> linarith
  · rcases h0 with h0 | h0 <;> linarith
  · exact absurd (Nat.cast_injective (R := ℝ) (by linarith)) hne

/-! ### The velocity of a twisted vertical line at the crossing -/

/-- The velocity, at the height `3 ζ / 4`, of the image under the half twist of a curve that
runs on the vertical line at the distance `1 / 2` to the left of the axis. -/
theorem hasDerivAt_twist_left (hζ : 0 < ζ) {s : ℝ} (hs : s = 1 ∨ s = -1) (c : ℝ) {z : ℝ → ℝ}
    {v τ : ℝ} (hz : HasDerivAt z v τ) (hτ : z τ = 3 * ζ / 4) :
    HasDerivAt (fun t => (c - Real.cos (s * Real.pi * twistProfile ζ (z t)) / 2,
      -Real.sin (s * Real.pi * twistProfile ζ (z t)) / 2, z t))
      (-(2 * Real.pi / ζ) * v, 0, v) τ := by
  have hP : HasDerivAt (fun t => twistProfile ζ (z t)) (-4 / ζ * v) τ := by
    have h := twistProfile_hasDerivAt hζ
    rw [← hτ] at h
    exact h.comp τ hz
  have hθ := hP.const_mul (s * Real.pi)
  have hcos := hθ.cos
  have hsin := hθ.sin
  rw [hτ, sin_twist_cross hζ hs] at hcos
  rw [hτ, cos_twist_cross hζ hs] at hsin
  have hss : s * s = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  have h1 := (hcos.div_const 2).const_sub c
  have h2 : HasDerivAt (fun t => -Real.sin (s * Real.pi * twistProfile ζ (z t)) / 2)
      (-(0 * (s * Real.pi * (-4 / ζ * v))) / 2) τ := hsin.neg.div_const 2
  convert h1.prodMk (h2.prodMk hz) using 1
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show -(2 * Real.pi / ζ) * v = -(-s * (s * Real.pi * (-4 / ζ * v)) / 2)
    have e : -(-s * (s * Real.pi * (-4 / ζ * v)) / 2) = s * s * (-(2 * Real.pi / ζ) * v) := by
      ring
    rw [e, hss, one_mul]
  · show (0 : ℝ) = -(0 * (s * Real.pi * (-4 / ζ * v))) / 2
    ring

/-- The velocity, at the height `3 ζ / 4`, of the image under the half twist of a curve that
runs on the vertical line at the distance `1 / 2` to the right of the axis. -/
theorem hasDerivAt_twist_right (hζ : 0 < ζ) {s : ℝ} (hs : s = 1 ∨ s = -1) (c : ℝ) {z : ℝ → ℝ}
    {v τ : ℝ} (hz : HasDerivAt z v τ) (hτ : z τ = 3 * ζ / 4) :
    HasDerivAt (fun t => (c + Real.cos (s * Real.pi * twistProfile ζ (z t)) / 2,
      Real.sin (s * Real.pi * twistProfile ζ (z t)) / 2, z t))
      (2 * Real.pi / ζ * v, 0, v) τ := by
  have hP : HasDerivAt (fun t => twistProfile ζ (z t)) (-4 / ζ * v) τ := by
    have h := twistProfile_hasDerivAt hζ
    rw [← hτ] at h
    exact h.comp τ hz
  have hθ := hP.const_mul (s * Real.pi)
  have hcos := hθ.cos
  have hsin := hθ.sin
  rw [hτ, sin_twist_cross hζ hs] at hcos
  rw [hτ, cos_twist_cross hζ hs] at hsin
  have hss : s * s = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  have h1 := (hcos.div_const 2).const_add c
  have h2 := hsin.div_const 2
  convert h1.prodMk (h2.prodMk hz) using 1
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show 2 * Real.pi / ζ * v = -s * (s * Real.pi * (-4 / ζ * v)) / 2
    have e : -s * (s * Real.pi * (-4 / ζ * v)) / 2 = s * s * (2 * Real.pi / ζ * v) := by
      ring
    rw [e, hss, one_mul]
  · show (0 : ℝ) = 0 * (s * Real.pi * (-4 / ζ * v)) / 2
    ring

/-! ### The twisted tangle -/

/-- Every parametrisation of the twisted tangle is the image of the parametrisation of the same
component of the given tangle. -/
theorem IsTwistOf.curve_eq (h : T'.IsTwistOf T ζ k front) (x : Fin N ⊕ Fin l) (t : ℝ) :
    T'.curve x t = twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1) (T.curve x t) := by
  rcases x with i | j
  · exact h.2.2.1 i t
  · exact h.2.2.2 j t

/-- The half twist carries the points of the given tangle to points of the twisted tangle. -/
theorem IsTwistOf.twistMap_mem_carrier (h : T'.IsTwistOf T ζ k front) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ T.carrier) :
    twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1) p ∈ T'.carrier := by
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    exact Or.inl (mem_iUnion.2 ⟨i, t, ht, h.2.2.1 i t⟩)
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact Or.inr (mem_iUnion.2 ⟨j, t, h.2.2.2 j t⟩)

/-- Every point of the twisted tangle is the image of a point of the given tangle. -/
theorem IsTwistOf.exists_of_mem_carrier (h : T'.IsTwistOf T ζ k front) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ T'.carrier) :
    ∃ p₀ ∈ T.carrier, twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1) p₀ = p := by
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    exact ⟨T.arc i t, Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩), (h.2.2.1 i t).symm⟩
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact ⟨T.circle j t, Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩), (h.2.2.2 j t).symm⟩

/-- The parametrisations of the components of a tangle are differentiable. -/
theorem curve_differentiableAt (T : TangleB N l) (x : Fin N ⊕ Fin l) (t : ℝ) :
    DifferentiableAt ℝ (T.curve x) t := by
  rcases x with i | j
  · exact ((T.arc_contDiff i).differentiable (by simp)).differentiableAt
  · exact ((T.circle_contDiff j).differentiable (by simp)).differentiableAt

/-- The velocity of the twisted tangle is the image of the velocity of the given tangle under
the derivative of the half twist. -/
theorem IsTwistOf.hasDerivAt_curve (h : T'.IsTwistOf T ζ k front) (x : Fin N ⊕ Fin l) (t : ℝ) :
    HasDerivAt (T'.curve x)
      (fderiv ℝ (twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1)) (T.curve x t)
        (deriv (T.curve x) t)) t := by
  have hf := ((contDiff_twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1)).differentiable
    (by simp)).differentiableAt.hasFDerivAt (x := T.curve x t)
  have hc := hf.comp_hasDerivAt t (T.curve_differentiableAt x t).hasDerivAt
  have e : T'.curve x = twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1) ∘ T.curve x :=
    funext fun t => h.curve_eq x t
  rw [e]
  exact hc

/-- The twisted tangle has the same height as the given one at the same parameter. -/
theorem IsTwistOf.height_eq (h : T'.IsTwistOf T ζ k front) (x : Fin N ⊕ Fin l) (t : ℝ) :
    (T'.curve x t).2.2 = (T.curve x t).2.2 := by
  rw [h.curve_eq x t]
  rfl

/-- The twisted tangle has the same vertical velocity as the given one at the same parameter. -/
theorem IsTwistOf.deriv_height_eq (h : T'.IsTwistOf T ζ k front) (x : Fin N ⊕ Fin l) (t : ℝ) :
    (deriv (T'.curve x) t).2.2 = (deriv (T.curve x) t).2.2 := by
  rw [Curve.deriv_snd_snd (T'.curve_differentiableAt x t),
    Curve.deriv_snd_snd (T.curve_differentiableAt x t)]
  congr 1
  funext s
  exact h.height_eq x s

/-- From the collar height on the twisted tangle has the same points as the given one. -/
theorem IsTwistOf.curve_eq_of_le (h : T'.IsTwistOf T ζ k front) (hζ : 0 < ζ) (x : Fin N ⊕ Fin l)
    (t : ℝ) (hz : ζ ≤ (T.curve x t).2.2) : T'.curve x t = T.curve x t := by
  rw [h.curve_eq x t, twistMap_of_ge hζ _ _ hz]

/-- From the collar height on the twisted tangle has the same velocities as the given one. -/
theorem IsTwistOf.deriv_eq_of_le (h : T'.IsTwistOf T ζ k front) (hζ : 0 < ζ) (x : Fin N ⊕ Fin l)
    (t : ℝ) (hz : ζ ≤ (T.curve x t).2.2) : deriv (T'.curve x) t = deriv (T.curve x) t := by
  rw [(h.hasDerivAt_curve x t).deriv, fderiv_twistMap_of_ge hζ _ _ hz]
  rfl

/-! ### The crossings of the twisted tangle -/

/-- The diagram of the half twist of a bottom-collared tangle has the crossings of the diagram
of the given tangle and one more, over the axis of the twist at the height `3 ζ / 4`. -/
theorem IsTwistOf.crossings_eq (h : T'.IsTwistOf T ζ k front) (hT : T.IsBottomCollared η ζ)
    (hp₀ : ((k : ℝ) + 1, 0, 3 * ζ / 4) ∈ T.carrier)
    (hp₁ : ((k : ℝ) + 2, 0, 3 * ζ / 4) ∈ T.carrier) :
    T'.crossings = insert ((k : ℝ) + 3 / 2, 3 * ζ / 4) T.crossings := by
  have hζ : 0 < ζ := hT.2.2.1
  have hs := twistSign_eq_or front
  ext q
  constructor
  · rintro ⟨P, hP, P', hP', hne, h1, h2⟩
    obtain ⟨p, hp, rfl⟩ := h.exists_of_mem_carrier hP
    obtain ⟨p', hp', rfl⟩ := h.exists_of_mem_carrier hP'
    have hpp : p ≠ p' := fun e => hne (by rw [e])
    have hz : p.2.2 = q.2 := by rw [← h1]; rfl
    have hz' : p'.2.2 = q.2 := by rw [← h2]; rfl
    by_cases hq : ζ ≤ q.2
    · right
      rw [twistMap_of_ge hζ _ _ (hq.trans_eq hz.symm)] at h1
      rw [twistMap_of_ge hζ _ _ (hq.trans_eq hz'.symm)] at h2
      exact ⟨p, hp, p', hp', hpp, h1, h2⟩
    · left
      rw [not_le] at hq
      obtain ⟨m, -, hm⟩ := hT.eq_of_mem_carrier_of_lt hp (hz.trans_lt hq)
      obtain ⟨m', -, hm'⟩ := hT.eq_of_mem_carrier_of_lt hp' (hz'.trans_lt hq)
      rw [hz] at hm
      rw [hz'] at hm'
      have hmm : m ≠ m' := by
        rintro rfl
        exact hpp (hm.trans hm'.symm)
      have hfst : (twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1)
            ((m : ℝ) + 1, 0, q.2)).1 =
          (twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1) ((m' : ℝ) + 1, 0, q.2)).1 := by
        rw [← hm, ← hm']
        have e := congrArg Prod.fst (h1.trans h2.symm)
        exact e
      obtain ⟨hq2, hcase⟩ := twistMap_place_fst_eq hζ hs hmm hfst
      rw [hm, hq2] at h1
      rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [twistMap_place_left_cross hζ hs] at h1
        rw [← h1]
        rfl
      · have e : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by
          push_cast
          ring
        rw [e, twistMap_place_right_cross hζ hs] at h1
        rw [← h1]
        rfl
  · rintro (rfl | hq)
    · refine ⟨_, h.twistMap_mem_carrier hp₀, _, h.twistMap_mem_carrier hp₁, ?_, ?_, ?_⟩
      · rw [twistMap_place_left_cross hζ hs, twistMap_place_right_cross hζ hs]
        intro e
        have e' : -(if front then (1 : ℝ) else -1) / 2 = (if front then (1 : ℝ) else -1) / 2 :=
          congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
        rcases hs with hs | hs <;> rw [hs] at e' <;> norm_num at e'
      · rw [twistMap_place_left_cross hζ hs]
        rfl
      · rw [twistMap_place_right_cross hζ hs]
        rfl
    · have hge := hT.le_snd_of_mem_crossings hq
      obtain ⟨p, hp, p', hp', hne, h1, h2⟩ := hq
      have hz : p.2.2 = q.2 := by rw [← h1]; rfl
      have hz' : p'.2.2 = q.2 := by rw [← h2]; rfl
      refine ⟨_, h.twistMap_mem_carrier hp, _, h.twistMap_mem_carrier hp', ?_, ?_, ?_⟩
      · rwa [twistMap_of_ge hζ _ _ (hge.trans_eq hz.symm),
          twistMap_of_ge hζ _ _ (hge.trans_eq hz'.symm)]
      · rwa [twistMap_of_ge hζ _ _ (hge.trans_eq hz.symm)]
      · rwa [twistMap_of_ge hζ _ _ (hge.trans_eq hz'.symm)]

/-- The half twist of a bottom-collared tangle passes over the new crossing only with the two
strands that it exchanges, at the parameters at which they reach the height `3 ζ / 4`. -/
theorem IsTwistOf.eq_of_proj_arc_eq (h : T'.IsTwistOf T ζ k front) (hT : T.IsBottomCollared η ζ)
    {i₀ i₁ : Fin N} {τ₀ τ₁ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (hτ₁ : τ₁ ∈ Icc (0 : ℝ) 1)
    (harc₀ : T.arc i₀ τ₀ = ((k : ℝ) + 1, 0, 3 * ζ / 4))
    (harc₁ : T.arc i₁ τ₁ = ((k : ℝ) + 2, 0, 3 * ζ / 4)) (i : Fin N) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hX : proj (T'.arc i t) = ((k : ℝ) + 3 / 2, 3 * ζ / 4)) :
    (i = i₀ ∧ t = τ₀) ∨ (i = i₁ ∧ t = τ₁) := by
  have hζ : 0 < ζ := hT.2.2.1
  rw [h.2.2.1 i t] at hX
  have hz : (T.arc i t).2.2 = 3 * ζ / 4 := by
    have e := congrArg Prod.snd hX
    exact e
  obtain ⟨m, -, hm⟩ := hT.arc_eq_of_lt i ht (by rw [hz]; linarith)
  rw [hz] at hm
  have hx : (twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1)
      ((m : ℝ) + 1, 0, 3 * ζ / 4)).1 = (k : ℝ) + 3 / 2 := by
    rw [← hm]
    have e := congrArg Prod.fst hX
    exact e
  rcases eq_or_eq_of_twistMap_place_fst ζ _ _ hx with rfl | rfl
  · exact Or.inl (T.arc_injective i i₀ t ht τ₀ hτ₀ (hm.trans harc₀.symm))
  · have e : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by
      push_cast
      ring
    rw [e] at hm
    exact Or.inr (T.arc_injective i i₁ t ht τ₁ hτ₁ (hm.trans harc₁.symm))

/-! ### The velocities at the new crossing -/

/-- The height of an arc of a tangle has the vertical velocity as its derivative. -/
theorem hasDerivAt_arc_height (T : TangleB N l) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s => (T.arc i s).2.2) (deriv (T.arc i) t).2.2 t := by
  have hd := ((T.arc_contDiff i).differentiable (by simp)).differentiableAt (x := t)
  exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt

/-- The velocity of the twisted tangle at the new crossing, on the strand that came down the
vertical line over the place `k + 1`. -/
theorem IsTwistOf.deriv_arc_left (h : T'.IsTwistOf T ζ k front) (hζ : 0 < ζ) {i : Fin N} {τ : ℝ}
    (harc : T.arc i τ = ((k : ℝ) + 1, 0, 3 * ζ / 4))
    (hnear : ∀ᶠ t in 𝓝 τ, T.arc i t = ((k : ℝ) + 1, 0, (T.arc i t).2.2)) :
    deriv (T'.arc i) τ =
      (-(2 * Real.pi / ζ) * (deriv (T.arc i) τ).2.2, 0, (deriv (T.arc i) τ).2.2) := by
  have hz : (T.arc i τ).2.2 = 3 * ζ / 4 := by rw [harc]
  have hd := hasDerivAt_twist_left hζ (twistSign_eq_or front) ((k : ℝ) + 3 / 2)
    (T.hasDerivAt_arc_height i τ) hz
  rw [← hd.deriv]
  apply EventuallyEq.deriv_eq
  filter_upwards [hnear] with t ht
  rw [h.2.2.1 i t, ht]
  exact twistMap_place_left ζ _ _ k

/-- The velocity of the twisted tangle at the new crossing, on the strand that came down the
vertical line over the place `k + 2`. -/
theorem IsTwistOf.deriv_arc_right (h : T'.IsTwistOf T ζ k front) (hζ : 0 < ζ) {i : Fin N} {τ : ℝ}
    (harc : T.arc i τ = ((k : ℝ) + 2, 0, 3 * ζ / 4))
    (hnear : ∀ᶠ t in 𝓝 τ, T.arc i t = ((k : ℝ) + 2, 0, (T.arc i t).2.2)) :
    deriv (T'.arc i) τ =
      (2 * Real.pi / ζ * (deriv (T.arc i) τ).2.2, 0, (deriv (T.arc i) τ).2.2) := by
  have hz : (T.arc i τ).2.2 = 3 * ζ / 4 := by rw [harc]
  have hd := hasDerivAt_twist_right hζ (twistSign_eq_or front) ((k : ℝ) + 3 / 2)
    (T.hasDerivAt_arc_height i τ) hz
  rw [← hd.deriv]
  apply EventuallyEq.deriv_eq
  filter_upwards [hnear] with t ht
  rw [h.2.2.1 i t, ht]
  exact twistMap_place_right ζ _ _ k

/-! ### The half twist is an exchange of two strands -/

/-- The half twist of a bottom-collared tangle at the places `k + 1` and `k + 2` exchanges the
strands of the two end points at these places with one crossing, over the point
`(k + 3 / 2, 3 ζ / 4)`. -/
theorem IsTwistOf.isSwapOf (h : T'.IsTwistOf T ζ k front) (hT : T.IsBottomCollared η ζ)
    (hk : k + 1 < 2 * N) {E₀ E₁ : Fin N × Bool} (h₀ : T.endPoint E₀ = ((k : ℝ) + 1, 0, 0))
    (h₁ : T.endPoint E₁ = ((k : ℝ) + 2, 0, 0)) :
    ∃ τ₀ τ₁ : ℝ, T'.IsSwapOf T ζ ((k : ℝ) + 3 / 2, 3 * ζ / 4) E₀ E₁ τ₀ τ₁ front := by
  have hζ : 0 < ζ := hT.2.2.1
  have hs := twistSign_eq_or front
  obtain ⟨τ₀, hτ₀, hside₀, harc₀, hlow₀, hv₀, hnear₀⟩ := hT.exists_param E₀
  obtain ⟨τ₁, hτ₁, hside₁, harc₁, hlow₁, hv₁, hnear₁⟩ := hT.exists_param E₁
  rw [h₀] at harc₀ hnear₀
  rw [h₁] at harc₁ hnear₁
  have hm₀ : τ₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ₀
  have hm₁ : τ₁ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ₁
  -- the two points of the twisted tangle over the new crossing
  have hP₀ : T'.arc E₀.1 τ₀ = ((k : ℝ) + 3 / 2, -(if front then (1 : ℝ) else -1) / 2,
      3 * ζ / 4) := by
    rw [h.2.2.1, harc₀]
    exact twistMap_place_left_cross hζ hs k
  have hP₁ : T'.arc E₁.1 τ₁ = ((k : ℝ) + 3 / 2, (if front then (1 : ℝ) else -1) / 2,
      3 * ζ / 4) := by
    rw [h.2.2.1, harc₁]
    exact twistMap_place_right_cross hζ hs k
  -- the velocities there
  have hD₀ := h.deriv_arc_left hζ harc₀ hnear₀
  have hD₁ := h.deriv_arc_right hζ harc₁ hnear₁
  have hdet : det2 (proj (deriv (T'.arc E₁.1) τ₁)) (proj (deriv (T'.arc E₀.1) τ₀)) =
      4 * Real.pi / ζ * ((deriv (T.arc E₀.1) τ₀).2.2 * (deriv (T.arc E₁.1) τ₁).2.2) := by
    rw [hD₀, hD₁]
    simp only [det2, proj]
    ring
  have hπζ : 0 < 4 * Real.pi / ζ := by positivity
  have hne : E₀ ≠ E₁ := by
    rintro rfl
    have e : (k : ℝ) + 1 = (k : ℝ) + 2 := congrArg Prod.fst (h₀.symm.trans h₁)
    linarith
  refine ⟨τ₀, τ₁, ?_⟩
  refine
    { height_eq := h.height_eq
      deriv_height_eq := h.deriv_height_eq
      curve_eq := h.curve_eq_of_le hζ
      deriv_eq := h.deriv_eq_of_le hζ
      low_deriv := fun i t ht hz => hT.deriv_ne_zero_of_lt i ht hz
      circle_high := hT.2.2.2.2.2.2.1
      ends_bottom := ?_
      crossings_high := fun q hq => hT.le_snd_of_mem_crossings hq
      crossings_eq := h.crossings_eq hT
        (Or.inl (mem_iUnion.2 ⟨E₀.1, τ₀, hm₀, harc₀⟩))
        (Or.inl (mem_iUnion.2 ⟨E₁.1, τ₁, hm₁, harc₁⟩))
      X_low := by
        show 3 * ζ / 4 < ζ
        linarith
      ne := hne
      endPoint_left := (h.endPoint_left hζ h₀).trans h₁.symm
      endPoint_right := (h.endPoint_right hζ h₁).trans h₀.symm
      endPoint_of_ne := ?_
      mem₀ := hτ₀
      mem₁ := hτ₁
      proj₀ := by rw [hP₀]; rfl
      proj₁ := by rw [hP₁]; rfl
      over_X := fun i t ht hX => h.eq_of_proj_arc_eq hT hm₀ hm₁ harc₀ harc₁ i ht hX
      depth_ne := ?_
      depth_lt := ?_
      det_ne := ?_
      det_pos := ?_
      low₀ := hlow₀
      low₁ := hlow₁
      side₀ := hside₀
      side₁ := hside₁ }
  · -- all end points lie on the bottom face
    rintro ⟨i, b⟩
    obtain ⟨p, q, -, -, e0, e1⟩ := hT.2.2.2.2.1 i
    cases b
    · show (T.arc i 0).2.2 = 0
      rw [e0]
    · show (T.arc i 1).2.2 = 0
      rw [e1]
  · -- the other end points are not moved
    intro e he₀ he₁
    have hplace : ∃ p : ℕ, T.endPoint e = ((p : ℝ) + 1, 0, 0) := by
      obtain ⟨i, b⟩ := e
      obtain ⟨p, q, -, -, e0, e1⟩ := hT.2.2.2.2.1 i
      cases b
      · exact ⟨p, e0⟩
      · exact ⟨q, e1⟩
    obtain ⟨p, hp⟩ := hplace
    refine h.endPoint_of_ne hp ?_ ?_
    · rintro rfl
      exact he₀ (T.endPoint_injective (hp.trans h₀.symm))
    · rintro rfl
      have e' : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by
        push_cast
        ring
      rw [e'] at hp
      exact he₁ (T.endPoint_injective (hp.trans h₁.symm))
  · -- the two branches have different depths
    rw [hP₀, hP₁]
    show -(if front then (1 : ℝ) else -1) / 2 ≠ (if front then (1 : ℝ) else -1) / 2
    rcases hs with hs | hs <;> rw [hs] <;> norm_num
  · -- the strand of the first end point is in front exactly for the positive sign
    rw [hP₀, hP₁]
    show -(if front then (1 : ℝ) else -1) / 2 < (if front then (1 : ℝ) else -1) / 2 ↔ front = true
    cases front <;> norm_num
  · -- the two branches are transversal
    rw [hdet]
    have hv₀' : (deriv (T.arc E₀.1) τ₀).2.2 ≠ 0 := by
      rcases hv₀ with ⟨-, hv⟩ | ⟨-, hv⟩
      · exact hv.ne'
      · exact hv.ne
    have hv₁' : (deriv (T.arc E₁.1) τ₁).2.2 ≠ 0 := by
      rcases hv₁ with ⟨-, hv⟩ | ⟨-, hv⟩
      · exact hv.ne'
      · exact hv.ne
    exact mul_ne_zero hπζ.ne' (mul_ne_zero hv₀' hv₁')
  · -- the sign of the determinant
    rw [hdet, mul_pos_iff_of_pos_left hπζ]
    rcases hv₀ with ⟨hb₀, hv₀⟩ | ⟨hb₀, hv₀⟩ <;> rcases hv₁ with ⟨hb₁, hv₁⟩ | ⟨hb₁, hv₁⟩ <;>
      rw [hb₀, hb₁]
    · exact iff_of_true (mul_pos hv₀ hv₁) rfl
    · exact iff_of_false (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hv₀.le hv₁.le)) (by simp)
    · exact iff_of_false (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hv₀.le hv₁.le)) (by simp)
    · exact iff_of_true (mul_pos_of_neg_of_neg hv₀ hv₁) rfl

end TangleB


end TwistSwapOf

section SwapMarking

/-!
## The marking of a diagram with one more crossing

Let the tangle `T'` be obtained from the tangle `T` by exchanging two strands below a collar
height, in the sense of `TangleB.IsSwapOf`, and let an oriented code `(P, o)` be placed on `T` in
the sense of `TangleB.RawPD.IsMarking`.  This part places the code `P.swap k hk front`, with its
orientation `o.swap k hk front`, on `T'`: the darts of `P` keep their components and parameters,
the two bottom end points at which the exchanged strands ended move up to the new crossing, and
the two new bottom end points sit at the exchanged end points.

Main results of this part:

* `TangleB.RawPD.swapCompAt`, `TangleB.RawPD.swapParAt`: the components and parameters of the darts
  of the code with one more crossing.
* `TangleB.IsSwapOf.isMarking`: they place the code with one more crossing on the new tangle.
-/

open Set

namespace TangleB

namespace RawPD

variable {a b : ℕ}

section Darts

/-- The darts of the diagram with a crossing added at the bottom end points `k` and `k'`, as the
darts of `D` together with four more: the bottom end points `k` and `k'` of `D` stand for the
ends `3` and `2` at the new crossing, to which the strands that ended there are now attached;
the four others stand for the ends `0` and `1` at the new crossing and for the bottom end points
`k'` and `k` of the new diagram, in this order. -/
def swapDart (D : RawPD a b) (k k' : Fin a) :
    D.Dart ⊕ ZMod 4 ≃ (Fin (D.numCrossings + 1) × ZMod 4) ⊕ (Fin a ⊕ Fin b) :=
  (swapRoles D.numCrossings a b k k').trans (snocDart D.numCrossings a b)

variable (D : RawPD a b) {k k' : Fin a}

/-- The ends at the crossings of `D` stand for themselves. -/
theorem swapDart_symm_castSucc (h : k ≠ k') (c : D.Crossing) (i : ZMod 4) :
    (D.swapDart k k').symm (Sum.inl (c.castSucc, i)) = Sum.inl (Sum.inl (c, i)) := by
  rw [swapDart, Equiv.symm_trans_apply, snocDart_symm_castSucc, swapRoles_symm_apply _ _ _ h,
    swapRoles_of_ne _ _ _ _ _ _ (fun e => by cases e) (fun e => by cases e)
      (fun e => by cases e) (fun e => by cases e)]

/-- The end `0` at the new crossing is the first of the four new darts. -/
theorem swapDart_symm_last_zero (h : k ≠ k') :
    (D.swapDart k k').symm (Sum.inl (Fin.last D.numCrossings, 0)) = Sum.inr 0 := by
  rw [swapDart, Equiv.symm_trans_apply, snocDart_symm_last, swapRoles_symm_apply _ _ _ h,
    swapRoles_of_ne _ _ _ _ _ _ (fun e => by cases e) (fun e => by cases e)
      (fun e => absurd (Sum.inr_injective e) (by decide))
      (fun e => absurd (Sum.inr_injective e) (by decide))]

/-- The end `1` at the new crossing is the second of the four new darts. -/
theorem swapDart_symm_last_one (h : k ≠ k') :
    (D.swapDart k k').symm (Sum.inl (Fin.last D.numCrossings, 1)) = Sum.inr 1 := by
  rw [swapDart, Equiv.symm_trans_apply, snocDart_symm_last, swapRoles_symm_apply _ _ _ h,
    swapRoles_of_ne _ _ _ _ _ _ (fun e => by cases e) (fun e => by cases e)
      (fun e => absurd (Sum.inr_injective e) (by decide))
      (fun e => absurd (Sum.inr_injective e) (by decide))]

/-- The end `2` at the new crossing is the place of the bottom end point `k'` of `D`. -/
theorem swapDart_symm_last_two (h : k ≠ k') :
    (D.swapDart k k').symm (Sum.inl (Fin.last D.numCrossings, 2)) =
      Sum.inl (Sum.inr (Sum.inl k')) := by
  rw [swapDart, Equiv.symm_trans_apply, snocDart_symm_last, swapRoles_symm_apply _ _ _ h,
    swapRoles_two _ _ _ h]

/-- The end `3` at the new crossing is the place of the bottom end point `k` of `D`. -/
theorem swapDart_symm_last_three (h : k ≠ k') :
    (D.swapDart k k').symm (Sum.inl (Fin.last D.numCrossings, 3)) =
      Sum.inl (Sum.inr (Sum.inl k)) := by
  rw [swapDart, Equiv.symm_trans_apply, snocDart_symm_last, swapRoles_symm_apply _ _ _ h,
    swapRoles_three]

/-- The bottom end point `k` of the new diagram is the last of the four new darts. -/
theorem swapDart_symm_left (h : k ≠ k') :
    (D.swapDart k k').symm (Sum.inr (Sum.inl k)) = Sum.inr 3 := by
  rw [swapDart, Equiv.symm_trans_apply, snocDart_symm_inr, swapRoles_symm_apply _ _ _ h,
    swapRoles_left _ _ _ h]

/-- The bottom end point `k'` of the new diagram is the third of the four new darts. -/
theorem swapDart_symm_right (h : k ≠ k') :
    (D.swapDart k k').symm (Sum.inr (Sum.inl k')) = Sum.inr 2 := by
  rw [swapDart, Equiv.symm_trans_apply, snocDart_symm_inr, swapRoles_symm_apply _ _ _ h,
    swapRoles_right]

/-- The other end points stand for themselves. -/
theorem swapDart_symm_inr (h : k ≠ k') (p : Fin a ⊕ Fin b) (h0 : p ≠ Sum.inl k)
    (h1 : p ≠ Sum.inl k') : (D.swapDart k k').symm (Sum.inr p) = Sum.inl (Sum.inr p) := by
  rw [swapDart, Equiv.symm_trans_apply, snocDart_symm_inr, swapRoles_symm_apply _ _ _ h,
    swapRoles_of_ne _ _ _ _ _ _
      (fun e => h0 (Sum.inr_injective (Sum.inl_injective e)))
      (fun e => h1 (Sum.inr_injective (Sum.inl_injective e)))
      (fun e => by cases e) (fun e => by cases e)]

/-- The arcs of the diagram with one more crossing, on the darts of `D` and the four new
darts: the arcs of `D`, an arc from the end `0` at the new crossing to the new bottom end point
`k`, and one from the end `1` to the new bottom end point `k'`. -/
theorem swapDart_symm_edge (k : ℕ) (hk : k + 1 < a) (front : Bool)
    (d : (D.swap k hk front).Dart) :
    (D.swapDart ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩).symm ((D.swap k hk front).edge d) =
      Equiv.sumCongr D.edgePerm revFour
        ((D.swapDart ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩).symm d) := by
  simp only [swap, swapEdge, swapDart, Equiv.symm_trans_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

end Darts

section Place

variable {ι : Type*}

/-- The component of the tangle that carries a dart of the diagram with one more crossing, on the
darts of `D` and the four new darts: the ends `0` and `1` at the new crossing lie on the strands
that ended at `k'` and at `k`, which now end at the new bottom end points `k` and `k'`. -/
def swapComp {D : RawPD a b} (comp : D.Dart → ι) (k k' : Fin a) : D.Dart ⊕ ZMod 4 → ι :=
  Sum.elim comp fun i =>
    if i = 0 ∨ i = 3 then comp (Sum.inr (Sum.inl k')) else comp (Sum.inr (Sum.inl k))

/-- The parameter at which a dart of the diagram with one more crossing sits, on the darts of `D`
and the four new darts: the new crossing is at the parameter `τ₀` of the strand that ended at `k`
and at the parameter `τ₁` of the strand that ended at `k'`. -/
def swapPar {D : RawPD a b} (par : D.Dart → ℝ) (k k' : Fin a) (τ₀ τ₁ : ℝ) : D.Dart ⊕ ZMod 4 → ℝ :=
  Sum.elim
    (fun d => if d = Sum.inr (Sum.inl k) then τ₀ else if d = Sum.inr (Sum.inl k') then τ₁
      else par d)
    fun i => if i = 0 then τ₁ else if i = 1 then τ₀ else if i = 2 then par (Sum.inr (Sum.inl k))
      else par (Sum.inr (Sum.inl k'))

variable {D : RawPD a b} (comp : D.Dart → ι) (par : D.Dart → ℝ) (k k' : Fin a) (τ₀ τ₁ : ℝ)

/-- A dart of `D` keeps its component. -/
theorem swapComp_inl (d : D.Dart) : swapComp comp k k' (Sum.inl d) = comp d := rfl

/-- The end `0` at the new crossing lies on the strand that ended at `k'`. -/
theorem swapComp_inr_zero : swapComp comp k k' (Sum.inr 0) = comp (Sum.inr (Sum.inl k')) := by
  simp only [swapComp, Sum.elim_inr]
  rw [if_pos (by decide)]

/-- The end `1` at the new crossing lies on the strand that ended at `k`. -/
theorem swapComp_inr_one : swapComp comp k k' (Sum.inr 1) = comp (Sum.inr (Sum.inl k)) := by
  simp only [swapComp, Sum.elim_inr]
  rw [if_neg (by decide)]

/-- The new bottom end point `k'` lies on the strand that ended at `k`. -/
theorem swapComp_inr_two : swapComp comp k k' (Sum.inr 2) = comp (Sum.inr (Sum.inl k)) := by
  simp only [swapComp, Sum.elim_inr]
  rw [if_neg (by decide)]

/-- The new bottom end point `k` lies on the strand that ended at `k'`. -/
theorem swapComp_inr_three : swapComp comp k k' (Sum.inr 3) = comp (Sum.inr (Sum.inl k')) := by
  simp only [swapComp, Sum.elim_inr]
  rw [if_pos (by decide)]

/-- The end `0` at the new crossing sits at the parameter `τ₁`. -/
theorem swapPar_inr_zero : swapPar par k k' τ₀ τ₁ (Sum.inr 0) = τ₁ := by
  simp only [swapPar, Sum.elim_inr]
  rw [if_pos trivial]

/-- The end `1` at the new crossing sits at the parameter `τ₀`. -/
theorem swapPar_inr_one : swapPar par k k' τ₀ τ₁ (Sum.inr 1) = τ₀ := by
  simp only [swapPar, Sum.elim_inr]
  rw [if_neg (by decide), if_pos trivial]

/-- The new bottom end point `k'` sits at the parameter of the old bottom end point `k`. -/
theorem swapPar_inr_two :
    swapPar par k k' τ₀ τ₁ (Sum.inr 2) = par (Sum.inr (Sum.inl k)) := by
  simp only [swapPar, Sum.elim_inr]
  rw [if_neg (by decide), if_neg (by decide), if_pos trivial]

/-- The new bottom end point `k` sits at the parameter of the old bottom end point `k'`. -/
theorem swapPar_inr_three :
    swapPar par k k' τ₀ τ₁ (Sum.inr 3) = par (Sum.inr (Sum.inl k')) := by
  simp only [swapPar, Sum.elim_inr]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]

/-- The old bottom end point `k` has moved to the parameter `τ₀` of the new crossing. -/
theorem swapPar_inl_left : swapPar par k k' τ₀ τ₁ (Sum.inl (Sum.inr (Sum.inl k))) = τ₀ := by
  simp only [swapPar, Sum.elim_inl]
  rw [if_pos trivial]

/-- The old bottom end point `k'` has moved to the parameter `τ₁` of the new crossing. -/
theorem swapPar_inl_right (h : k ≠ k') :
    swapPar par k k' τ₀ τ₁ (Sum.inl (Sum.inr (Sum.inl k'))) = τ₁ := by
  simp only [swapPar, Sum.elim_inl]
  rw [if_neg (fun e => h (Sum.inl_injective (Sum.inr_injective e)).symm), if_pos trivial]

/-- The other darts of `D` keep their parameters. -/
theorem swapPar_inl_of_ne {d : D.Dart} (h0 : d ≠ Sum.inr (Sum.inl k))
    (h1 : d ≠ Sum.inr (Sum.inl k')) : swapPar par k k' τ₀ τ₁ (Sum.inl d) = par d := by
  simp only [swapPar, Sum.elim_inl]
  rw [if_neg h0, if_neg h1]

end Place

section Out

variable {D : RawPD a b} (o : D.Orientation) (k k' : Fin a)

/-- The end `0` at the new crossing is directed against the old bottom end point `k'`. -/
theorem swapOut_inr_zero :
    swapOut o k k' (Sum.inr 0) = !o.out (Sum.inr (Sum.inl k')) := by
  simp only [swapOut, Sum.elim_inr]
  rw [if_pos trivial]

/-- The end `1` at the new crossing is directed against the old bottom end point `k`. -/
theorem swapOut_inr_one :
    swapOut o k k' (Sum.inr 1) = !o.out (Sum.inr (Sum.inl k)) := by
  simp only [swapOut, Sum.elim_inr]
  rw [if_neg (by decide), if_pos trivial]

/-- The new bottom end point `k'` is directed like the old bottom end point `k`. -/
theorem swapOut_inr_two :
    swapOut o k k' (Sum.inr 2) = o.out (Sum.inr (Sum.inl k)) := by
  simp only [swapOut, Sum.elim_inr]
  rw [if_neg (by decide), if_neg (by decide), if_pos trivial]

/-- The new bottom end point `k` is directed like the old bottom end point `k'`. -/
theorem swapOut_inr_three :
    swapOut o k k' (Sum.inr 3) = o.out (Sum.inr (Sum.inl k')) := by
  simp only [swapOut, Sum.elim_inr]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]

end Out

section Values

variable {ι : Type*} (D : RawPD a b) (comp : D.Dart → ι) (par : D.Dart → ℝ) (k : ℕ)
  (hk : k + 1 < a) (τ₀ τ₁ : ℝ)

/-- The component of the tangle that carries a dart of the diagram with a crossing added at the
bottom end points `k` and `k + 1`, given the components `comp` that carry the darts of `D`. -/
def swapCompAt : (Fin (D.numCrossings + 1) × ZMod 4) ⊕ (Fin a ⊕ Fin b) → ι := fun d =>
  swapComp comp ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩
    ((D.swapDart ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩).symm d)

/-- The parameter at which a dart of the diagram with a crossing added at the bottom end points
`k` and `k + 1` sits, given the parameters `par` of the darts of `D` and the parameters `τ₀` and
`τ₁` of the new crossing on the strands that ended at `k` and at `k + 1`. -/
def swapParAt : (Fin (D.numCrossings + 1) × ZMod 4) ⊕ (Fin a ⊕ Fin b) → ℝ := fun d =>
  swapPar par ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ τ₀ τ₁
    ((D.swapDart ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩).symm d)

/-- An end at a crossing of `D` keeps its component. -/
theorem swapCompAt_castSucc (c : D.Crossing) (i : ZMod 4) :
    D.swapCompAt comp k hk (Sum.inl (c.castSucc, i)) = comp (Sum.inl (c, i)) := by
  rw [swapCompAt, swapDart_symm_castSucc D (fin_mk_ne_succ hk), swapComp_inl]

/-- The end `0` at the new crossing lies on the strand that ended at `k + 1`. -/
theorem swapCompAt_last_zero :
    D.swapCompAt comp k hk (Sum.inl (Fin.last D.numCrossings, 0)) =
      comp (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) := by
  rw [swapCompAt, swapDart_symm_last_zero D (fin_mk_ne_succ hk), swapComp_inr_zero]

/-- The end `1` at the new crossing lies on the strand that ended at `k`. -/
theorem swapCompAt_last_one :
    D.swapCompAt comp k hk (Sum.inl (Fin.last D.numCrossings, 1)) =
      comp (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  rw [swapCompAt, swapDart_symm_last_one D (fin_mk_ne_succ hk), swapComp_inr_one]

/-- The end `2` at the new crossing lies on the strand that ended at `k + 1`. -/
theorem swapCompAt_last_two :
    D.swapCompAt comp k hk (Sum.inl (Fin.last D.numCrossings, 2)) =
      comp (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) := by
  rw [swapCompAt, swapDart_symm_last_two D (fin_mk_ne_succ hk), swapComp_inl]

/-- The end `3` at the new crossing lies on the strand that ended at `k`. -/
theorem swapCompAt_last_three :
    D.swapCompAt comp k hk (Sum.inl (Fin.last D.numCrossings, 3)) =
      comp (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  rw [swapCompAt, swapDart_symm_last_three D (fin_mk_ne_succ hk), swapComp_inl]

/-- The new bottom end point `k` lies on the strand that ended at `k + 1`. -/
theorem swapCompAt_left :
    D.swapCompAt comp k hk (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) =
      comp (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) := by
  rw [swapCompAt, swapDart_symm_left D (fin_mk_ne_succ hk), swapComp_inr_three]

/-- The new bottom end point `k + 1` lies on the strand that ended at `k`. -/
theorem swapCompAt_right :
    D.swapCompAt comp k hk (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) =
      comp (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  rw [swapCompAt, swapDart_symm_right D (fin_mk_ne_succ hk), swapComp_inr_two]

/-- The other end points keep their components. -/
theorem swapCompAt_inr (p : Fin a ⊕ Fin b) (h0 : p ≠ Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)
    (h1 : p ≠ Sum.inl ⟨k + 1, hk⟩) : D.swapCompAt comp k hk (Sum.inr p) = comp (Sum.inr p) := by
  rw [swapCompAt, swapDart_symm_inr D (fin_mk_ne_succ hk) p h0 h1, swapComp_inl]

/-- An end at a crossing of `D` keeps its parameter. -/
theorem swapParAt_castSucc (c : D.Crossing) (i : ZMod 4) :
    D.swapParAt par k hk τ₀ τ₁ (Sum.inl (c.castSucc, i)) = par (Sum.inl (c, i)) := by
  rw [swapParAt, swapDart_symm_castSucc D (fin_mk_ne_succ hk),
    swapPar_inl_of_ne _ _ _ _ _ (fun e => by cases e) (fun e => by cases e)]

/-- The end `0` at the new crossing sits at the parameter `τ₁`. -/
theorem swapParAt_last_zero :
    D.swapParAt par k hk τ₀ τ₁ (Sum.inl (Fin.last D.numCrossings, 0)) = τ₁ := by
  rw [swapParAt, swapDart_symm_last_zero D (fin_mk_ne_succ hk), swapPar_inr_zero]

/-- The end `1` at the new crossing sits at the parameter `τ₀`. -/
theorem swapParAt_last_one :
    D.swapParAt par k hk τ₀ τ₁ (Sum.inl (Fin.last D.numCrossings, 1)) = τ₀ := by
  rw [swapParAt, swapDart_symm_last_one D (fin_mk_ne_succ hk), swapPar_inr_one]

/-- The end `2` at the new crossing sits at the parameter `τ₁`. -/
theorem swapParAt_last_two :
    D.swapParAt par k hk τ₀ τ₁ (Sum.inl (Fin.last D.numCrossings, 2)) = τ₁ := by
  rw [swapParAt, swapDart_symm_last_two D (fin_mk_ne_succ hk),
    swapPar_inl_right _ _ _ _ _ (fin_mk_ne_succ hk)]

/-- The end `3` at the new crossing sits at the parameter `τ₀`. -/
theorem swapParAt_last_three :
    D.swapParAt par k hk τ₀ τ₁ (Sum.inl (Fin.last D.numCrossings, 3)) = τ₀ := by
  rw [swapParAt, swapDart_symm_last_three D (fin_mk_ne_succ hk), swapPar_inl_left]

/-- The new bottom end point `k` sits at the parameter of the old bottom end point `k + 1`. -/
theorem swapParAt_left :
    D.swapParAt par k hk τ₀ τ₁ (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) =
      par (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) := by
  rw [swapParAt, swapDart_symm_left D (fin_mk_ne_succ hk), swapPar_inr_three]

/-- The new bottom end point `k + 1` sits at the parameter of the old bottom end point `k`. -/
theorem swapParAt_right :
    D.swapParAt par k hk τ₀ τ₁ (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) =
      par (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  rw [swapParAt, swapDart_symm_right D (fin_mk_ne_succ hk), swapPar_inr_two]

/-- The other end points keep their parameters. -/
theorem swapParAt_inr (p : Fin a ⊕ Fin b) (h0 : p ≠ Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)
    (h1 : p ≠ Sum.inl ⟨k + 1, hk⟩) :
    D.swapParAt par k hk τ₀ τ₁ (Sum.inr p) = par (Sum.inr p) := by
  rw [swapParAt, swapDart_symm_inr D (fin_mk_ne_succ hk) p h0 h1,
    swapPar_inl_of_ne _ _ _ _ _ (fun e => h0 (Sum.inr_injective e))
      (fun e => h1 (Sum.inr_injective e))]

/-- The new parameters lie in `[0, 1]`. -/
theorem swapPar_mem {k k' : Fin a} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (hτ₁ : τ₁ ∈ Icc (0 : ℝ) 1)
    (hpar : ∀ d, par d ∈ Icc (0 : ℝ) 1) (y : D.Dart ⊕ ZMod 4) :
    swapPar par k k' τ₀ τ₁ y ∈ Icc (0 : ℝ) 1 := by
  rcases y with d | i
  · simp only [swapPar, Sum.elim_inl]
    split_ifs
    exacts [hτ₀, hτ₁, hpar d]
  · simp only [swapPar, Sum.elim_inr]
    split_ifs
    exacts [hτ₁, hτ₀, hpar _, hpar _]

end Values

end RawPD

variable {N l : ℕ} {T' T : TangleB N l} {ζ : ℝ} {X : ℝ × ℝ} {E₀ E₁ : Fin N × Bool} {τ₀ τ₁ : ℝ}
  {front : Bool} {P : RawPD (2 * N) 0} {o : P.Orientation} {comp : P.Dart → Fin N ⊕ Fin l}
  {par : P.Dart → ℝ}

/-- The points of the old tangle at the ends at the crossings of its diagram lie at the collar
height or above. -/
theorem IsSwapOf.le_height_of_isMarking (h : T'.IsSwapOf T ζ X E₀ E₁ τ₀ τ₁ front)
    (hM : P.IsMarking o T comp par) (x : P.Crossing × ZMod 4) :
    ζ ≤ (T.curve (comp (Sum.inl x)) (par (Sum.inl x))).2.2 := by
  obtain ⟨m1, -, m3, -, -, m6, -⟩ := hM
  have h0 : ∀ c, ζ ≤ (T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))).2.2 := fun c =>
    h.crossings_high (proj (T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))))
      (m6.mapsTo (mem_univ c))
  have h1 : ∀ c, ζ ≤ (T.curve (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1)))).2.2 := fun c => by
    have e := congrArg Prod.snd (m3 c).2
    have e' : (T.curve (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1)))).2.2 =
        (T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))).2.2 := e.symm
    rw [e']
    exact h0 c
  obtain ⟨c, i⟩ := x
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases hi with rfl | rfl | rfl | rfl
  · exact h0 c
  · exact h1 c
  · have e := m1 (c, 0)
    have e2 : P.opp (c, 0) = (c, 2) := rfl
    rw [e2] at e
    rw [e.1, e.2]
    exact h0 c
  · have e := m1 (c, 1)
    have e2 : P.opp (c, 1) = (c, 3) := rfl
    rw [e2] at e
    rw [e.1, e.2]
    exact h1 c

/-- The direction of the diagram at a bottom end point that sits at the end `e` of an arc. -/
theorem RawPD.IsMarking.out_inr (hM : P.IsMarking o T comp par) {i : Fin (2 * N)}
    {e : Fin N × Bool} (hp : par (Sum.inr (Sum.inl i)) = if e.2 then 1 else 0) :
    o.out (Sum.inr (Sum.inl i)) = !e.2 := by
  obtain ⟨e', -, h2, h3, -⟩ := hM.2.2.2.2.2.2.1 i
  rw [h3]
  rw [hp] at h2
  cases he : e.2 <;> cases he' : e'.2 <;> simp_all

/-- A dart of the old diagram that sits below the collar height is a bottom end point. -/
theorem IsSwapOf.exists_eq_inr_of_lt (h : T'.IsSwapOf T ζ X E₀ E₁ τ₀ τ₁ front)
    (hM : P.IsMarking o T comp par) {d : P.Dart} {i : Fin N} (hc : comp d = Sum.inl i)
    (hz : (T.arc i (par d)).2.2 < ζ) : ∃ j, d = Sum.inr (Sum.inl j) := by
  rcases d with x | j | j
  · have h1 := h.le_height_of_isMarking hM x
    rw [hc] at h1
    exact absurd h1 (not_le.2 hz)
  · exact ⟨j, rfl⟩
  · exact j.elim0

/-- A dart of the old diagram that sits on the strand of the end `E`, between this end and a
parameter `τ` up to which the strand stays below the collar height, is the bottom end point of
the diagram at `E`. -/
theorem IsSwapOf.eq_end_of_low (h : T'.IsSwapOf T ζ X E₀ E₁ τ₀ τ₁ front)
    (hM : P.IsMarking o T comp par) {i : Fin (2 * N)} {E : Fin N × Bool} {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hlow : ∀ t ∈ Icc (0 : ℝ) 1, (E.2 = false ∧ t ≤ τ) ∨ (E.2 = true ∧ τ ≤ t) →
      (T.arc E.1 t).2.2 < ζ)
    (hc : comp (Sum.inr (Sum.inl i)) = Sum.inl E.1)
    (hp : par (Sum.inr (Sum.inl i)) = if E.2 then 1 else 0) {d : P.Dart}
    (hd : comp d = Sum.inl E.1) (hd' : (E.2 = false ∧ par d ≤ τ) ∨ (E.2 = true ∧ τ ≤ par d)) :
    d = Sum.inr (Sum.inl i) := by
  have hz := hlow (par d) (hM.2.1 d) hd'
  obtain ⟨j, rfl⟩ := h.exists_eq_inr_of_lt hM hd hz
  obtain ⟨e, h1, h2, -, -⟩ := hM.2.2.2.2.2.2.1 j
  have he2 : par (Sum.inr (Sum.inl j)) = if E.2 then 1 else 0 := by
    rw [h2] at hd' ⊢
    rcases hd' with ⟨hE, hle⟩ | ⟨hE, hle⟩
    · rw [hE]
      cases he : e.2
      · rfl
      · rw [he] at hle
        simp only [if_true] at hle
        linarith [hτ.2]
    · rw [hE]
      cases he : e.2
      · rw [he] at hle
        simp only [Bool.false_eq_true, if_false] at hle
        linarith [hτ.1]
      · rfl
  have hmono := hM.2.2.2.2.2.2.2.1
  have hji : j = i := hmono.injective (by
    show (T.curve (comp (Sum.inr (Sum.inl j))) (par (Sum.inr (Sum.inl j)))).1 =
      (T.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i)))).1
    rw [hd, hc, he2, hp])
  rw [hji]

/-- Between its end point and the new crossing, the strand of `E₀` meets no crossing of the new
diagram. -/
theorem IsSwapOf.strand₀ (h : T'.IsSwapOf T ζ X E₀ E₁ τ₀ τ₁ front) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hlow : (E₀.2 = false ∧ t < τ₀) ∨ (E₀.2 = true ∧ τ₀ < t)) :
    proj (T'.arc E₀.1 t) ∉ T'.crossings := by
  intro hx
  rcases h.cross (Sum.inl E₀.1) t (fun _ _ => ht) hx with h1 | h1 | h1
  · have h2 := h.crossings_high _ h1
    have h3 := h.low₀ t ht (hlow.imp (fun a => ⟨a.1, a.2.le⟩) (fun a => ⟨a.1, a.2.le⟩))
    exact absurd h2 (not_le.2 h3)
  · rcases hlow with a | a
    · exact absurd h1.2 (ne_of_lt a.2)
    · exact absurd h1.2 (ne_of_gt a.2)
  · have hE : E₀.1 = E₁.1 := Sum.inl_injective h1.1
    have hne : E₀.2 ≠ E₁.2 := fun e => h.ne (Prod.ext hE e)
    rcases hlow with a | a
    · rcases h.side₀ with s0 | s0
      · rcases h.side₁ with s1 | s1
        · exact hne (a.1.trans s1.1.symm)
        · rw [h1.2] at a
          linarith [a.2, s0.2, s1.2]
      · rw [a.1] at s0
        exact absurd s0.1 (by simp)
    · rcases h.side₀ with s0 | s0
      · rw [a.1] at s0
        exact absurd s0.1 (by simp)
      · rcases h.side₁ with s1 | s1
        · rw [h1.2] at a
          linarith [a.2, s0.2, s1.2]
        · exact hne (a.1.trans s1.1.symm)

/-- Between its end point and the new crossing, the strand of `E₁` meets no crossing of the new
diagram. -/
theorem IsSwapOf.strand₁ (h : T'.IsSwapOf T ζ X E₀ E₁ τ₀ τ₁ front) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hlow : (E₁.2 = false ∧ t < τ₁) ∨ (E₁.2 = true ∧ τ₁ < t)) :
    proj (T'.arc E₁.1 t) ∉ T'.crossings := by
  intro hx
  rcases h.cross (Sum.inl E₁.1) t (fun _ _ => ht) hx with h1 | h1 | h1
  · have h2 := h.crossings_high _ h1
    have h3 := h.low₁ t ht (hlow.imp (fun a => ⟨a.1, a.2.le⟩) (fun a => ⟨a.1, a.2.le⟩))
    exact absurd h2 (not_le.2 h3)
  · have hE : E₁.1 = E₀.1 := Sum.inl_injective h1.1
    have hne : E₁.2 ≠ E₀.2 := fun e => h.ne (Prod.ext hE e).symm
    rcases hlow with a | a
    · rcases h.side₁ with s1 | s1
      · rcases h.side₀ with s0 | s0
        · exact hne (a.1.trans s0.1.symm)
        · rw [h1.2] at a
          linarith [a.2, s0.2, s1.2]
      · rw [a.1] at s1
        exact absurd s1.1 (by simp)
    · rcases h.side₁ with s1 | s1
      · rw [a.1] at s1
        exact absurd s1.1 (by simp)
      · rcases h.side₀ with s0 | s0
        · rw [h1.2] at a
          linarith [a.2, s0.2, s1.2]
        · exact hne (a.1.trans s0.1.symm)
  · rcases hlow with a | a
    · exact absurd h1.2 (ne_of_lt a.2)
    · exact absurd h1.2 (ne_of_gt a.2)

/-- The new parameters of the darts of the old diagram, for which the bottom end points `i` and
`i'` have moved up to the new crossing, lie between the old parameters of the two ends of every
arc. -/
theorem RawPD.IsMarking.par_le_aux (hM : P.IsMarking o T comp par) {i i' : Fin (2 * N)}
    {E E' : Fin N × Bool} {τ τ' : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (hτ' : τ' ∈ Ioo (0 : ℝ) 1)
    (hp : par (Sum.inr (Sum.inl i)) = if E.2 then 1 else 0)
    (hp' : par (Sum.inr (Sum.inl i')) = if E'.2 then 1 else 0) {q : P.Dart → ℝ}
    (hq1 : q (Sum.inr (Sum.inl i)) = τ) (hq2 : q (Sum.inr (Sum.inl i')) = τ')
    (hq3 : ∀ d, d ≠ Sum.inr (Sum.inl i) → d ≠ Sum.inr (Sum.inl i') → q d = par d) (d : P.Dart) :
    (o.out d = true → par d ≤ q d) ∧ (o.out d = false → q d ≤ par d) := by
  by_cases h0 : d = Sum.inr (Sum.inl i)
  · have ho := hM.out_inr hp
    rw [h0, hq1, hp, ho]
    cases hE : E.2
    · exact ⟨fun _ => by simpa using hτ.1.le, fun hf => by simp at hf⟩
    · exact ⟨fun hf => by simp at hf, fun _ => by simpa using hτ.2.le⟩
  by_cases h1 : d = Sum.inr (Sum.inl i')
  · have ho := hM.out_inr hp'
    rw [h1, hq2, hp', ho]
    cases hE : E'.2
    · exact ⟨fun _ => by simpa using hτ'.1.le, fun hf => by simp at hf⟩
    · exact ⟨fun hf => by simp at hf, fun _ => by simpa using hτ'.2.le⟩
  · rw [hq3 d h0 h1]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

/-- The new parameter of a dart of the old diagram on the strand of the end `E` is on the same
side of the new crossing as the dart: no dart at which the strand runs away from `E` lies
between `E` and the new crossing, and no dart at which it runs towards `E` either. -/
theorem IsSwapOf.side_aux (h : T'.IsSwapOf T ζ X E₀ E₁ τ₀ τ₁ front)
    (hM : P.IsMarking o T comp par) {i i' : Fin (2 * N)} {E E' : Fin N × Bool} {τ τ' : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hlow : ∀ t ∈ Icc (0 : ℝ) 1, (E.2 = false ∧ t ≤ τ) ∨ (E.2 = true ∧ τ ≤ t) →
      (T.arc E.1 t).2.2 < ζ)
    (hne : E ≠ E') (hside : (E.2 = false ∧ τ < 1 / 2) ∨ (E.2 = true ∧ 1 / 2 < τ))
    (hside' : (E'.2 = false ∧ τ' < 1 / 2) ∨ (E'.2 = true ∧ 1 / 2 < τ'))
    (hc : comp (Sum.inr (Sum.inl i)) = Sum.inl E.1)
    (hp : par (Sum.inr (Sum.inl i)) = if E.2 then 1 else 0)
    (hc' : comp (Sum.inr (Sum.inl i')) = Sum.inl E'.1)
    (hp' : par (Sum.inr (Sum.inl i')) = if E'.2 then 1 else 0) {q : P.Dart → ℝ}
    (hq1 : q (Sum.inr (Sum.inl i)) = τ) (hq2 : q (Sum.inr (Sum.inl i')) = τ')
    (hq3 : ∀ d, d ≠ Sum.inr (Sum.inl i) → d ≠ Sum.inr (Sum.inl i') → q d = par d) {d : P.Dart}
    (hd : comp d = Sum.inl E.1) :
    (o.out d = true → E.2 = false → q d < τ → False) ∧
      (o.out d = true → E.2 = true → τ ≤ q d → False) ∧
      (o.out d = false → E.2 = true → τ < q d → False) ∧
      (o.out d = false → E.2 = false → q d ≤ τ → False) := by
  by_cases h0 : d = Sum.inr (Sum.inl i)
  · have ho := hM.out_inr hp
    rw [h0, hq1, ho]
    refine ⟨fun _ _ hlt => lt_irrefl _ hlt, fun h1 h2 _ => ?_, fun _ _ hlt => lt_irrefl _ hlt,
      fun h1 h2 _ => ?_⟩
    · rw [h2] at h1
      simp at h1
    · rw [h2] at h1
      simp at h1
  by_cases h1 : d = Sum.inr (Sum.inl i')
  · have ho := hM.out_inr hp'
    have hE : E'.1 = E.1 := by
      rw [h1, hc'] at hd
      exact Sum.inl_injective hd
    have hne2 : E.2 ≠ E'.2 := fun e => hne (Prod.ext hE.symm e)
    rw [h1, hq2, ho]
    refine ⟨fun a b _ => ?_, fun a b hle => ?_, fun a b _ => ?_, fun a b hle => ?_⟩
    · have a' : E'.2 = false := by simpa using a
      exact hne2 (b.trans a'.symm)
    · have a' : E'.2 = false := by simpa using a
      rcases hside with s | s
      · rw [b] at s
        exact absurd s.1 (by simp)
      · rcases hside' with s' | s'
        · linarith [s.2, s'.2]
        · rw [a'] at s'
          exact absurd s'.1 (by simp)
    · have a' : E'.2 = true := by simpa using a
      exact hne2 (b.trans a'.symm)
    · have a' : E'.2 = true := by simpa using a
      rcases hside with s | s
      · rcases hside' with s' | s'
        · rw [a'] at s'
          exact absurd s'.1 (by simp)
        · linarith [s.2, s'.2]
      · rw [b] at s
        exact absurd s.1 (by simp)
  · rw [hq3 d h0 h1]
    refine ⟨fun _ b hlt => ?_, fun _ b hle => ?_, fun _ b hlt => ?_, fun _ b hle => ?_⟩
    · exact h0 (h.eq_end_of_low hM hτ hlow hc hp hd (Or.inl ⟨b, hlt.le⟩))
    · exact h0 (h.eq_end_of_low hM hτ hlow hc hp hd (Or.inr ⟨b, hle⟩))
    · exact h0 (h.eq_end_of_low hM hτ hlow hc hp hd (Or.inr ⟨b, hlt.le⟩))
    · exact h0 (h.eq_end_of_low hM hτ hlow hc hp hd (Or.inl ⟨b, hle⟩))

/-- The arcs of the old diagram are arcs of the new tangle: if the tangle runs out along a dart
of the old diagram, it reaches the other end of the arc of that dart, both taken at their new
parameters, without meeting a crossing of the new diagram. -/
theorem IsSwapOf.edge_old (h : T'.IsSwapOf T ζ X E₀ E₁ τ₀ τ₁ front)
    (hM : P.IsMarking o T comp par) {k k' : Fin (2 * N)} (hkk : k ≠ k')
    (hc₀ : comp (Sum.inr (Sum.inl k)) = Sum.inl E₀.1)
    (hp₀ : par (Sum.inr (Sum.inl k)) = if E₀.2 then 1 else 0)
    (hc₁ : comp (Sum.inr (Sum.inl k')) = Sum.inl E₁.1)
    (hp₁ : par (Sum.inr (Sum.inl k')) = if E₁.2 then 1 else 0) (d : P.Dart)
    (hd : o.out d = true) :
    ∃ δ > 0, comp (P.edge d) = comp d ∧
      SameParam (comp d) (RawPD.swapPar par k k' τ₀ τ₁ (Sum.inl (P.edge d)))
        (RawPD.swapPar par k k' τ₀ τ₁ (Sum.inl d) + δ) ∧
      ∀ θ ∈ Ioo 0 δ,
        proj (T'.curve (comp d) (RawPD.swapPar par k k' τ₀ τ₁ (Sum.inl d) + θ)) ∉
          T'.crossings := by
  obtain ⟨δ, hδ, hce, hsp, hno⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.2.1 d hd
  set q : P.Dart → ℝ := fun d => RawPD.swapPar par k k' τ₀ τ₁ (Sum.inl d) with hq
  have hq1 : q (Sum.inr (Sum.inl k)) = τ₀ := RawPD.swapPar_inl_left par k k' τ₀ τ₁
  have hq2 : q (Sum.inr (Sum.inl k')) = τ₁ := RawPD.swapPar_inl_right par k k' τ₀ τ₁ hkk
  have hq3 : ∀ d, d ≠ Sum.inr (Sum.inl k) → d ≠ Sum.inr (Sum.inl k') → q d = par d :=
    fun d h0 h1 => RawPD.swapPar_inl_of_ne par k k' τ₀ τ₁ h0 h1
  have hq3' : ∀ d, d ≠ Sum.inr (Sum.inl k') → d ≠ Sum.inr (Sum.inl k) → q d = par d :=
    fun d h0 h1 => hq3 d h1 h0
  have hout' : o.out (P.edge d) = false := by
    rw [o.out_edge, hd]
    rfl
  have hpl := hM.par_le_aux h.mem₀ h.mem₁ hp₀ hp₁ hq1 hq2 hq3
  have P1 : par d ≤ q d := (hpl d).1 hd
  have P2 : q (P.edge d) ≤ par (P.edge d) := (hpl (P.edge d)).2 hout'
  have ho₀ := hM.out_inr hp₀
  have ho₁ := hM.out_inr hp₁
  show ∃ δ > 0, comp (P.edge d) = comp d ∧ SameParam (comp d) (q (P.edge d)) (q d + δ) ∧
    ∀ θ ∈ Ioo 0 δ, proj (T'.curve (comp d) (q d + θ)) ∉ T'.crossings
  rcases hx : comp d with i | j
  · have hsp' : par (P.edge d) = par d + δ := by
      rw [hx] at hsp
      exact hsp
    have S₀ := fun {d' : P.Dart} (hd' : comp d' = Sum.inl E₀.1) =>
      h.side_aux hM h.mem₀ h.low₀ h.ne h.side₀ h.side₁ hc₀ hp₀ hc₁ hp₁ hq1 hq2 hq3 hd'
    have S₁ := fun {d' : P.Dart} (hd' : comp d' = Sum.inl E₁.1) =>
      h.side_aux hM h.mem₁ h.low₁ h.ne.symm h.side₁ h.side₀ hc₁ hp₁ hc₀ hp₀ hq2 hq1 hq3' hd'
    have P3 : q d < q (P.edge d) := by
      by_contra hle
      rw [not_lt] at hle
      by_cases a0 : d = Sum.inr (Sum.inl k)
      · have hE : E₀.2 = false := by
          rw [← a0, hd] at ho₀
          simpa using ho₀.symm
        have hce' : comp (P.edge d) = Sum.inl E₀.1 := by rw [hce, a0, hc₀]
        have e : q d = τ₀ := by rw [a0, hq1]
        exact (S₀ hce').2.2.2 hout' hE (by rw [← e]; exact hle)
      by_cases a1 : d = Sum.inr (Sum.inl k')
      · have hE : E₁.2 = false := by
          rw [← a1, hd] at ho₁
          simpa using ho₁.symm
        have hce' : comp (P.edge d) = Sum.inl E₁.1 := by rw [hce, a1, hc₁]
        have e : q d = τ₁ := by rw [a1, hq2]
        exact (S₁ hce').2.2.2 hout' hE (by rw [← e]; exact hle)
      by_cases b0 : P.edge d = Sum.inr (Sum.inl k)
      · have hE : E₀.2 = true := by
          rw [← b0, hout'] at ho₀
          simpa using ho₀.symm
        have hcd : comp d = Sum.inl E₀.1 := by rw [← hce, b0, hc₀]
        have e : q (P.edge d) = τ₀ := by rw [b0, hq1]
        exact (S₀ hcd).2.1 hd hE (by rw [← e]; exact hle)
      by_cases b1 : P.edge d = Sum.inr (Sum.inl k')
      · have hE : E₁.2 = true := by
          rw [← b1, hout'] at ho₁
          simpa using ho₁.symm
        have hcd : comp d = Sum.inl E₁.1 := by rw [← hce, b1, hc₁]
        have e : q (P.edge d) = τ₁ := by rw [b1, hq2]
        exact (S₁ hcd).2.1 hd hE (by rw [← e]; exact hle)
      · rw [hq3 d a0 a1, hq3 _ b0 b1, hsp'] at hle
        linarith
    refine ⟨q (P.edge d) - q d, sub_pos.2 P3, hce.trans hx, ?_, ?_⟩
    · show q (P.edge d) = q d + (q (P.edge d) - q d)
      ring
    · intro θ hθ hmem
      have ht : q d + θ ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [(hM.2.1 d).1, hθ.1], by linarith [(hM.2.1 (P.edge d)).2, hθ.2]⟩
      rcases h.cross (Sum.inl i) (q d + θ) (fun _ _ => ht) hmem with c1 | c1 | c1
      · have h2 := hno (q d + θ - par d) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        rw [hx] at h2
        apply h2
        have e : par d + (q d + θ - par d) = q d + θ := by ring
        rw [e]
        exact c1
      · have hi : comp d = Sum.inl E₀.1 := by rw [hx, c1.1]
        cases hE : E₀.2
        · exact (S₀ hi).1 hd hE (by linarith [c1.2, hθ.1])
        · exact (S₀ (hce.trans hi)).2.2.1 hout' hE (by linarith [c1.2, hθ.2])
      · have hi : comp d = Sum.inl E₁.1 := by rw [hx, c1.1]
        cases hE : E₁.2
        · exact (S₁ hi).1 hd hE (by linarith [c1.2, hθ.1])
        · exact (S₁ (hce.trans hi)).2.2.1 hout' hE (by linarith [c1.2, hθ.2])
  · have a0 : d ≠ Sum.inr (Sum.inl k) := fun e => by
      rw [e, hc₀] at hx
      cases hx
    have a1 : d ≠ Sum.inr (Sum.inl k') := fun e => by
      rw [e, hc₁] at hx
      cases hx
    have b0 : P.edge d ≠ Sum.inr (Sum.inl k) := fun e => by
      rw [← hce, e, hc₀] at hx
      cases hx
    have b1 : P.edge d ≠ Sum.inr (Sum.inl k') := fun e => by
      rw [← hce, e, hc₁] at hx
      cases hx
    refine ⟨δ, hδ, hce.trans hx, ?_, fun θ hθ hmem => ?_⟩
    · rw [hq3 d a0 a1, hq3 _ b0 b1]
      rw [hx] at hsp
      exact hsp
    · rw [hq3 d a0 a1] at hmem
      rcases h.cross (Sum.inr j) (par d + θ) (fun i hi => by cases hi) hmem with c1 | c1 | c1
      · have h2 := hno θ hθ
        rw [hx] at h2
        exact h2 c1
      · cases c1.1
      · cases c1.1

/-- The arcs of the new diagram are arcs of the new tangle, on the darts of the old diagram and
the four new darts. -/
theorem IsSwapOf.edge_aux (h : T'.IsSwapOf T ζ X E₀ E₁ τ₀ τ₁ front)
    (hM : P.IsMarking o T comp par) {k k' : Fin (2 * N)} (hkk : k ≠ k')
    (hc₀ : comp (Sum.inr (Sum.inl k)) = Sum.inl E₀.1)
    (hp₀ : par (Sum.inr (Sum.inl k)) = if E₀.2 then 1 else 0)
    (hc₁ : comp (Sum.inr (Sum.inl k')) = Sum.inl E₁.1)
    (hp₁ : par (Sum.inr (Sum.inl k')) = if E₁.2 then 1 else 0) (y : P.Dart ⊕ ZMod 4)
    (hy : RawPD.swapOut o k k' y = true) :
    ∃ δ > 0, RawPD.swapComp comp k k' (Equiv.sumCongr P.edgePerm RawPD.revFour y) =
        RawPD.swapComp comp k k' y ∧
      SameParam (RawPD.swapComp comp k k' y)
        (RawPD.swapPar par k k' τ₀ τ₁ (Equiv.sumCongr P.edgePerm RawPD.revFour y))
        (RawPD.swapPar par k k' τ₀ τ₁ y + δ) ∧
      ∀ θ ∈ Ioo 0 δ, proj (T'.curve (RawPD.swapComp comp k k' y)
        (RawPD.swapPar par k k' τ₀ τ₁ y + θ)) ∉ T'.crossings := by
  have ho₀ := hM.out_inr hp₀
  have ho₁ := hM.out_inr hp₁
  rcases y with d | i
  · exact h.edge_old hM hkk hc₀ hp₀ hc₁ hp₁ d hy
  · have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases hi i with rfl | rfl | rfl | rfl
    · have hE : E₁.2 = true := by
        rw [RawPD.swapOut_inr_zero, ho₁] at hy
        simpa using hy
      have e3 : Equiv.sumCongr P.edgePerm RawPD.revFour (Sum.inr 0) = Sum.inr 3 := rfl
      rw [e3, RawPD.swapComp_inr_zero, RawPD.swapComp_inr_three, RawPD.swapPar_inr_zero,
        RawPD.swapPar_inr_three, hc₁, hp₁, hE]
      refine ⟨1 - τ₁, by linarith [h.mem₁.2], rfl, ?_, fun θ hθ => ?_⟩
      · show (if true = true then (1 : ℝ) else 0) = τ₁ + (1 - τ₁)
        rw [if_pos rfl]
        ring
      · exact h.strand₁ ⟨by linarith [h.mem₁.1, hθ.1], by linarith [hθ.2]⟩
          (Or.inr ⟨hE, by linarith [hθ.1]⟩)
    · have hE : E₀.2 = true := by
        rw [RawPD.swapOut_inr_one, ho₀] at hy
        simpa using hy
      have e3 : Equiv.sumCongr P.edgePerm RawPD.revFour (Sum.inr 1) = Sum.inr 2 := rfl
      rw [e3, RawPD.swapComp_inr_one, RawPD.swapComp_inr_two, RawPD.swapPar_inr_one,
        RawPD.swapPar_inr_two, hc₀, hp₀, hE]
      refine ⟨1 - τ₀, by linarith [h.mem₀.2], rfl, ?_, fun θ hθ => ?_⟩
      · show (if true = true then (1 : ℝ) else 0) = τ₀ + (1 - τ₀)
        rw [if_pos rfl]
        ring
      · exact h.strand₀ ⟨by linarith [h.mem₀.1, hθ.1], by linarith [hθ.2]⟩
          (Or.inr ⟨hE, by linarith [hθ.1]⟩)
    · have hE : E₀.2 = false := by
        rw [RawPD.swapOut_inr_two, ho₀] at hy
        simpa using hy
      have e3 : Equiv.sumCongr P.edgePerm RawPD.revFour (Sum.inr 2) = Sum.inr 1 := rfl
      rw [e3, RawPD.swapComp_inr_one, RawPD.swapComp_inr_two, RawPD.swapPar_inr_one,
        RawPD.swapPar_inr_two, hc₀, hp₀, hE]
      refine ⟨τ₀, h.mem₀.1, rfl, ?_, fun θ hθ => ?_⟩
      · show τ₀ = (if false = true then (1 : ℝ) else 0) + τ₀
        rw [if_neg (by simp)]
        ring
      · rw [if_neg (by simp), zero_add]
        exact h.strand₀ ⟨hθ.1.le, by linarith [hθ.2, h.mem₀.2]⟩ (Or.inl ⟨hE, hθ.2⟩)
    · have hE : E₁.2 = false := by
        rw [RawPD.swapOut_inr_three, ho₁] at hy
        simpa using hy
      have e3 : Equiv.sumCongr P.edgePerm RawPD.revFour (Sum.inr 3) = Sum.inr 0 := rfl
      rw [e3, RawPD.swapComp_inr_zero, RawPD.swapComp_inr_three, RawPD.swapPar_inr_zero,
        RawPD.swapPar_inr_three, hc₁, hp₁, hE]
      refine ⟨τ₁, h.mem₁.1, rfl, ?_, fun θ hθ => ?_⟩
      · show τ₁ = (if false = true then (1 : ℝ) else 0) + τ₁
        rw [if_neg (by simp)]
        ring
      · rw [if_neg (by simp), zero_add]
        exact h.strand₁ ⟨hθ.1.le, by linarith [hθ.2, h.mem₁.2]⟩ (Or.inl ⟨hE, hθ.2⟩)

/-- The bottom end points of the new diagram sit at the same points of space as those of the old
diagram: the two exchanged strands end at each other's end points. -/
theorem IsSwapOf.curve_inr_eq (h : T'.IsSwapOf T ζ X E₀ E₁ τ₀ τ₁ front)
    (hM : P.IsMarking o T comp par) {k : ℕ} (hk : k + 1 < 2 * N)
    (hc₀ : comp (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) = Sum.inl E₀.1)
    (hp₀ : par (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) = if E₀.2 then 1 else 0)
    (hc₁ : comp (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) = Sum.inl E₁.1)
    (hp₁ : par (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) = if E₁.2 then 1 else 0) (i : Fin (2 * N)) :
    T'.curve (P.swapCompAt comp k hk (Sum.inr (Sum.inl i)))
        (P.swapParAt par k hk τ₀ τ₁ (Sum.inr (Sum.inl i))) =
      T.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i))) := by
  by_cases hi0 : i = ⟨k, Nat.lt_of_succ_lt hk⟩
  · rw [hi0, RawPD.swapCompAt_left, RawPD.swapParAt_left, hc₁, hp₁, hc₀, hp₀]
    exact h.endPoint_right
  by_cases hi1 : i = ⟨k + 1, hk⟩
  · rw [hi1, RawPD.swapCompAt_right, RawPD.swapParAt_right, hc₁, hp₁, hc₀, hp₀]
    exact h.endPoint_left
  · rw [RawPD.swapCompAt_inr _ _ _ _ _ (fun e => hi0 (Sum.inl_injective e))
        (fun e => hi1 (Sum.inl_injective e)),
      RawPD.swapParAt_inr _ _ _ _ _ _ _ (fun e => hi0 (Sum.inl_injective e))
        (fun e => hi1 (Sum.inl_injective e))]
    obtain ⟨e, h1, h2, -, -⟩ := hM.2.2.2.2.2.2.1 i
    have hmono := hM.2.2.2.2.2.2.2.1
    rw [h1, h2]
    refine h.endPoint_of_ne e (fun he => hi0 (hmono.injective ?_))
      (fun he => hi1 (hmono.injective ?_))
    · show (T.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i)))).1 =
        (T.curve (comp (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)))
          (par (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)))).1
      rw [h1, h2, hc₀, hp₀, he]
    · show (T.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i)))).1 =
        (T.curve (comp (Sum.inr (Sum.inl ⟨k + 1, hk⟩)))
          (par (Sum.inr (Sum.inl ⟨k + 1, hk⟩)))).1
      rw [h1, h2, hc₁, hp₁, he]

/-- **The marking of the diagram with one more crossing.**  Let the tangle `T'` be obtained from
the tangle `T` by exchanging the strands of the end points `E₀` and `E₁` below the collar height,
and let the oriented code `(P, o)` be placed on `T` by `comp` and `par`, with its bottom end
points `k` and `k + 1` at `E₀` and `E₁`.  Then the code with a crossing added at the bottom end
points `k` and `k + 1` is placed on `T'`: the old darts keep their places, except that the two
old end points move up to the new crossing. -/
theorem IsSwapOf.isMarking (h : T'.IsSwapOf T ζ X E₀ E₁ τ₀ τ₁ front)
    (hM : P.IsMarking o T comp par) {k : ℕ} (hk : k + 1 < 2 * N)
    (hc₀ : comp (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) = Sum.inl E₀.1)
    (hp₀ : par (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) = if E₀.2 then 1 else 0)
    (hc₁ : comp (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) = Sum.inl E₁.1)
    (hp₁ : par (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) = if E₁.2 then 1 else 0) :
    (P.swap k hk front).IsMarking (o.swap k hk front) T' (P.swapCompAt comp k hk)
      (P.swapParAt par k hk τ₀ τ₁) := by
  have hkk := RawPD.fin_mk_ne_succ hk
  have ho₀ := hM.out_inr hp₀
  have ho₁ := hM.out_inr hp₁
  have hhigh := h.le_height_of_isMarking hM
  have hkey := h.curve_inr_eq hM hk hc₀ hp₀ hc₁ hp₁
  have hM' := hM
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, -, -, -, m13, m14⟩ := hM'
  have hbot' : ∀ e, (T'.endPoint e).2.2 = 0 := fun e =>
    (h.height_eq (Sum.inl e.1) (if e.2 then 1 else 0)).trans (h.ends_bottom e)
  have hi4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  -- the two ends of a strand through a crossing
  have n1 : ∀ (c : Fin (P.numCrossings + 1)) (i : ZMod 4),
      P.swapCompAt comp k hk (Sum.inl (c, i + 2)) = P.swapCompAt comp k hk (Sum.inl (c, i)) ∧
        P.swapParAt par k hk τ₀ τ₁ (Sum.inl (c, i + 2)) =
          P.swapParAt par k hk τ₀ τ₁ (Sum.inl (c, i)) := by
    intro c i
    induction c using Fin.lastCases with
    | last =>
      rcases hi4 i with rfl | rfl | rfl | rfl
      · show P.swapCompAt comp k hk (Sum.inl (Fin.last _, 2)) =
            P.swapCompAt comp k hk (Sum.inl (Fin.last _, 0)) ∧
          P.swapParAt par k hk τ₀ τ₁ (Sum.inl (Fin.last _, 2)) =
            P.swapParAt par k hk τ₀ τ₁ (Sum.inl (Fin.last _, 0))
        rw [RawPD.swapCompAt_last_two, RawPD.swapCompAt_last_zero, RawPD.swapParAt_last_two,
          RawPD.swapParAt_last_zero]
        exact ⟨rfl, rfl⟩
      · show P.swapCompAt comp k hk (Sum.inl (Fin.last _, 3)) =
            P.swapCompAt comp k hk (Sum.inl (Fin.last _, 1)) ∧
          P.swapParAt par k hk τ₀ τ₁ (Sum.inl (Fin.last _, 3)) =
            P.swapParAt par k hk τ₀ τ₁ (Sum.inl (Fin.last _, 1))
        rw [RawPD.swapCompAt_last_three, RawPD.swapCompAt_last_one, RawPD.swapParAt_last_three,
          RawPD.swapParAt_last_one]
        exact ⟨rfl, rfl⟩
      · show P.swapCompAt comp k hk (Sum.inl (Fin.last _, 0)) =
            P.swapCompAt comp k hk (Sum.inl (Fin.last _, 2)) ∧
          P.swapParAt par k hk τ₀ τ₁ (Sum.inl (Fin.last _, 0)) =
            P.swapParAt par k hk τ₀ τ₁ (Sum.inl (Fin.last _, 2))
        rw [RawPD.swapCompAt_last_two, RawPD.swapCompAt_last_zero, RawPD.swapParAt_last_two,
          RawPD.swapParAt_last_zero]
        exact ⟨rfl, rfl⟩
      · show P.swapCompAt comp k hk (Sum.inl (Fin.last _, 1)) =
            P.swapCompAt comp k hk (Sum.inl (Fin.last _, 3)) ∧
          P.swapParAt par k hk τ₀ τ₁ (Sum.inl (Fin.last _, 1)) =
            P.swapParAt par k hk τ₀ τ₁ (Sum.inl (Fin.last _, 3))
        rw [RawPD.swapCompAt_last_three, RawPD.swapCompAt_last_one, RawPD.swapParAt_last_three,
          RawPD.swapParAt_last_one]
        exact ⟨rfl, rfl⟩
    | cast c =>
      rw [RawPD.swapCompAt_castSucc, RawPD.swapCompAt_castSucc, RawPD.swapParAt_castSucc,
        RawPD.swapParAt_castSucc]
      exact m1 (c, i)
  -- the points and velocities at the old crossings
  have e0 : ∀ c : P.Crossing, T'.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))) =
      T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))) := fun c =>
    h.curve_eq _ _ (hhigh (c, 0))
  have e1 : ∀ c : P.Crossing, T'.curve (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))) =
      T.curve (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))) := fun c =>
    h.curve_eq _ _ (hhigh (c, 1))
  have d0 : ∀ c : P.Crossing, deriv (T'.curve (comp (Sum.inl (c, 0)))) (par (Sum.inl (c, 0))) =
      deriv (T.curve (comp (Sum.inl (c, 0)))) (par (Sum.inl (c, 0))) := fun c =>
    h.deriv_eq _ _ (hhigh (c, 0))
  have d1 : ∀ c : P.Crossing, deriv (T'.curve (comp (Sum.inl (c, 1)))) (par (Sum.inl (c, 1))) =
      deriv (T.curve (comp (Sum.inl (c, 1)))) (par (Sum.inl (c, 1))) := fun c =>
    h.deriv_eq _ _ (hhigh (c, 1))
  have n3 : ∀ c : Fin (P.numCrossings + 1),
      T'.curve (P.swapCompAt comp k hk (Sum.inl (c, 0)))
          (P.swapParAt par k hk τ₀ τ₁ (Sum.inl (c, 0))) ≠
        T'.curve (P.swapCompAt comp k hk (Sum.inl (c, 1)))
          (P.swapParAt par k hk τ₀ τ₁ (Sum.inl (c, 1))) ∧
      proj (T'.curve (P.swapCompAt comp k hk (Sum.inl (c, 0)))
          (P.swapParAt par k hk τ₀ τ₁ (Sum.inl (c, 0)))) =
        proj (T'.curve (P.swapCompAt comp k hk (Sum.inl (c, 1)))
          (P.swapParAt par k hk τ₀ τ₁ (Sum.inl (c, 1)))) := by
    intro c
    induction c using Fin.lastCases with
    | last =>
      rw [RawPD.swapCompAt_last_zero, RawPD.swapCompAt_last_one, RawPD.swapParAt_last_zero,
        RawPD.swapParAt_last_one, hc₀, hc₁]
      exact ⟨fun e => h.depth_ne (congrArg (fun p => p.2.1) e).symm,
        h.proj₁.trans h.proj₀.symm⟩
    | cast c =>
      rw [RawPD.swapCompAt_castSucc, RawPD.swapCompAt_castSucc, RawPD.swapParAt_castSucc,
        RawPD.swapParAt_castSucc, e0, e1]
      exact m3 c
  have n4 : ∀ c : Fin (P.numCrossings + 1), (P.swap k hk front).oddOver c = true ↔
      InFront (T'.curve (P.swapCompAt comp k hk (Sum.inl (c, 1)))
          (P.swapParAt par k hk τ₀ τ₁ (Sum.inl (c, 1))))
        (T'.curve (P.swapCompAt comp k hk (Sum.inl (c, 0)))
          (P.swapParAt par k hk τ₀ τ₁ (Sum.inl (c, 0)))) := by
    intro c
    induction c using Fin.lastCases with
    | last =>
      rw [RawPD.swap_oddOver_last, RawPD.swapCompAt_last_zero, RawPD.swapCompAt_last_one,
        RawPD.swapParAt_last_zero, RawPD.swapParAt_last_one, hc₀, hc₁]
      exact ⟨fun hf => ⟨h.proj₀.trans h.proj₁.symm, h.depth_lt.2 hf⟩, fun hI => h.depth_lt.1 hI.2⟩
    | cast c =>
      rw [RawPD.swap_oddOver_castSucc, RawPD.swapCompAt_castSucc, RawPD.swapCompAt_castSucc,
        RawPD.swapParAt_castSucc, RawPD.swapParAt_castSucc, e0, e1]
      exact m4 c
  have n5 : ∀ c : Fin (P.numCrossings + 1),
      (o.swap k hk front).out (Sum.inl (c, 0)) = (o.swap k hk front).out (Sum.inl (c, 1)) ↔
      0 < det2 (proj (deriv (T'.curve (P.swapCompAt comp k hk (Sum.inl (c, 0))))
          (P.swapParAt par k hk τ₀ τ₁ (Sum.inl (c, 0)))))
        (proj (deriv (T'.curve (P.swapCompAt comp k hk (Sum.inl (c, 1))))
          (P.swapParAt par k hk τ₀ τ₁ (Sum.inl (c, 1))))) := by
    intro c
    induction c using Fin.lastCases with
    | last =>
      rw [RawPD.Orientation.swap_out_last_zero, RawPD.Orientation.swap_out_last_one, ho₀, ho₁,
        RawPD.swapCompAt_last_zero, RawPD.swapCompAt_last_one, RawPD.swapParAt_last_zero,
        RawPD.swapParAt_last_one, hc₀, hc₁, Bool.not_not, Bool.not_not]
      exact ⟨fun e => h.det_pos.2 e.symm, fun hd => (h.det_pos.1 hd).symm⟩
    | cast c =>
      have a0 : (o.swap k hk front).out (Sum.inl (c.castSucc, 0)) = o.out (Sum.inl (c, 0)) :=
        o.swap_out_castSucc k hk front (c, 0)
      have a1 : (o.swap k hk front).out (Sum.inl (c.castSucc, 1)) = o.out (Sum.inl (c, 1)) :=
        o.swap_out_castSucc k hk front (c, 1)
      rw [a0, a1, RawPD.swapCompAt_castSucc, RawPD.swapCompAt_castSucc, RawPD.swapParAt_castSucc,
        RawPD.swapParAt_castSucc, d0, d1]
      exact m5 c
  have g_last : proj (T'.curve (P.swapCompAt comp k hk (Sum.inl (Fin.last _, 0)))
      (P.swapParAt par k hk τ₀ τ₁ (Sum.inl (Fin.last _, 0)))) = X := by
    rw [RawPD.swapCompAt_last_zero, RawPD.swapParAt_last_zero, hc₁]
    exact h.proj₁
  have g_cast : ∀ c : P.Crossing, proj (T'.curve (P.swapCompAt comp k hk (Sum.inl (c.castSucc, 0)))
      (P.swapParAt par k hk τ₀ τ₁ (Sum.inl (c.castSucc, 0)))) =
        proj (T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))) := fun c => by
    rw [RawPD.swapCompAt_castSucc, RawPD.swapParAt_castSucc, e0]
  have n6 : BijOn (fun c : Fin (P.numCrossings + 1) =>
      proj (T'.curve (P.swapCompAt comp k hk (Sum.inl (c, 0)))
        (P.swapParAt par k hk τ₀ τ₁ (Sum.inl (c, 0))))) univ T'.crossings := by
    refine ⟨fun c _ => ?_, fun c _ c' _ e => ?_, fun q hq => ?_⟩
    · induction c using Fin.lastCases with
      | last =>
        show proj _ ∈ _
        rw [g_last, h.crossings_eq]
        exact mem_insert _ _
      | cast c =>
        show proj _ ∈ _
        rw [g_cast]
        exact h.crossings_subset (m6.mapsTo (mem_univ c))
    · have e' : proj (T'.curve (P.swapCompAt comp k hk (Sum.inl (c, 0)))
          (P.swapParAt par k hk τ₀ τ₁ (Sum.inl (c, 0)))) =
        proj (T'.curve (P.swapCompAt comp k hk (Sum.inl (c', 0)))
          (P.swapParAt par k hk τ₀ τ₁ (Sum.inl (c', 0)))) := e
      induction c using Fin.lastCases with
      | last =>
        induction c' using Fin.lastCases with
        | last => rfl
        | cast c' =>
          rw [g_last, g_cast] at e'
          exact absurd (e' ▸ m6.mapsTo (mem_univ c')) h.X_notMem
      | cast c =>
        induction c' using Fin.lastCases with
        | last =>
          rw [g_last, g_cast] at e'
          exact absurd (e'.symm ▸ m6.mapsTo (mem_univ c)) h.X_notMem
        | cast c' =>
          rw [g_cast, g_cast] at e'
          rw [m6.injOn (mem_univ c) (mem_univ c') e']
    · rw [h.crossings_eq] at hq
      rcases hq with rfl | hq
      · exact ⟨Fin.last _, mem_univ _, g_last⟩
      · obtain ⟨c, -, hc⟩ := m6.surjOn hq
        exact ⟨c.castSucc, mem_univ _, (g_cast c).trans hc⟩
  have n7 : ∀ i : Fin (2 * N), ∃ e : Fin N × Bool,
      P.swapCompAt comp k hk (Sum.inr (Sum.inl i)) = Sum.inl e.1 ∧
      P.swapParAt par k hk τ₀ τ₁ (Sum.inr (Sum.inl i)) = (if e.2 then 1 else 0) ∧
      (o.swap k hk front).out (Sum.inr (Sum.inl i)) = !e.2 ∧ (T'.endPoint e).2.2 = 0 := by
    intro i
    by_cases hi0 : i = ⟨k, Nat.lt_of_succ_lt hk⟩
    · rw [hi0]
      exact ⟨E₁, by rw [RawPD.swapCompAt_left, hc₁], by rw [RawPD.swapParAt_left, hp₁],
        by rw [RawPD.Orientation.swap_out_left, ho₁], hbot' E₁⟩
    by_cases hi1 : i = ⟨k + 1, hk⟩
    · rw [hi1]
      exact ⟨E₀, by rw [RawPD.swapCompAt_right, hc₀], by rw [RawPD.swapParAt_right, hp₀],
        by rw [RawPD.Orientation.swap_out_right, ho₀], hbot' E₀⟩
    · obtain ⟨e, h1, h2, h3, -⟩ := m7 i
      have q0 : (Sum.inl i : Fin (2 * N) ⊕ Fin 0) ≠ Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩ :=
        fun e => hi0 (Sum.inl_injective e)
      have q1 : (Sum.inl i : Fin (2 * N) ⊕ Fin 0) ≠ Sum.inl ⟨k + 1, hk⟩ :=
        fun e => hi1 (Sum.inl_injective e)
      exact ⟨e, by rw [RawPD.swapCompAt_inr _ _ _ _ _ q0 q1, h1],
        by rw [RawPD.swapParAt_inr _ _ _ _ _ _ _ q0 q1, h2],
        by rw [RawPD.Orientation.swap_out_inr o k hk front _ q0 q1, h3], hbot' e⟩
  have n8 : StrictMono (fun i : Fin (2 * N) =>
      (T'.curve (P.swapCompAt comp k hk (Sum.inr (Sum.inl i)))
        (P.swapParAt par k hk τ₀ τ₁ (Sum.inr (Sum.inl i)))).1) := by
    intro i j hij
    show (T'.curve _ _).1 < (T'.curve _ _).1
    rw [hkey i, hkey j]
    exact m8 hij
  have n9 : ∀ e, (T'.endPoint e).2.2 = 0 → ∃ i : Fin (2 * N),
      T'.curve (P.swapCompAt comp k hk (Sum.inr (Sum.inl i)))
        (P.swapParAt par k hk τ₀ τ₁ (Sum.inr (Sum.inl i))) = T'.endPoint e := by
    intro e _
    by_cases he0 : e = E₀
    · obtain ⟨i, hi⟩ := m9 E₁ (h.ends_bottom E₁)
      exact ⟨i, by rw [hkey i, hi, he0, h.endPoint_left]⟩
    by_cases he1 : e = E₁
    · obtain ⟨i, hi⟩ := m9 E₀ (h.ends_bottom E₀)
      exact ⟨i, by rw [hkey i, hi, he1, h.endPoint_right]⟩
    · obtain ⟨i, hi⟩ := m9 e (h.ends_bottom e)
      exact ⟨i, by rw [hkey i, hi, h.endPoint_of_ne e he0 he1]⟩
  have n13 : ∀ d : (P.swap k hk front).Dart, (o.swap k hk front).out d = true → ∃ δ > 0,
      P.swapCompAt comp k hk ((P.swap k hk front).edge d) = P.swapCompAt comp k hk d ∧
      SameParam (P.swapCompAt comp k hk d)
        (P.swapParAt par k hk τ₀ τ₁ ((P.swap k hk front).edge d))
        (P.swapParAt par k hk τ₀ τ₁ d + δ) ∧
      ∀ θ ∈ Ioo 0 δ, proj (T'.curve (P.swapCompAt comp k hk d)
        (P.swapParAt par k hk τ₀ τ₁ d + θ)) ∉ T'.crossings := by
    intro d hd
    obtain ⟨δ, hδ, a1, a2, a3⟩ := h.edge_aux hM hkk hc₀ hp₀ hc₁ hp₁ _ hd
    refine ⟨δ, hδ, ?_, ?_, a3⟩
    · show RawPD.swapComp comp _ _ ((P.swapDart _ _).symm ((P.swap k hk front).edge d)) = _
      rw [RawPD.swapDart_symm_edge]
      exact a1
    · show SameParam _ (RawPD.swapPar par _ _ τ₀ τ₁
        ((P.swapDart _ _).symm ((P.swap k hk front).edge d))) _
      rw [RawPD.swapDart_symm_edge]
      exact a2
  have n14 : P.loops = Nat.card {j : Fin l // ∀ t, proj (T'.circle j t) ∉ T'.crossings} := by
    rw [m14]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun j => ⟨fun hj t hx => ?_, fun hj t hx => ?_⟩)
    · rcases h.cross (Sum.inr j) t (fun i hi => by cases hi) hx with c1 | c1 | c1
      · exact hj t c1
      · cases c1.1
      · cases c1.1
    · have e := h.curve_eq (Sum.inr j) t (h.circle_high j t)
      refine hj t ?_
      show proj (T'.curve (Sum.inr j) t) ∈ _
      rw [e]
      exact h.crossings_subset hx
  exact ⟨fun x => n1 x.1 x.2,
    fun d => RawPD.swapPar_mem P par τ₀ τ₁ ⟨h.mem₀.1.le, h.mem₀.2.le⟩ ⟨h.mem₁.1.le, h.mem₁.2.le⟩
      m2 _,
    n3, n4, n5, n6, n7, n8, n9, fun i => i.elim0, fun i => i.elim0,
    fun e he => absurd ((hbot' e).symm.trans he) (ne_of_lt T'.height_pos), n13, n14⟩

end TangleB


end SwapMarking

section SwapGeneric

/-!
## Exchanging two strands keeps a tangle in generic position

Let the tangle `T'` arise from the tangle `T` by exchanging two strands below a collar height,
in the sense of `TangleB.IsSwapOf`.  If the projection of `T` is generic, so is the projection of
`T'`: above the collar height the two tangles agree to first order, and below it the new tangle
moves vertically and has a single, transversal, double point.

Main results of this part:

* `TangleB.IsSwapOf.hasGenericProjection`: the new tangle is in generic position.
-/

open Set

namespace TangleB

variable {N l : ℕ} {T T' : TangleB N l} {ζ : ℝ} {X : ℝ × ℝ} {E₀ E₁ : Fin N × Bool} {τ₀ τ₁ : ℝ}
  {front : Bool}

/-- The points of a tangle are the points of its components: those of an arc at the parameters
of the unit interval, and those of a closed curve at all parameters. -/
theorem mem_carrier_iff_exists_curve (T : TangleB N l) {p : ℝ × ℝ × ℝ} :
    p ∈ T.carrier ↔ ∃ (x : Fin N ⊕ Fin l) (t : ℝ),
      (∀ i, x = Sum.inl i → t ∈ Icc (0 : ℝ) 1) ∧ p = T.curve x t := by
  constructor
  · rintro (hp | hp)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      obtain ⟨t, ht, rfl⟩ := hi
      exact ⟨Sum.inl i, t, fun _ _ => ht, rfl⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      obtain ⟨t, rfl⟩ := hj
      exact ⟨Sum.inr j, t, fun _ hi => absurd hi Sum.inr_ne_inl, rfl⟩
  · rintro ⟨i | j, t, ht, rfl⟩
    · exact Or.inl (mem_iUnion.2 ⟨i, t, ht i rfl, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)

/-- The points of a tangle with their velocities are those of its components: for an arc at the
parameters of the unit interval, and for a closed curve at all parameters. -/
theorem mem_jets_iff_exists_curve (T : TangleB N l) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ T.jets ↔ ∃ (x : Fin N ⊕ Fin l) (t : ℝ),
      (∀ i, x = Sum.inl i → t ∈ Icc (0 : ℝ) 1) ∧ j = (T.curve x t, deriv (T.curve x) t) := by
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩)
    · exact ⟨Sum.inl i, t, fun _ _ => ht, rfl⟩
    · exact ⟨Sum.inr k, t, fun _ hi => absurd hi Sum.inr_ne_inl, rfl⟩
  · rintro ⟨i | k, t, ht, rfl⟩
    · exact Or.inl ⟨i, t, ht i rfl, rfl⟩
    · exact Or.inr ⟨k, t, rfl⟩

/-- Below the collar height, a point of the new tangle that lies over a crossing of its diagram
is one of the two points over the new crossing. -/
theorem IsSwapOf.eq_of_low_of_mem_crossings (h : T'.IsSwapOf T ζ X E₀ E₁ τ₀ τ₁ front)
    (x : Fin N ⊕ Fin l) (t : ℝ) (ht : ∀ i, x = Sum.inl i → t ∈ Icc (0 : ℝ) 1)
    (hlow : (T.curve x t).2.2 < ζ) (hx : proj (T'.curve x t) ∈ T'.crossings) :
    (x = Sum.inl E₀.1 ∧ t = τ₀) ∨ (x = Sum.inl E₁.1 ∧ t = τ₁) := by
  rcases h.cross x t ht hx with h1 | h1
  · have h2 : ζ ≤ (T.curve x t).2.2 := h.crossings_high (proj (T.curve x t)) h1
    exact absurd h2 (not_le.2 hlow)
  · exact h1

/-- A tangle in generic position stays in generic position when two of its strands are exchanged
below the collar height. -/
theorem IsSwapOf.hasGenericProjection (h : T'.IsSwapOf T ζ X E₀ E₁ τ₀ τ₁ front)
    (hgen : T.HasGenericProjection) : T'.HasGenericProjection := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨x, t, ht, rfl⟩ := (mem_jets_iff_exists_curve T').1 hj
    by_cases hz : ζ ≤ (T.curve x t).2.2
    · have h1 := hgen.1 _ ((mem_jets_iff_exists_curve T).2 ⟨x, t, ht, rfl⟩)
      rw [← h.deriv_eq x t hz] at h1
      exact h1
    · rw [not_le] at hz
      rcases x with i | k
      · intro h0
        have h1 : (deriv (T'.curve (Sum.inl i)) t).2.2 = 0 := congrArg Prod.snd h0
        rw [h.deriv_height_eq (Sum.inl i) t] at h1
        exact h.low_deriv i t (ht i rfl) hz h1
      · exact absurd (h.circle_high k t) (not_le.2 hz)
  · intro j hj j' hj' hne hproj
    obtain ⟨x, t, ht, rfl⟩ := (mem_jets_iff_exists_curve T').1 hj
    obtain ⟨x', t', ht', rfl⟩ := (mem_jets_iff_exists_curve T').1 hj'
    have hheight : (T.curve x t).2.2 = (T.curve x' t').2.2 := by
      rw [← h.height_eq, ← h.height_eq]
      have h3 : (proj (T'.curve x t)).2 = (proj (T'.curve x' t')).2 := congrArg Prod.snd hproj
      exact h3
    by_cases hz : ζ ≤ (T.curve x t).2.2
    · have hz' : ζ ≤ (T.curve x' t').2.2 := hz.trans_eq hheight
      have e := h.curve_eq x t hz
      have e' := h.curve_eq x' t' hz'
      have h1 := hgen.2.1 _ ((mem_jets_iff_exists_curve T).2 ⟨x, t, ht, rfl⟩) _
        ((mem_jets_iff_exists_curve T).2 ⟨x', t', ht', rfl⟩)
        (by rw [← e, ← e']; exact hne) (by rw [← e, ← e']; exact hproj)
      rw [← h.deriv_eq x t hz, ← h.deriv_eq x' t' hz'] at h1
      exact h1
    · rw [not_le] at hz
      have hz' : (T.curve x' t').2.2 < ζ := lt_of_eq_of_lt hheight.symm hz
      have hp : T'.curve x t ∈ T'.carrier :=
        (mem_carrier_iff_exists_curve T').2 ⟨x, t, ht, rfl⟩
      have hp' : T'.curve x' t' ∈ T'.carrier :=
        (mem_carrier_iff_exists_curve T').2 ⟨x', t', ht', rfl⟩
      have hc : proj (T'.curve x t) ∈ T'.crossings := ⟨_, hp, _, hp', hne, rfl, hproj.symm⟩
      have hc' : proj (T'.curve x' t') ∈ T'.crossings := ⟨_, hp, _, hp', hne, hproj, rfl⟩
      rcases h.eq_of_low_of_mem_crossings x t ht hz hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h.eq_of_low_of_mem_crossings x' t' ht' hz' hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hne
      · intro h0
        refine h.det_ne ?_
        have h1 : ∀ u v : ℝ × ℝ, det2 u v = -det2 v u := fun u v => by
          unfold det2
          ring
        rw [h1]
        exact neg_eq_zero.2 h0
      · exact h.det_ne
      · exact absurd rfl hne
  · intro p hp q hq r hr hpq hqr
    obtain ⟨x, t, ht, rfl⟩ := (mem_carrier_iff_exists_curve T').1 hp
    obtain ⟨y, s, hs, rfl⟩ := (mem_carrier_iff_exists_curve T').1 hq
    obtain ⟨w, u, hu, rfl⟩ := (mem_carrier_iff_exists_curve T').1 hr
    have h1 : (T.curve x t).2.2 = (T.curve y s).2.2 := by
      rw [← h.height_eq, ← h.height_eq]
      have h3 : (proj (T'.curve x t)).2 = (proj (T'.curve y s)).2 := congrArg Prod.snd hpq
      exact h3
    have h2 : (T.curve y s).2.2 = (T.curve w u).2.2 := by
      rw [← h.height_eq, ← h.height_eq]
      have h3 : (proj (T'.curve y s)).2 = (proj (T'.curve w u)).2 := congrArg Prod.snd hqr
      exact h3
    by_cases hz : ζ ≤ (T.curve x t).2.2
    · have hzy : ζ ≤ (T.curve y s).2.2 := hz.trans_eq h1
      have hzw : ζ ≤ (T.curve w u).2.2 := hzy.trans_eq h2
      simp only [h.curve_eq x t hz, h.curve_eq y s hzy, h.curve_eq w u hzw] at hpq hqr ⊢
      exact hgen.2.2 _ ((mem_carrier_iff_exists_curve T).2 ⟨x, t, ht, rfl⟩) _
        ((mem_carrier_iff_exists_curve T).2 ⟨y, s, hs, rfl⟩) _
        ((mem_carrier_iff_exists_curve T).2 ⟨w, u, hu, rfl⟩) hpq hqr
    · rw [not_le] at hz
      have hzy : (T.curve y s).2.2 < ζ := lt_of_eq_of_lt h1.symm hz
      have hzw : (T.curve w u).2.2 < ζ := lt_of_eq_of_lt h2.symm hzy
      by_contra hcon
      rw [not_or, not_or] at hcon
      obtain ⟨n1, n2, n3⟩ := hcon
      have hc : proj (T'.curve x t) ∈ T'.crossings := ⟨_, hp, _, hq, n1, rfl, hpq.symm⟩
      have hcy : proj (T'.curve y s) ∈ T'.crossings := ⟨_, hp, _, hq, n1, hpq, rfl⟩
      have hcw : proj (T'.curve w u) ∈ T'.crossings := ⟨_, hq, _, hr, n2, hqr, rfl⟩
      rcases h.eq_of_low_of_mem_crossings x t ht hz hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h.eq_of_low_of_mem_crossings y s hs hzy hcy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h.eq_of_low_of_mem_crossings w u hu hzw hcw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals first | exact n1 rfl | exact n2 rfl | exact n3 rfl

end TangleB


end SwapGeneric

section PresentsSwap

/-!
## The diagram of a half twist

A half twist of a tangle that is collared at the bottom face turns the two vertical segments
over two neighbouring places of the bottom line around each other.  By
`TangleB.IsTwistOf.isSwapOf` this is an exchange of two strands with one crossing, so the
projection of the twisted tangle is generic (`TangleB.IsSwapOf.hasGenericProjection`) and the
code with one crossing added at the two bottom end points is placed on it
(`TangleB.IsSwapOf.isMarking`).  The only thing left to see is that the two bottom end points
`k` and `k + 1` of the code are the end points of the tangle at the places `k + 1` and `k + 2`:
the code numbers its bottom end points from left to right, and the end points of a collared
tangle are exactly the places `1, …, 2 N`.

Main results of this part:

* `TangleB.RawPD.IsMarking.curve_inr_of_isBottomCollared`: the bottom end point `j` of a code placed
  on a bottom-collared tangle is the point `(j + 1, 0, 0)`.
* `TangleB.RawPD.Presents.swap_of_isTwistOf`: the code of the diagram of a half twist.
-/

namespace TangleB

variable {N l : ℕ}

/-- A strictly increasing sequence of `n` natural numbers below `n` is `0, 1, …, n - 1`. -/
theorem strictMono_fin_val {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) (hlt : ∀ j, f j < n)
    (j : Fin n) : f j = j := by
  have hg : StrictMono (fun j : Fin n => (⟨f j, hlt j⟩ : Fin n)) := fun i j hij => hf hij
  have hsurj : Function.Surjective (fun j : Fin n => (⟨f j, hlt j⟩ : Fin n)) :=
    Finite.injective_iff_surjective.1 hg.injective
  have hid := (hg.range_inj strictMono_id).1 (by rw [hsurj.range_eq, Set.range_id])
  exact congrArg Fin.val (congrFun hid j)

/-- In a diagram code placed on a bottom-collared tangle, the bottom end point `j` sits at the
place `j + 1` of the bottom line. -/
theorem RawPD.IsMarking.curve_inr_of_isBottomCollared {T : TangleB N l} {η ζ : ℝ}
    (hT : T.IsBottomCollared η ζ) {P : RawPD (2 * N) 0} {o : P.Orientation}
    {comp : P.Dart → Fin N ⊕ Fin l} {par : P.Dart → ℝ} (hM : P.IsMarking o T comp par)
    (j : Fin (2 * N)) :
    T.curve (comp (Sum.inr (Sum.inl j))) (par (Sum.inr (Sum.inl j))) = ((j : ℝ) + 1, 0, 0) := by
  have hex : ∀ j : Fin (2 * N), ∃ p : ℕ, p < 2 * N ∧
      T.curve (comp (Sum.inr (Sum.inl j))) (par (Sum.inr (Sum.inl j))) = ((p : ℝ) + 1, 0, 0) := by
    intro j
    obtain ⟨e, h1, h2, -, -⟩ := hM.2.2.2.2.2.2.1 j
    obtain ⟨p, q, hp, hq, h0, h1'⟩ := hT.2.2.2.2.1 e.1
    rw [h1, h2]
    cases he : e.2
    · exact ⟨p, hp, by simpa [curve] using h0⟩
    · exact ⟨q, hq, by simpa [curve] using h1'⟩
  choose f hf hfeq using hex
  have hmono : StrictMono f := by
    intro i i' hii
    have h1 := hM.2.2.2.2.2.2.2.1 hii
    simp only [hfeq] at h1
    have h2 : (f i : ℝ) < f i' := by linarith
    exact_mod_cast h2
  rw [hfeq j, strictMono_fin_val hmono hf j]

/-- **The diagram of a half twist.**  If the oriented code `(P, o)` is the code of the diagram
of a bottom-collared tangle `T`, then the code with a crossing added at the bottom end points
`k` and `k + 1` is the code of the diagram of the half twist of `T` that exchanges the end
points at the places `k + 1` and `k + 2`. -/
theorem RawPD.Presents.swap_of_isTwistOf {T T' : TangleB N l} {P : RawPD (2 * N) 0}
    {o : P.Orientation} (hP : P.Presents o T) {η ζ : ℝ} (hT : T.IsBottomCollared η ζ) {k : ℕ}
    (hk : k + 1 < 2 * N) {front : Bool} (h : T'.IsTwistOf T ζ k front) :
    (P.swap k hk front).Presents (o.swap k hk front) T' := by
  obtain ⟨hgen, comp, par, hM⟩ := hP
  obtain ⟨E₀, hc₀, hp₀, -, -⟩ := hM.2.2.2.2.2.2.1 ⟨k, Nat.lt_of_succ_lt hk⟩
  obtain ⟨E₁, hc₁, hp₁, -, -⟩ := hM.2.2.2.2.2.2.1 ⟨k + 1, hk⟩
  have h₀ : T.endPoint E₀ = ((k : ℝ) + 1, 0, 0) := by
    have e := hM.curve_inr_of_isBottomCollared hT ⟨k, Nat.lt_of_succ_lt hk⟩
    rw [hc₀, hp₀] at e
    exact e
  have h₁ : T.endPoint E₁ = ((k : ℝ) + 2, 0, 0) := by
    have e := hM.curve_inr_of_isBottomCollared hT ⟨k + 1, hk⟩
    rw [hc₁, hp₁] at e
    have e2 : (((k + 1 : ℕ) : ℝ) + 1 : ℝ) = (k : ℝ) + 2 := by
      push_cast
      ring
    rw [← e2]
    exact e
  obtain ⟨τ₀, τ₁, hS⟩ := h.isSwapOf hT hk h₀ h₁
  exact ⟨hS.hasGenericProjection hgen, _, _, hS.isMarking hM hk hc₀ hp₀ hc₁ hp₁⟩

end TangleB


end PresentsSwap
