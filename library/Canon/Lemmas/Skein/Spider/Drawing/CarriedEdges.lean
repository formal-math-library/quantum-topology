/-
Homeomorphisms that carry the labels of a drawn web along its edges.
-/
import Canon.Lemmas.Skein.Spider.Drawing.WebEdges

/-!
# Labels carried along the edges of a drawn web

A homeomorphism that carries one drawn web onto another carries all the labels as soon as it carries
them at the vertices and at one point of each edge. At a vertex it carries them when it carries the
legs to those of a turn of the vertex.

## Main results

* `Skein.PlanarWebSignature.carriesLabels_of_edges`: labels are carried along the edges.
* `Skein.PlanarWebSignature.eventually_view_eq_of_legs`: the labels at a turned vertex.
-/

open Complex Set Topology Filter

namespace Skein.WebDrawing

variable {C X : Type*} {τ : C → C} {G G' : Set ℂ} {V V' : ℂ → ℂ → Set (C ⊕ X)}

/-- A point of an edge is not isolated. -/
theorem IsEdgePoint.frequently_ne {z : ℂ} (h : IsEdgePoint τ G V z) (hz : z ∈ G) :
    ∃ᶠ w in 𝓝[G] z, w ≠ z := by
  obtain ⟨ρ, σ, K, c, hρ, hσ, hρσ, hK, hG, -⟩ := h
  obtain ⟨h₁, h₂⟩ := hG.self_of_nhds.1 hz
  have h₃ : Tendsto σ (𝓝 (ρ z)) (𝓝 z) := by
    conv_rhs => rw [← h₂]
    exact hσ.tendsto _
  have h₄ : Tendsto σ (𝓝[<] (ρ z)) (𝓝[G] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h₃.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h₃.eventually hG)] with s hs hs'
    exact hs'.2 (by rw [hρσ]; exact ⟨hK (le_of_lt hs) h₁, rfl⟩)
  refine h₄.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs e
  rw [mem_Iio, ← e, hρσ] at hs
  exact lt_irrefl _ hs

end Skein.WebDrawing

namespace Skein.PlanarWebSignature

open WebDrawing

variable {S : PlanarWebSignature} {t : List S.Colour} {d d' : S.Web [] t} {ψ : ℂ ≃ₜ ℂ}

/-- The ends at the top are natural numbers, and each has the colour of a letter. -/
theorem exists_top (d : S.Web [] t) {a : ℂ} (ha : a ∈ drawing d.1) (h0 : a.im = 0) :
    ∃ i : ℕ, a = i ∧ (∀ j < d.1.length, a ≠ (numbers d).point j) ∧ ∃ c, t[i]? = some c ∧
      ∀ᶠ w in 𝓝[drawing d.1] a, view d.1 a w =
        {b | a.im < w.im ∧ b = .inl c ∨ w.im < a.im ∧ b = .inl (S.dual c)} := by
  have hN : (numbers d).height d.1.length = 0 := Numbers.height_length
  have hp : ∀ j < d.1.length, a ≠ (numbers d).point j := fun j hj e => by
    have h₁ : a.im = (numbers d).height j + 1 := congrArg im e
    have h₂ := Numbers.height_le_height (W := numbers d).2 (Nat.succ_le_of_lt hj)
    rw [Nat.succ_eq_add_one, Numbers.height_succ] at h₂
    linarith
  obtain ⟨j, hj, e⟩ | ⟨T, hT, haT⟩ := exists_mem_strands d ha
  · exact absurd e (hp j hj)
  obtain ⟨-, L, hL, i, hc, hs⟩ := exists_strandSet_of_mem_strands d hT haT
  have hV := eventually_view_eq d hp hL hc hs
  obtain ⟨-, h₁, h₂⟩ := Numbers.re_eq_of_mem_strandSet (List.getElem?_eq_some_iff.1 hc).1 hs
  obtain rfl : L = d.1.length := by
    by_contra hne
    have h₃ := Numbers.height_le_height (W := numbers d).2 (Nat.succ_le_of_lt (hL.lt_of_ne hne))
    rw [Nat.succ_eq_add_one, Numbers.height_succ] at h₃
    linarith
  rw [levelWord_length d.2] at hc
  refine ⟨i, Complex.ext ?_ (by simpa using h0), hp, _, hc, hV⟩
  rw [h₂, h0, hN, sub_self, Numbers.strand, strand_of_nonneg le_rfl]
  simp

/-- The labels that one sees from the ends at the top are carried. -/
theorem eventually_view_eq_of_im_eq_zero (hfix : ∀ z, 0 ≤ z.im → ψ z = z)
    (hψ : ψ '' drawing d.1 = drawing d'.1) {a : ℂ} (ha : a ∈ drawing d.1) (h0 : a.im = 0) :
    ∀ᶠ w in 𝓝[drawing d.1] a, view d.1 a w = view d'.1 (ψ a) (ψ w) := by
  have ha' : ψ a = a := hfix a h0.ge
  obtain ⟨i, hi, -, c, hc, hV⟩ := exists_top d ha h0
  obtain ⟨i', hi', -, c', hc', hV'⟩ := exists_top d' (hψ ▸ ⟨a, ha, ha'⟩) h0
  obtain rfl : i = i' := by exact_mod_cast hi.symm.trans hi'
  obtain rfl : c = c' := Option.some_injective _ (hc.symm.trans hc')
  have hψt := CarriesLabels.tendsto hψ a
  rw [ha'] at hψt ⊢
  filter_upwards [hV, hψt.eventually hV', self_mem_nhdsWithin] with w hw hw' hwd
  have h₁ := im_nonpos_of_mem_drawing hwd
  have h₂ := im_nonpos_of_mem_drawing (hψ ▸ mem_image_of_mem ψ hwd)
  have h₃ : w.im < 0 ↔ (ψ w).im < 0 := by
    refine ⟨fun h => h₂.lt_of_ne fun e => h.ne ?_, fun h => h₁.lt_of_ne fun e => h.ne ?_⟩
    · rw [← ψ.injective (hfix _ e.ge), e]
    · rw [hfix _ e.ge, e]
  rw [hw, hw', h0, h₃]
  simp [h₁.not_gt, h₂.not_gt]

/-- **A homeomorphism carries the labels of a drawn web** when it carries them at the vertices and
at one point of each edge; at the ends at the top they are carried anyway. -/
theorem carriesLabels_of_edges (hfix : ∀ z, 0 ≤ z.im → ψ z = z)
    (hψ : ψ '' drawing d.1 = drawing d'.1) (hn : ψ '' nodes d.1 = nodes d'.1)
    (hv : ∀ z ∈ nodes d.1, ∀ᶠ w in 𝓝[drawing d.1] z, view d.1 z w = view d'.1 (ψ z) (ψ w))
    (he : ∀ z ∈ drawing d.1 \ nodes d.1, ∃ A ⊆ drawing d.1 \ nodes d.1, IsPreconnected A ∧ z ∈ A ∧
      ∃ a ∈ A, a.im = 0 ∨ ∀ᶠ w in 𝓝[drawing d.1] a, view d.1 a w = view d'.1 (ψ a) (ψ w)) :
    CarriesLabels ψ d.1 d'.1 := by
  refine ⟨hfix, hψ, fun z hz => ?_⟩
  by_cases hzn : z ∈ nodes d.1
  · exact hv z hzn
  obtain ⟨A, hA, hAc, hzA, a, ha, h⟩ := he z ⟨hz, hzn⟩
  have h₁ : ∀ᶠ w in 𝓝[drawing d.1] a, view d.1 a w = view d'.1 (ψ a) (ψ w) :=
    h.elim (eventually_view_eq_of_im_eq_zero hfix hψ (hA ha).1) id
  have h₂ : ∀ z ∈ A, IsEdgePoint S.dual (drawing d.1) (view d.1) z ∧
      IsEdgePoint S.dual (drawing d'.1) (view d'.1) (ψ z) := fun z hz =>
    ⟨isEdgePoint d (hA hz).1 (hA hz).2, isEdgePoint d' (hψ ▸ mem_image_of_mem ψ (hA hz).1)
      fun h => (hA hz).2 (ψ.injective.mem_set_image.1 (hn ▸ h))⟩
  exact (Meets.eventually_eq S.dual_dual hψ hAc (fun z hz => (hA hz).1) h₂ ha hzA
    (((h₂ a ha).1.frequently_ne (hA ha).1).and_eventually h₁)).2

/-- The legs of the turns of a vertex. -/
theorem legs_turn_iterate (v : S.Vertex) (k : ℕ) : S.legs (S.turn^[k] v) = (S.legs v).rotate k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', S.legs_turn, ih, List.rotate_rotate]

/-- Further turns give back the vertex. -/
theorem exists_turn_iterate_eq (v : S.Vertex) (k : ℕ) : ∃ m, S.turn^[m + k] v = v := by
  rcases S.turn_orbit v with h | ⟨h, -⟩
  · exact ⟨0, Function.iterate_fixed h _⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.2 h).ne'
    refine ⟨n * k, ?_⟩
    have : Function.IsPeriodicPt S.turn (S.legs v).length v := S.turn_iterate v
    rw [← Nat.succ_mul, ← hn, mul_comm]
    exact this.const_mul k

/-- **The labels at a vertex are carried** when its legs are carried to those of a turn of it. -/
theorem eventually_view_eq_of_legs (hψ : ψ '' drawing d.1 = drawing d'.1) {j j' : ℕ}
    {x x' : S.Layer} (hx : d.1[j]? = some x) (hx' : d'.1[j']? = some x') {v : S.Vertex} {k : ℕ}
    (hv : x.2.1 = .vertex v) (hv' : x'.2.1 = .vertex (S.turn^[k] v))
    (hz : ψ ((numbers d).point j) = (numbers d').point j')
    (h : ∀ i < (S.legs v).length, ∀ᶠ w in 𝓝 ((numbers d).point j),
      w ∈ segment ℝ ((numbers d).point j) ((numbers d).point j +
        legDirection (S.legs v).length ((i + k) % (S.legs v).length)) ↔
      ψ w ∈ segment ℝ ((numbers d').point j')
        ((numbers d').point j' + legDirection (S.legs v).length i)) :
    ∀ᶠ w in 𝓝[drawing d.1] (numbers d).point j,
      view d.1 ((numbers d).point j) w = view d'.1 (ψ ((numbers d).point j)) (ψ w) := by
  have hψt := CarriesLabels.tendsto hψ ((numbers d).point j)
  have h₁ := nhdsWithin_le_nhds (s := drawing d.1)
    ((finite_lt_nat (S.legs v).length).eventually_all.2 h)
  rw [hz] at hψt ⊢
  have hl : (S.legs (S.turn^[k] v)).length = (S.legs v).length := by
    rw [legs_turn_iterate, List.length_rotate]
  filter_upwards [eventually_view_vertex d hx hv,
    hψt.eventually (eventually_view_vertex d' hx' hv'), h₁] with w hw hw' hlegs
  by_cases hwz : w = (numbers d).point j
  · rw [hwz, hz]
    ext (a | a)
    · simp [view]
    · rw [inr_mem_view_point_iff d hx, inr_mem_view_point_iff d' hx', hv, hv']
      constructor
      · rintro ⟨v', e, i, rfl, -⟩
        obtain rfl : v = v' := by simpa using e
        obtain ⟨m, hm⟩ := exists_turn_iterate_eq v k
        refine ⟨_, rfl, i + m, ?_, .inl rfl⟩
        rw [← Function.iterate_add_apply, add_assoc, Function.iterate_add_apply, hm]
      · rintro ⟨v', e, i, rfl, -⟩
        obtain rfl : S.turn^[k] v = v' := by simpa using e
        exact ⟨v, rfl, i + k, by rw [Function.iterate_add_apply], .inl rfl⟩
  · obtain ⟨i, c, hi, hwi, e⟩ := hw.resolve_left hwz
    obtain ⟨i', c', hi', hwi', e'⟩ := hw'.resolve_left fun h => hwz (ψ.injective (h.trans hz.symm))
    have hlt := (List.getElem?_eq_some_iff.1 hi').1
    rw [hl] at hlt hwi'
    obtain rfl : i = (i' + k) % (S.legs v).length := by
      obtain ⟨-, -, h₂⟩ := mem_segment_legDirection_iff.1 hwi
      obtain ⟨-, -, h₃⟩ := mem_segment_legDirection_iff.1 ((hlegs i' hlt).2 hwi')
      have h₄ : w.im - ((numbers d).point j).im ≠ 0 := fun h₄ =>
        hwz (Complex.ext (by rw [h₂, h₄]; ring) (sub_eq_zero.1 h₄))
      rw [h₂, add_right_inj, mul_right_inj' h₄, sub_left_inj] at h₃
      exact_mod_cast h₃
    rw [legs_turn_iterate, List.getElem?_rotate hlt, hi] at hi'
    have hp : Function.IsPeriodicPt S.turn (S.legs v).length v := S.turn_iterate v
    rw [e, e', ← Function.iterate_add_apply, hp.iterate_mod_apply, Option.some_injective _ hi']

end Skein.PlanarWebSignature
