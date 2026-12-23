/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.DiscFlaps
import Canon.Lemmas.Surface.ArcChain
import Canon.Lemmas.Surface.BoundaryGluing.BandGluing

/-!
# Bands glued in thirds: the disc with its flaps

Let `b j` be bands over a disc `D₀` whose sides are glued in thirds (`Surface.IsBandGluing`).
Every band is cut into its three thirds `t ≤ 1 / 3`, `1 / 3 ≤ t ≤ 2 / 3` and `2 / 3 ≤ t`.  The
two end thirds of a band which is not glued are flaps of the disc, attached along the sides
`t = 0` and `t = 1`, and so is the middle third of a glued band, attached along its side `s = 0`.
The disc with these flaps is again compact and simply connected; the remaining thirds of the
bands are bands over it.

## Main definitions

* `Surface.IsBandGluing.thirdsCore D₀ b G`: the disc with the middle thirds of the glued bands
  and the end thirds of the other bands.

## Main results

* `Surface.IsBandGluing.mem_thirdsCore_iff`: the points of the disc with its flaps.
* `Surface.IsBandGluing.isCompact_thirdsCore`,
  `Surface.IsBandGluing.isSimplyConnected_thirdsCore`: the disc with its flaps is compact and
  simply connected.
-/

open Set Function Topology unitInterval

noncomputable section

namespace Surface

namespace IsBandGluing

variable {X : Type*} [TopologicalSpace X] {J : Type*} {D₀ : Set X}
  {b : J → C(I × I, X)} {G : Set J} {τ : J → J}

/-- The **disc with its flaps**: the disc `D₀` with the middle thirds of the bands `j ∈ G` and
the two end thirds of the other bands. -/
def thirdsCore (D₀ : Set X) (b : J → C(I × I, X)) (G : Set J) : Set X :=
  D₀ ∪ (⋃ j ∈ G, b j '' {p | 1 / 3 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 / 3}) ∪
    ⋃ j ∈ Gᶜ, b j '' {p | (p.2 : ℝ) ≤ 1 / 3 ∨ 2 / 3 ≤ (p.2 : ℝ)}

/-- The points of the disc with its flaps. -/
theorem mem_thirdsCore_iff {x : X} : x ∈ thirdsCore D₀ b G ↔ x ∈ D₀ ∨
    (∃ j ∈ G, ∃ p : I × I, 1 / 3 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 / 3 ∧ b j p = x) ∨
    ∃ j ∉ G, ∃ p : I × I, ((p.2 : ℝ) ≤ 1 / 3 ∨ 2 / 3 ≤ (p.2 : ℝ)) ∧ b j p = x := by
  simp only [thirdsCore, mem_union, mem_iUnion, mem_image, mem_ofPred_eq, mem_compl_iff,
    exists_prop, or_assoc, and_assoc]

/-- The disc lies in the disc with its flaps. -/
theorem subset_thirdsCore : D₀ ⊆ thirdsCore D₀ b G := fun _ hx =>
  mem_thirdsCore_iff.2 (Or.inl hx)

/-- The middle third of a glued band lies in the disc with its flaps. -/
theorem apply_mem_thirdsCore_of_mem {j : J} (hj : j ∈ G) {p : I × I} (h1 : 1 / 3 ≤ (p.2 : ℝ))
    (h2 : (p.2 : ℝ) ≤ 2 / 3) : b j p ∈ thirdsCore D₀ b G :=
  mem_thirdsCore_iff.2 (Or.inr (Or.inl ⟨j, hj, p, h1, h2, rfl⟩))

/-- The end thirds of a band which is not glued lie in the disc with its flaps. -/
theorem apply_mem_thirdsCore_of_notMem {j : J} (hj : j ∉ G) {p : I × I}
    (h : (p.2 : ℝ) ≤ 1 / 3 ∨ 2 / 3 ≤ (p.2 : ℝ)) : b j p ∈ thirdsCore D₀ b G :=
  mem_thirdsCore_iff.2 (Or.inr (Or.inr ⟨j, hj, p, h, rfl⟩))

/-! ### Coincidences of the points of the bands -/

/-- Two coinciding points of the bands whose heights differ by less than `2 / 3` have the same
index and the same coordinates. -/
private theorem eq_of_apply_eq (h : IsBandGluing D₀ b G τ) {j j' : J} {p p' : I × I}
    (he : b j p = b j' p') (hlt : |(p.2 : ℝ) - p'.2| < 2 / 3) : j = j' ∧ p = p' := by
  rw [abs_lt] at hlt
  rcases (h.apply_eq_apply_iff j j' p p').1 he with h1 | ⟨-, -, -, -, h2 | h2⟩
  · exact h1
  · linarith [hlt.1, hlt.2]
  · linarith [hlt.1, hlt.2]

/-- Two coinciding points of the bands of which the first lies on a band that is not glued have
the same index and the same coordinates. -/
private theorem eq_of_apply_eq_of_notMem (h : IsBandGluing D₀ b G τ) {j j' : J} {p p' : I × I}
    (he : b j p = b j' p') (hj : j ∉ G) : j = j' ∧ p = p' := by
  rcases (h.apply_eq_apply_iff j j' p p').1 he with h1 | ⟨h2, -⟩
  · exact h1
  · exact absurd h2 hj

/-! ### The flaps -/

/-- The middle third of the unit square: `(s, t) ↦ (s, (1 + t) / 3)`. -/
private def midFlap : C(I × I, I × I) :=
  ⟨fun p => (p.1, subInterval 3 1 (by norm_num) p.2), by fun_prop⟩

/-- The first third of the unit square with the coordinates exchanged, so that the side `t = 0`
becomes the side `s = 0`: `(u, v) ↦ (v, u / 3)`. -/
private def lowFlap : C(I × I, I × I) :=
  ⟨fun p => (p.2, subInterval 3 0 (by norm_num) p.1), by fun_prop⟩

/-- The last third of the unit square with the coordinates exchanged and reflected, so that the
side `t = 1` becomes the side `s = 0`: `(u, v) ↦ (v, 1 - u / 3)`. -/
private def highFlap : C(I × I, I × I) :=
  ⟨fun p => (p.2, unitInterval.symm (subInterval 3 0 (by norm_num) p.1)), by fun_prop⟩

/-- The height of the point `midFlap (s, t)` is `(1 + t) / 3`. -/
private theorem coe_midFlap_snd (p : I × I) :
    (((midFlap p).2 : I) : ℝ) = (1 + (p.2 : ℝ)) / 3 := by
  show ((subInterval 3 1 (by norm_num) p.2 : I) : ℝ) = _
  rw [coe_subInterval]
  norm_num

/-- The height of the point `lowFlap (u, v)` is `u / 3`. -/
private theorem coe_lowFlap_snd (p : I × I) : (((lowFlap p).2 : I) : ℝ) = (p.1 : ℝ) / 3 := by
  show ((subInterval 3 0 (by norm_num) p.1 : I) : ℝ) = _
  rw [coe_subInterval]
  norm_num

/-- The height of the point `highFlap (u, v)` is `1 - u / 3`. -/
private theorem coe_highFlap_snd (p : I × I) :
    (((highFlap p).2 : I) : ℝ) = 1 - (p.1 : ℝ) / 3 := by
  show ((unitInterval.symm (subInterval 3 0 (by norm_num) p.1) : I) : ℝ) = _
  rw [unitInterval.coe_symm_eq, coe_subInterval]
  norm_num

/-- The map `midFlap` is injective. -/
private theorem midFlap_injective : Injective midFlap := fun p p' hpp => by
  have h1 : p.1 = p'.1 := (congrArg Prod.fst hpp :)
  have h2 : subInterval 3 1 (by norm_num) p.2 = subInterval 3 1 (by norm_num) p'.2 :=
    (congrArg Prod.snd hpp :)
  exact Prod.ext h1 (subInterval_injective 3 1 _ h2)

/-- The map `lowFlap` is injective. -/
private theorem lowFlap_injective : Injective lowFlap := fun p p' hpp => by
  have h1 : p.2 = p'.2 := (congrArg Prod.fst hpp :)
  have h2 : subInterval 3 0 (by norm_num) p.1 = subInterval 3 0 (by norm_num) p'.1 :=
    (congrArg Prod.snd hpp :)
  exact Prod.ext (subInterval_injective 3 0 _ h2) h1

/-- The map `highFlap` is injective. -/
private theorem highFlap_injective : Injective highFlap := fun p p' hpp => by
  have h1 : p.2 = p'.2 := (congrArg Prod.fst hpp :)
  have h2 : unitInterval.symm (subInterval 3 0 (by norm_num) p.1) =
      unitInterval.symm (subInterval 3 0 (by norm_num) p'.1) := (congrArg Prod.snd hpp :)
  exact Prod.ext (subInterval_injective 3 0 _ (unitInterval.symm_bijective.injective h2)) h1

/-- A point of the unit interval between `r / 3` and `(r + 1) / 3` lies in the `r`-th third. -/
private theorem exists_subInterval_three_eq (r : ℕ) (hr : r < 3) {t : I} (h0 : (r : ℝ) / 3 ≤ t)
    (h1 : (t : ℝ) ≤ ((r : ℝ) + 1) / 3) : ∃ t' : I, subInterval 3 r hr t' = t :=
  ⟨⟨3 * (t : ℝ) - r, by linarith, by linarith⟩, Subtype.ext (by
    rw [coe_subInterval]
    push_cast
    ring)⟩

/-- The flaps of the disc: the middle thirds of the glued bands, attached along their sides
`s = 0`, and the two end thirds of the other bands, attached along the sides `t = 0` and
`t = 1`. -/
private def flap (b : J → C(I × I, X)) (G : Set J) : ↥G ⊕ (↥Gᶜ × Bool) → C(I × I, X)
  | Sum.inl j => (b j).comp midFlap
  | Sum.inr (j, false) => (b j).comp lowFlap
  | Sum.inr (j, true) => (b j).comp highFlap

/-- The disc with its flaps is the union of the disc and of the flaps. -/
private theorem thirdsCore_eq : thirdsCore D₀ b G = D₀ ∪ ⋃ i, range (flap b G i) := by
  ext x
  rw [mem_thirdsCore_iff]
  constructor
  · rintro (hx | ⟨j, hj, p, h1, h2, rfl⟩ | ⟨j, hj, p, h1 | h1, rfl⟩)
    · exact Or.inl hx
    · obtain ⟨t', ht'⟩ := exists_subInterval_three_eq 1 (by norm_num) (t := p.2)
        (by norm_num; linarith) (by norm_num; linarith)
      refine Or.inr (mem_iUnion.2 ⟨Sum.inl ⟨j, hj⟩, (p.1, t'), ?_⟩)
      show b j (p.1, subInterval 3 1 _ t') = b j p
      rw [ht']
    · obtain ⟨t', ht'⟩ := exists_subInterval_three_eq 0 (by norm_num) (t := p.2)
        (by norm_num; exact p.2.2.1) (by norm_num; linarith)
      refine Or.inr (mem_iUnion.2 ⟨Sum.inr (⟨j, hj⟩, false), (t', p.1), ?_⟩)
      show b j (p.1, subInterval 3 0 _ t') = b j p
      rw [ht']
    · obtain ⟨t', ht'⟩ := exists_subInterval_three_eq 0 (by norm_num)
        (t := unitInterval.symm p.2) (by norm_num; exact p.2.2.2)
        (by rw [unitInterval.coe_symm_eq]; norm_num; linarith)
      refine Or.inr (mem_iUnion.2 ⟨Sum.inr (⟨j, hj⟩, true), (t', p.1), ?_⟩)
      show b j (p.1, unitInterval.symm (subInterval 3 0 _ t')) = b j p
      rw [ht', unitInterval.symm_symm]
  · rintro (hx | hx)
    · exact Or.inl hx
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx
      rcases i with j | ⟨j, _ | _⟩
      · have h1 := coe_midFlap_snd p
        have h2 := p.2.2.1
        have h3 := p.2.2.2
        exact Or.inr (Or.inl ⟨j, j.2, midFlap p, by rw [h1]; linarith, by rw [h1]; linarith,
          rfl⟩)
      · have h1 := coe_lowFlap_snd p
        have h3 := p.1.2.2
        exact Or.inr (Or.inr ⟨j, j.2, lowFlap p, Or.inl (by rw [h1]; linarith), rfl⟩)
      · have h1 := coe_highFlap_snd p
        have h3 := p.1.2.2
        exact Or.inr (Or.inr ⟨j, j.2, highFlap p, Or.inr (by rw [h1]; linarith), rfl⟩)

/-- The flaps are embedded squares. -/
private theorem flap_injective (h : IsBandGluing D₀ b G τ) (i : ↥G ⊕ (↥Gᶜ × Bool)) :
    Injective (flap b G i) := by
  intro p p' hpp
  rcases i with j | ⟨j, _ | _⟩
  · refine midFlap_injective (h.eq_of_apply_eq hpp ?_).2
    rw [coe_midFlap_snd, coe_midFlap_snd, abs_lt]
    have h1 := p.2.2.1
    have h2 := p.2.2.2
    have h3 := p'.2.2.1
    have h4 := p'.2.2.2
    constructor <;> linarith
  · exact lowFlap_injective (h.eq_of_apply_eq_of_notMem hpp j.2).2
  · exact highFlap_injective (h.eq_of_apply_eq_of_notMem hpp j.2).2

/-- Two flaps with a common point are the same flap. -/
private theorem flap_eq_flap (h : IsBandGluing D₀ b G τ) {i i' : ↥G ⊕ (↥Gᶜ × Bool)}
    {p p' : I × I} (hpp : flap b G i p = flap b G i' p') : i = i' := by
  rcases i with j | ⟨j, s⟩ <;> rcases i' with j' | ⟨j', s'⟩
  · have h0 : b j (midFlap p) = b j' (midFlap p') := hpp
    have h1 := (h.eq_of_apply_eq h0 (by
      rw [coe_midFlap_snd, coe_midFlap_snd, abs_lt]
      have h1 := p.2.2.1
      have h2 := p.2.2.2
      have h3 := p'.2.2.1
      have h4 := p'.2.2.2
      constructor <;> linarith)).1
    rw [Subtype.ext h1]
  · have h0 : ∃ z z', b j z = b j' z' := by
      cases s'
      · exact ⟨_, _, hpp⟩
      · exact ⟨_, _, hpp⟩
    obtain ⟨z, z', h0⟩ := h0
    exact absurd ((h.eq_of_apply_eq_of_notMem h0.symm j'.2).1 ▸ j.2) j'.2
  · have h0 : ∃ z z', b j z = b j' z' := by
      cases s
      · exact ⟨_, _, hpp⟩
      · exact ⟨_, _, hpp⟩
    obtain ⟨z, z', h0⟩ := h0
    exact absurd ((h.eq_of_apply_eq_of_notMem h0 j.2).1 ▸ j'.2) j.2
  · have hp1 := p.1.2.2
    have hp1' := p'.1.2.2
    cases s <;> cases s'
    · have h0 : b j (lowFlap p) = b j' (lowFlap p') := hpp
      rw [Subtype.ext (h.eq_of_apply_eq_of_notMem h0 j.2).1]
    · have h0 : b j (lowFlap p) = b j' (highFlap p') := hpp
      have h1 := congrArg (fun z : I × I => (z.2 : ℝ)) (h.eq_of_apply_eq_of_notMem h0 j.2).2
      simp only [coe_lowFlap_snd, coe_highFlap_snd] at h1
      linarith
    · have h0 : b j (highFlap p) = b j' (lowFlap p') := hpp
      have h1 := congrArg (fun z : I × I => (z.2 : ℝ)) (h.eq_of_apply_eq_of_notMem h0 j.2).2
      simp only [coe_lowFlap_snd, coe_highFlap_snd] at h1
      linarith
    · have h0 : b j (highFlap p) = b j' (highFlap p') := hpp
      rw [Subtype.ext (h.eq_of_apply_eq_of_notMem h0 j.2).1]

/-- A flap meets the disc exactly in its side `s = 0`. -/
private theorem range_flap_inter (h : IsBandGluing D₀ b G τ) (i : ↥G ⊕ (↥Gᶜ × Bool)) :
    range (flap b G i) ∩ D₀ = flap b G i '' {p | p.1 = 0} := by
  ext x
  constructor
  · rintro ⟨⟨p, rfl⟩, hx⟩
    refine ⟨p, ?_, rfl⟩
    have hp1 := p.2.2.1
    have hp2 := p.2.2.2
    have hq1 := p.1.2.1
    have hq2 := p.1.2.2
    rcases i with j | ⟨j, _ | _⟩
    · have h0 : b j (midFlap p) ∈ D₀ := hx
      have h1 := coe_midFlap_snd p
      rcases (h.apply_mem_iff _ _).1 h0 with h2 | h2 | ⟨-, h2, -⟩
      · rw [h2, Icc.coe_zero] at h1
        linarith
      · rw [h2, Icc.coe_one] at h1
        linarith
      · exact h2
    · have h0 : b j (lowFlap p) ∈ D₀ := hx
      have h1 := coe_lowFlap_snd p
      rcases (h.apply_mem_iff _ _).1 h0 with h2 | h2 | ⟨h2, -⟩
      · rw [h2, Icc.coe_zero] at h1
        exact Subtype.ext (by rw [Icc.coe_zero]; linarith)
      · rw [h2, Icc.coe_one] at h1
        linarith
      · exact absurd h2 j.2
    · have h0 : b j (highFlap p) ∈ D₀ := hx
      have h1 := coe_highFlap_snd p
      rcases (h.apply_mem_iff _ _).1 h0 with h2 | h2 | ⟨h2, -⟩
      · rw [h2, Icc.coe_zero] at h1
        linarith
      · rw [h2, Icc.coe_one] at h1
        exact Subtype.ext (by rw [Icc.coe_zero]; linarith)
      · exact absurd h2 j.2
  · rintro ⟨p, hp, rfl⟩
    refine ⟨mem_range_self p, ?_⟩
    have hp' : p.1 = 0 := hp
    have hp1 := p.2.2.1
    have hp2 := p.2.2.2
    rcases i with j | ⟨j, _ | _⟩
    · have h1 := coe_midFlap_snd p
      refine (h.apply_mem_iff _ _).2 (Or.inr (Or.inr ⟨j.2, hp', ?_, ?_⟩))
      · rw [h1]
        linarith
      · rw [h1]
        linarith
    · refine (h.apply_mem_iff _ _).2 (Or.inl (Subtype.ext ?_))
      rw [coe_lowFlap_snd, hp', Icc.coe_zero, zero_div]
    · refine (h.apply_mem_iff _ _).2 (Or.inr (Or.inl (Subtype.ext ?_)))
      rw [coe_highFlap_snd, hp', Icc.coe_zero, Icc.coe_one, zero_div, sub_zero]

/-! ### The disc with its flaps is a disc -/

/-- The disc with its flaps is compact. -/
theorem isCompact_thirdsCore [Finite J] (h : IsBandGluing D₀ b G τ) :
    IsCompact (thirdsCore D₀ b G) := by
  rw [thirdsCore_eq]
  exact h.isCompact.union (isCompact_iUnion fun i => isCompact_range (flap b G i).continuous)

/-- **The disc with its flaps is simply connected**: the flaps are pushed into the disc, each
towards the side along which it is attached. -/
theorem isSimplyConnected_thirdsCore [T2Space X] [Finite J] (h : IsBandGluing D₀ b G τ) :
    IsSimplyConnected (thirdsCore D₀ b G) := by
  rw [thirdsCore_eq]
  exact FundamentalGroup.isSimplyConnected_union_flaps h.isCompact h.isSimplyConnected
    (flap b G) h.flap_injective
    (fun _ _ hne => disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hp'⟩ =>
      hne (h.flap_eq_flap (hp.trans hp'.symm)))
    h.range_flap_inter

end IsBandGluing

end Surface
