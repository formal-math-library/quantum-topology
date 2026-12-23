/-
The two sides of a two-sided closed set in a simply connected space.
-/
import Canon.Lemmas.Covering.Separation
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The two sides of a two-sided closed set

A closed set with a connected neighbourhood, on which a function has it as its zero set with
connected positive and negative parts, cuts a simply connected space into two connected open
sides.

## Main results

* `SmithConjecture.exists_sides`.
-/

open Set Topology unitInterval

namespace SmithConjecture

variable {X : Type*} [TopologicalSpace X]

/-- A path from off a closed set to that set has, before it first arrives, a point in a given
neighbourhood of the set which is joined to its start off the set. -/
theorem exists_joinedIn_compl_of_path {L N : Set X} (hL : IsClosed L) (hN : IsOpen N)
    (hLN : L ⊆ N) {a b : X} (p : Path a b) (ha : a ∉ L) (hb : b ∈ L) :
    ∃ y ∈ N \ L, JoinedIn Lᶜ a y := by
  let T : Set I := {t | p t ∈ L}
  have hT : IsClosed T := hL.preimage p.continuous
  have hTne : T.Nonempty := ⟨1, show p 1 ∈ L by rwa [p.target]⟩
  obtain ⟨τ, hτ, hmin⟩ := hT.isCompact.exists_isMinOn hTne continuous_id.continuousOn
  have hτ0 : (0 : I) < τ := lt_of_le_of_ne τ.2.1 fun h => ha <| by
    have : p 0 ∈ L := h ▸ hτ
    rwa [p.source] at this
  have hnhds : p ⁻¹' N ∈ 𝓝 τ := (hN.preimage p.continuous).mem_nhds (hLN hτ)
  obtain ⟨s, hsτ, hs⟩ := exists_Ioc_subset_of_mem_nhds hnhds ⟨0, hτ0⟩
  obtain ⟨u, hu₁, hu₂⟩ := exists_between hsτ
  have hlt : ∀ t, t ≤ u → p t ∉ L := fun t ht h =>
    absurd (hmin h) (not_le.2 (ht.trans_lt hu₂))
  refine ⟨p u, ⟨hs ⟨hu₁, hu₂.le⟩, hlt u le_rfl⟩, ?_⟩
  refine ⟨(p.subpath 0 u).cast p.source.symm rfl, fun t => ?_⟩
  obtain ⟨v, hv, e⟩ := (p.range_subpath_of_le 0 u u.2.1).subset (mem_range_self t)
  show p.subpath 0 u t ∈ Lᶜ
  exact e ▸ hlt v hv.2

/-- **The two sides of a two-sided closed set.** In a simply connected, locally path-connected
space a non-empty closed set which is the zero set of a function on a connected open neighbourhood
with connected positive and negative parts has a complement of two connected open sides, one
holding the positive part and the other the negative one. -/
theorem exists_sides [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {L N : Set X}
    (hL : IsClosed L) (hLne : L.Nonempty) (hN : IsOpen N) (hLN : L ⊆ N) (hNc : IsPathConnected N)
    {c : X → ℝ} (hc : ContinuousOn c N) (hcL : ∀ x ∈ N, c x = 0 ↔ x ∈ L)
    (hpos : IsPathConnected (N ∩ {x | 0 < c x})) (hneg : IsPathConnected (N ∩ {x | c x < 0})) :
    ∃ P M : Set X, IsOpen P ∧ IsOpen M ∧ IsPathConnected P ∧ IsPathConnected M ∧
      Disjoint P M ∧ P ∪ M = Lᶜ ∧ N ∩ {x | 0 < c x} ⊆ P ∧ N ∩ {x | c x < 0} ⊆ M := by
  obtain ⟨f, hloc, hp, hm⟩ := Separation.exists_side_function hL hN hLN hNc hc hcL
  have hconst : ∀ {a b : X}, JoinedIn Lᶜ a b → f a = f b := by
    rintro a b ⟨q, hq⟩
    have h : IsLocallyConstant fun t => f (q t) := (IsLocallyConstant.iff_eventually_eq _).2
      fun t => q.continuous.continuousAt.eventually (hloc _ (hq t))
    simpa using h.apply_eq_of_preconnectedSpace 0 1
  have hopen : ∀ e : ℤˣ, IsOpen {x | x ∉ L ∧ f x = e} := fun e =>
    isOpen_iff_mem_nhds.2 fun x hx => by
      filter_upwards [hL.isOpen_compl.mem_nhds hx.1, hloc x hx.1] with y hy hfy
      exact ⟨hy, hfy.trans hx.2⟩
  obtain ⟨b, hb⟩ := hLne
  -- every point off the set is joined, on its own side, to a point of the neighbourhood
  have hreach : ∀ x, x ∉ L → ∃ y ∈ N \ L, JoinedIn Lᶜ x y := fun x hx =>
    exists_joinedIn_compl_of_path hL hN hLN (PathConnectedSpace.somePath x b) hx hb
  have hsub : ∀ {x y : X}, JoinedIn Lᶜ x y → JoinedIn {z | z ∉ L ∧ f z = f x} x y := by
    rintro x y ⟨q, hq⟩
    refine ⟨q, fun t => ⟨hq t, (hconst ?_).symm⟩⟩
    exact ⟨(q.subpath 0 t).cast q.source.symm rfl, fun s => hq _⟩
  have hside : ∀ (e : ℤˣ) (A : Set X), A ⊆ {x | x ∉ L ∧ f x = e} → IsPathConnected A →
      (∀ y ∈ N \ L, f y = e → y ∈ A) → IsPathConnected {x | x ∉ L ∧ f x = e} := by
    intro e A hA hAc hAN
    obtain ⟨a, ha⟩ := hAc.nonempty
    refine ⟨a, hA ha, fun {x} hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hreach x hx.1
    have hye : f y = e := (hconst hxy).symm.trans hx.2
    have hxy' := hsub hxy
    rw [hx.2] at hxy'
    exact ((hAc.joinedIn a ha y (hAN y hy hye)).mono hA).trans hxy'.symm
  have hne : ∀ x ∈ N, c x ≠ 0 → x ∉ L := fun x hx h0 hxL => h0 ((hcL x hx).2 hxL)
  have hposS : N ∩ {x | 0 < c x} ⊆ {x | x ∉ L ∧ f x = 1} := fun x hx =>
    ⟨hne x hx.1 (ne_of_gt hx.2), hp x hx.1 hx.2⟩
  have hnegS : N ∩ {x | c x < 0} ⊆ {x | x ∉ L ∧ f x = -1} := fun x hx =>
    ⟨hne x hx.1 (ne_of_lt hx.2), hm x hx.1 hx.2⟩
  refine ⟨{x | x ∉ L ∧ f x = 1}, {x | x ∉ L ∧ f x = -1}, hopen 1, hopen (-1),
    hside 1 _ hposS hpos fun y hy hye => ⟨hy.1, ?_⟩,
    hside (-1) _ hnegS hneg fun y hy hye => ⟨hy.1, ?_⟩,
    Set.disjoint_left.2 fun x h h' => absurd (h.2.symm.trans h'.2) (by decide), ?_, hposS, hnegS⟩
  · by_contra hle
    have : c y < 0 := lt_of_le_of_ne (not_lt.1 hle) fun h0 => hy.2 ((hcL y hy.1).1 h0)
    exact absurd (hye.symm.trans (hm y hy.1 this)) (by decide)
  · by_contra hle
    have : 0 < c y := lt_of_le_of_ne (not_lt.1 hle) fun h0 => hy.2 ((hcL y hy.1).1 h0.symm)
    exact absurd (hye.symm.trans (hp y hy.1 this)) (by decide)
  · ext x
    refine ⟨fun h => h.elim And.left And.left, fun h => ?_⟩
    exact (Int.units_eq_one_or (f x)).imp (⟨h, ·⟩) (⟨h, ·⟩)

end SmithConjecture
