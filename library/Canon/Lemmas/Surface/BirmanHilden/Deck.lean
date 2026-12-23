/-
The deck transformation of the branched double covering of the marked sphere.
-/
import Canon.Lemmas.Surface.BirmanHilden.Lifting

/-!
# The deck transformation

A continuous map of `S` over the identity of the sphere that is not the identity fixes exactly
the points over the marked points and exchanges the two points of every other fibre.  So it is an
involution, and every continuous map over a map of the sphere commutes with it.

## Main results

* `Surface.BirmanHilden.exists_deck`: such a map exists.
* `Surface.BirmanHilden.IsBranchedOver.deck_apply_eq_self_iff`: its fixed points.
* `Surface.BirmanHilden.IsBranchedOver.eq_or_eq_deck`: the fibres are its orbits.
* `Surface.BirmanHilden.IsBranchedOver.deck_comm`: the lifts commute with it.
* `Surface.BirmanHilden.IsBranchedOver.image_branchSet`: the maps of the sphere that have a
  bijective lift preserve the marked points.
-/

open OnePoint Set Topology
open BranchedCover

noncomputable section

namespace Surface.BirmanHilden

variable {n : ℕ} {S : Type*} [TopologicalSpace S] {q : S → OnePoint ℂ}

/-- There is one point over a marked point. -/
theorem IsBranchedOver.eq_of_mem (hq : IsBranchedOver n q) {x y : S} (hx : q x ∈ branchSet n)
    (h : q y = q x) : y = x :=
  congrArg Prod.fst ((existsUnique_of_mem hq (b := (q x, (0 : ℝ))) ⟨hx, mem_univ _⟩).unique
    (y₁ := (y, 0)) (y₂ := (x, 0)) (Prod.ext h rfl) rfl)

/-- There are two points over an unmarked point. -/
theorem IsBranchedOver.exists_pair (hq : IsBranchedOver n q) {z : OnePoint ℂ}
    (hz : z ∉ branchSet n) :
    ∃ u v : S, u ≠ v ∧ q u = z ∧ q v = z ∧ ∀ x, q x = z → x = u ∨ x = v := by
  have h := (hq.1 (z, (0 : ℝ)) fun h => hz h.1).natCard_fiber
  rw [Nat.card_fin] at h
  obtain ⟨u, v, huv, hu⟩ := Set.ncard_eq_two.1 ((Nat.card_coe_set_eq _).symm.trans h)
  have hmem : ∀ w : S × ℝ, w ∈ ({u, v} : Set (S × ℝ)) ↔ q w.1 = z ∧ w.2 = 0 := fun w => by
    rw [← hu]
    exact Prod.ext_iff
  have hu' := (hmem u).1 (mem_insert _ _)
  have hv' := (hmem v).1 (mem_insert_of_mem _ rfl)
  refine ⟨u.1, v.1, fun h1 => huv (Prod.ext h1 (hu'.2.trans hv'.2.symm)), hu'.1, hv'.1,
    fun x hx => ?_⟩
  obtain h1 | h1 := (hmem (x, 0)).2 ⟨hx, rfl⟩
  · exact Or.inl (congrArg Prod.fst h1)
  · exact Or.inr (congrArg Prod.fst (mem_singleton_iff.1 h1))

/-- Every point of the sphere is a value of `q`. -/
theorem IsBranchedOver.surjective (hq : IsBranchedOver n q) : Function.Surjective q := fun z => by
  by_cases hz : z ∈ branchSet n
  · obtain ⟨y, hy, -⟩ := existsUnique_of_mem hq (b := (z, (0 : ℝ))) ⟨hz, mem_univ _⟩
    exact ⟨y.1, congrArg Prod.fst hy⟩
  · obtain ⟨u, -, -, hu, -, -⟩ := hq.exists_pair hz
    exact ⟨u, hu⟩

variable {ι : S → S}

/-- A map over the identity that is not the identity fixes exactly the points over the marked
points. -/
theorem IsBranchedOver.deck_apply_eq_self_iff (hq : IsBranchedOver n q) (hι : Continuous ι)
    (hιq : ∀ x, q (ι x) = q x) (hne : ι ≠ id) (x : S) : ι x = x ↔ q x ∈ branchSet n := by
  refine ⟨fun h => by_contra fun hx => hne ?_, fun hx => hq.eq_of_mem hx (hιq x)⟩
  exact eq_of_lift_eq hq hι continuous_id hιq (fun _ => rfl) hx h

/-- The fibres are the orbits. -/
theorem IsBranchedOver.eq_or_eq_deck (hq : IsBranchedOver n q) (hι : Continuous ι)
    (hιq : ∀ x, q (ι x) = q x) (hne : ι ≠ id) {x y : S} (h : q y = q x) :
    y = x ∨ y = ι x := by
  by_cases hx : q x ∈ branchSet n
  · exact Or.inl (hq.eq_of_mem hx h)
  · obtain ⟨u, v, -, -, -, hall⟩ := hq.exists_pair hx
    have hxx : ι x ≠ x := fun e => hx ((hq.deck_apply_eq_self_iff hι hιq hne x).1 e)
    rcases hall x rfl with h1 | h1 <;> rcases hall (ι x) (hιq x) with h2 | h2 <;>
      rcases hall y h with h3 | h3
    all_goals first
      | exact Or.inl (h3.trans h1.symm)
      | exact Or.inr (h3.trans h2.symm)
      | exact absurd (h2.trans h1.symm) hxx

/-- The map is an involution. -/
theorem IsBranchedOver.deck_deck (hq : IsBranchedOver n q) (hι : Continuous ι)
    (hιq : ∀ x, q (ι x) = q x) (hne : ι ≠ id) (x : S) : ι (ι x) = x := by
  by_cases hx : q x ∈ branchSet n
  · have h := (hq.deck_apply_eq_self_iff hι hιq hne x).2 hx
    rw [h, h]
  · rcases hq.eq_or_eq_deck hι hιq hne (x := ι x) (y := x) (hιq x).symm with h | h
    · exact absurd ((hq.deck_apply_eq_self_iff hι hιq hne x).1 h.symm) hx
    · exact h.symm

/-- A map of the sphere with a bijective lift preserves the marked points. -/
theorem IsBranchedOver.image_branchSet (hq : IsBranchedOver n q) (f : S ≃ₜ S)
    (g : OnePoint ℂ ≃ₜ OnePoint ℂ) (hfg : ∀ x, q (f x) = g (q x)) :
    g '' branchSet n = branchSet n := by
  have key : ∀ z, g z ∈ branchSet n ↔ z ∈ branchSet n := fun z => by
    constructor
    · intro hz
      by_contra hn'
      obtain ⟨u, v, huv, hu, hv, -⟩ := hq.exists_pair hn'
      refine huv (f.injective ?_)
      refine hq.eq_of_mem (x := f v) ?_ ?_ <;> simp [hfg, hu, hv, hz]
    · intro hz
      by_contra hn'
      obtain ⟨u, v, huv, hu, hv, -⟩ := hq.exists_pair hn'
      refine huv ?_
      have hb : ∀ w, q w = g z → q (f.symm w) = z := fun w hw => by
        apply g.injective
        rw [← hfg, f.apply_symm_apply, hw]
      have hu' := hb u hu
      have hv' := hb v hv
      exact f.symm.injective (hq.eq_of_mem (x := f.symm v) (hv'.symm ▸ hz) (hu'.trans hv'.symm))
  ext z
  refine ⟨?_, fun hz => ⟨g.symm z, (key _).1 (by rwa [g.apply_symm_apply]), g.apply_symm_apply z⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact (key y).2 hy

/-- A homeomorphism over one of the sphere commutes with the deck transformation. -/
theorem IsBranchedOver.deck_comm (hq : IsBranchedOver n q) (hι : Continuous ι)
    (hιq : ∀ x, q (ι x) = q x) (hne : ι ≠ id) (f : S ≃ₜ S) (g : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hfg : ∀ x, q (f x) = g (q x)) (x : S) : f (ι x) = ι (f x) := by
  have h : q (f (ι x)) = q (f x) := by rw [hfg, hfg, hιq]
  have hfix := hq.deck_apply_eq_self_iff hι hιq hne
  by_cases hx : q x ∈ branchSet n
  · have hfx : q (f x) ∈ branchSet n := by
      rw [hfg, ← hq.image_branchSet f g hfg]
      exact mem_image_of_mem _ hx
    rw [(hfix x).2 hx, (hfix _).2 hfx]
  · exact (hq.eq_or_eq_deck hι hιq hne h).resolve_left fun h1 =>
      hx ((hfix x).1 (f.injective h1))

/-- **The deck transformation.** -/
theorem exists_deck [LocallyPathConnectedSpace S] (hn : 1 ≤ n) (hq : IsBranchedOver n q) :
    ∃ ι : S ≃ₜ S, (∀ x, q (ι x) = q x) ∧ (ι : S → S) ≠ id := by
  obtain ⟨a, b, hab, ha, hb, -⟩ := exists_fiber hq
  obtain ⟨ι, hι, hιa⟩ := exists_lift hn hq (g := Homeomorph.refl _) (by simp) ha
    (hb.trans ha.symm)
  exact ⟨ι, hι, fun h => hab ((congrFun h a).symm.trans hιa)⟩

end Surface.BirmanHilden
