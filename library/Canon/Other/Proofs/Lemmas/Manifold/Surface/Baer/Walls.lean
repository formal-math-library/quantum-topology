import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Position
import Canon.Other.Proofs.Lemmas.Topology.LiftedWallSides

/-!
# The walls over a necklace

The circles of a necklace lift to walls in a simply connected covering. Near a wall its sides
are those of the function of the circle, so a lifted curve changes the side of a wall where the
curve below crosses the circle.

## Main results

* `Canon.Necklace.eq_or_adjacent`: circles which meet are equal or neighbours.
* `Canon.Necklace.eventually_side_wall`: near a wall its side is read on the surface.
* `Canon.Necklace.IsCrossing.exists_flip`: a lifted crossing changes the side of its wall.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  (N : Necklace F n)

/-- Fewer steps than there are circles lead to another circle. -/
theorem add_natCast_ne {k : ℕ} (hk : 0 < k) (hkn : k < n) (a : ZMod n) : a + (k : ZMod n) ≠ a :=
  fun e => Nat.not_le_of_lt hkn <| Nat.le_of_dvd hk <|
    (ZMod.natCast_eq_zero_iff _ _).1 (add_eq_left.1 e)

include N in
/-- The two neighbours of a circle differ. -/
theorem sub_one_ne_add_one (i : ZMod n) : i - 1 ≠ i + 1 := fun e =>
  add_natCast_ne (k := 2) two_pos (by have := N.four_le; omega) (i - 1)
    (by push_cast; linear_combination -e)

include N in
/-- A neighbour of a circle differs from it. -/
theorem nbr_ne (i : ZMod n) (c : Bool) : (bif c then i + 1 else i - 1) ≠ i := by
  intro e
  have h := congrArg N.plane e
  cases c <;> simp [N.plane_add_one, N.plane_sub_one] at h

/-- The two neighbours of a circle are disjoint. -/
theorem disjoint_nbr (i : ZMod n) : Disjoint (N.core (i - 1)) (N.core (i + 1)) :=
  N.disjoint_of_plane_eq _ _ (N.sub_one_ne_add_one i)
    (by rw [N.plane_sub_one, N.plane_add_one])

/-- Circles which meet are equal or neighbours. -/
theorem eq_or_adjacent {i j : ZMod n} (h : (N.core i ∩ N.core j).Nonempty) :
    j = i ∨ j = i + 1 ∨ i = j + 1 := by
  by_contra! hn
  obtain ⟨x, hx, hx'⟩ := h
  exact disjoint_left.1 (N.disjoint_of_ne i j hn.1.symm hn.2.1 hn.2.2) hx hx'

variable {N} [T2Space F] {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → F} {hp : IsCoveringMap p}

/-- Near a wall its side is the side of the function of its circle. -/
theorem eventually_side_wall {D : (N.family hp).Wall} {y : E} (hy : y ∈ D.1.2) :
    ∀ᶠ z in 𝓝 y, (N.family hp).configuration.side D z = N.side (N.plane D.1.1) (p z) := by
  have hr : ∀ᶠ z in 𝓝 y, p z ∈ range ((N.family hp).collar D.1.1) :=
    hp.continuous.continuousAt.eventually_mem
      (((N.family hp).isOpenEmbedding _).isOpen_range.mem_nhds
        (TwoSidedLift.subset_range ((N.family hp).collar_zero _) (D.proj_mem hy)))
  filter_upwards [hr, D.eventually_sign_sideFun hy] with z ⟨⟨x, t⟩, hz⟩ hs
  obtain ⟨s, -, hc⟩ := (N.exists_collar D.1.1).choose_spec.2 x t
  have hc' : p z = N.band D.1.1 (s, t) := hz ▸ hc
  refine decide_eq_decide.2 ?_
  rw [← sign_eq_one_iff, hs, show (N.family hp).proj z = p z from rfl, ← hz,
    TwoSidedLift.height_apply ((N.family hp).isOpenEmbedding _).injective, hz, hc',
    ← N.sign_height D.1.1 s t, sign_eq_one_iff]

/-- A lifted crossing changes the side of the wall of its circle. -/
theorem IsCrossing.exists_flip {b : ℝ → E} (hb : Continuous b) {u : ℝ → F}
    (hbu : ∀ s, p (b s) = u s) {t : ℝ} {D : (N.family hp).Wall} (hD : b t ∈ D.1.2)
    (h : N.IsCrossing u t D.1.1) :
    ∃ c, (∀ᶠ s in 𝓝[<] t, (N.family hp).configuration.side D (b s) = c) ∧
      ∀ᶠ s in 𝓝[>] t, (N.family hp).configuration.side D (b s) = !c := by
  obtain ⟨-, -, c, hl, hr⟩ := h.eventually_side
  have hs : ∀ᶠ s in 𝓝 t,
      (N.family hp).configuration.side D (b s) = N.side (N.plane D.1.1) (u s) := by
    filter_upwards [hb.continuousAt.eventually (eventually_side_wall hD)] with s hs
    rw [hs, hbu]
  exact ⟨c, ((hs.filter_mono nhdsWithin_le_nhds).and hl).mono fun _ h => h.1.trans h.2,
    ((hs.filter_mono nhdsWithin_le_nhds).and hr).mono fun _ h => h.1.trans h.2⟩

end Canon.Necklace

end
