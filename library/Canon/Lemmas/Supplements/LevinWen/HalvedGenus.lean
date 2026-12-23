import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.StringNet.HalvedMap

/-!
# The genus of a map with halved edges

A new vertex in the middle of every edge of a combinatorial map does not change the surface.
-/

universe t

namespace Supplements.LevinWen

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- The map with halved edges has the genus of the given one. -/
theorem hasGenus_halved {g : ℕ} (h : M.HasGenus g) : (halved M).HasGenus g := by
  obtain ⟨⟨d₀⟩, hconn, heuler⟩ := h
  have : Finite V := Finite.of_surjective M.vert M.vert_surjective
  have : Finite E := Finite.of_surjective M.edge M.edge_surjective
  have : Fintype E := Fintype.ofFinite E
  let H := Subgroup.closure {(halved M).rot, (halved M).flip}
  let R : D ⊕ D → D ⊕ D → Prop := fun x y => ∃ s ∈ H, s x = y
  have refl (x) : R x x := ⟨1, H.one_mem, rfl⟩
  have symm {x y} : R x y → R y x := by
    rintro ⟨s, hs, rfl⟩
    exact ⟨s⁻¹, H.inv_mem hs, s.symm_apply_apply x⟩
  have trans {x y z} : R x y → R y z → R x z := by
    rintro ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨t * s, H.mul_mem ht hs, rfl⟩
  have hr (x) : R x ((halved M).rot x) := ⟨_, Subgroup.subset_closure (Set.mem_insert _ _), rfl⟩
  have hf (x) : R x ((halved M).flip x) :=
    ⟨_, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), rfl⟩
  have key : ∀ s ∈ Subgroup.closure {M.rot, M.flip}, ∀ d, R (.inl d) (.inl (s d)) := by
    intro s hs
    induction hs using Subgroup.closure_induction with
    | mem s hs =>
      obtain rfl | rfl := hs
      · exact fun d => hr (.inl d)
      · exact fun d => trans (hf (.inl d)) (trans (hr (.inr d)) (hf (.inr (M.flip d))))
    | one => exact fun d => refl _
    | mul s t _ _ hs ht => exact fun d => trans (ht d) (hs (t d))
    | inv s _ hs => exact fun d => by simpa using symm (hs (s⁻¹ d))
  have hall (x) : R (.inl d₀) x := by
    obtain d | d := x
    · obtain ⟨s, hs, rfl⟩ := hconn d₀ d
      exact key s hs d₀
    · obtain ⟨s, hs, rfl⟩ := hconn d₀ d
      exact trans (key s hs d₀) (hf (.inl (s d₀)))
  refine ⟨⟨.inl d₀⟩, fun x y => trans (symm (hall x)) (hall y), ?_⟩
  have hD : Nat.card D = 2 * Nat.card E := by
    rw [CombinatorialMapB.card_darts_eq_sum M.edge]
    simp [M.card_darts_of_edge, mul_comm]
  rw [Nat.card_sum]
  omega

end Supplements.LevinWen
