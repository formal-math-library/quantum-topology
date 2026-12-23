/-
Decompositions of the sphere with one disc whose boundary is a circle without repetitions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.AnnularMap

/-!
# Disc maps

A disc map is a decomposition of the sphere without loops with one marked 2-cell, the disc, no
two sides of which start at one vertex and which is not beside itself.  When no edge separates
two of the other 2-cells there is one of them, and when also no vertex has valency one every
vertex has valency two.

## Main definitions

* `ShortProofs.TuraevViroExtended.IsDiscMap`: the decompositions in question.

## Main results

* `ShortProofs.TuraevViroExtended.IsDiscMap.eraseEdge`, `insertEdge`, `eraseVertex`: the moves.
* `ShortProofs.TuraevViroExtended.IsDiscMap.exists_ordinary_eq`: one ordinary 2-cell.
* `ShortProofs.TuraevViroExtended.IsDiscMap.rot_rot`: valency two.
-/

universe u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv CombinatorialMapB

variable {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {fd : F}

/-- A sphere without loops and with one disc `fd`: the other side of a side of the disc is no side
of it, and no vertex starts two of its sides. -/
structure IsDiscMap (M : CombinatorialMapB D V E F) (fd : F) : Prop where
  hasGenus : M.HasGenus 0
  disc_opposite : ∀ z, M.face z = fd → M.face (M.flip z) ≠ fd
  disc_vertex_inj : ∀ z z', M.face z = fd → M.face z' = fd → M.vert z = M.vert z' → z = z'
  vert_flip_ne : ∀ z, M.vert z ≠ M.vert (M.flip z)

namespace IsDiscMap

variable {ι : D' → D} {d : D}

/-- Erasing an edge between ordinary 2-cells keeps disc maps. -/
theorem eraseEdge (h : IsDiscMap M fd) (he : M.IsEdgeErasure M' ι d) (hd : M.face d ≠ fd)
    (hd' : M.face (M.flip d) ≠ fd) : IsDiscMap M' (he.faceMap fd) := by
  have key : ∀ x, M'.face x = he.faceMap fd ↔ M.face (ι x) = fd := fun x => by
    refine ⟨fun e => ?_, fun e => by rw [← he.faceMap_face x, e]⟩
    rw [← he.faceMap_face x] at e
    exact ((he.faceMap_eq_iff _ _).1 e).resolve_right fun k => k.2.elim (fun k => hd k.symm)
      fun k => hd' k.symm
  refine ⟨?_, fun z hz => ?_, fun z z' hz hz' hv => ?_, fun z e => ?_⟩
  · obtain ⟨σ, hσ⟩ := he.exists_componentEquiv
    have h1 := connected_iff_of_component M M' ι σ hσ
    have h2 := h.hasGenus
    simp only [HasGenus, ← and_assoc, h1, he.card_sub_card_add_card] at h2 ⊢
    exact h2
  · rw [key] at hz
    rw [Ne, key, he.flip_apply]
    exact h.disc_opposite _ hz
  · rw [key] at hz hz'
    exact he.injective (h.disc_vertex_inj _ _ hz hz' ((he.vert_eq_iff _ _).1 hv))
  · rw [he.vert_eq_iff, he.flip_apply] at e
    exact h.vert_flip_ne _ e

/-- Inserting an edge across an ordinary 2-cell keeps disc maps. -/
theorem insertEdge {fd' : F'} (h : IsDiscMap M' fd') (he : M.IsEdgeErasure M' ι d)
    (hfd : he.faceMap fd = fd') (hd : he.faceMap (M.face d) ≠ fd') : IsDiscMap M fd := by
  have hd' : he.faceMap (M.face (M.flip d)) = he.faceMap (M.face d) :=
    (he.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
  have hdisc : ∀ z, M.face z = fd → ∃ x, ι x = z ∧ M'.face x = fd' := by
    intro z hz
    have hz' : he.faceMap (M.face z) = fd' := by rw [hz, hfd]
    obtain ⟨x, rfl⟩ := he.exists_eq (y := z) (fun e => by subst e; exact hd hz')
      fun e => by subst e; exact hd (hd'.symm.trans hz')
    exact ⟨x, rfl, by rwa [he.faceMap_face] at hz'⟩
  refine ⟨?_, fun z hz => ?_, fun z z' hz hz' hv => ?_, fun z e => ?_⟩
  · obtain ⟨σ, hσ⟩ := he.exists_componentEquiv
    have h1 := connected_iff_of_component M M' ι σ hσ
    have h2 := h.hasGenus
    simp only [HasGenus, ← and_assoc, h1, he.card_sub_card_add_card] at h2 ⊢
    exact h2
  · obtain ⟨x, rfl, hx⟩ := hdisc z hz
    rw [← he.flip_apply]
    exact fun e => h.disc_opposite x hx (by rw [← he.faceMap_face, e, hfd])
  · obtain ⟨x, rfl, hx⟩ := hdisc z hz
    obtain ⟨x', rfl, hx'⟩ := hdisc z' hz'
    exact congrArg ι (h.disc_vertex_inj x x' hx hx' ((he.vert_eq_iff x x').2 hv))
  · by_cases h1 : z = d
    · exact he.vert_ne (h1 ▸ e)
    by_cases h2 : z = M.flip d
    · rw [h2, M.flip_flip] at e
      exact he.vert_ne e.symm
    obtain ⟨x, rfl⟩ := he.exists_eq h1 h2
    rw [← he.flip_apply, ← he.vert_eq_iff] at e
    exact h.vert_flip_ne _ e

/-- Erasing a vertex of valency two keeps disc maps when the new edge is no loop. -/
theorem eraseVertex (h : IsDiscMap M fd) (he : M.IsVertexErasure M' ι d)
    (hloop : M.vert (M.flip d) ≠ M.vert (M.flip (M.rot d))) :
    IsDiscMap M' (he.faceEquiv.symm fd) := by
  have key : ∀ x, M'.face x = he.faceEquiv.symm fd ↔ M.face (ι x) = fd := fun x => by
    rw [Equiv.eq_symm_apply, he.faceEquiv_face]
  refine ⟨?_, fun z hz => ?_, fun z z' hz hz' hv => ?_, fun z e => ?_⟩
  · obtain ⟨σ, hσ⟩ := he.exists_componentEquiv
    have h1 := connected_iff_of_component M M' ι σ hσ
    have h2 := h.hasGenus
    simp only [HasGenus, ← and_assoc, h1, he.card_sub_card_add_card] at h2 ⊢
    exact h2
  · rw [key] at hz
    rw [Ne, key, he.face_flip_apply]
    exact h.disc_opposite _ hz
  · rw [key] at hz hz'
    exact he.injective (h.disc_vertex_inj _ _ hz hz' ((he.vert_eq_iff _ _).1 hv))
  · rw [he.vert_eq_iff] at e
    by_cases h1 : ι z = M.flip d
    · rw [he.flip_apply_flip z h1, h1] at e
      exact hloop e
    by_cases h2 : ι z = M.flip (M.rot d)
    · rw [he.flip_apply_flip_rot z h2, h2] at e
      exact hloop e.symm
    rw [he.flip_apply z h1 h2] at e
    exact h.vert_flip_ne _ e

/-- The dart after a side of the disc around its vertex has an ordinary 2-cell. -/
theorem face_rot (h : IsDiscMap M fd) {z : D} (hz : M.face z = fd) : M.face (M.rot z) ≠ fd := by
  have := h.disc_opposite (M.flip (M.rot z)) (by rwa [IsAnnularMap.face_flip_rot])
  rwa [M.flip_flip] at this

/-- A set of darts closed under both permutations is everything. -/
theorem mem_of_closed (h : IsDiscMap M fd) {A : Set D} (hr : Set.MapsTo M.rot A A)
    (hf : Set.MapsTo M.flip A A) {x : D} (hx : x ∈ A) (y : D) : y ∈ A := by
  have hiff : ∀ σ : Perm D, Set.MapsTo σ A A → ∀ z, σ z ∈ A ↔ z ∈ A := fun σ hσ z =>
    ⟨fun hz => mem_of_sameCycle_of_mapsTo hσ hz
      (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _)), fun hz => hσ hz⟩
  obtain ⟨s, hs, rfl⟩ := h.hasGenus.2.1 x y
  have key : ∀ z, s z ∈ A ↔ z ∈ A := by
    induction hs using Subgroup.closure_induction with
    | mem σ hσ =>
      rcases hσ with rfl | rfl
      exacts [hiff _ hr, hiff _ hf]
    | one => exact fun z => Iff.rfl
    | mul σ τ _ _ hσ hτ => exact fun z => (hσ (τ z)).trans (hτ z)
    | inv σ _ hσ => exact fun z => by rw [← hσ (σ⁻¹ z), Perm.inv_def, Equiv.apply_symm_apply]
  exact (key x).2 hx

/-- **When no edge separates two ordinary 2-cells, there is only one.** -/
theorem exists_ordinary_eq (h : IsDiscMap M fd)
    (hmerge : ∀ z, M.face z ≠ fd → M.face (M.flip z) ≠ fd → M.face z = M.face (M.flip z)) :
    ∃ f₀, f₀ ≠ fd ∧ ∀ f, f = f₀ ∨ f = fd := by
  classical
  obtain ⟨zd, hzd⟩ := M.face_surjective fd
  set f₀ := M.face (M.flip zd)
  -- the sides beside the disc at its two ends of one corner have one 2-cell
  have hcorner : ∀ z, M.face z = fd → M.face (M.rot z) = M.face (M.flip z) := by
    intro z hz
    have hex : ∃ j, M.rot^[j + 1] z = z :=
      ⟨orderOf M.rot - 1, by
        rw [Nat.sub_add_cancel (orderOf_pos M.rot), Perm.iterate_eq_pow, pow_orderOf_eq_one]
        rfl⟩
    have hord : ∀ j, j < Nat.find hex → M.face (M.rot^[j + 1] z) ≠ fd := fun j hj e =>
      Nat.find_min hex hj (h.disc_vertex_inj _ _ e hz (vert_iterate_rot M z _))
    have key : ∀ j, j < Nat.find hex → M.face (M.rot^[j + 1] z) = M.face (M.rot z) := fun j => by
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro hj
        have e := IsAnnularMap.face_flip_rot M (M.rot^[j + 1] z)
        rw [← Function.iterate_succ_apply' M.rot (j + 1)] at e
        exact (hmerge _ (hord _ hj) (e ▸ hord j (by omega))).trans (e.trans (ih (by omega)))
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_add_one_of_ne_zero fun h0 =>
      h.face_rot hz (by
        have e := Nat.find_spec hex
        rw [h0] at e
        exact (congrArg M.face e).trans hz)
    have hlast : M.rot.symm z = M.rot^[j + 1] z := by
      rw [Equiv.symm_apply_eq, ← Function.iterate_succ_apply' M.rot (j + 1)]
      exact ((congrArg (fun n => M.rot^[n + 1] z) hj).symm.trans (Nat.find_spec hex)).symm
    rw [M.face_flip_eq, hlast, key j (by omega)]
  have hA := h.mem_of_closed
    (A := {z | (M.face z ≠ fd → M.face z = f₀) ∧ (M.face z = fd → M.face (M.flip z) = f₀)})
    (x := zd) ?_ ?_ ⟨fun e => absurd hzd e, fun _ => rfl⟩
  · refine ⟨f₀, h.disc_opposite zd hzd, fun f => ?_⟩
    obtain ⟨z, rfl⟩ := M.face_surjective f
    by_cases hz : M.face z = fd
    exacts [Or.inr hz, Or.inl ((hA z).1 hz)]
  · rintro z ⟨h₁, h₂⟩
    have e := IsAnnularMap.face_flip_rot M z
    by_cases hz : M.face z = fd
    · exact ⟨fun _ => (hcorner z hz).trans (h₂ hz), fun k => absurd k (h.face_rot hz)⟩
    · refine ⟨fun hz' => ?_, fun _ => e.trans (h₁ hz)⟩
      exact (hmerge _ hz' (e ▸ hz)).trans (e.trans (h₁ hz))
  · rintro z ⟨h₁, h₂⟩
    by_cases hz : M.face z = fd
    · exact ⟨fun _ => h₂ hz, fun k => absurd k (h.disc_opposite z hz)⟩
    · refine ⟨fun hz' => ?_, fun _ => (congrArg M.face (M.flip_flip z)).trans (h₁ hz)⟩
      exact (hmerge z hz hz').symm.trans (h₁ hz)

/-- **With one ordinary 2-cell and no vertex of valency one every vertex has valency two.** -/
theorem rot_rot (h : IsDiscMap M fd) {f₀ : F} (hne : f₀ ≠ fd) (hF : ∀ f, f = f₀ ∨ f = fd)
    (hleaf : ∀ z, M.rot z ≠ z) (z : D) : M.rot (M.rot z) = z := by
  classical
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Fintype V := Fintype.ofFinite V
  have : Fintype E := Fintype.ofFinite E
  let n : V → ℕ := fun v => Nat.card {d // M.vert d = v}
  have htwo : ∀ v, 2 ≤ n v := fun v => by
    obtain ⟨x, rfl⟩ := M.vert_surjective v
    have : Nontrivial {d // M.vert d = M.vert x} :=
      ⟨⟨⟨x, rfl⟩, ⟨M.rot x, M.vert_rot_eq x⟩, fun e => hleaf x (congrArg Subtype.val e).symm⟩⟩
    exact Finite.one_lt_card
  have hsum : ∑ v, n v = 2 * Fintype.card V := by
    have h2 : Nat.card F = 2 := by
      have : Set.univ = ({f₀, fd} : Set F) := by
        ext f
        simpa using hF f
      rw [← Set.ncard_univ, this, Set.ncard_pair hne]
    have h1 := h.hasGenus.2.2
    rw [h2] at h1
    rw [← card_darts_eq_sum M.vert, card_darts_eq_sum M.edge]
    simp only [M.card_darts_of_edge, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    simp only [Nat.card_eq_fintype_card] at h1
    push_cast at h1
    omega
  have heq : n (M.vert z) = 2 := by
    refine ((Finset.sum_eq_sum_iff_of_le fun v _ => htwo v).1 ?_ _ (Finset.mem_univ _)).symm
    rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_univ, mul_comm]
  rw [show n (M.vert z) = Function.minimalPeriod M.rot z from M.card_darts_at_vert z] at heq
  have := Function.iterate_minimalPeriod (f := ⇑M.rot) (x := z)
  rwa [heq] at this

end IsDiscMap

end ShortProofs.TuraevViroExtended
