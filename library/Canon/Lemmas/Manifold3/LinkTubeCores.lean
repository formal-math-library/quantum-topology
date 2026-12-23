/-
The complement of the cores of disjoint open solid tori.
-/
import Canon.Lemmas.Knot.OpenTube

/-!
# Pushing off the cores

Let `ν` be an open embedding of `n` copies of `S¹ × ℂ` into a Hausdorff space.  The complement of
the cores is homeomorphic to the complement of the closed unit tubes.

* `Manifold3.LinkTube.nonempty_homeomorph_compl_cores`
-/

open Set Metric Topology

namespace Manifold3.LinkTube

variable {N : Type*} [TopologicalSpace N] {n : ℕ} {ν : Fin n × (Circle × ℂ) → N}

/-- One tube of the family. -/
theorem isOpenEmbedding_slice (hν : IsOpenEmbedding ν) (i : Fin n) :
    IsOpenEmbedding fun p : Circle × ℂ => ν (i, p) := by
  refine hν.comp ⟨isEmbedding_prodMkRight i, ?_⟩
  have h : range (fun p : Circle × ℂ => (i, p)) = Prod.fst ⁻¹' {i} := by
    ext ⟨j, p⟩
    simp [eq_comm]
  rw [h]
  exact (isOpen_discrete _).preimage continuous_fst

/-- The closed tubes with a radius at most one on each component form a closed set. -/
theorem isClosed_image_tubes [T2Space N] (hν : Continuous ν) (r : Fin n → ℝ) :
    IsClosed (ν '' {p | ‖p.2.2‖ ≤ r p.1}) := by
  have h : {p : Fin n × (Circle × ℂ) | ‖p.2.2‖ ≤ r p.1} =
      ⋃ i, ({i} : Set (Fin n)) ×ˢ ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) (r i)) := by
    ext ⟨i, u, w⟩
    simp
  rw [h]
  exact ((isCompact_iUnion fun i => isCompact_singleton.prod
    (isCompact_univ.prod (isCompact_closedBall 0 (r i)))).image hν).isClosed

/-- The complement of the cores is homeomorphic to the complement of the closed unit tubes. -/
theorem nonempty_homeomorph_compl_cores [T2Space N] (hν : IsOpenEmbedding ν) :
    Nonempty (↥(ν '' {p | p.2.2 = 0})ᶜ ≃ₜ ↥(ν '' {p | ‖p.2.2‖ ≤ 1})ᶜ) := by
  classical
  let C : Finset (Fin n) → Set N := fun s => ν '' {p | ‖p.2.2‖ ≤ if p.1 ∈ s then 1 else 0}
  suffices h : ∀ s, Nonempty (↥(C ∅)ᶜ ≃ₜ ↥(C s)ᶜ) by
    obtain ⟨e⟩ := h Finset.univ
    refine ⟨((Homeomorph.setCongr ?_).trans e).trans (Homeomorph.setCongr ?_)⟩ <;>
      simp [C, norm_le_zero_iff]
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl _⟩
  | insert i s hi ih =>
    obtain ⟨e⟩ := ih
    -- the other tubes, and their complement
    let D : Set N := ν '' {p | ‖p.2.2‖ ≤ if p.1 = i then -1 else if p.1 ∈ s then 1 else 0}
    have hD : IsClosed D :=
      isClosed_image_tubes hν.continuous fun j => if j = i then -1 else if j ∈ s then 1 else 0
    have hg : ∀ p : Circle × ℂ, ν (i, p) ∈ Dᶜ := by
      rintro p ⟨q, hq, hqp⟩
      obtain rfl := hν.injective hqp
      have : ‖p.2‖ ≤ -1 := by simpa using hq
      linarith [norm_nonneg p.2]
    let g : Circle × ℂ → ↥Dᶜ := fun p => ⟨ν (i, p), hg p⟩
    have hgo : IsOpenEmbedding g :=
      IsOpenEmbedding.of_comp g hD.isOpen_compl.isOpenEmbedding_subtypeVal
        (isOpenEmbedding_slice hν i)
    obtain ⟨c⟩ := Knot.OpenTube.nonempty_homeomorph_compl_core hgo
    have key : ∀ (S : Set (Circle × ℂ)) (t : Finset (Fin n)),
        (∀ p, p ∈ S ↔ ‖p.2‖ ≤ if i ∈ t then 1 else 0) → (∀ j, j ≠ i → (j ∈ t ↔ j ∈ s)) →
        Subtype.val '' (g '' S)ᶜ = (C t)ᶜ := by
      intro S t hS ht
      ext x
      constructor
      · rintro ⟨⟨y, hy⟩, hyS, rfl⟩ ⟨⟨j, p⟩, hp, rfl⟩
        by_cases hj : j = i
        · subst hj
          exact hyS ⟨p, (hS p).2 hp, rfl⟩
        · exact hy ⟨(j, p), by simpa [hj, ht j hj] using hp, rfl⟩
      · intro hx
        have hxD : x ∈ Dᶜ := by
          rintro ⟨⟨j, p⟩, hp, hpx⟩
          refine hx ⟨(j, p), ?_, hpx⟩
          by_cases hj : j = i
          · subst hj
            have : ‖p.2‖ ≤ -1 := by simpa using hp
            linarith [norm_nonneg p.2]
          · simpa [hj, ht j hj] using hp
        refine ⟨⟨x, hxD⟩, ?_, rfl⟩
        rintro ⟨p, hp, hpx⟩
        exact hx ⟨(i, p), (hS p).1 hp, congrArg Subtype.val hpx⟩
    exact ⟨((e.trans (Homeomorph.setCongr
        (key _ s (fun p => by simp [hi, norm_le_zero_iff]) fun _ _ => Iff.rfl).symm)).trans
      (((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans c).trans
        (IsEmbedding.subtypeVal.homeomorphImage _))).trans (Homeomorph.setCongr
          (key _ _ (fun p => by simp) fun j hj => by simp [hj]))⟩

end Manifold3.LinkTube
