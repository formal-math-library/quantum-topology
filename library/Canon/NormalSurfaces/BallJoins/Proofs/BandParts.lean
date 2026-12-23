/-
Where a band lies in a filling.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.Blocks
import Canon.NormalSurfaces.BallJoins.Proofs.Chord

/-!
# Where a band lies in a filling

A band on one side of a filling lies in one part, and its two arcs on the other side lie in rims of
caps at that part.  From such a cap the arc cuts off a strip by a chord.

## Main results

* `NormalSurfaces.BallFilling.exists_band_parts`: the parts at a band.
* `NormalSurfaces.BallFilling.exists_strip`: the strip.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces.BallFilling

variable {X : Type*} [TopologicalSpace X] {R : Set X} {side : Bool → Set X}
  (F : BallFilling R side)

/-- A part lies in its side. -/
theorem part_subset_side (i : F.index) : F.part i ⊆ side (F.colour i) :=
  F.iUnion_part (F.colour i) ▸ subset_iUnion_of_subset ⟨i, rfl⟩ subset_rfl

/-- Two balls of a filling are disjoint or meet in a disc with rim on the sphere. -/
theorem disjoint_or_cap {i j : F.index} (hij : i ≠ j) :
    Disjoint (F.block i) (F.block j) ∨
      IsBallPair (EuclideanSpace ℝ (Fin 2)) (F.block i ∩ F.block j) R := by
  refine (disjoint_or_nonempty_inter (F.block i) (F.block j)).imp_right fun hne => ?_
  refine isBallPair_congr_rim (F.isBallPair_cap i j hij (F.part_inter_nonempty hij hne)) ?_
  rw [← F.block_inter i, ← F.block_inter j]
  ext x
  simp only [mem_inter_iff]
  tauto

/-- What a cap has in the sphere. -/
theorem cap_inter (i j : F.index) :
    F.block i ∩ F.block j ∩ R = F.part i ∩ F.part j := by
  rw [← F.block_inter i, ← F.block_inter j]
  ext x
  simp only [mem_inter_iff]
  tauto

/-- The solids of a filling, read on given indices of the balls. -/
theorem solid_eq_of_equiv {ι : Type} (e : ι ≃ F.index) (colour : ι → Bool) (B : ι → Set X)
    (h : ∀ i, F.block (e i) = B i ∧ F.colour (e i) = colour i) (b : Bool) :
    F.solid b = ⋃ i : {i // colour i = b}, B i := by
  ext x
  simp only [solid, mem_iUnion]
  constructor
  · rintro ⟨⟨j, hj⟩, hx⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨⟨i, (h i).2 ▸ hj⟩, (h i).1 ▸ hx⟩
  · rintro ⟨⟨i, hi⟩, hx⟩
    exact ⟨⟨e i, (h i).2.trans hi⟩, (h i).1.symm ▸ hx⟩

/-- **The parts at a band.**  The band lies in one part of its side, and its arcs on the other
side in parts of that side; balls over the other parts meet it in these arcs only. -/
theorem exists_band_parts {b : Bool} {δ Cδ G₁ G₂ E : Set X}
    (hδ : IsBallPair (EuclideanSpace ℝ (Fin 2)) δ Cδ)
    (hδb : δ ⊆ side b) (hδo : δ ∩ side (!b) = G₁ ∪ G₂) (hG₁ : IsBallPair ℝ G₁ E)
    (hG₂ : IsBallPair ℝ G₂ E) :
    ∃ a c₁ c₂, F.colour a = b ∧ F.colour c₁ = (!b) ∧ F.colour c₂ = (!b) ∧ δ ⊆ F.part a ∧
      G₁ ⊆ F.part c₁ ∧ G₂ ⊆ F.part c₂ ∧ (∀ j, j ≠ a → δ ∩ F.block j ⊆ G₁ ∪ G₂) ∧
      ∀ j, j ≠ a → j ≠ c₁ → j ≠ c₂ → Disjoint δ (F.block j) := by
  have := F.finite
  have hin : ∀ {S : Set X} (b' : Bool), IsConnected S → S ⊆ side b' →
      ∃ i, F.colour i = b' ∧ S ⊆ F.part i := fun {S} b' hS hSb => by
    obtain ⟨i, hi⟩ := exists_subset_of_isConnected_of_subset_iUnion
      (F := fun i : {i // F.colour i = b'} => F.part i) (fun i => F.isClosed_part i)
      (fun i j hij => F.disjoint_part i j (fun e => hij (Subtype.ext e)) (i.2.trans j.2.symm))
      hS ((F.iUnion_part b').symm ▸ hSb)
    exact ⟨i, i.2, hi⟩
  have hG : G₁ ∪ G₂ ⊆ δ ∩ side (!b) := hδo.superset
  obtain ⟨a, ha, hδa⟩ := hin b hδ.isConnected hδb
  obtain ⟨c₁, hc₁, hG₁c⟩ :=
    hin (!b) hG₁.isConnected ((subset_union_left.trans hG).trans inter_subset_right)
  obtain ⟨c₂, hc₂, hG₂c⟩ :=
    hin (!b) hG₂.isConnected ((subset_union_right.trans hG).trans inter_subset_right)
  have hR : ∀ {x} j, x ∈ δ → x ∈ F.block j → x ∈ F.part j := fun j hx hxj =>
    (F.block_inter j).subset ⟨hxj, F.part_subset a (hδa hx)⟩
  have hsub : ∀ j, j ≠ a → δ ∩ F.block j ⊆ G₁ ∪ G₂ := fun j hja x hx => by
    have hxj := hR j hx.1 hx.2
    refine hδo.subset ⟨hx.1, ?_⟩
    have hne : F.colour j ≠ b := fun e => disjoint_left.1
      (F.disjoint_part j a hja (e.trans ha.symm)) hxj (hδa hx.1)
    have : F.colour j = (!b) := by
      revert hne
      cases F.colour j <;> cases b <;> simp
    exact this ▸ F.part_subset_side j hxj
  refine ⟨a, c₁, c₂, ha, hc₁, hc₂, hδa, hG₁c, hG₂c, hsub, fun j hja h1 h2 =>
    disjoint_left.2 fun x hx hxj => ?_⟩
  have hxj' := hR j hx hxj
  by_cases hjb : F.colour j = b
  · exact disjoint_left.1 (F.disjoint_part j a hja (hjb.trans ha.symm)) hxj' (hδa hx)
  have hjb' : F.colour j = (!b) := by
    revert hjb
    cases F.colour j <;> cases b <;> simp
  rcases hsub j hja ⟨hx, hxj⟩ with h | h
  · exact disjoint_left.1 (F.disjoint_part j c₁ h1 (hjb'.trans hc₁.symm)) hxj' (hG₁c h)
  · exact disjoint_left.1 (F.disjoint_part j c₂ h2 (hjb'.trans hc₂.symm)) hxj' (hG₂c h)

/-- **An arc of the rim of a cap cuts off a strip**, which meets the sphere in the arc. -/
theorem exists_strip [T2Space X] {i j : F.index} (hij : i ≠ j) {G E : Set X}
    (hG : IsBallPair ℝ G E) (hGi : G ⊆ F.part i) (hGj : G ⊆ F.part j) :
    ∃ χ T L : Set X, T ∪ L = F.block i ∩ F.block j ∧ T ∩ L = χ ∧ IsBallPair ℝ χ (G ∩ E) ∧
      T ∩ R = G ∧ χ ∩ R = G ∩ E ∧ G ∩ E ⊆ χ ∧
      L ∩ R = (F.part i ∩ F.part j) \ (G \ E) ∧ IsBallPair (EuclideanSpace ℝ (Fin 2)) T (G ∪ χ) ∧
      IsBallPair (EuclideanSpace ℝ (Fin 2)) L ((F.part i ∩ F.part j) \ (G \ E) ∪ χ) := by
  obtain ⟨x, hx⟩ := hG.isConnected.nonempty
  have hK := F.isBallPair_cap i j hij ⟨x, hGi hx, hGj hx⟩
  have hΓK : F.part i ∩ F.part j ⊆ F.block i ∩ F.block j :=
    inter_subset_inter (F.part_subset_block i) (F.part_subset_block j)
  obtain ⟨χ, T, L, hTL, hTLχ, hχ, hχC, hχG, hTC, hLC, hT, hL⟩ := exists_chord_of_arc hK hG
    fun y hy => ⟨hΓK ⟨hGi hy, hGj hy⟩, hGi hy, hGj hy⟩
  rw [inter_eq_right.2 hΓK] at hLC hL
  have hconv : ∀ {A : Set X}, A ⊆ F.block i ∩ F.block j → A ∩ R = A ∩ (F.part i ∩ F.part j) :=
    fun {A} hA => subset_antisymm (fun y hy => ⟨hy.1, (F.cap_inter i j).subset ⟨hA hy.1, hy.2⟩⟩)
      fun y hy => ⟨hy.1, F.part_subset i hy.2.1⟩
  have hTK : T ⊆ F.block i ∩ F.block j := hTL ▸ subset_union_left
  have hLK : L ⊆ F.block i ∩ F.block j := hTL ▸ subset_union_right
  refine ⟨χ, T, L, hTL, hTLχ, hχ, (hconv hTK).trans hTC, ?_, hχG, (hconv hLK).trans hLC, hT, hL⟩
  rw [hconv ((hTLχ ▸ inter_subset_left : χ ⊆ T).trans hTK), hχC]

end NormalSurfaces.BallFilling
