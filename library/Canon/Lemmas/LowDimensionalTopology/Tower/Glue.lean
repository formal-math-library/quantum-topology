/-
Gluing maps with boundedly many pieces.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn

/-!
# Gluing maps with boundedly many pieces

A set is covered by finitely many closed pieces and an injective map `φ` carries each piece onto a
piece of the target.  Maps of the pieces onto their images that agree with `φ` where two pieces
meet glue to a map of the whole, whose pieces add up.

## Main results

* `LowDimensionalTopology.Tower.exists_glue`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Pieces on boundedly many sets add up on their union. -/
theorem HasPiecesOn.iUnion {K : ℕ} : ∀ {l : ℕ} {P : Fin l → Set V} {f : V → W},
    (∀ i, HasPiecesOn K f (P i)) → HasPiecesOn (l * K) f (⋃ i, P i) := by
  intro l
  induction l with
  | zero =>
    intro P f _
    refine ⟨fun j => absurd j.isLt (by simp), fun x hx => ?_⟩
    obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact i.elim0
  | succ l ih =>
    intro P f h
    have := (h 0).union (ih fun i => h i.succ)
    refine (this.mono_set ?_).mono (by rw [Nat.succ_mul, add_comm])
    refine iUnion_subset fun i => ?_
    induction i using Fin.cases with
    | zero => exact subset_union_left
    | succ i => exact (subset_iUnion (fun i => P i.succ) i).trans subset_union_right

/-- **Gluing.**  Maps of closed pieces onto their images under an injective map `φ` that agree
with `φ` where two pieces meet glue to a map of the union. -/
theorem exists_glue {l K : ℕ} {P : Fin l → Set V} {φ : V → W} {f : Fin l → V → W}
    (hP : ∀ i, IsClosed (P i)) (hφ : InjOn φ (⋃ i, P i))
    (hcont : ∀ i, ContinuousOn (f i) (P i)) (hbij : ∀ i, BijOn (f i) (P i) (φ '' P i))
    (hK : ∀ i, HasPiecesOn K (f i) (P i))
    (hagree : ∀ i j, i ≠ j → EqOn (f i) φ (P i ∩ P j)) :
    ∃ F : V → W, HasPiecesOn (l * K) F (⋃ i, P i) ∧ ContinuousOn F (⋃ i, P i) ∧
      BijOn F (⋃ i, P i) (φ '' ⋃ i, P i) ∧ ∀ i, EqOn F (f i) (P i) := by
  classical
  let F : V → W := fun x => if h : ∃ i, x ∈ P i then f h.choose x else φ x
  have hF : ∀ i, EqOn F (f i) (P i) := fun i x hx => by
    have h : ∃ i, x ∈ P i := ⟨i, hx⟩
    simp only [F, dif_pos h]
    obtain rfl | hne := eq_or_ne h.choose i
    · rfl
    · rw [hagree _ _ hne ⟨h.choose_spec, hx⟩, hagree i _ hne.symm ⟨hx, h.choose_spec⟩]
  refine ⟨F, HasPiecesOn.iUnion fun i => (hK i).congr (hF i).symm, ?_, ⟨?_, ?_, ?_⟩, hF⟩
  · exact (locallyFinite_of_finite P).continuousOn_iUnion hP fun i => (hcont i).congr (hF i)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [hF i hi]
    exact image_mono (subset_iUnion P i) ((hbij i).mapsTo hi)
  · intro x hx y hy hxy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    rw [hF i hi, hF j hj] at hxy
    obtain rfl | hne := eq_or_ne i j
    · exact (hbij i).injOn hi hj hxy
    obtain ⟨a, ha, hax⟩ := (hbij i).mapsTo hi
    obtain ⟨b, hb, hby⟩ := (hbij j).mapsTo hj
    have hab : a = b := hφ (subset_iUnion P i ha) (subset_iUnion P j hb)
      (by rw [hax, hby, hxy])
    subst hab
    have hxa : x = a := (hbij i).injOn hi ha (by rw [hagree i j hne ⟨ha, hb⟩, hax])
    have hya : y = a := (hbij j).injOn hj hb (by rw [hagree j i hne.symm ⟨hb, ha⟩, hby])
    rw [hxa, hya]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨z, hz, hzx⟩ := (hbij i).surjOn (mem_image_of_mem φ hi)
    exact ⟨z, subset_iUnion P i hz, (hF i hz).trans hzx⟩

end LowDimensionalTopology.Tower
