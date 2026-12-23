/-
Spines through isomorphisms of combinatorial maps.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutDisc
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutSphere
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelState

/-!
# Spines through isomorphisms

An isomorphism of combinatorial maps carries a full spine to a full spine and, onto a sphere, the
spine of a sphere to one.

## Main results

* `IsFullSpine.map_cells`, `IsSphereSpine.map_cells`: the spines.
-/

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv Function
open TuraevViro.Excision (CellRelabel)

universe t

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} (R : CellRelabel M M') {A : Set F} {A' : Set F'}
  {Γ : Set E} {Γ' : Set E'}

/-- An isomorphism carries the vertices of a spine to those of its image. -/
theorem onSpine_map_cells_iff (hΓ : ∀ e, e ∈ Γ ↔ R.edge e ∈ Γ') (v : V) :
    OnSpine M' Γ' (R.vert v) ↔ OnSpine M Γ v := by
  constructor
  · rintro ⟨d', hd, he⟩
    obtain ⟨d, rfl⟩ := R.dart.surjective d'
    rw [← R.map_vert] at hd
    rw [← R.map_edge, ← hΓ] at he
    exact ⟨d, R.vert.injective hd, he⟩
  · rintro ⟨d, hd, he⟩
    refine ⟨R.dart d, ?_, ?_⟩
    · rw [← R.map_vert, hd]
    · rw [← R.map_edge, ← hΓ]
      exact he

/-- An isomorphism carries the next side to the next side. -/
theorem cells_next (d : D) :
    R.dart ((M.rot⁻¹ * M.flip) d) = (M'.rot⁻¹ * M'.flip) (R.dart d) := by
  apply M'.rot.injective
  rw [Perm.mul_apply, Perm.mul_apply, ← R.map_rot]
  simp [R.map_flip]

open Classical in
/-- An isomorphism carries the corners of a cell to the corners of its image. -/
theorem corners_map_cells (d : D) :
    corners M' (R.dart d) = (corners M d).image R.vert := by
  simp only [corners, Finset.image_insert, Finset.image_singleton, R.map_vert, R.map_flip,
    R.map_rot]

/-- **An isomorphism carries a full spine to a full spine.** -/
theorem IsFullSpine.map_cells (hf : IsFullSpine M A Γ) (hA : ∀ f, f ∈ A ↔ R.face f ∈ A')
    (hΓ : ∀ e, e ∈ Γ ↔ R.edge e ∈ Γ') : IsFullSpine M' A' Γ' := by
  classical
  have hface : ∀ d, M'.face (R.dart d) ∈ A' ↔ M.face d ∈ A := fun d => by
    rw [← R.map_face, ← hA]
  have hedge : ∀ d, M'.edge (R.dart d) ∈ Γ' ↔ M.edge d ∈ Γ := fun d => by
    rw [← R.map_edge, ← hΓ]
  refine ⟨fun d' => ?_, fun d' e' hv hw => ?_, fun d' hd => ?_, fun d' e' hd he hc => ?_,
    fun d' h1 h2 => ?_, fun d' hd => ?_, fun d' hd => ?_, fun d' hd => ?_⟩ <;>
    obtain ⟨d, rfl⟩ := R.dart.surjective d'
  · rw [← R.map_flip, ← R.map_vert, ← R.map_vert]
    exact fun e => hf.vert_flip_ne d (R.vert.injective e)
  · obtain ⟨e, rfl⟩ := R.dart.surjective e'
    simp only [← R.map_flip, ← R.map_vert, EmbeddingLike.apply_eq_iff_eq] at hv hw
    exact congrArg R.dart (hf.eq_of_ends d e hv hw)
  · simp only [← cells_next]
    exact congrArg R.dart (hf.next_three d ((hface d).1 hd))
  · obtain ⟨e, rfl⟩ := R.dart.surjective e'
    rw [corners_map_cells, corners_map_cells] at hc
    rw [← R.map_face, ← R.map_face]
    exact congrArg R.face (hf.eq_of_corners d e ((hface d).1 hd) ((hface e).1 he)
      (Finset.image_injective R.vert.injective hc))
  · rw [← R.map_vert, onSpine_map_cells_iff R hΓ] at h1
    rw [← R.map_flip, ← R.map_vert, onSpine_map_cells_iff R hΓ] at h2
    exact (hedge d).2 (hf.mem_of_onSpine d h1 h2)
  · obtain ⟨v, hv, hoff⟩ := hf.exists_off d ((hface d).1 hd)
    refine ⟨R.vert v, ?_, (onSpine_map_cells_iff R hΓ v).not.2 hoff⟩
    rw [corners_map_cells]
    exact Finset.mem_image_of_mem _ hv
  · obtain ⟨e, hne, hv, he⟩ := hf.exists_ne d ((hedge d).1 hd)
    exact ⟨R.dart e, fun h => hne (R.dart.injective h), by rw [← R.map_vert, ← R.map_vert, hv],
      (hedge e).2 he⟩
  · rw [← R.map_flip, hface, hface]
    exact hf.face_or d ((hedge d).1 hd)

/-- **An isomorphism onto a sphere carries the spine of a sphere to one.** -/
theorem IsSphereSpine.map_cells (hs : IsSphereSpine M A Γ) (hA : ∀ f, f ∈ A ↔ R.face f ∈ A')
    (hΓ : ∀ e, e ∈ Γ ↔ R.edge e ∈ Γ') (hconn : ∀ d d', M'.component d = M'.component d')
    (hχ : ∀ d, M'.componentEulerChar (M'.component d) = 2) : IsSphereSpine M' A' Γ' := by
  refine ⟨hconn, hχ, fun d' hd => ?_, ?_, fun v' w' hv hw => ?_, ?_⟩
  · obtain ⟨d, rfl⟩ := R.dart.surjective d'
    rw [← R.map_edge, ← hΓ] at hd
    rw [← R.map_face, ← hA]
    exact hs.face_mem d hd
  · obtain ⟨e, he⟩ := hs.nonempty
    exact ⟨R.edge e, (hΓ e).1 he⟩
  · obtain ⟨v, rfl⟩ := R.vert.surjective v'
    obtain ⟨w, rfl⟩ := R.vert.surjective w'
    refine (hs.joined v w ((onSpine_map_cells_iff R hΓ v).1 hv)
      ((onSpine_map_cells_iff R hΓ w).1 hw)).lift R.vert fun a b ⟨d, hd, ha, hb⟩ =>
        ⟨R.dart d, ?_, ?_, ?_⟩
    · rw [← R.map_edge, ← hΓ]
      exact hd
    · rw [← R.map_vert, ha]
    · rw [← R.map_flip, ← R.map_vert, hb]
  · rw [← Nat.card_congr (R.vert.subtypeEquiv fun v => (onSpine_map_cells_iff R hΓ v).symm),
      ← Nat.card_congr (R.face.subtypeEquiv fun f => (hA f).not),
      ← Nat.card_congr (R.edge.subtypeEquiv hΓ : {e // e ∈ Γ} ≃ {e // e ∈ Γ'})]
    exact hs.card_eq

end ShortProofs.TuraevViroExtended

end
