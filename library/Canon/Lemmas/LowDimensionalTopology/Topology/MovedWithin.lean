/-
Homeomorphisms that are ends of isotopies supported in a compact part of a given set.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Separation.Hausdorff

/-!
# Homeomorphisms moved within a set

A homeomorphism is moved within a set `U` if it is the last member of a continuous family of
homeomorphisms that begins at the identity and fixes all the points off one compact subset of `U`.
In a Hausdorff space the inverses of such a family again depend continuously on the parameter, and
such a homeomorphism is carried along every open embedding.

## Main definitions

* `LowDimensionalTopology.IsMovedWithin`.

## Main results

* `LowDimensionalTopology.exists_isMovedWithin_of_bijective`: bijective stages suffice.
* `LowDimensionalTopology.IsMovedWithin.exists_of_isOpenEmbedding`: the push forward.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology Filter
open scoped unitInterval

namespace LowDimensionalTopology

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {U V : Set S}

/-- A homeomorphism is *moved within* `U` if it is the end of a continuous family of
homeomorphisms from the identity, all fixed off one compact subset of `U`. -/
def IsMovedWithin (U : Set S) (H : S ≃ₜ S) : Prop :=
  ∃ (F : I → S ≃ₜ S) (K : Set S), IsCompact K ∧ K ⊆ U ∧
    Continuous (fun p : I × S => F p.1 p.2) ∧ F 0 = Homeomorph.refl S ∧ F 1 = H ∧
    ∀ t, ∀ x ∉ K, F t x = x

/-- A continuous bijection fixed off a compact set of a Hausdorff space is a homeomorphism. -/
theorem isHomeomorph_of_forall_notMem [T2Space S] {f : S → S} (hf : Continuous f)
    (hb : Bijective f) {K : Set S} (hK : IsCompact K) (hfix : ∀ x ∉ K, f x = x) :
    IsHomeomorph f := by
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hf, fun C hC => ?_, hb⟩
  have hB : ∀ x ∈ closure Kᶜ, f x = x := fun x hx =>
    closure_minimal (t := {y | f y = y}) hfix (isClosed_eq hf continuous_id) hx
  have h : f '' C = f '' (C ∩ K) ∪ C ∩ closure Kᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxK : x ∈ K
      · exact Or.inl ⟨x, ⟨hx, hxK⟩, rfl⟩
      · rw [hfix x hxK]
        exact Or.inr ⟨hx, subset_closure hxK⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨hy, hy'⟩)
      · exact ⟨x, hx.1, rfl⟩
      · exact ⟨y, hy, hB y hy'⟩
  rw [h]
  exact ((hK.inter_left hC).image hf).isClosed.union (hC.inter isClosed_closure)

/-- In a Hausdorff space a continuous family fixed off one compact set has a continuous family
of inverses. -/
theorem continuous_symm_family [T2Space S] {F : I → S ≃ₜ S}
    (hc : Continuous fun p : I × S => F p.1 p.2) {K : Set S} (hK : IsCompact K)
    (hfix : ∀ t, ∀ x ∉ K, F t x = x) : Continuous fun p : I × S => (F p.1).symm p.2 := by
  let Φ : I × S ≃ I × S := ⟨fun p => (p.1, F p.1 p.2), fun p => (p.1, (F p.1).symm p.2),
    fun p => by simp, fun p => by simp⟩
  have h := isHomeomorph_of_forall_notMem (f := Φ) (continuous_fst.prodMk hc) Φ.bijective
    (isCompact_univ.prod hK) fun p hp => Prod.ext rfl (hfix _ _ fun h => hp ⟨trivial, h⟩)
  have hs : (h.homeomorph Φ).symm = fun p : I × S => Φ.symm p :=
    funext fun p => (h.homeomorph Φ).symm_apply_eq.2 (Φ.apply_symm_apply p).symm
  exact continuous_snd.comp (hs ▸ (h.homeomorph Φ).symm.continuous)

/-- Bijective stages suffice. -/
theorem exists_isMovedWithin_of_bijective [T2Space S] {F : I → S → S}
    (hc : Continuous fun p : I × S => F p.1 p.2) (hb : ∀ t, Bijective (F t))
    (h0 : ∀ x, F 0 x = x) {K : Set S} (hK : IsCompact K) (hKU : K ⊆ U)
    (hfix : ∀ t, ∀ x ∉ K, F t x = x) : ∃ H, IsMovedWithin U H ∧ ∀ x, H x = F 1 x := by
  have hh : ∀ t, IsHomeomorph (F t) := fun t => isHomeomorph_of_forall_notMem
    (hc.comp (continuous_const.prodMk continuous_id)) (hb t) hK (hfix t)
  exact ⟨(hh 1).homeomorph, ⟨fun t => (hh t).homeomorph, K, hK, hKU, hc, Homeomorph.ext h0, rfl,
    hfix⟩, fun _ => rfl⟩

namespace IsMovedWithin

variable {H H' : S ≃ₜ S}

/-- A larger set will do. -/
theorem mono (h : IsMovedWithin U H) (hUV : U ⊆ V) : IsMovedWithin V H := by
  obtain ⟨F, K, hK, hKU, hF⟩ := h
  exact ⟨F, K, hK, hKU.trans hUV, hF⟩

/-- Composites are moved within the same set. -/
theorem trans (h : IsMovedWithin U H) (h' : IsMovedWithin U H') :
    IsMovedWithin U (H.trans H') := by
  obtain ⟨F, K, hK, hKU, hc, h0, h1, hfix⟩ := h
  obtain ⟨F', K', hK', hKU', hc', h0', h1', hfix'⟩ := h'
  refine ⟨fun t => (F t).trans (F' t), K ∪ K', hK.union hK', union_subset hKU hKU',
    hc'.comp (continuous_fst.prodMk hc), by simp only [h0, h0']; rfl,
    by simp only [h1, h1'], fun t x hx => ?_⟩
  show F' t (F t x) = x
  rw [hfix t x fun h => hx (Or.inl h), hfix' t x fun h => hx (Or.inr h)]

/-- The inverse is moved within the same set. -/
theorem symm [T2Space S] (h : IsMovedWithin U H) : IsMovedWithin U H.symm := by
  obtain ⟨F, K, hK, hKU, hc, h0, h1, hfix⟩ := h
  exact ⟨fun t => (F t).symm, K, hK, hKU, continuous_symm_family hc hK hfix,
    by simp only [h0]; rfl, by simp only [h1],
    fun t x hx => (F t).symm_apply_eq.2 (hfix t x hx).symm⟩

/-- The points off the set stay. -/
theorem apply_eq (h : IsMovedWithin U H) {x : S} (hx : x ∉ U) : H x = x := by
  obtain ⟨F, K, -, hKU, -, -, rfl, hfix⟩ := h
  exact hfix 1 x fun h => hx (hKU h)

/-- The set is kept. -/
theorem mapsTo (h : IsMovedWithin U H) : MapsTo H U U := fun x hx => by
  by_contra h'
  have he := H.injective (h.apply_eq h')
  exact h' (he.symm ▸ hx)

/-- **The push forward along an open embedding**: the homeomorphism acts on the image and the
other points stay. -/
theorem exists_of_isOpenEmbedding [T2Space S] {W : Set E} {G : E ≃ₜ E} (hG : IsMovedWithin W G)
    {e : E → S} (he : IsOpenEmbedding e) (hW : MapsTo e W U) :
    ∃ H, IsMovedWithin U H ∧ ∀ z, H (e z) = e (G z) := by
  obtain ⟨F, K, hK, hKW, hc, h0, rfl, hfix⟩ := hG
  let f : I → S → S := fun t => extend e (e ∘ F t) id
  have hon : ∀ t z, f t (e z) = e (F t z) := fun t z =>
    he.injective.extend_apply (e ∘ F t) id z
  have hoff : ∀ t x, x ∉ e '' K → f t x = x := fun t x hx => by
    by_cases h : ∃ z, e z = x
    · obtain ⟨z, rfl⟩ := h
      rw [hon, hfix t z fun hz => hx ⟨z, hz, rfl⟩]
    · exact extend_apply' _ _ _ h
  have hcont : Continuous fun p : I × S => f p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    obtain ⟨t, x⟩ := p
    by_cases hx : x ∈ e '' K
    · obtain ⟨z, -, rfl⟩ := hx
      refine ((IsOpenEmbedding.id (X := I)).prodMap he).continuousAt_iff (x := (t, z)) |>.1 ?_
      have h : ((fun p : I × S => f p.1 p.2) ∘ Prod.map id e) = fun p : I × E => e (F p.1 p.2) :=
        funext fun p => hon p.1 p.2
      rw [h]
      exact (he.continuous.comp hc).continuousAt
    · refine continuous_snd.continuousAt.congr (eventuallyEq_of_mem
        (prod_mem_nhds univ_mem ((hK.image he.continuous).isClosed.isOpen_compl.mem_nhds hx))
        fun q hq => (hoff q.1 q.2 hq.2).symm)
  have hinv : ∀ (φ : E ≃ₜ E) x, extend e (e ∘ φ.symm) id (extend e (e ∘ φ) id x) = x :=
      fun φ x => by
    by_cases h : ∃ z, e z = x
    · obtain ⟨z, rfl⟩ := h
      rw [he.injective.extend_apply, comp_apply, he.injective.extend_apply, comp_apply,
        φ.symm_apply_apply]
    · rw [extend_apply' _ _ _ h, id, extend_apply' _ _ _ h, id]
  have hbij : ∀ t, Bijective (f t) := fun t => bijective_iff_has_inverse.2
    ⟨extend e (e ∘ (F t).symm) id, hinv (F t), fun x => by simpa using hinv (F t).symm x⟩
  have hzero : ∀ x, f 0 x = x := fun x => by
    by_cases h : ∃ z, e z = x
    · obtain ⟨z, rfl⟩ := h
      rw [hon, h0]
      rfl
    · exact extend_apply' _ _ _ h
  obtain ⟨H, hH, hH'⟩ := exists_isMovedWithin_of_bijective hcont hbij hzero
    (hK.image he.continuous) (image_subset_iff.2 fun z hz => hW (hKW hz)) hoff
  exact ⟨H, hH, fun z => (hH' _).trans (hon 1 z)⟩

end IsMovedWithin

end LowDimensionalTopology
