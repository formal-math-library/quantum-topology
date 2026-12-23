/-
A gluing with one tetrahedron cut into eight.
-/
import Canon.Lemmas.NormalSurfaces.OctagonSubdivision.Patch
import Canon.Lemmas.Topology.TetrahedralGluing.Transport

/-!
# The octagon subdivision of a gluing

In a gluing of `n` tetrahedra one tetrahedron, its corners renamed by a permutation, is replaced
by the eight tetrahedra of `NormalSurfaces.octagonPatch`.  The first of the eight takes the number
of the old tetrahedron and the seven others the numbers after the old ones.

## Main results

* `NormalSurfaces.octagonSubdivision`: the gluing, with `octagonSubdivision_outer` and
  `octagonSubdivision_inner` describing all of its pairings.
* `NormalSurfaces.nonempty_octagonSubdivision_space_homeomorph`: the space is unchanged.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

open Equiv TetrahedralGluing TetrahedralGluing.Patch

variable {n : ℕ} (g : TetrahedralGluing (Fin n)) (t₀ : Fin n) (π : Perm (Fin 4))

/-- The number of the tetrahedron `k` of the eight. -/
def octagonCellIndex (k : Fin 8) : Fin (n + 7) :=
  if h : k = 0 then Fin.castAdd 7 t₀ else Fin.natAdd n (k.pred h)

/-- The numbering of the tetrahedra after the subdivision. -/
def octagonIndex : {t // t ≠ t₀} ⊕ Fin 8 ≃ Fin (n + 7) where
  toFun := Sum.elim (fun t => Fin.castAdd 7 t.1) (octagonCellIndex t₀)
  invFun := Fin.addCases (fun t => if h : t = t₀ then .inr 0 else .inl ⟨t, h⟩)
    fun k => .inr k.succ
  left_inv x := by
    rcases x with ⟨t, ht⟩ | k
    · simp [ht]
    · by_cases h : k = 0 <;> simp [octagonCellIndex, h]
  right_inv i := by
    refine Fin.addCases (fun t => ?_) (fun k => ?_) i
    · by_cases h : t = t₀ <;> simp [octagonCellIndex, h]
    · simp [octagonCellIndex]

/-- The faces of the gluing as faces off `t₀` and ports. -/
def oldFaces : Fin n × Fin 4 ≃ {t // t ≠ t₀} × Fin 4 ⊕ Fin 4 where
  toFun f := if h : f.1 = t₀ then .inr (π⁻¹ f.2) else .inl (⟨f.1, h⟩, f.2)
  invFun := Sum.elim (fun f => (f.1.1, f.2)) fun i => (t₀, π i)
  left_inv f := by
    by_cases h : f.1 = t₀ <;> simp [h, Prod.ext_iff]
  right_inv x := by
    rcases x with ⟨⟨t, ht⟩, a⟩ | i <;> simp [*]

/-- The renaming of the corners of a face of the gluing. -/
def oldFrame (f : Fin n × Fin 4) : Perm (Fin 4) :=
  if f.1 = t₀ then swap (π⁻¹ f.2) 3 * π⁻¹ else 1

/-- The renaming carries the labels to the labels. -/
theorem oldFrame_label (f : Fin n × Fin 4) :
    oldFrame t₀ π f f.2 = portLabel (oldFaces t₀ π f) := by
  by_cases h : f.1 = t₀ <;> simp [oldFrame, oldFaces, portLabel, h]

/-- The pairing of the faces of a gluing. -/
def gluingPairing : Pairing (Fin n × Fin 4) Prod.snd where
  partner := g.partner
  map := g.vertexMap
  partner_partner := g.partner_partner
  partner_ne := g.partner_ne
  map_self := g.vertexMap_self
  map_partner := g.vertexMap_partner

/-- The gluing without `t₀`, as surroundings of a patch with four ports. -/
def octagonContext : Context {t // t ≠ t₀} (Fin 4) :=
  (gluingPairing g).transport (oldFaces t₀ π) (oldFrame t₀ π) (oldFrame_label t₀ π)

/-- A gluing with the tetrahedron `t₀`, whose corners `π` names, cut into eight. -/
def octagonSubdivision : TetrahedralGluing (Fin (n + 7)) :=
  (octagonPatch.assemble (octagonContext g t₀ π)).reindex (octagonIndex t₀)

/-- The renaming of the corners of a tetrahedron. -/
def octagonFrame (t : Fin n) : Perm (Fin 4) :=
  if t = t₀ then π⁻¹ else 1

/-- The face of the subdivision that a face of the gluing becomes. -/
def octagonFace (f : Fin n × Fin 4) : Fin (n + 7) × Fin 4 :=
  if f.1 = t₀ then (octagonCellIndex t₀ (octagonPortCell (π⁻¹ f.2)), π⁻¹ f.2)
  else (Fin.castAdd 7 f.1, f.2)

/-- The embedded old face in the subdivision. -/
theorem octagonPatch_embed_oldFaces (f : Fin n × Fin 4) :
    ((octagonIndex t₀ (octagonPatch.embed (oldFaces t₀ π f)).1.1,
        (octagonPatch.embed (oldFaces t₀ π f)).1.2) = octagonFace t₀ π f) ∧
      (octagonPatch.embed (oldFaces t₀ π f)).2 * oldFrame t₀ π f = octagonFrame t₀ π f.1 := by
  by_cases h : f.1 = t₀
  · have hm : ∀ i, octagonPatch.map (.inr i) = swap i 3 := fun _ => rfl
    simp [oldFaces, h, embed, octagonPatch_portFace, octagonIndex, octagonFace, oldFrame,
      octagonFrame, hm, ← mul_assoc]
  · simp [oldFaces, h, embed, octagonIndex, octagonFace, oldFrame, octagonFrame]

/-- The pairings of the subdivision that come from the gluing. -/
theorem octagonSubdivision_outer (f : Fin n × Fin 4) :
    (octagonSubdivision g t₀ π).partner (octagonFace t₀ π f) =
        octagonFace t₀ π (g.partner f) ∧
      (octagonSubdivision g t₀ π).vertexMap (octagonFace t₀ π f) =
        octagonFrame t₀ π (g.partner f).1 * g.vertexMap f * (octagonFrame t₀ π f.1)⁻¹ := by
  obtain ⟨h1, h2⟩ := octagonPatch.assemble_embed (octagonContext g t₀ π) (oldFaces t₀ π f)
  obtain ⟨e1, e2⟩ := octagonPatch_embed_oldFaces t₀ π f
  obtain ⟨d1, d2⟩ := octagonPatch_embed_oldFaces t₀ π (g.partner f)
  have hC : (octagonContext g t₀ π).partner (oldFaces t₀ π f) =
      oldFaces t₀ π (g.partner f) := by
    simp [octagonContext, Pairing.transport, gluingPairing]
  have hmap : (octagonContext g t₀ π).map (oldFaces t₀ π f) =
      oldFrame t₀ π (g.partner f) * g.vertexMap f * (oldFrame t₀ π f)⁻¹ := by
    simp [octagonContext, Pairing.transport, gluingPairing]
  rw [hC] at h1 h2
  rw [← e1, ← d1, ← d2, ← e2]
  simp [octagonSubdivision, TetrahedralGluing.reindex, h1, h2, hmap, mul_assoc]

/-- The pairings among the eight tetrahedra. -/
theorem octagonSubdivision_inner {k j : Fin 8} {a b : Fin 4}
    (h : octagonNeighbour k a = some (j, b)) :
    (octagonSubdivision g t₀ π).partner (octagonCellIndex t₀ k, a) =
        (octagonCellIndex t₀ j, b) ∧
      (octagonSubdivision g t₀ π).vertexMap (octagonCellIndex t₀ k, a) = swap a b := by
  have hp : octagonPatch.partner (.inl (k, a)) = .inl (j, b) := by simp [octagonPatch, h]
  obtain ⟨h1, h2⟩ := octagonPatch.assemble_inner (octagonContext g t₀ π) hp
  simp only at h1 h2
  have hk : ∀ i, (octagonIndex t₀).symm (octagonCellIndex t₀ i) = .inr i := fun i =>
    (octagonIndex t₀).symm_apply_apply (.inr i)
  refine ⟨?_, ?_⟩
  · simp [octagonSubdivision, TetrahedralGluing.reindex, hk, h1]
    rfl
  · simp [octagonSubdivision, TetrahedralGluing.reindex, hk, h2]
    simp [octagonPatch, h]

/-- The gluing is, up to isomorphism, the tetrahedron in its surroundings. -/
theorem isIso_tetrahedron_assemble :
    g.IsIso (tetrahedron.assemble (octagonContext g t₀ π)) := by
  let e : Fin n ≃ {t // t ≠ t₀} ⊕ Fin 1 :=
    { toFun := fun t => if h : t = t₀ then .inr 0 else .inl ⟨t, h⟩
      invFun := Sum.elim (fun t => t.1) fun _ => t₀
      left_inv := fun t => by by_cases h : t = t₀ <;> simp [h]
      right_inv := by
        rintro (⟨t, ht⟩ | i)
        · simp [ht]
        · simp [Subsingleton.elim i 0] }
  have hemb : ∀ f : Fin n × Fin 4,
      (tetrahedron.embed (oldFaces t₀ π f)).1 = (e f.1, octagonFrame t₀ π f.1 f.2) ∧
        (tetrahedron.embed (oldFaces t₀ π f)).2 * oldFrame t₀ π f =
          octagonFrame t₀ π f.1 := by
    intro f
    by_cases h : f.1 = t₀
    · have hp : tetrahedron.portFace (π⁻¹ f.2) = (0, π⁻¹ f.2) :=
        Sum.inl_injective (tetrahedron.inl_portFace _)
      have hm : tetrahedron.map (.inr (π⁻¹ f.2)) = swap (π⁻¹ f.2) 3 := rfl
      simp only [oldFaces, Equiv.coe_fn_mk, h, dite_true, embed, hp, hm, oldFrame, if_true,
        octagonFrame, e]
      exact ⟨trivial, by simp [← mul_assoc]⟩
    · simp [oldFaces, h, embed, oldFrame, octagonFrame, e]
  refine ⟨e, octagonFrame t₀ π, fun f => ?_⟩
  obtain ⟨h1, h2⟩ := tetrahedron.assemble_embed (octagonContext g t₀ π) (oldFaces t₀ π f)
  obtain ⟨e1, e2⟩ := hemb f
  obtain ⟨d1, d2⟩ := hemb (g.partner f)
  have hC : (octagonContext g t₀ π).partner (oldFaces t₀ π f) =
      oldFaces t₀ π (g.partner f) := by
    simp [octagonContext, Pairing.transport, gluingPairing]
  have hmap : (octagonContext g t₀ π).map (oldFaces t₀ π f) =
      oldFrame t₀ π (g.partner f) * g.vertexMap f * (oldFrame t₀ π f)⁻¹ := by
    simp [octagonContext, Pairing.transport, gluingPairing]
  rw [hC] at h1 h2
  rw [e1] at h1 h2
  rw [d1] at h1
  refine ⟨h1, ?_⟩
  rw [h2, hmap, ← d2, ← e2]
  simp [mul_assoc]

/-- The subdivision has a space homeomorphic to that of the gluing. -/
theorem nonempty_octagonSubdivision_space_homeomorph :
    Nonempty (g.space ≃ₜ (octagonSubdivision g t₀ π).space) := by
  obtain ⟨φ, -⟩ := (isIso_tetrahedron_assemble g t₀ π).exists_homeomorph
  obtain ⟨ψ⟩ := nonempty_octagonPatch_space_homeomorph (octagonContext g t₀ π)
  obtain ⟨χ, -⟩ := ((octagonPatch.assemble (octagonContext g t₀ π)).isIso_reindex
    (octagonIndex t₀)).exists_homeomorph
  exact ⟨(φ.trans ψ.symm).trans χ⟩

end NormalSurfaces
