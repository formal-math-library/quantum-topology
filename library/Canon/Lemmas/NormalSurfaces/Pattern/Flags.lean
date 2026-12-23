/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Combinatorics.FlagSurface
import Canon.Lemmas.NormalSurfaces.Pattern.ChordEnds
import Canon.Lemmas.NormalSurfaces.Pattern.Restrict

/-!
# The surface of a state

A crossing of a state is a face of a tetrahedron with a coloured point and an uncoloured
neighbour on its rim.  Changing the end of the arc at the crossing, the face at the edge and the
tetrahedron are three involutions; they present the closed surface that separates the two sides,
every curve on the boundary of a tetrahedron being capped by a disc.

* `NormalSurfaces.State.Crossing`, `endFlip`, `sideFlip`, `sheetFlip`: the flags.
* `NormalSurfaces.State.isFlagSurface`: they form a closed surface.
* `NormalSurfaces.State.chi`, `numComponents`, `IsSpherical`, `weight`: its Euler characteristic,
  number of components, being a union of spheres, and the number of flags.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

namespace Point

/-- Neighbours on a face have neighbouring numbers. -/
theorem neighbours_key {a : Fin 4} {p q : Point N} (hp : p.OnFace a) (hq : q.OnFace a)
    (h : p.Adj q) : Neighbours (3 * (N + 1)) (p.key a) (q.key a) := by
  refine ⟨key_lt hp, key_lt hq, ?_⟩
  have := key_of_adj hp hq h
  omega

/-- Points of a face with neighbouring numbers are neighbours. -/
theorem adj_of_neighbours {a : Fin 4} {p q : Point N} (hp : p.OnFace a) (hq : q.OnFace a)
    (h : Neighbours (3 * (N + 1)) (p.key a) (q.key a)) : p.Adj q := by
  rcases h.2.2 with e | e | e | e
  · exact adj_of_key hp hq (Or.inl e)
  · exact (adj_of_key hq hp (Or.inl e)).symm
  · exact adj_of_key hp hq (Or.inr e)
  · exact (adj_of_key hq hp (Or.inr e)).symm

/-- Two neighbours lie on exactly one face besides a given one that holds both. -/
theorem existsUnique_otherFace {a : Fin 4} {p q : Point N} (hp : p.OnFace a) (hq : q.OnFace a)
    (h : p.Adj q) : ∃! c, c ≠ a ∧ p.OnFace c ∧ q.OnFace c := by
  obtain ⟨x, y, hxy, h0, hx, hy⟩ := h
  have hpx : p.1 x ≠ 0 := by omega
  have hqy : q.1 y ≠ 0 := by omega
  have hax : a ≠ x := fun e => hpx (e ▸ hp)
  have hay : a ≠ y := fun e => hqy (e ▸ hq)
  have key : ∀ a x y : Fin 4, x ≠ y → a ≠ x → a ≠ y →
      ∃ c, (c ≠ a ∧ c ≠ x ∧ c ≠ y) ∧ ∀ d, d ≠ a ∧ d ≠ x ∧ d ≠ y → d = c := by decide
  obtain ⟨c, ⟨hca, hcx, hcy⟩, huniq⟩ := key a x y hxy hax hay
  refine ⟨c, ⟨hca, h0 c hcx hcy⟩, fun d hd => huniq d ⟨hd.1, fun e => ?_, fun e => ?_⟩⟩
  · exact hpx (e ▸ hd.2.1)
  · exact hqy (e ▸ hd.2.2)

end Point

namespace State

variable (Q : State g N)

/-- A crossing: a face of a tetrahedron, a coloured point on its rim and an uncoloured
neighbour on the rim. -/
@[ext]
structure Crossing where
  /-- The tetrahedron. -/
  tetrahedron : τ
  /-- The face. -/
  face : Fin 4
  /-- The coloured point. -/
  near : Point N
  /-- The uncoloured point. -/
  far : Point N
  /-- The coloured point is on the face. -/
  onFace_near : near.OnFace face
  /-- The uncoloured point is on the face. -/
  onFace_far : far.OnFace face
  /-- The two points are neighbours. -/
  adj : near.Adj far
  /-- The first point is coloured. -/
  near_mem : near ∈ Q.pts tetrahedron
  /-- The second point is not coloured. -/
  far_notMem : far ∉ Q.pts tetrahedron

/-- There are finitely many crossings. -/
instance instFiniteCrossing [Finite τ] : Finite Q.Crossing :=
  Finite.of_injective (fun φ => (φ.tetrahedron, φ.face, φ.near, φ.far)) fun φ ψ h => by
    simp only [Prod.mk.injEq] at h
    exact Crossing.ext h.1 h.2.1 h.2.2.1 h.2.2.2

variable {Q}

namespace Crossing

/-- Two crossings are the two ends of one arc: they lie in one face and join the same coloured
region to the same uncoloured region. -/
def IsOtherEnd (φ ψ : Q.Crossing) : Prop :=
  ψ ≠ φ ∧ ψ.tetrahedron = φ.tetrahedron ∧ ψ.face = φ.face ∧
    Q.rel (φ.tetrahedron, φ.face) φ.near ψ.near ∧
      Q.dualRel (φ.tetrahedron, φ.face) φ.far ψ.far

/-- An arc has exactly one other end. -/
theorem existsUnique_isOtherEnd (φ : Q.Crossing) : ∃! ψ, φ.IsOtherEnd ψ := by
  obtain ⟨⟨k, l⟩, ⟨hne, hn, hlX, hR, hu⟩, huniq⟩ :=
    (Q.isChordSystem (φ.tetrahedron, φ.face)).existsUnique_other_end (by omega)
      (Point.neighbours_key φ.onFace_near φ.onFace_far φ.adj)
      ⟨φ.near, φ.onFace_near, rfl, φ.near_mem⟩
      (fun ⟨p, hp, hk, hY⟩ => φ.far_notMem (Point.key_injective hp φ.onFace_far hk ▸ hY))
  obtain ⟨p₀, p, hrel, hp₀, rfl⟩ := hR
  obtain rfl := Point.key_injective (Q.rel_mem' hrel).1 φ.onFace_near hp₀
  obtain ⟨r, hr, rfl⟩ := Point.exists_key_eq φ.face hn.2.1
  have hp := (Q.rel_mem' hrel).2.1
  have hrX : r ∉ Q.pts φ.tetrahedron := fun e => hlX ⟨r, hr, rfl, e⟩
  let ψ : Q.Crossing := ⟨φ.tetrahedron, φ.face, p, r, hp, hr, Point.adj_of_neighbours hp hr hn,
    (Q.rel_mem' hrel).2.2.2, hrX⟩
  refine ⟨ψ, ⟨fun e => hne (Prod.ext (congrArg (fun χ : Q.Crossing => χ.near.key φ.face) e)
    (congrArg (fun χ : Q.Crossing => χ.far.key φ.face) e)), rfl, rfl, hrel,
    φ.onFace_far, hr, φ.far_notMem, hrX, fun a b hab => hu _ _ ⟨a, b, hab, rfl, rfl⟩⟩, ?_⟩
  rintro ⟨t, a, p', r', hp', hr', hadj', hY', hX'⟩ ⟨hne', ht, ha, hrel', hdual⟩
  dsimp only at ht ha hrel' hdual
  subst ht ha
  have h := huniq (p'.key φ.face, r'.key φ.face) ⟨fun e => hne' ?_,
    Point.neighbours_key hp' hr' hadj',
    fun ⟨x, hx, hxk, hxY⟩ => hX' (Point.key_injective hx hr' hxk ▸ hxY),
    ⟨φ.near, p', hrel', rfl, rfl⟩,
    fun a b ⟨x, y, hxy, hx, hy⟩ => hx ▸ hy ▸ hdual.2.2.2.2 x y hxy⟩
  · rw [Prod.mk.injEq] at h
    exact Crossing.ext rfl rfl (Point.key_injective hp' hp h.1) (Point.key_injective hr' hr h.2)
  · rw [Prod.mk.injEq] at e
    exact Crossing.ext rfl rfl (Point.key_injective hp' φ.onFace_near e.1)
      (Point.key_injective hr' φ.onFace_far e.2)

/-- The other end of the arc at a crossing. -/
noncomputable def endFlip (φ : Q.Crossing) : Q.Crossing :=
  φ.existsUnique_isOtherEnd.exists.choose

/-- The changed crossing is the other end of the arc. -/
theorem isOtherEnd_endFlip (φ : Q.Crossing) : φ.IsOtherEnd φ.endFlip :=
  φ.existsUnique_isOtherEnd.exists.choose_spec

/-- The other end is determined by its properties. -/
theorem IsOtherEnd.endFlip_eq {φ ψ : Q.Crossing} (h : φ.IsOtherEnd ψ) : φ.endFlip = ψ :=
  φ.existsUnique_isOtherEnd.unique φ.isOtherEnd_endFlip h

/-- Being the other end is symmetric. -/
theorem IsOtherEnd.symm {φ ψ : Q.Crossing} (h : φ.IsOtherEnd ψ) : ψ.IsOtherEnd φ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.1 ▸ h.2.2.1 ▸ Q.rel_symm _ _ _ h.2.2.2.1,
    h.2.1 ▸ h.2.2.1 ▸ Q.dual.rel_symm _ _ _ h.2.2.2.2⟩

/-- Changing the end twice does nothing. -/
theorem endFlip_endFlip (φ : Q.Crossing) : φ.endFlip.endFlip = φ :=
  φ.isOtherEnd_endFlip.symm.endFlip_eq

/-- The same crossing in the other face at its edge. -/
noncomputable def sideFlip (φ : Q.Crossing) : Q.Crossing :=
  have h := Point.existsUnique_otherFace φ.onFace_near φ.onFace_far φ.adj
  { φ with
    face := h.exists.choose
    onFace_near := h.exists.choose_spec.2.1
    onFace_far := h.exists.choose_spec.2.2 }

/-- Changing the face gives another face. -/
theorem sideFlip_face_ne (φ : Q.Crossing) : φ.sideFlip.face ≠ φ.face :=
  (Point.existsUnique_otherFace φ.onFace_near φ.onFace_far φ.adj).exists.choose_spec.1

/-- The crossing in the other face is determined by that face. -/
theorem eq_sideFlip {φ ψ : Q.Crossing} (ht : ψ.tetrahedron = φ.tetrahedron)
    (hn : ψ.near = φ.near) (hf : ψ.far = φ.far) (ha : ψ.face ≠ φ.face) : ψ = φ.sideFlip :=
  Crossing.ext ht ((Point.existsUnique_otherFace φ.onFace_near φ.onFace_far φ.adj).unique
    ⟨ha, hn ▸ ψ.onFace_near, hf ▸ ψ.onFace_far⟩
    ⟨φ.sideFlip_face_ne, φ.sideFlip.onFace_near, φ.sideFlip.onFace_far⟩) hn hf

/-- Changing the face twice does nothing. -/
theorem sideFlip_sideFlip (φ : Q.Crossing) : φ.sideFlip.sideFlip = φ :=
  (eq_sideFlip (φ := φ.sideFlip) (ψ := φ) rfl rfl rfl φ.sideFlip_face_ne.symm).symm

/-- The same crossing in the tetrahedron on the other side of its face. -/
def sheetFlip (φ : Q.Crossing) : Q.Crossing where
  tetrahedron := (g.partner (φ.tetrahedron, φ.face)).1
  face := (g.partner (φ.tetrahedron, φ.face)).2
  near := φ.near.map (g.vertexMap (φ.tetrahedron, φ.face))
  far := φ.far.map (g.vertexMap (φ.tetrahedron, φ.face))
  onFace_near := g.vertexMap_self (φ.tetrahedron, φ.face) ▸ Point.onFace_map_iff.2 φ.onFace_near
  onFace_far := g.vertexMap_self (φ.tetrahedron, φ.face) ▸ Point.onFace_map_iff.2 φ.onFace_far
  adj := φ.adj.map _
  near_mem := (Q.mem_map (φ.tetrahedron, φ.face) _ φ.onFace_near).1 φ.near_mem
  far_notMem := fun e =>
    φ.far_notMem ((Q.mem_map (φ.tetrahedron, φ.face) _ φ.onFace_far).2 e)

/-- Changing the tetrahedron twice does nothing. -/
theorem sheetFlip_sheetFlip (φ : Q.Crossing) : φ.sheetFlip.sheetFlip = φ := by
  have h := g.partner_partner (φ.tetrahedron, φ.face)
  have e : g.vertexMap ((g.partner (φ.tetrahedron, φ.face)).1,
      (g.partner (φ.tetrahedron, φ.face)).2) = (g.vertexMap (φ.tetrahedron, φ.face))⁻¹ :=
    g.vertexMap_partner _
  refine Crossing.ext (congrArg Prod.fst h) (congrArg Prod.snd h) ?_ ?_ <;>
    simp [sheetFlip, e]

/-- Changing the tetrahedron changes the face of the tetrahedron. -/
theorem sheetFlip_face_ne (φ : Q.Crossing) :
    (φ.sheetFlip.tetrahedron, φ.sheetFlip.face) ≠ (φ.tetrahedron, φ.face) :=
  g.partner_ne _

/-- Changing the tetrahedron carries the other end to the other end. -/
theorem endFlip_sheetFlip (φ : Q.Crossing) : φ.sheetFlip.endFlip = φ.endFlip.sheetFlip := by
  obtain ⟨hne, ht, ha, hrel, hdual⟩ := φ.isOtherEnd_endFlip
  refine IsOtherEnd.endFlip_eq ⟨fun e => hne ?_, ?_, ?_, ?_, ?_⟩
  · simpa [sheetFlip_sheetFlip] using congrArg sheetFlip e
  · simp [sheetFlip, ht, ha]
  · simp [sheetFlip, ht, ha]
  · have := Q.rel_map _ _ _ hrel
    simpa [sheetFlip, ht, ha] using this
  · have := Q.dual.rel_map _ _ _ hdual
    simpa [sheetFlip, ht, ha, dual_rel] using this

end Crossing

variable (Q)

/-- Changing the end, as a permutation of the crossings. -/
noncomputable def endPerm : Perm Q.Crossing :=
  Function.Involutive.toPerm _ Crossing.endFlip_endFlip

/-- Changing the face at the edge, as a permutation of the crossings. -/
noncomputable def sidePerm : Perm Q.Crossing :=
  Function.Involutive.toPerm _ Crossing.sideFlip_sideFlip

/-- Changing the tetrahedron, as a permutation of the crossings. -/
def sheetPerm : Perm Q.Crossing :=
  Function.Involutive.toPerm _ Crossing.sheetFlip_sheetFlip

/-- **The crossings of a state present a closed surface.** -/
theorem isFlagSurface : IsFlagSurface Q.endPerm Q.sidePerm Q.sheetPerm where
  invol₀ := Crossing.endFlip_endFlip
  invol₁ := Crossing.sideFlip_sideFlip
  invol₂ := Crossing.sheetFlip_sheetFlip
  ne₀ φ := φ.isOtherEnd_endFlip.1
  ne₁ φ e := φ.sideFlip_face_ne (congrArg Crossing.face e)
  ne₂ φ e := φ.sheetFlip_face_ne (congrArg (fun ψ : Q.Crossing => (ψ.tetrahedron, ψ.face)) e)
  comm := Crossing.endFlip_sheetFlip
  ne₀₂ φ e := φ.sheetFlip_face_ne (by
    have h := congrArg (fun ψ : Q.Crossing => (ψ.tetrahedron, ψ.face)) e
    exact h.symm.trans (Prod.ext φ.isOtherEnd_endFlip.2.1 φ.isOtherEnd_endFlip.2.2.1))

/-- The Euler characteristic of the surface of a state. -/
noncomputable def chi : ℤ :=
  eulerChar Q.endPerm Q.sidePerm Q.sheetPerm

/-- The components of the surface of a state, as classes of crossings. -/
noncomputable abbrev componentSetoid : Setoid Q.Crossing :=
  flagSetoid Q.endPerm Q.sidePerm Q.sheetPerm

/-- The number of components of the surface of a state. -/
noncomputable def numComponents : ℕ :=
  Nat.card (Quotient Q.componentSetoid)

/-- The surface of a state is a union of spheres: its Euler characteristic is twice the number
of its components. -/
def IsSpherical : Prop :=
  Q.chi = 2 * Q.numComponents

/-- The number of crossings, the measure for inductions. -/
noncomputable def weight : ℕ :=
  Nat.card Q.Crossing

end State

end NormalSurfaces
