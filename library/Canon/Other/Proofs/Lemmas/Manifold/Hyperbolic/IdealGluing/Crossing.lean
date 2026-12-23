import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Basic
import Mathlib.Logic.Relation

/-!
# Placed tetrahedra and their crossings

A placed tetrahedron is a group element with a tetrahedron. Across each face lies a placed
neighbour, whose coordinates at a point are linear in the old ones; the two share exactly the
points of the face. The placed tetrahedra reached from one by crossing faces through a point form
its star there.

## Main results

* `Canon.IdealGluing.tileCoord_neighbourTile`
* `Canon.IdealGluing.tileCoord_eq_zero_of_mem`
-/

noncomputable section

open Matrix Set Filter Topology
open scoped MatrixGroups

namespace Canon.IdealGluing

open UpperHalfSpace3 IdealTetrahedron

variable {ι : Type*} {D : IdealGluing ι} {G : Type*} [Group G] [MulAction G UpperHalfSpace3]
  {p : ι → Fin 4 → G}

variable (D) in
/-- The coordinates of a point in a placed tetrahedron. -/
def tileCoord (t : G × ι) (x : UpperHalfSpace3) : Fin 4 → ℝ :=
  pointCoord (D.vertex t.2) (t.1⁻¹ • x)

variable (D) in
/-- The points of a placed tetrahedron. -/
def tile (t : G × ι) : Set UpperHalfSpace3 := {x | ∀ k, 0 ≤ D.tileCoord t x k}

variable (D p) in
/-- The placed tetrahedron across a face. -/
def neighbourTile (t : G × ι) (a : Fin 4) : G × ι :=
  (t.1 * (p t.2 a)⁻¹, D.neighbour t.2 a)

theorem mem_tile_iff {t : G × ι} {x : UpperHalfSpace3} :
    x ∈ D.tile t ↔ t.1⁻¹ • x ∈ closedCell (D.vertex t.2) := Iff.rfl

section
variable [IsIsometricSMul G UpperHalfSpace3]

theorem continuous_tileCoord (t : G × ι) (k : Fin 4) : Continuous fun x => D.tileCoord t x k :=
  (continuous_apply k).comp ((continuous_pointCoord _).comp (isometry_smul _ t.1⁻¹).continuous)

theorem isClosed_tile (t : G × ι) : IsClosed (D.tile t) :=
  (isClosed_closedCell _).preimage (isometry_smul UpperHalfSpace3 t.1⁻¹).continuous

/-- The placed tetrahedra are connected. -/
theorem isPreconnected_tile (hD : D.IsMatched) (t : G × ι) : IsPreconnected (D.tile t) := by
  have h : D.tile t = (fun x => t.1 • x) '' closedCell (D.vertex t.2) := by
    ext x
    exact ⟨fun hx => ⟨_, hx, smul_inv_smul _ _⟩, fun ⟨y, hy, e⟩ => by
      rw [mem_tile_iff, ← e, inv_smul_smul]; exact hy⟩
  rw [h]
  exact (isPreconnected_closedCell (hD.independent _)).image _
    (isometry_smul UpperHalfSpace3 t.1).continuous.continuousOn

end

/-- A pairing takes a combination of the forms of a tetrahedron to that of its partner's forms
with the face coefficients kept and a multiple of the coordinates of the opposite vertex added. -/
theorem coord_congr_nullSum (hD : D.IsMatched) (i : ι) (a : Fin 4) (c : Fin 4 → ℝ) :
    coord (D.vertex (D.neighbour i a))
      ((D.pairing i a : Matrix (Fin 2) (Fin 2) ℂ) * nullSum (D.vertex i) c *
        (D.pairing i a : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) =
      fun l => (if l = D.perm i a a then 0 else c ((D.perm i a).symm l)) +
        c a * coord (D.vertex (D.neighbour i a))
          (nullForm ((D.pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ D.vertex i a)) l := by
  funext l
  rw [← nullSum_mulVec, nullSum_eq_sum, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  congr 1
  split_ifs with hl
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hba := Finset.ne_of_mem_erase hb
    rw [hD.nullForm_pairing i a b hba, coord_nullForm (hD.independent _), hl,
      Pi.single_eq_of_ne (fun e => hba ((D.perm i a).injective e).symm), mul_zero]
  · rw [Finset.sum_eq_single ((D.perm i a).symm l)]
    · have hne : (D.perm i a).symm l ≠ a := fun e => hl ((Equiv.symm_apply_eq _).1 e)
      rw [hD.nullForm_pairing i a _ hne, coord_nullForm (hD.independent _),
        Equiv.apply_symm_apply, Pi.single_eq_same, mul_one]
    · intro b hb hbl
      rw [hD.nullForm_pairing i a b (Finset.ne_of_mem_erase hb),
        coord_nullForm (hD.independent _),
        Pi.single_eq_of_ne (fun e => hbl (by rw [e, Equiv.symm_apply_apply])), mul_zero]
    · intro h
      exact absurd (Finset.mem_erase.2 ⟨fun e => hl ((Equiv.symm_apply_eq _).1 e),
        Finset.mem_univ _⟩) h

/-- The coordinates across a face. -/
theorem tileCoord_neighbourTile (hD : D.IsMatched) (hp : D.IsGauge p) (t : G × ι) (a : Fin 4)
    (x : UpperHalfSpace3) : D.tileCoord (D.neighbourTile p t a) x =
      fun l => (if l = D.perm t.2 a a then 0 else D.tileCoord t x ((D.perm t.2 a).symm l)) +
        D.tileCoord t x a * coord (D.vertex (D.neighbour t.2 a))
          (nullForm ((D.pairing t.2 a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ D.vertex t.2 a)) l := by
  simp only [tileCoord, neighbourTile, _root_.mul_inv_rev, inv_inv, mul_smul, hp.smul_eq,
    pointCoord, toHermitian_smul]
  conv_lhs => rw [← nullSum_coord (hD.independent t.2) (isHermitian_toHermitian (t.1⁻¹ • x))]
  exact coord_congr_nullSum hD _ _ _

/-- On a face the coordinates of the neighbour are those of the matched vertices. -/
theorem tileCoord_neighbourTile_of_zero (hD : D.IsMatched) (hp : D.IsGauge p) {t : G × ι}
    {a : Fin 4} {x : UpperHalfSpace3} (ha : D.tileCoord t x a = 0) (b : Fin 4) :
    D.tileCoord (D.neighbourTile p t a) x (D.perm t.2 a b) = D.tileCoord t x b := by
  simp only [tileCoord_neighbourTile hD hp, ha, zero_mul, add_zero, Equiv.symm_apply_apply,
    (D.perm t.2 a).injective.eq_iff]
  split_ifs with h
  · rw [h, ha]
  · rfl

/-- The coordinate opposite the common face changes sign across it. -/
theorem tileCoord_neighbourTile_opposite (hD : D.IsMatched) (hp : D.IsGauge p) (t : G × ι)
    (a : Fin 4) (x : UpperHalfSpace3) :
    D.tileCoord (D.neighbourTile p t a) x (D.perm t.2 a a) = D.tileCoord t x a *
      coord (D.vertex (D.neighbour t.2 a))
        (nullForm ((D.pairing t.2 a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ D.vertex t.2 a))
        (D.perm t.2 a a) := by
  rw [tileCoord_neighbourTile hD hp]
  simp

/-- A point of two neighbours lies on their face. -/
theorem tileCoord_eq_zero_of_mem (hD : D.IsMatched) (hp : D.IsGauge p) {t : G × ι} {a : Fin 4}
    {x : UpperHalfSpace3} (ht : x ∈ D.tile t) (h : x ∈ D.tile (D.neighbourTile p t a)) :
    D.tileCoord t x a = 0 := by
  have h' := h (D.perm t.2 a a)
  rw [tileCoord_neighbourTile_opposite hD hp] at h'
  nlinarith [ht a, hD.opposite t.2 a]

/-- Crossing back returns. -/
theorem neighbourTile_neighbourTile (hD : D.IsMatched) (hp : D.IsGauge p) (t : G × ι)
    (a : Fin 4) : D.neighbourTile p (D.neighbourTile p t a) (D.perm t.2 a a) = t := by
  refine Prod.ext ?_ (hD.neighbour_neighbour _ _)
  simp [neighbourTile, hp.pairing_back]

variable (D p) in
/-- Crossing a face through a point. -/
def Cross (x : UpperHalfSpace3) (t t' : G × ι) : Prop :=
  ∃ a, x ∈ D.tile t ∧ D.tileCoord t x a = 0 ∧ t' = D.neighbourTile p t a

/-- The point stays in the tetrahedron when a face through it is crossed. -/
theorem Cross.mem (hD : D.IsMatched) (hp : D.IsGauge p) {x : UpperHalfSpace3} {t t' : G × ι}
    (h : D.Cross p x t t') : x ∈ D.tile t' := by
  obtain ⟨a, ht, ha, rfl⟩ := h
  intro l
  obtain ⟨b, rfl⟩ := (D.perm t.2 a).surjective l
  rw [tileCoord_neighbourTile_of_zero hD hp ha]
  exact ht b

/-- Crossings can be undone. -/
theorem Cross.symm (hD : D.IsMatched) (hp : D.IsGauge p) {x : UpperHalfSpace3} {t t' : G × ι}
    (h : D.Cross p x t t') : D.Cross p x t' t := by
  have hm := h.mem hD hp
  obtain ⟨a, ht, ha, rfl⟩ := h
  exact ⟨D.perm t.2 a a, hm, by rw [tileCoord_neighbourTile_of_zero hD hp ha, ha],
    (neighbourTile_neighbourTile hD hp t a).symm⟩

variable (D p) in
/-- The placed tetrahedra reached from one by crossing faces through a point. -/
def tileStar (x : UpperHalfSpace3) (t : G × ι) : Set (G × ι) :=
  {t' | Relation.ReflTransGen (D.Cross p x) t t'}

theorem mem_tileStar_self (x : UpperHalfSpace3) (t : G × ι) : t ∈ D.tileStar p x t :=
  Relation.ReflTransGen.refl

theorem mem_of_mem_tileStar (hD : D.IsMatched) (hp : D.IsGauge p) {x : UpperHalfSpace3}
    {t t' : G × ι} (ht : x ∈ D.tile t) (h : t' ∈ D.tileStar p x t) : x ∈ D.tile t' := by
  induction h with
  | refl => exact ht
  | tail _ h _ => exact h.mem hD hp

theorem tileStar_symm (hD : D.IsMatched) (hp : D.IsGauge p) {x : UpperHalfSpace3}
    {t t' : G × ι} (h : t' ∈ D.tileStar p x t) : t ∈ D.tileStar p x t' := by
  induction h with
  | refl => exact mem_tileStar_self x t
  | tail _ h ih => exact Relation.ReflTransGen.head (h.symm hD hp) ih

theorem tileStar_eq (hD : D.IsMatched) (hp : D.IsGauge p) {x : UpperHalfSpace3}
    {t t' : G × ι} (h : t' ∈ D.tileStar p x t) : D.tileStar p x t' = D.tileStar p x t :=
  Set.ext fun _ => ⟨fun h' => h.trans h', fun h' => (tileStar_symm hD hp h).trans h'⟩

/-- A point has at most two vanishing coordinates in a placed tetrahedron. -/
theorem exists_two_pos (hD : D.IsMatched) {t : G × ι} {x : UpperHalfSpace3} (ht : x ∈ D.tile t) :
    ∃ k l, k ≠ l ∧ 0 < D.tileCoord t x k ∧ 0 < D.tileCoord t x l := by
  have hv := hD.independent t.2
  have hw := cellWeight_mem hv ht
  have hs := sum_pointCoord_pos hv ht
  obtain ⟨k, hk⟩ : ∃ k, 0 < D.tileCoord t x k := by
    by_contra h
    push Not at h
    exact hs.not_ge (Finset.sum_nonpos fun k _ => h k)
  obtain ⟨l, hlk, hl⟩ : ∃ l, l ≠ k ∧ 0 < D.tileCoord t x l := by
    by_contra h
    push Not at h
    refine hw.2 k ?_
    change (∑ l, D.tileCoord t x l)⁻¹ * D.tileCoord t x k = 1
    rw [Finset.sum_eq_single k (fun l _ hl => le_antisymm (h l hl) (ht l)) (by simp)]
    exact inv_mul_cancel₀ hk.ne'
  exact ⟨k, l, hlk.symm, hk, hl⟩

end Canon.IdealGluing

end
