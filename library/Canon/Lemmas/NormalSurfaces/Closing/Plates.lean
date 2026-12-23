/-
Plates, read from one of their sides.
-/
import Canon.Lemmas.NormalSurfaces.Closing.Boxes
import Canon.Lemmas.NormalSurfaces.Closing.ColumnCharts

/-!
# The two sides of a plate

The plate of a face has a half on each side, and both are read in the coordinates of the one
tetrahedron.  So read, the halves meet where the coordinate at the face vanishes, and what a point
of a plate shares with vertex balls, columns and their ends is seen on its coordinates.  Along
five sides of the hexagon a parameter runs from one end to the other.

## Main definitions and results

* `NormalSurfaces.plateSide`, `NormalSurfaces.plateImage`, `NormalSurfaces.plateSide_eq_iff`: the
  two halves.
* `NormalSurfaces.plateSide_mem_edgeColumn_iff`, `NormalSurfaces.plateSide_mem_columnEnd_iff`,
  `NormalSurfaces.plateSide_mem_grownBody_iff`: what they share with the rest.
* `NormalSurfaces.plateChain`, `NormalSurfaces.chainRatio`: the five sides and their parameter.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv Set TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} (g : TetrahedralGluing τ)

/-- A point of either half of the plate of a face, in the coordinates of that face. -/
def plateSide (f : τ × Fin 4) (b : Bool) (y : stdSimplex ℝ (Fin 4)) : g.space :=
  bif b then Quot.mk g.Glued ⟨(g.partner f).1, relabelPoint (g.vertexMap f)⁻¹ y⟩
  else Quot.mk g.Glued ⟨f.1, y⟩

/-- It is continuous. -/
theorem continuous_plateSide (f : τ × Fin 4) (b : Bool) : Continuous (plateSide g f b) := by
  cases b
  · exact continuous_quot_mk.comp
      (@continuous_sigmaMk τ (fun _ => stdSimplex ℝ (Fin 4)) _ f.1)
  · exact continuous_quot_mk.comp
      ((@continuous_sigmaMk τ (fun _ => stdSimplex ℝ (Fin 4)) _ (g.partner f).1).comp
        (continuous_relabelPoint _))

/-- A half seen from the other side. -/
theorem plateSide_true (f : τ × Fin 4) (y : stdSimplex ℝ (Fin 4)) :
    plateSide g f true y = plateSide g (g.partner f) false (relabelPoint (g.vertexMap f)⁻¹ y) :=
  rfl

/-- The coordinates on the other side. -/
theorem relabelPoint_vertexMap_apply (f : τ × Fin 4) (y : stdSimplex ℝ (Fin 4)) (c : Fin 4) :
    (relabelPoint (g.vertexMap f)⁻¹ y : Fin 4 → ℝ) (g.vertexMap f c) = (y : Fin 4 → ℝ) c := by
  simp

/-- The relabelled half is the half on the other side. -/
theorem relabelPoint_mem_plateHalf {f : τ × Fin 4} {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ plateHalf f.2) :
    relabelPoint (g.vertexMap f)⁻¹ y ∈ plateHalf (g.partner f).2 := by
  refine ⟨mem_crushedCore_of_map _ (relabelPoint_vertexMap_apply g f y) hy.1, ?_⟩
  rw [← g.vertexMap_self f, relabelPoint_vertexMap_apply]
  exact hy.2

/-- Two halves in one tetrahedron meet only when they are one. -/
theorem eq_of_mem_plateHalf {y : stdSimplex ℝ (Fin 4)} {a b : Fin 4} (ha : y ∈ plateHalf a)
    (hb : y ∈ plateHalf b) : a = b := by
  by_contra h
  have h' := (mem_crushedCore_iff.1 ha.1).2 a b h
  linarith [ha.2, hb.2]

/-- A vanishing coordinate on a half is that of its face. -/
theorem eq_of_mem_plateHalf_of_eq_zero {y : stdSimplex ℝ (Fin 4)} {a b : Fin 4}
    (ha : y ∈ plateHalf a) (hb : (y : Fin 4 → ℝ) b = 0) : b = a := by
  by_contra h
  have h' := (mem_crushedCore_iff.1 ha.1).2 b a h
  linarith [ha.2]

variable {g}

/-- The first side of a plate is injective on its half. -/
private theorem plateSide_false_inj {f : τ × Fin 4} {y y' : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ plateHalf f.2) (hy' : y' ∈ plateHalf f.2)
    (h : plateSide g f false y = plateSide g f false y') : y = y' := by
  rcases eq_or_mate_of_mem_crushedCore g hy.1 h with ⟨-, e⟩ | ⟨b, hb, hp, hc⟩
  · exact e.symm
  · obtain rfl := eq_of_mem_plateHalf_of_eq_zero hy hb
    refine absurd (Prod.ext hp ?_) (g.partner_ne f)
    by_contra hne
    have h' := hc f.2
    rw [g.vertexMap_self, hb] at h'
    exact hne (eq_of_mem_plateHalf_of_eq_zero hy' h')

/-- **The two halves meet where the coordinate at the face vanishes.** -/
theorem plateSide_eq_iff {f : τ × Fin 4} {b b' : Bool} {y y' : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ plateHalf f.2) (hy' : y' ∈ plateHalf f.2) :
    plateSide g f b y = plateSide g f b' y' ↔ y = y' ∧ (b = b' ∨ (y : Fin 4 → ℝ) f.2 = 0) := by
  have hR : Function.Injective (relabelPoint (g.vertexMap f)⁻¹) := fun y y' e => by
    ext c
    rw [← relabelPoint_vertexMap_apply g f y, ← relabelPoint_vertexMap_apply g f y', e]
  have htrue : ∀ {y y'}, y ∈ plateHalf f.2 → y' ∈ plateHalf f.2 →
      plateSide g f true y = plateSide g f true y' → y = y' := fun {y y'} hy hy' h =>
    hR (plateSide_false_inj (relabelPoint_mem_plateHalf g hy) (relabelPoint_mem_plateHalf g hy') h)
  have hmix : ∀ {y y'}, y ∈ plateHalf f.2 → y' ∈ plateHalf f.2 →
      plateSide g f false y = plateSide g f true y' → y = y' ∧ (y : Fin 4 → ℝ) f.2 = 0 := by
    intro y y' hy hy' h
    rcases eq_or_mate_of_mem_crushedCore g hy.1 h with ⟨ht, e⟩ | ⟨b, hb, hp, hc⟩
    · exact absurd (Prod.ext ht (eq_of_mem_plateHalf hy
        (e ▸ relabelPoint_mem_plateHalf g hy')).symm) (g.partner_ne f)
    · obtain rfl := eq_of_mem_plateHalf_of_eq_zero hy hb
      refine ⟨?_, hb⟩
      ext c
      rw [← hc c, Prod.mk.eta, relabelPoint_vertexMap_apply]
  constructor
  · intro h
    cases b <;> cases b'
    · exact ⟨plateSide_false_inj hy hy' h, Or.inl rfl⟩
    · exact (hmix hy hy' h).imp_right Or.inr
    · obtain ⟨e, h0⟩ := hmix hy' hy h.symm
      exact ⟨e.symm, Or.inr (e ▸ h0)⟩
    · exact ⟨htrue hy hy' h, Or.inl rfl⟩
  · rintro ⟨rfl, rfl | h0⟩
    · rfl
    · have hg : plateSide g f false y = plateSide g f true y :=
        Quot.sound (glued_acrossFace g (y := ⟨f.1, y⟩) h0)
      cases b <;> cases b' <;> first | rfl | exact hg | exact hg.symm

variable (g) in
/-- Both copies of a set of points of a half. -/
def plateImage (f : τ × Fin 4) (Y : Set (stdSimplex ℝ (Fin 4))) : Set g.space :=
  plateSide g f false '' Y ∪ plateSide g f true '' Y

/-- A point of both copies. -/
theorem mem_plateImage_iff {f : τ × Fin 4} {Y : Set (stdSimplex ℝ (Fin 4))} {z : g.space} :
    z ∈ plateImage g f Y ↔ ∃ b, ∃ y ∈ Y, plateSide g f b y = z := by
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    exacts [⟨false, y, hy, rfl⟩, ⟨true, y, hy, rfl⟩]
  · rintro ⟨b, y, hy, rfl⟩
    cases b
    exacts [Or.inl ⟨y, hy, rfl⟩, Or.inr ⟨y, hy, rfl⟩]

/-- A point of a half is in both copies of a set only when it is in the set. -/
theorem plateSide_mem_plateImage_iff {f : τ × Fin 4} {Y : Set (stdSimplex ℝ (Fin 4))}
    (hY : Y ⊆ plateHalf f.2) {b : Bool} {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ plateHalf f.2) :
    plateSide g f b y ∈ plateImage g f Y ↔ y ∈ Y := by
  rw [mem_plateImage_iff]
  refine ⟨?_, fun h => ⟨b, y, h, rfl⟩⟩
  rintro ⟨b', y', hy', e⟩
  exact ((plateSide_eq_iff (hY hy') hy).1 e).1 ▸ hy'

/-- The plate is made of the two halves. -/
theorem facePlate_eq [DecidableEq τ] (f : τ × Fin 4) :
    facePlate g f = plateImage g f (plateHalf f.2) := by
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨⟨t, y⟩, ⟨a, hm, hy⟩, rfl⟩
    rcases Finset.mem_insert.1 hm with e | e
    · subst e
      exact Or.inl ⟨y, hy, rfl⟩
    · replace e := Finset.mem_singleton.1 e
      refine Or.inr ⟨relabelPoint (g.vertexMap (g.partner f))⁻¹ y, ?_, ?_⟩
      · have h := relabelPoint_mem_plateHalf g (f := g.partner f)
          (show y ∈ plateHalf (g.partner f).2 by rw [← e]; exact hy)
        rwa [g.partner_partner] at h
      · rw [plateSide, cond_true, g.vertexMap_partner, inv_inv, ← e]
        congr 1
        refine Sigma.ext rfl (heq_of_eq ?_)
        ext c
        simp
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, ⟨f.2, Finset.mem_insert_self _ _, hy⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, ⟨(g.partner f).2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      relabelPoint_mem_plateHalf g hy⟩, rfl⟩

/-- On a half a pair of coordinates reaches `15 / 16` only in the face and only just. -/
theorem eq_of_le_add_of_mem_plateHalf {y : stdSimplex ℝ (Fin 4)} {a u v : Fin 4} (huv : u ≠ v)
    (hy : y ∈ plateHalf a) (h : 15 / 16 ≤ (y : Fin 4 → ℝ) u + (y : Fin 4 → ℝ) v) :
    u ≠ a ∧ v ≠ a ∧ (y : Fin 4 → ℝ) u + (y : Fin 4 → ℝ) v = 15 / 16 := by
  obtain ⟨h1, h2⟩ := mem_crushedCore_iff.1 hy.1
  obtain ⟨c, d, huc, hud, hvc, hvd, hcd, -⟩ := exists_others u v huv
  refine ⟨fun e => ?_, fun e => ?_,
    by linarith [add_four_eq_one y huv huc hud hvc hvd hcd, h2 c d hcd]⟩
  · subst e
    linarith [hy.2, h1 v]
  · subst e
    linarith [hy.2, h1 u]

/-- On a half a coordinate reaches `3 / 4` only in the face and only just. -/
theorem eq_of_le_of_mem_plateHalf {y : stdSimplex ℝ (Fin 4)} {a c : Fin 4} (hy : y ∈ plateHalf a)
    (h : 3 / 4 ≤ (y : Fin 4 → ℝ) c) : c ≠ a ∧ (y : Fin 4 → ℝ) c = 3 / 4 :=
  ⟨fun e => by subst e; linarith [hy.2],
    le_antisymm ((mem_crushedCore_iff.1 hy.1).1 c) h⟩

/-- A pair of corners in the face seen from the other side. -/
private theorem pair_partner (f : τ × Fin 4) (y : stdSimplex ℝ (Fin 4))
    {p : g.EndPair → ℝ → ℝ → Prop} :
    (∃ u v, u ≠ (g.partner f).2 ∧ v ≠ (g.partner f).2 ∧ u ≠ v ∧
      p (g.endPair ((g.partner f).1, u, v))
        ((relabelPoint (g.vertexMap f)⁻¹ y : Fin 4 → ℝ) u)
        ((relabelPoint (g.vertexMap f)⁻¹ y : Fin 4 → ℝ) v)) ↔
    ∃ u v, u ≠ f.2 ∧ v ≠ f.2 ∧ u ≠ v ∧
      p (g.endPair (f.1, u, v)) ((y : Fin 4 → ℝ) u) ((y : Fin 4 → ℝ) v) := by
  rw [← g.vertexMap_self f]
  constructor
  · rintro ⟨u, v, hu, hv, huv, hp⟩
    obtain ⟨u, rfl⟩ := (g.vertexMap f).surjective u
    obtain ⟨v, rfl⟩ := (g.vertexMap f).surjective v
    rw [(g.vertexMap f).injective.ne_iff] at hu hv huv
    rw [relabelPoint_vertexMap_apply, relabelPoint_vertexMap_apply,
      g.endPair_map (t := f.1) (a := f.2) hu.symm hv.symm] at hp
    exact ⟨u, v, hu, hv, huv, hp⟩
  · rintro ⟨u, v, hu, hv, huv, hp⟩
    refine ⟨g.vertexMap f u, g.vertexMap f v, (g.vertexMap f).injective.ne hu,
      (g.vertexMap f).injective.ne hv, (g.vertexMap f).injective.ne huv, ?_⟩
    rwa [relabelPoint_vertexMap_apply, relabelPoint_vertexMap_apply,
      g.endPair_map (t := f.1) (a := f.2) hu.symm hv.symm]

/-- **What a plate shares with a column.** -/
theorem plateSide_mem_edgeColumn_iff {f : τ × Fin 4} {b : Bool} {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ plateHalf f.2) {C : g.EndPair} :
    plateSide g f b y ∈ edgeColumn g C ↔ ∃ u v, u ≠ f.2 ∧ v ≠ f.2 ∧ u ≠ v ∧
      g.endPair (f.1, u, v) = C ∧ (y : Fin 4 → ℝ) u + (y : Fin 4 → ℝ) v = 15 / 16 := by
  suffices key : ∀ {f : τ × Fin 4} {y : stdSimplex ℝ (Fin 4)}, y ∈ plateHalf f.2 →
      (plateSide g f false y ∈ edgeColumn g C ↔ ∃ u v, u ≠ f.2 ∧ v ≠ f.2 ∧ u ≠ v ∧
        g.endPair (f.1, u, v) = C ∧ (y : Fin 4 → ℝ) u + (y : Fin 4 → ℝ) v = 15 / 16) by
    cases b
    · exact key hy
    · rw [plateSide_true, key (relabelPoint_mem_plateHalf g hy)]
      exact pair_partner f y (p := fun D r s => D = C ∧ r + s = 15 / 16)
  intro f y hy
  refine (mk_mem_glueImage_iff g (glued_mem_columnPart g)).trans ⟨?_, ?_⟩
  · rintro ⟨u, v, huv, hC, -, -, hs⟩
    obtain ⟨hu, hv, he⟩ := eq_of_le_add_of_mem_plateHalf huv hy hs
    exact ⟨u, v, hu, hv, huv, hC, he⟩
  · rintro ⟨u, v, -, -, huv, hC, he⟩
    exact ⟨u, v, huv, hC, (mem_crushedCore_iff.1 hy.1).1 u, (mem_crushedCore_iff.1 hy.1).1 v, he.ge⟩

/-- **What a plate shares with an end of a column.** -/
theorem plateSide_mem_columnEnd_iff {f : τ × Fin 4} {b : Bool} {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ plateHalf f.2) {C : g.EndPair} :
    plateSide g f b y ∈ columnEnd g C ↔ ∃ u v, u ≠ f.2 ∧ v ≠ f.2 ∧ u ≠ v ∧
      g.endPair (f.1, u, v) = C ∧ (y : Fin 4 → ℝ) u = 3 / 4 ∧
        (y : Fin 4 → ℝ) u + (y : Fin 4 → ℝ) v = 15 / 16 := by
  suffices key : ∀ {f : τ × Fin 4} {y : stdSimplex ℝ (Fin 4)}, y ∈ plateHalf f.2 →
      (plateSide g f false y ∈ columnEnd g C ↔ ∃ u v, u ≠ f.2 ∧ v ≠ f.2 ∧ u ≠ v ∧
        g.endPair (f.1, u, v) = C ∧ (y : Fin 4 → ℝ) u = 3 / 4 ∧
          (y : Fin 4 → ℝ) u + (y : Fin 4 → ℝ) v = 15 / 16) by
    cases b
    · exact key hy
    · rw [plateSide_true, key (relabelPoint_mem_plateHalf g hy)]
      exact pair_partner f y (p := fun D r s => D = C ∧ r = 3 / 4 ∧ r + s = 15 / 16)
  intro f y hy
  refine (mk_mem_glueImage_iff g (glued_mem_columnEndPart g)).trans ⟨?_, ?_⟩
  · rintro ⟨u, v, huv, hC, h3, hs⟩
    obtain ⟨hu, hv, he⟩ := eq_of_le_add_of_mem_plateHalf huv hy hs
    exact ⟨u, v, hu, hv, huv, hC, h3, he⟩
  · rintro ⟨u, v, -, -, huv, hC, h3, he⟩
    exact ⟨u, v, huv, hC, h3, he.ge⟩

/-- **What a plate shares with a body without it.** -/
theorem plateSide_mem_grownBody_iff {f : τ × Fin 4} {b : Bool} {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ plateHalf f.2) {K : Set g.EndPair} {F : Finset (τ × Fin 4)}
    (hF : ∀ e ∈ F, g.partner e ∈ F) (hf : f ∉ F) :
    plateSide g f b y ∈ grownBody g K F ↔ (∃ c, c ≠ f.2 ∧ (y : Fin 4 → ℝ) c = 3 / 4) ∨
      ∃ u v, u ≠ f.2 ∧ v ≠ f.2 ∧ u ≠ v ∧
        g.endPair (f.1, u, v) ∈ K ∧ (y : Fin 4 → ℝ) u + (y : Fin 4 → ℝ) v = 15 / 16 := by
  suffices key : ∀ {f : τ × Fin 4} {y : stdSimplex ℝ (Fin 4)}, f ∉ F → y ∈ plateHalf f.2 →
      (plateSide g f false y ∈ grownBody g K F ↔ (∃ c, c ≠ f.2 ∧ (y : Fin 4 → ℝ) c = 3 / 4) ∨
        ∃ u v, u ≠ f.2 ∧ v ≠ f.2 ∧ u ≠ v ∧
          g.endPair (f.1, u, v) ∈ K ∧ (y : Fin 4 → ℝ) u + (y : Fin 4 → ℝ) v = 15 / 16) by
    cases b
    · exact key hf hy
    · have hf' : g.partner f ∉ F := fun h => hf (g.partner_partner f ▸ hF _ h)
      rw [plateSide_true, key hf' (relabelPoint_mem_plateHalf g hy)]
      refine or_congr ?_ (pair_partner f y (p := fun D r s => D ∈ K ∧ r + s = 15 / 16))
      rw [← g.vertexMap_self f]
      constructor
      · rintro ⟨c, hc, hc'⟩
        obtain ⟨c, rfl⟩ := (g.vertexMap f).surjective c
        exact ⟨c, fun e => hc (e ▸ rfl), by rwa [relabelPoint_vertexMap_apply] at hc'⟩
      · rintro ⟨c, hc, hc'⟩
        exact ⟨_, (g.vertexMap f).injective.ne hc, by rwa [relabelPoint_vertexMap_apply]⟩
  intro f y hf hy
  refine (mk_mem_glueImage_iff g (glued_mem_grownPart g hF)).trans ⟨?_, ?_⟩
  · rintro (⟨c, hc⟩ | ⟨u, v, huv, hK, hs⟩ | ⟨c, hc, hy'⟩)
    · exact Or.inl ⟨c, eq_of_le_of_mem_plateHalf hy hc⟩
    · obtain ⟨hu, hv, he⟩ := eq_of_le_add_of_mem_plateHalf huv hy hs
      exact Or.inr ⟨u, v, hu, hv, huv, hK, he⟩
    · obtain rfl := eq_of_mem_plateHalf hy hy'
      exact absurd hc hf
  · rintro (⟨c, -, hc⟩ | ⟨u, v, -, -, huv, hK, he⟩)
    · exact Or.inl ⟨c, hc.ge⟩
    · exact Or.inr (Or.inl ⟨u, v, huv, hK, he.ge⟩)

/-- The five sides of the hexagons of a half other than the one along the side `i k`. -/
def plateChain (a i j k : Fin 4) : Set (stdSimplex ℝ (Fin 4)) :=
  {y | y ∈ plateHalf a ∧ ((y : Fin 4 → ℝ) i = 3 / 4 ∨ (y : Fin 4 → ℝ) j = 3 / 4 ∨
    (y : Fin 4 → ℝ) k = 3 / 4 ∨ (y : Fin 4 → ℝ) i + (y : Fin 4 → ℝ) j = 15 / 16 ∨
    (y : Fin 4 → ℝ) j + (y : Fin 4 → ℝ) k = 15 / 16)}

/-- The parameter along the five sides: the slope seen from a point just inside the sixth. -/
noncomputable def chainRatio (a i j k : Fin 4) (y : stdSimplex ℝ (Fin 4)) : ℝ :=
  ((y : Fin 4 → ℝ) k - (y : Fin 4 → ℝ) i) / ((y : Fin 4 → ℝ) j + (y : Fin 4 → ℝ) a - 1 / 32)

/-- The five sides are closed. -/
theorem isClosed_plateChain (a i j k : Fin 4) : IsClosed (plateChain a i j k) := by
  have hc : ∀ c, Continuous fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) c := fun c =>
    (continuous_apply c).comp continuous_subtype_val
  have h1 : IsClosed (plateHalf a) := by
    rw [plateHalf_eq_boxBody]
    simp only [boxBody, formBody, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      (continuous_finsetSum _ fun e _ => continuous_const.mul (hc e))
  simp only [plateChain, ofPred_and, ofPred_or, ofPred_mem_eq]
  exact h1.inter ((isClosed_eq (hc i) continuous_const).union <|
    (isClosed_eq (hc j) continuous_const).union <| (isClosed_eq (hc k) continuous_const).union <|
    (isClosed_eq ((hc i).add (hc j)) continuous_const).union
      (isClosed_eq ((hc j).add (hc k)) continuous_const))

variable {a i j k : Fin 4}

/-- The bounds on the five sides. -/
theorem chainRatio_mem_Icc (hia : i ≠ a) (hja : j ≠ a) (hka : k ≠ a) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ plateHalf a) :
    1 / 32 ≤ (y : Fin 4 → ℝ) j + (y : Fin 4 → ℝ) a - 1 / 32 ∧
      chainRatio a i j k y ∈ Icc (-18 : ℝ) 18 := by
  obtain ⟨h1, h2⟩ := mem_crushedCore_iff.1 hy.1
  have hs := add_four_eq_one y hia.symm hja.symm hka.symm hij hik hjk
  have hd : 1 / 32 ≤ (y : Fin 4 → ℝ) j + (y : Fin 4 → ℝ) a - 1 / 32 := by
    linarith [h2 j a hja]
  refine ⟨hd, ?_, ?_⟩
  · rw [chainRatio, le_div_iff₀ (by linarith)]
    linarith [h1 i, h1 k, h2 i a hia, h2 k a hka, hy.2]
  · rw [chainRatio, div_le_iff₀ (by linarith)]
    linarith [h1 i, h1 k, h2 i a hia, h2 k a hka, hy.2]

/-- An affine function that is below a level at zero is below it before it reaches it. -/
private theorem affine_lt {α β c d d' : ℝ} (h0 : α < c) (hd : 0 < d) (h : α + β * d = c)
    (hlt : d < d') : c < α + β * d' := by
  have hβ : 0 < β := by
    by_contra hβ
    nlinarith
  nlinarith

/-- **On the five sides the parameter and the height determine the point.** -/
theorem eq_of_chainRatio_eq (hia : i ≠ a) (hja : j ≠ a) (hka : k ≠ a) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) {y y' : stdSimplex ℝ (Fin 4)} (hy : y ∈ plateChain a i j k)
    (hy' : y' ∈ plateChain a i j k) (ha : (y : Fin 4 → ℝ) a = (y' : Fin 4 → ℝ) a)
    (hf : chainRatio a i j k y = chainRatio a i j k y') : y = y' := by
  set φ := chainRatio a i j k y with hφ
  set s := (y : Fin 4 → ℝ) a with hs
  have hval : ∀ (y : stdSimplex ℝ (Fin 4)), y ∈ plateHalf a → (y : Fin 4 → ℝ) a = s →
      chainRatio a i j k y = φ → ∃ d, 0 < d ∧ (y : Fin 4 → ℝ) j = 1 / 32 - s + d ∧
        (y : Fin 4 → ℝ) i = 31 / 64 + (-(1 + φ) / 2) * d ∧
        (y : Fin 4 → ℝ) k = 31 / 64 + ((φ - 1) / 2) * d := by
    intro y hy hya hyφ
    obtain ⟨hd, -⟩ := chainRatio_mem_Icc hia hja hka hij hjk hik hy
    have htot := add_four_eq_one y hia.symm hja.symm hka.symm hij hik hjk
    rw [chainRatio, div_eq_iff (by linarith)] at hyφ
    rw [← hya]
    refine ⟨(y : Fin 4 → ℝ) j + (y : Fin 4 → ℝ) a - 1 / 32, by linarith, by ring, ?_, ?_⟩
    · linear_combination (1 / 2) * htot - (1 / 2) * hyφ
    · linear_combination (1 / 2) * htot + (1 / 2) * hyφ
  have hle : ∀ {y : stdSimplex ℝ (Fin 4)}, y ∈ plateHalf a →
      (y : Fin 4 → ℝ) i + (y : Fin 4 → ℝ) j ≤ 15 / 16 ∧
        (y : Fin 4 → ℝ) j + (y : Fin 4 → ℝ) k ≤ 15 / 16 := fun {y} hy => by
    obtain ⟨-, h2⟩ := mem_crushedCore_iff.1 hy.1
    have htot := add_four_eq_one y hia.symm hja.symm hka.symm hij hik hjk
    constructor <;> linarith [h2 k a hka, h2 i a hia]
  obtain ⟨d, hd, hj, hi, hk⟩ := hval y hy.1 rfl rfl
  obtain ⟨d', hd', hj', hi', hk'⟩ := hval y' hy'.1 ha.symm hf.symm
  have hs0 : 0 ≤ s := y.2.1 a
  have hs1 : s ≤ 1 / 64 := hy.1.2
  have hnot : ∀ {y y' : stdSimplex ℝ (Fin 4)} {d d' : ℝ}, y ∈ plateChain a i j k →
      y' ∈ plateHalf a → 0 < d → (y : Fin 4 → ℝ) j = 1 / 32 - s + d →
      (y : Fin 4 → ℝ) i = 31 / 64 + (-(1 + φ) / 2) * d →
      (y : Fin 4 → ℝ) k = 31 / 64 + ((φ - 1) / 2) * d →
      (y' : Fin 4 → ℝ) j = 1 / 32 - s + d' →
      (y' : Fin 4 → ℝ) i = 31 / 64 + (-(1 + φ) / 2) * d' →
      (y' : Fin 4 → ℝ) k = 31 / 64 + ((φ - 1) / 2) * d' → ¬d < d' := by
    intro y y' d d' hy hy' hd hj hi hk hj' hi' hk' hlt
    obtain ⟨h1, -⟩ := mem_crushedCore_iff.1 hy'.1
    obtain ⟨h4, h5⟩ := hle hy'
    rcases hy.2 with h | h | h | h | h
    · linarith [h1 i, affine_lt (α := 31 / 64) (c := 3 / 4) (by norm_num) hd (hi ▸ h) hlt]
    · linarith [h1 j]
    · linarith [h1 k, affine_lt (α := 31 / 64) (c := 3 / 4) (by norm_num) hd (hk ▸ h) hlt]
    · have := affine_lt (α := 31 / 64 + 1 / 32 - s) (β := (1 - φ) / 2) (c := 15 / 16) (d' := d')
        (by linarith) hd (by linear_combination h - hi - hj) hlt
      linarith
    · have := affine_lt (α := 31 / 64 + 1 / 32 - s) (β := (1 + φ) / 2) (c := 15 / 16) (d' := d')
        (by linarith) hd (by linear_combination h - hj - hk) hlt
      linarith
  obtain rfl : d = d' := le_antisymm (not_lt.1 (hnot hy' hy.1 hd' hj' hi' hk' hj hi hk))
    (not_lt.1 (hnot hy hy'.1 hd hj hi hk hj' hi' hk'))
  ext c
  have hcases : ∀ a i j k c : Fin 4, i ≠ a → j ≠ a → k ≠ a → i ≠ j → j ≠ k → i ≠ k →
      c = a ∨ c = i ∨ c = j ∨ c = k := by decide
  rcases hcases a i j k c hia hja hka hij hjk hik with rfl | rfl | rfl | rfl <;> linarith

/-- **Every parameter occurs at every height.** -/
theorem exists_chainRatio_eq (hia : i ≠ a) (hja : j ≠ a) (hka : k ≠ a) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) {φ s : ℝ} (hφ : φ ∈ Icc (-18 : ℝ) 18) (hs : s ∈ Icc (0 : ℝ) (1 / 64)) :
    ∃ y ∈ plateChain a i j k, (y : Fin 4 → ℝ) a = s ∧ chainRatio a i j k y = φ := by
  let gi : ℝ → ℝ := fun d => 31 / 64 + (-(1 + φ) / 2) * d
  let gk : ℝ → ℝ := fun d => 31 / 64 + ((φ - 1) / 2) * d
  let gj : ℝ → ℝ := fun d => 1 / 32 - s + d
  let h : ℝ → ℝ := fun d => max (max (gi d - 3 / 4) (gj d - 3 / 4))
    (max (gk d - 3 / 4) (max (gi d + gj d - 15 / 16) (gj d + gk d - 15 / 16)))
  obtain ⟨hφ0, hφ1⟩ := hφ
  obtain ⟨hs0, hs1⟩ := hs
  have hsmall : ∀ d, 0 ≤ d → d < 1 / 32 → h d < 0 := fun d hd hd' => by
    have h1 : φ * d ≤ 18 * d := mul_le_mul_of_nonneg_right hφ1 hd
    have h2 : -18 * d ≤ φ * d := mul_le_mul_of_nonneg_right hφ0 hd
    simp only [h, gi, gj, gk, max_lt_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
  have h1 : 0 ≤ h 1 := le_trans (by simp only [gj]; linarith)
    (le_max_of_le_left (le_max_right _ _))
  have hc : ContinuousOn h (Icc 0 1) := by
    simp only [h, gi, gj, gk]
    fun_prop
  obtain ⟨d, ⟨hd0, -⟩, hd⟩ := intermediate_value_Icc zero_le_one hc
    ⟨(hsmall 0 le_rfl (by norm_num)).le, h1⟩
  have hd32 : 1 / 32 ≤ d := not_lt.1 fun hlt => (hsmall d hd0 hlt).ne hd
  have hall : (gi d - 3 / 4 ≤ 0 ∧ gj d - 3 / 4 ≤ 0) ∧ gk d - 3 / 4 ≤ 0 ∧
      gi d + gj d - 15 / 16 ≤ 0 ∧ gj d + gk d - 15 / 16 ≤ 0 := by
    simpa only [h, max_le_iff] using hd.le
  obtain ⟨⟨hi, hj⟩, hk, hij', hjk'⟩ := hall
  let w : Fin 4 → ℝ := fun c => if c = a then s else if c = i then gi d else if c = j then gj d
    else gk d
  have hwa : w a = s := if_pos rfl
  have hwi : w i = gi d := by simp [w, hia]
  have hwj : w j = gj d := by simp [w, hja, hij.symm]
  have hwk : w k = gk d := by simp [w, hka, hik.symm, hjk.symm]
  have hcases : ∀ a i j k c : Fin 4, i ≠ a → j ≠ a → k ≠ a → i ≠ j → j ≠ k → i ≠ k →
      c = a ∨ c = i ∨ c = j ∨ c = k := by decide
  have hgj : gj d = 1 / 32 - s + d := rfl
  have hsum : gi d + gj d + gk d + s = 1 := by simp only [gi, gj, gk]; ring
  have huniv : (Finset.univ : Finset (Fin 4)) = {a, i, j, k} :=
    (Finset.eq_univ_of_forall fun c => by
      simpa using hcases a i j k c hia hja hka hij hjk hik).symm
  let y : stdSimplex ℝ (Fin 4) := ⟨w, fun c => by
    rcases hcases a i j k c hia hja hka hij hjk hik with rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
    · linarith, by
    rw [huniv, Finset.sum_insert (by simp [hia.symm, hja.symm, hka.symm]),
      Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
    linarith⟩
  have hcore : y ∈ plateHalf a := by
    refine ⟨mem_crushedCore_iff.2 ⟨fun c => ?_, fun c e hce => ?_⟩, show w a ≤ _ by linarith⟩
    · show w c ≤ _
      rcases hcases a i j k c hia hja hka hij hjk hik with rfl | rfl | rfl | rfl <;> linarith
    · show _ ≤ w c + w e
      rcases hcases a i j k c hia hja hka hij hjk hik with rfl | rfl | rfl | rfl <;>
        rcases hcases _ _ _ _ e hia hja hka hij hjk hik with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hce | linarith
  refine ⟨y, ⟨hcore, ?_⟩, hwa, ?_⟩
  · show w i = _ ∨ w j = _ ∨ w k = _ ∨ w i + w j = _ ∨ w j + w k = _
    rw [hwi, hwj, hwk]
    simp only [h] at hd
    rcases max_choice (max (gi d - 3 / 4) (gj d - 3 / 4))
      (max (gk d - 3 / 4) (max (gi d + gj d - 15 / 16) (gj d + gk d - 15 / 16))) with e | e <;>
      rw [e] at hd
    · rcases max_choice (gi d - 3 / 4) (gj d - 3 / 4) with e | e <;> rw [e] at hd
      · left; linarith
      · right; left; linarith
    · rcases max_choice (gk d - 3 / 4) (max (gi d + gj d - 15 / 16) (gj d + gk d - 15 / 16))
        with e | e <;> rw [e] at hd
      · right; right; left; linarith
      · rcases max_choice (gi d + gj d - 15 / 16) (gj d + gk d - 15 / 16) with e | e <;>
          rw [e] at hd
        · right; right; right; left; linarith
        · right; right; right; right; linarith
  · show (w k - w i) / (w j + w a - 1 / 32) = φ
    rw [hwi, hwj, hwk, hwa, div_eq_iff (by simp only [gj]; linarith)]
    simp only [gi, gj, gk]
    ring

end NormalSurfaces
