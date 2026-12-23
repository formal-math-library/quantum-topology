/-
Maps between polytopes with the same incidences, and their agreement on hexagons.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.CornerShapes
import Canon.Lemmas.NormalSurfaces.Crushing.FlagMap
import Mathlib.Data.Set.Function

/-!
# Cell maps

Two polytopes with the same incidences are homeomorphic by their flags, forms going to forms.  A
hexagon of a cell is read by a frame, a renaming of the sides of a prism at one of its faces.  If
linear maps carry the corners of two hexagons in the cells, and of those in their images, to each
other, then they commute with the cell maps on the hexagons.

## Main definitions and results

* `NormalSurfaces.cellMap`, `NormalSurfaces.cellMap_form_eq_zero_iff`.
* `NormalSurfaces.HexFrame` and the frames `coreFrame`, `entryFrame`, `exitFrame`.
* `NormalSurfaces.cellMap_agree`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Equiv

namespace NormalSurfaces

/-- The sides of a hexagon at the face `a`. -/
def hexSides (a : Fin 4) : Set PrismSide := {i | IsPrismSide a i ∧ i ≠ .inl true}

/-- A hexagon of a cell: its sides named as those of a prism at its face `a`, and its corners by
the labels with `e 0 = a`. -/
structure HexFrame {I J : Type*} [DecidableEq I] (T : J → Finset I) (i₀ : I) (a : Fin 4) where
  /-- The names of the sides. -/
  side : PrismSide → I
  /-- The corners. -/
  corner : {e : Perm (Fin 4) // e 0 = a} ≃ {j : J // i₀ ∈ T j}
  side_zero : side (.inl false) = i₀
  injOn_side : InjOn side (hexSides a)
  image_corner : ∀ e, (prismCorner a (false, e)).image side = T (corner e)

/-- The labels carried by a renaming of the corners. -/
def mapLabel (π : Perm (Fin 4)) {a a₂ : Fin 4} (h : π a = a₂) :
    {e : Perm (Fin 4) // e 0 = a} ≃ {e : Perm (Fin 4) // e 0 = a₂} where
  toFun e := ⟨π * e.1, by simp [e.2, h]⟩
  invFun e := ⟨π⁻¹ * e.1, by simp [e.2, ← h]⟩
  left_inv e := Subtype.ext (by simp)
  right_inv e := Subtype.ext (by simp)

/-- A side of a prism through a corner of its entry face is a side of that hexagon. -/
theorem hexSides_of_mem {a : Fin 4} {e : {e : Perm (Fin 4) // e 0 = a}} {i : PrismSide}
    (h : i ∈ prismCorner a (false, e)) : i ∈ hexSides a := by
  obtain ⟨e, rfl⟩ := e
  simp only [prismCorner, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> simp [hexSides, IsPrismSide, e.injective.eq_iff]

/-- The strip of a core along the edge opposite to that of two coordinates; a fixed one if they
are equal. -/
def edgeSide (a b : Fin 4) : {P : Finset (Fin 4) // P.card = 2} :=
  if h : a = b then ⟨{0, 1}, by decide⟩ else ⟨{a, b}, Finset.card_pair h⟩

/-- The names of the sides of a core at its face `a`. -/
def coreSideAt (a : Fin 4) : PrismSide → CoreSide
  | .inl _ => .inl a
  | .inr (.inl b) => .inr (.inl b)
  | .inr (.inr b) => .inr (.inr (edgeSide a b))

/-- The hexagon in the face `a` of a core. -/
def coreFrame (a : Fin 4) : HexFrame coreCorner (.inl a) a where
  side := coreSideAt a
  corner := Equiv.subtypeEquivRight fun e => by simp [coreCorner, eq_comm]
  side_zero := rfl
  injOn_side := by
    rintro (i | i | i) ⟨hi, hi'⟩ (j | j | j) ⟨hj, hj'⟩ h
    all_goals simp only [coreSideAt, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢
    · cases i <;> cases j <;> first | rfl | exact absurd rfl hi' | exact absurd rfl hj'
    · exact h
    · simp only [IsPrismSide] at hi hj
      simp only [edgeSide, dif_neg (Ne.symm hi), dif_neg (Ne.symm hj), Subtype.mk.injEq] at h
      exact (by decide : ∀ a i j : Fin 4, i ≠ a → j ≠ a →
        ({a, i} : Finset (Fin 4)) = {a, j} → i = j) a i j hi hj h
  image_corner e := by
    obtain ⟨e, rfl⟩ := e
    simp [prismCorner, coreCorner, coreSideAt, edgeSide, stripPair, e.injective.eq_iff]
    rfl

/-- The hexagon in the entry face of a prism. -/
def entryFrame (c : Fin 4) : HexFrame (prismCorner c) (.inl false) c where
  side := id
  corner :=
    { toFun e := ⟨(false, e), by simp [prismCorner]⟩
      invFun j := j.1.2
      left_inv _ := rfl
      right_inv := fun ⟨⟨b, e⟩, h⟩ => by
        simp only [prismCorner, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
          reduceCtorEq, or_false] at h
        subst h; rfl }
  side_zero := rfl
  injOn_side := injOn_id _
  image_corner _ := Finset.image_id

/-- The hexagon in the exit face `m` of a prism. -/
def exitFrame (c m : Fin 4) : HexFrame (prismCorner c) (.inl true) m where
  side := swapSide c m
  corner :=
    { toFun e := ⟨(true, mapLabel (swap c m) (swap_apply_right c m) e), by simp [prismCorner]⟩
      invFun j := mapLabel (swap c m) (swap_apply_left c m) j.1.2
      left_inv e := Subtype.ext (by simp [mapLabel])
      right_inv := fun ⟨⟨b, e⟩, h⟩ => by
        simp only [prismCorner, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
          reduceCtorEq, or_false] at h
        subst h; simp [mapLabel] }
  side_zero := rfl
  injOn_side := (Bool.involutive_not.injective.sumMap
    ((swap c m).injective.sumMap (swap c m).injective)).injOn
  image_corner e := by
    simp [prismCorner, swapSide, mapLabel]
    rfl

variable {I J I₂ J₂ V V' : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype I₂]
  [DecidableEq I₂] [Fintype J₂] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [AddCommGroup V'] [Module ℝ V']
  [TopologicalSpace V'] [IsTopologicalAddGroup V'] [ContinuousSMul ℝ V'] [T2Space V']
  {T : J → Finset I} {H : I → V → ℝ} {H' : I → V' → ℝ} {W : Set V} {W' : Set V'} {v : J → V}
  {v' : J → V'}

/-- The map of a polytope to one with the same incidences. -/
noncomputable def cellMap (h : IsCornerModel T H W v) (h' : IsCornerModel T H' W' v') :
    {y | y ∈ W ∧ ∀ i, 0 ≤ H i y} ≃ₜ {y | y ∈ W' ∧ ∀ i, 0 ≤ H' i y} :=
  h.flagHomeomorph.symm.trans h'.flagHomeomorph

/-- The point of a flag and that of the same flag in the second polytope. -/
theorem cellMap_flagPoint (h : IsCornerModel T H W v) (h' : IsCornerModel T H' W' v')
    (l : flags T) : cellMap h h' (h.flagHomeomorph l) = h'.flagHomeomorph l := by simp [cellMap]

/-- Forms vanish on corresponding points alike. -/
theorem cellMap_form_eq_zero_iff (h : IsCornerModel T H W v) (h' : IsCornerModel T H' W' v')
    (y : {y | y ∈ W ∧ ∀ i, 0 ≤ H i y}) (i : I) :
    H' i (cellMap h h' y) = 0 ↔ H i y = 0 := by
  obtain ⟨l, rfl⟩ := h.flagHomeomorph.surjective y
  rw [cellMap_flagPoint, h'.coe_flagHomeomorph, h.coe_flagHomeomorph,
    h'.form_flagPoint_eq_zero l.2, h.form_flagPoint_eq_zero l.2]

variable {T₂ : J₂ → Finset I₂} {H₂ : I₂ → V → ℝ} {H₂' : I₂ → V' → ℝ} {W₂ : Set V} {W₂' : Set V'}
  {v₂ : J₂ → V} {v₂' : J₂ → V'}

/-- **Cell maps agree on hexagons.**  If `φ` and `φ'` carry the corners of one hexagon to those
of another, before and after, they commute with the cell maps there. -/
theorem cellMap_agree {h : IsCornerModel T H W v} {h' : IsCornerModel T H' W' v'}
    {h₂ : IsCornerModel T₂ H₂ W₂ v₂} {h₂' : IsCornerModel T₂ H₂' W₂' v₂'} {i₀ : I} {i₂ : I₂}
    {a a₂ : Fin 4} (F : HexFrame T i₀ a) (F₂ : HexFrame T₂ i₂ a₂) (π : Perm (Fin 4))
    (hπ : π a = a₂) (φ : V →ₗ[ℝ] V) (φ' : V' →ₗ[ℝ] V')
    (hv : ∀ e, φ (v (F.corner e)) = v₂ (F₂.corner (mapLabel π hπ e)))
    (hv' : ∀ e, φ' (v' (F.corner e)) = v₂' (F₂.corner (mapLabel π hπ e)))
    (y : {y | y ∈ W ∧ ∀ i, 0 ≤ H i y}) (hy : H i₀ y = 0) :
    ∃ z : {y | y ∈ W₂ ∧ ∀ i, 0 ≤ H₂ i y},
      (z : V) = φ y ∧ (cellMap h₂ h₂' z : V') = φ' (cellMap h h' y) := by
  classical
  subst hπ
  obtain ⟨l, rfl⟩ := h.flagHomeomorph.surjective y
  rw [h.coe_flagHomeomorph, h.form_flagPoint_eq_zero l.2] at hy
  let ren : PrismSide → PrismSide := Sum.map id (Sum.map π π)
  let σ : I → I₂ := fun i => F₂.side (ren (Function.invFunOn F.side (hexSides a) i))
  have hren : ∀ s ∈ hexSides a, σ (F.side s) = F₂.side (ren s) := fun s hs =>
    congrArg (fun s => F₂.side (ren s)) (F.injOn_side.leftInvOn_invFunOn hs)
  have hzero : σ i₀ = i₂ := by
    rw [← F.side_zero, hren _ (by simp [hexSides, IsPrismSide]), show ren (.inl false) = .inl false
      from rfl, F₂.side_zero]
  let e : {j // i₀ ∈ T j} ≃ {j // σ i₀ ∈ T₂ j} :=
    F.corner.symm.trans ((mapLabel π rfl).trans (F₂.corner.trans
      (Equiv.subtypeEquivRight fun _ => by rw [hzero])))
  have he : ∀ j, T₂ (e j) = (T j.1).image σ := fun j => by
    obtain ⟨l₀, rfl⟩ := F.corner.surjective j
    show T₂ (F₂.corner (mapLabel π rfl (F.corner.symm (F.corner l₀)))) = _
    rw [symm_apply_apply, ← F₂.image_corner, ← F.image_corner, Finset.image_image,
      Finset.image_congr (f := σ ∘ F.side) (g := F₂.side ∘ ren)
        fun s hs => hren s (hexSides_of_mem hs), ← Finset.image_image]
    congr 1
  have hσ : ∀ j j' : {j // i₀ ∈ T j}, ∀ i ∈ T j.1, ∀ i' ∈ T j'.1, σ i = σ i' → i = i' := by
    intro j j' i hi i' hi' heq
    obtain ⟨l₁, rfl⟩ := F.corner.surjective j
    obtain ⟨l₂, rfl⟩ := F.corner.surjective j'
    rw [← F.image_corner] at hi hi'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hi'
    have hs₁ := hexSides_of_mem hs
    have hs₂ := hexSides_of_mem hs'
    rw [hren _ hs₁, hren _ hs₂] at heq
    have hmem : ∀ {s}, s ∈ hexSides a → ren s ∈ hexSides (π a) := fun {s} hs => by
      rcases s with b | b | b <;>
        simpa [hexSides, IsPrismSide, ren, π.injective.eq_iff] using hs
    refine congrArg _ ?_
    have hinj : Function.Injective ren :=
      Function.injective_id.sumMap (π.injective.sumMap π.injective)
    exact hinj (F₂.injOn_side (hmem hs₁) (hmem hs₂) heq)
  have hmem : mapFlag σ l.1 ∈ flags T₂ :=
    mapFlag_mem_flags l.2 hy (fun j => (e j).1) fun j => (he j).ge
  refine ⟨h₂.flagHomeomorph ⟨_, hmem⟩, ?_, ?_⟩
  · rw [h₂.coe_flagHomeomorph, h.coe_flagHomeomorph]
    refine flagPoint_map φ σ e he (fun j => ?_) hσ l.2 hy
    obtain ⟨l₀, rfl⟩ := F.corner.surjective j
    rw [hv]
    show v₂ (F₂.corner (mapLabel π rfl (F.corner.symm (F.corner l₀)))) = _
    rw [symm_apply_apply]
  · rw [cellMap_flagPoint, cellMap_flagPoint, h₂'.coe_flagHomeomorph, h'.coe_flagHomeomorph]
    refine flagPoint_map φ' σ e he (fun j => ?_) hσ l.2 hy
    obtain ⟨l₀, rfl⟩ := F.corner.surjective j
    rw [hv']
    show v₂' (F₂.corner (mapLabel π rfl (F.corner.symm (F.corner l₀)))) = _
    rw [symm_apply_apply]

end NormalSurfaces
