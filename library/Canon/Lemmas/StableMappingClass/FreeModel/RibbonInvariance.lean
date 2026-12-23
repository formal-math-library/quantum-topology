/-
Automorphisms that fix the surface relator preserve the ribbon cyclic order.
-/
import Canon.Lemmas.StableMappingClass.FreeModel.RibbonEdges
import Canon.Lemmas.StableMappingClass.FreeModel.BoundaryDerivation

/-!
# Invariance of the ribbon order

The linking number of two chords, with the ends of the second moved slightly forward, is additive
in the first chord, invariant under translations and almost always zero for a fixed pair of chords.
Such a pairing is determined by its values on the boundary chord from `1` to the relator, so an
automorphism that fixes the relator preserves it, hence also the cyclic order.

## Main definitions

* `linking`: the linking number.

## Main results

* `eq_zero_of_surfaceRelator`: the uniqueness.
* `ribbonBtw_map`: invariance of the cyclic order.
-/

namespace StableMappingClass.FreeModel

open Surface MonoidAlgebra

noncomputable section

variable {g : ℕ}

/-- The indicator of `p` coming no later than `q` in the order of the keys. -/
def keyLe (p q : FreeGroup (Fin g ⊕ Fin g)) : ℤ :=
  if ribbonKey p ≤ ribbonKey q then 1 else 0

/-- The linking number of the chord from `p` to `q` with the chord from `r` to `s` moved slightly
forward. -/
def linking (p q r s : FreeGroup (Fin g ⊕ Fin g)) : ℤ :=
  keyLe p r - keyLe q r - keyLe p s + keyLe q s

open scoped Classical in
/-- The indicator of a point just after `r` lying on the arc from `p` to `q`. -/
def arcIndicator (p q r : FreeGroup (Fin g ⊕ Fin g)) : ℤ :=
  if p ≠ q ∧ (r = p ∨ RibbonBtw p r q) then 1 else 0

/-- The indicator of an arc in terms of the keys. -/
theorem arcIndicator_eq (p q r : FreeGroup (Fin g ⊕ Fin g)) :
    arcIndicator p q r = keyLe p r - keyLe q r + (1 - keyLe p q) := by
  have e₁ : p = q ↔ ribbonKey p = ribbonKey q := ribbonKey_injective.eq_iff.symm
  have e₂ : r = p ↔ ribbonKey r = ribbonKey p := ribbonKey_injective.eq_iff.symm
  simp only [arcIndicator, keyLe, RibbonBtw, ne_eq, e₁, e₂]
  generalize ribbonKey p = a, ribbonKey q = b, ribbonKey r = c
  grind

/-- The linking number through the cyclic order alone. -/
theorem linking_eq_arcIndicator (p q r s : FreeGroup (Fin g ⊕ Fin g)) :
    linking p q r s = arcIndicator p q r - arcIndicator p q s := by
  rw [arcIndicator_eq, arcIndicator_eq, linking]
  ring

/-- Additivity in the first chord. -/
theorem linking_add_left (p q t r s : FreeGroup (Fin g ⊕ Fin g)) :
    linking p q r s + linking q t r s = linking p t r s := by
  unfold linking; ring

/-- Additivity in the second chord. -/
theorem linking_add_right (p q r s t : FreeGroup (Fin g ⊕ Fin g)) :
    linking p q r s + linking p q s t = linking p q r t := by
  unfold linking; ring

/-- Translation invariance of the indicator. -/
theorem arcIndicator_mul_left (u p q r : FreeGroup (Fin g ⊕ Fin g)) :
    arcIndicator (u * p) (u * q) (u * r) = arcIndicator p q r := by
  unfold arcIndicator
  congr 1
  rw [ribbonBtw_mul_left]
  simp

/-- Translation invariance of the linking number. -/
theorem linking_mul_left (u p q r s : FreeGroup (Fin g ⊕ Fin g)) :
    linking (u * p) (u * q) (u * r) (u * s) = linking p q r s := by
  simp only [linking_eq_arcIndicator, arcIndicator_mul_left]

/-- The cyclic order in terms of the linking number. -/
theorem ribbonBtw_iff_linking (p r q : FreeGroup (Fin g ⊕ Fin g)) :
    RibbonBtw p r q ↔ p ≠ q ∧ r ≠ p ∧ linking p q r q = 1 := by
  have e₁ : p = q ↔ ribbonKey p = ribbonKey q := ribbonKey_injective.eq_iff.symm
  have e₂ : r = p ↔ ribbonKey r = ribbonKey p := ribbonKey_injective.eq_iff.symm
  simp only [linking, keyLe, RibbonBtw, ne_eq, e₁, e₂]
  generalize ribbonKey p = a, ribbonKey q = b, ribbonKey r = c
  grind

/-- The boundary chord from `1` to the relator meets another chord only at `1`. -/
theorem linking_one_surfaceRelator (r s : FreeGroup (Fin g ⊕ Fin g)) :
    linking 1 (surfaceRelator g) r s =
      (if r = 1 then 1 else 0) - (if s = 1 then 1 else 0) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [linking, Subsingleton.elim r 1, Subsingleton.elim s 1]
  have h : ∀ r, arcIndicator 1 (surfaceRelator g) r = if r = 1 then 1 else 0 := fun r => by
    have := not_ribbonBtw_mul_surfaceRelator 1 r
    rw [one_mul] at this
    simp [arcIndicator, (surfaceRelator_ne_one hg).symm, this]
  rw [linking_eq_arcIndicator, h, h]

/-- Two edges of the tree are linked only if they meet. -/
theorem finite_linking_letter (t x : (Fin g ⊕ Fin g) × Bool) :
    {h | linking 1 (FreeGroup.mk [t]) h (h * FreeGroup.mk [x]) ≠ 0}.Finite := by
  refine Set.Finite.subset (Set.toFinite {1, FreeGroup.mk [t], (FreeGroup.mk [x])⁻¹,
    FreeGroup.mk [t] * (FreeGroup.mk [x])⁻¹}) fun h hh => ?_
  contrapose! hh
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hh
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hh
  have h₃' : h * FreeGroup.mk [x] ≠ 1 := fun e => h₃ (eq_inv_of_mul_eq_one_left e)
  have h₄' : h * FreeGroup.mk [x] ≠ FreeGroup.mk [t] := fun e =>
    h₄ (by rw [← e, mul_inv_cancel_right])
  have := ribbonBtw_edge_iff 1 t x (r := h) h₁ (by rwa [one_mul]) h₃' (by rwa [one_mul])
  rw [one_mul] at this
  simp only [Set.mem_ofPred_eq, not_not, linking_eq_arcIndicator, arcIndicator, sub_eq_zero]
  congr 1
  simp [h₁, h₃', this]

/-- For two fixed chords only finitely many translates are linked. -/
theorem finite_linking (a b : FreeGroup (Fin g ⊕ Fin g)) :
    {h | linking 1 a h (h * b) ≠ 0}.Finite := by
  have hb : ∀ t, {h | linking 1 (FreeGroup.mk [t]) h (h * b) ≠ 0}.Finite := by
    intro t
    rw [← FreeGroup.mk_toWord (x := b)]
    generalize b.toWord = L
    induction L with
    | nil => simp [← FreeGroup.one_eq_mk, linking]
    | cons x L ih =>
      refine ((finite_linking_letter t x).union
        (ih.preimage (f := (· * FreeGroup.mk [x])) (mul_left_injective _).injOn)).subset
        fun h hh => ?_
      rw [Set.mem_ofPred_eq, show FreeGroup.mk (x :: L) = FreeGroup.mk [x] * FreeGroup.mk L by
        simp [FreeGroup.mul_mk],
        ← linking_add_right 1 (FreeGroup.mk [t]) h (h * FreeGroup.mk [x]), ← mul_assoc] at hh
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_not] at hc
      exact hh (by rw [hc.1, hc.2, add_zero])
  rw [← FreeGroup.mk_toWord (x := a)]
  generalize a.toWord = L
  induction L with
  | nil => simp [← FreeGroup.one_eq_mk, linking]
  | cons t L ih =>
    refine ((hb t).union
      (ih.preimage (f := ((FreeGroup.mk [t])⁻¹ * ·)) (mul_right_injective _).injOn)).subset
      fun h hh => ?_
    rw [Set.mem_ofPred_eq, show FreeGroup.mk (t :: L) = FreeGroup.mk [t] * FreeGroup.mk L by
      simp [FreeGroup.mul_mk], ← linking_add_left 1 (FreeGroup.mk [t])] at hh
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_not] at hc
    have := linking_mul_left (FreeGroup.mk [t]) 1 (FreeGroup.mk L)
      ((FreeGroup.mk [t])⁻¹ * h) ((FreeGroup.mk [t])⁻¹ * h * b)
    rw [mul_one, mul_inv_cancel_left, ← mul_assoc, mul_inv_cancel_left] at this
    exact hh (by rw [hc.1, this, hc.2, add_zero])

/-- A pairing of chords that is additive in the first chord, invariant, almost always zero and
zero on the boundary chord is zero. -/
theorem eq_zero_of_surfaceRelator
    (D : FreeGroup (Fin g ⊕ Fin g) → FreeGroup (Fin g ⊕ Fin g) → FreeGroup (Fin g ⊕ Fin g) →
      FreeGroup (Fin g ⊕ Fin g) → ℤ)
    (hl : ∀ p q t r s, D p q r s + D q t r s = D p t r s)
    (hinv : ∀ u p q r s, D (u * p) (u * q) (u * r) (u * s) = D p q r s)
    (hfin : ∀ a b, {h | D 1 a h (h * b) ≠ 0}.Finite)
    (hζ : ∀ r s, D 1 (surfaceRelator g) r s = 0) (p q r s : FreeGroup (Fin g ⊕ Fin g)) :
    D p q r s = 0 := by
  let d : FreeGroup (Fin g ⊕ Fin g) → FreeGroup (Fin g ⊕ Fin g) →
      MonoidAlgebra ℤ (FreeGroup (Fin g ⊕ Fin g)) := fun b w =>
    MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (fun h => D 1 w h (h * b)) (hfin w b))
  have hdc : ∀ b w h, (d b w).coeff h = D 1 w h (h * b) := fun _ _ _ => rfl
  have hd : ∀ b u v, d b (u * v) = d b u + single u 1 * d b v := fun b u v => by
    ext h
    have := hinv u 1 v (u⁻¹ * h) (u⁻¹ * h * b)
    rw [mul_one, mul_inv_cancel_left, ← mul_assoc, mul_inv_cancel_left] at this
    simp [hdc, ← hl 1 u (u * v), this]
  have key : ∀ a b h, D 1 a h (h * b) = 0 := fun a b h => by
    have := eq_zero_of_map_surfaceRelator (d b) (hd b)
      (by ext h; simp [hdc, hζ]) a
    simpa [hdc] using congrArg (fun x => x.coeff h) this
  rw [← hinv p⁻¹, inv_mul_cancel, show p⁻¹ * s = p⁻¹ * r * (r⁻¹ * s) by group, key]

/-- An automorphism that fixes the relator preserves linking numbers. -/
theorem linking_map {α : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (hα : α ∈ MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g))
    (p q r s : FreeGroup (Fin g ⊕ Fin g)) :
    linking (α p) (α q) (α r) (α s) = linking p q r s := by
  have hζ : α (surfaceRelator g) = surfaceRelator g := by
    simpa using MulAction.mem_stabilizer_iff.1 hα
  refine sub_eq_zero.1 (eq_zero_of_surfaceRelator
    (fun p q r s => linking (α p) (α q) (α r) (α s) - linking p q r s) ?_ ?_ ?_ ?_ p q r s)
  · intro p q t r s
    simp only [linking]; ring
  · intro u p q r s
    simp only [map_mul, linking_mul_left]
  · intro a b
    refine (((finite_linking (α a) (α b)).preimage α.injective.injOn).union
      (finite_linking a b)).subset fun h hh => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, map_one, map_mul] at hh ⊢
    omega
  · intro r s
    simp only [map_one, hζ, linking_one_surfaceRelator]
    simp [EmbeddingLike.map_eq_one_iff]

/-- An automorphism that fixes the relator preserves the cyclic order. -/
theorem ribbonBtw_map {α : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (hα : α ∈ MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g))
    (p q r : FreeGroup (Fin g ⊕ Fin g)) :
    RibbonBtw (α p) (α q) (α r) ↔ RibbonBtw p q r := by
  simp [ribbonBtw_iff_linking, linking_map hα]

end

end StableMappingClass.FreeModel
