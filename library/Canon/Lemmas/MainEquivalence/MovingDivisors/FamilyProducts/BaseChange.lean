import Canon.Lemmas.MainEquivalence.MovingDivisors.ForgottenRoots

/-!
# Products of families after a base change

Let `c` be the product of a family `g` with a family `z` over an affine scheme.  After a base change
of `g` there is a product with `z`, too: it is the base change of `c`.

## Main result

* `SatakeTheory.MainEquivalence.FamilyProduct.exists_baseChange`
-/

universe u

open CategoryTheory Limits
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {S : CommAlgCat.{u} k} {T₁ T₂ B : ClassicalPrestack k}
  {τ₁ : T₁.toBasedCategory ⥤ᵇ B.toBasedCategory} {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {b : (affineBase S).toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- **Products of families after a base change** of the first one. -/
theorem FamilyProduct.exists_baseChange {g g' : (fiberProduct τ₁ b).obj}
    {z : (fiberProduct τ₂ b).obj} (c : FamilyProduct g z) (n : g ⟶ g') :
    ∃ (c' : FamilyProduct g' z) (m : c.point ⟶ c'.point), c.left ≫ m.fst = n ≫ c'.left ∧
      c.right ≫ m.snd = c'.right ∧ IsPushout ((fiberProduct τ₁ b).p.map n)
        ((fiberProduct τ₁ b).p.map c.left) ((fiberProduct τ₁ b).p.map c'.left)
          ((fiberProduct τ₁ b).p.map m.fst) := by
  obtain ⟨D, i, j, h⟩ : ∃ (D : CommAlgCat.{u} k) (i : (fiberProduct τ₁ b).p.obj g' ⟶ D)
      (j : (fiberProduct τ₁ b).p.obj c.point.fst ⟶ D),
        IsPushout ((fiberProduct τ₁ b).p.map n) ((fiberProduct τ₁ b).p.map c.left) i j :=
    ⟨_, _, _, IsPushout.of_hasPushout _ _⟩
  let W := fiberProduct (fiberProductSnd τ₁ b) (fiberProductSnd τ₂ b)
  obtain ⟨d, m, hm⟩ := W.exists_lift c.point j
  obtain rfl : (fiberProduct τ₁ b).p.obj d.fst = D :=
    @IsHomLift.codomain_eq _ _ _ _ W.p _ _ _ _ j m hm
  obtain rfl : j = (fiberProduct τ₁ b).p.map m.fst :=
    @IsHomLift.eq_of_isHomLift _ _ _ _ W.p _ _ j m hm
  have : (fiberProduct τ₁ b).p.IsHomLift ((fiberProduct τ₁ b).p.map n ≫ i) (c.left ≫ m.fst) := by
    rw [h.w, ← Functor.map_comp]
    infer_instance
  obtain ⟨l, ⟨_, hl⟩, -⟩ := ((fiberProduct τ₁ b).isStronglyCocartesian n).universal_property' i
    (c.left ≫ m.fst)
  obtain rfl : i = (fiberProduct τ₁ b).p.map l := IsHomLift.eq_of_isHomLift _ i l
  refine ⟨⟨d, l, c.right ≫ m.snd, ?_⟩, m, hl.symm, rfl, h⟩
  have h' := c.isPushout.paste_horiz h
  rw [fromBase_comp_map] at h'
  convert h' using 1
  rw [Functor.map_comp, @IsHomLift.fac' _ _ _ _ (fiberProduct τ₂ b).p _ _ _ _ _ _
    (FiberProductPoint.isHomLift_snd m)]
  simp

end SatakeTheory.MainEquivalence
