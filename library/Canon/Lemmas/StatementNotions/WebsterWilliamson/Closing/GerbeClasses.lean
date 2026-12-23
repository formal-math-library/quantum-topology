import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ChernProducts

/-!
# The classes on a trivial gerbe

The classes on the product of a quotient stack with the classifying stack of the multiplicative
group are polynomials in the Chern class of the new character, with classes on the quotient stack as
coefficients.

## Main results

* `WebsterWilliamson.QuotientStack.gerbe.existsUnique_add_comp`: every class is uniquely the sum of
  an inverse image and of a multiple of the Chern class.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack.gerbe

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S : QuotientStack k}
  {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  {P : Sheaf (etaleTopology S.gerbe F) (ModuleCat.{0} ℤ_[ℓ])}
  (e : (inverseImage (isSmooth_projection S) ℤ_[ℓ]).obj X ≅ P)

/-- Every class on the product is uniquely the sum of an inverse image and of a multiple of the
Chern class of the new character. -/
theorem existsUnique_add_comp {b b' : ℤ} (hb : b + 1 = b') {n m : ℕ} (hm : n + 2 = m)
    (z : Ext P (constantSheaf F ℓ ∅ b') m) :
    ∃! p : Ext X (constantSheaf F ℓ ∅ b') m × Ext P (constantSheaf F ℓ ∅ b) n,
      extMap ℤ_[ℓ] (inverseImage (isSmooth_projection S) ℤ_[ℓ]) e
        (constantIso F (isSmooth_projection S) ℓ b') m p.1 +
          p.2.comp (c.chern (character S) hb) hm = z := by
  have π : (projection S).IsSmooth := isSmooth_projection S
  have σ := isPuncture_splitting_one S
  have ι := isAffineBundle_projection_comp_splitting (1 : Character S)
  let r := extMap ℤ_[ℓ] (inverseImage π ℤ_[ℓ]) e (constantIso F π ℓ b') m
  let t := (inverseImage σ.isSmooth ℤ_[ℓ]).mapExtAddHom P (constantSheaf F ℓ ∅ b') m
  obtain ⟨E, hE⟩ := exists_mapExactFunctor_extMap (R := ℤ_[ℓ])
    (inverseImage_comp (F := F) π σ.isSmooth ι.isSmooth ℤ_[ℓ] rfl) e (constantIso F π ℓ b') m
  have hι := bijective_mapExtAddHom_constantSheaf ι X ∅ b' m
  have key (x) : t (z - r x) = 0 ↔
      x.mapExactFunctor (inverseImage ι.isSmooth ℤ_[ℓ]) = E.symm (t z) := by
    rw [map_sub, sub_eq_zero, AddEquiv.eq_symm_apply, eq_comm]
    exact Eq.congr_left (hE x)
  have key' (x) : t (z - r x) = 0 ↔
      ∃ y : Ext P (constantSheaf F ℓ ∅ b) n, y.comp (c.chern (character S) hb) hm = z - r x := by
    subst hm
    exact σ.mapExactFunctor_eq_zero_iff c hb _
  obtain ⟨x, hx⟩ := hι.2 (E.symm (t z))
  obtain ⟨y, hy⟩ := (key' x).1 ((key x).2 hx)
  refine ⟨(x, y), (congrArg (r x + ·) hy).trans (add_sub_cancel _ _), fun ⟨x', y'⟩ h ↦ ?_⟩
  have hy' : y'.comp (c.chern (character S) hb) hm = z - r x' := eq_sub_of_add_eq' h
  obtain rfl := hι.1 (((key x').1 ((key' x').2 ⟨y', hy'⟩)).trans hx.symm)
  refine Prod.ext rfl (sub_eq_zero.1 (eq_zero_of_comp_character c e hb hm _ ?_))
  exact (map_sub ((c.chern (character S) hb).postcomp P hm) y' y).trans
    (sub_eq_zero.2 (hy'.trans hy.symm))

end WebsterWilliamson.QuotientStack.gerbe
