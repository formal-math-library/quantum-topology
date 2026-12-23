import Canon.Algebra.Homology.ExtAlgebra
import Canon.Lemmas.RingTheory.CentralQuotientExt.Class

/-!
# Powers of the class of a central quotient

When the kernel of the map onto a cyclic module is projective, as for `k[x]` and `k`, multiplication
by the class of degree two of a central quotient is injective, so its powers do not vanish.

## Main statement

* `IsCentralQuotient.of_classTwo_pow_ne_zero`: the powers of the class.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits

namespace IsCentralQuotient

variable {A B : Type u} [Ring A] [Ring B] {π : A →+* B} {f : A} (h : IsCentralQuotient π f)
  {X : ModuleCat.{u} B} (g : ModuleCat.of B B ⟶ X) [Epi g]

include h in
/-- Multiplication by the class of degree two is injective. -/
theorem eq_zero_of_classTwo_comp_eq_zero [Projective (h.coverKer g)]
    (hv : ∀ u : h.reduce.obj (h.coverKer g) ⟶ X, h.inflate g ≫ u = 0) {n m : ℕ} (hm : 2 + n = m)
    (x : Ext.{u} X X n) (hx : (h.classTwo g).comp x hm = 0) : x = 0 := by
  subst hm
  have hB : Projective (ModuleCat.of B B) :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of B B)
  have hm : Projective (h.reduce.obj (h.coverKer g)) := h.projective_reduce _
  have h₁ : (h.shortExact_kerSequence g).extClass.comp x (add_comm 1 n) = 0 := by
    have h₀ : Ext.comp (Y := h.baseKer g) (h.shortExact_base g).extClass
        ((h.shortExact_kerSequence g).extClass.comp x (add_comm 1 n)) (by omega : _ = 2 + n) = 0 :=
      (Ext.comp_assoc _ _ _ rfl (add_comm 1 n) (by omega)).symm.trans hx
    obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ (h.shortExact_base g) X _ _ h₀
    rw [← hz, Ext.eq_zero_of_projective z, Ext.comp_zero]
    rfl
  obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₁ (h.shortExact_kerSequence g) X x
    (add_comm 1 n) h₁
  cases n with
  | zero =>
    obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
    rw [Ext.mk₀_comp_mk₀]
    exact (congrArg Ext.mk₀.{u} (hv u)).trans (Ext.mk₀_zero _ _)
  | succ n =>
    have hz : z = 0 := Ext.eq_zero_of_projective (P := h.reduce.obj (h.coverKer g)) z
    rw [hz, Ext.comp_zero]
    rfl

/-- **The powers of the class of degree two do not vanish.** -/
theorem of_classTwo_pow_ne_zero [Projective (h.coverKer g)]
    (hv : ∀ u : h.reduce.obj (h.coverKer g) ⟶ X, h.inflate g ≫ u = 0) (hX : ¬IsZero X) (q : ℕ) :
    ExtAlgebra.of 2 (h.classTwo g) ^ q ≠ 0 := by
  suffices H : ∃ x : Ext.{u} X X (2 * q), x ≠ 0 ∧
      ExtAlgebra.of 2 (h.classTwo g) ^ q = ExtAlgebra.of (2 * q) x by
    obtain ⟨x, hx, e⟩ := H
    rw [e]
    exact fun h0 => hx (DirectSum.of_injective (β := fun m => Ext.{u} X X m) _
      (h0.trans (map_zero _).symm))
  induction q with
  | zero =>
    refine ⟨Ext.mk₀ (𝟙 X), fun h0 => hX ((IsZero.iff_id_eq_zero X).2 ?_), pow_zero _⟩
    exact (Ext.mk₀_bijective X X).1 (h0.trans (Ext.mk₀_zero X X).symm)
  | succ q ih =>
    obtain ⟨x, hx, e⟩ := ih
    refine ⟨(h.classTwo g).comp x (add_comm 2 (2 * q)),
      fun h0 => hx (h.eq_zero_of_classTwo_comp_eq_zero g hv _ x h0), ?_⟩
    rw [pow_succ, e, ExtAlgebra.of_mul_of]
    rfl

end IsCentralQuotient
