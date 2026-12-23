import Canon.Lemmas.Links3.Proofs.QuantumGroup.CoordinateBasis
import Canon.Lemmas.QuantumGroup.OqSL2.Coalgebra
import Canon.Published3.QuantumGroup.OqSL2Lift

/-!
# The quantum coordinate algebra of `SL(2)`

The quantum coordinate algebra `Canon.CoordinateSL2 q` and the official one, `QuantumGroup.OqSL2`,
are isomorphic by exactly one map that takes generators to generators.  This isomorphism keeps the
comultiplications and the counits, and under it the homomorphisms given by four elements of an
algebra that satisfy the relations are the same.
-/

noncomputable section

open TensorProduct

namespace Published3.Links.CoordinateAlgebra

open Canon QuantumGroup
open Canon.CoordinateSL2 (gen Rel)
open CoordinateBasis (equiv equiv_gen)

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- **The quantum coordinate algebras are isomorphic**, by exactly one isomorphism that takes
generators to generators. -/
theorem existsUnique_equiv :
    ∃! e : CoordinateSL2 q ≃ₐ[R] OqSL2 R q, e (gen .a) = OqSL2.a ∧ e (gen .b) = OqSL2.b ∧
      e (gen .c) = OqSL2.c ∧ e (gen .d) = OqSL2.d := by
  refine ⟨equiv q, equiv_gen q, fun e h => ?_⟩
  obtain ⟨ha, hb, hc, hd⟩ := equiv_gen q
  refine AlgEquiv.coe_toAlgHom_injective (CoordinateSL2.algHom_ext fun x => ?_)
  obtain rfl | rfl | rfl | rfl := x.eq_or
  exacts [h.1.trans ha.symm, h.2.1.trans hb.symm, h.2.2.1.trans hc.symm, h.2.2.2.trans hd.symm]

/-- **The generators**, by their places in the quantum matrix. -/
theorem equiv_gen_apply (i j : Fin 2) : equiv q (gen (i, j)) = OqSL2.gen i j := by
  obtain ⟨ha, hb, hc, hd⟩ := equiv_gen q
  fin_cases i <;> fin_cases j
  exacts [ha, hb, hc, hd]

/-- **The comultiplications** agree. -/
theorem comul_equiv (x : CoordinateSL2 q) :
    Coalgebra.comul (R := R) (equiv q x) =
      Algebra.TensorProduct.map (equiv q : CoordinateSL2 q →ₐ[R] OqSL2 R q)
        (equiv q : CoordinateSL2 q →ₐ[R] OqSL2 R q) (CoordinateSL2.comul x) := by
  obtain ⟨ha, hb, hc, hd⟩ := equiv_gen q
  refine DFunLike.congr_fun (f := OqSL2.comul.comp
    (equiv q : CoordinateSL2 q →ₐ[R] OqSL2 R q)) (g := (Algebra.TensorProduct.map
      (equiv q : CoordinateSL2 q →ₐ[R] OqSL2 R q)
        (equiv q : CoordinateSL2 q →ₐ[R] OqSL2 R q)).comp CoordinateSL2.comul)
    (CoordinateSL2.algHom_ext fun x => ?_) x
  obtain rfl | rfl | rfl | rfl := x.eq_or <;>
    simp [CoordinateSL2.comul, CoordinateSL2.values, ha, hb, hc, hd]

/-- **The counits** agree. -/
theorem counit_equiv (x : CoordinateSL2 q) :
    Coalgebra.counit (R := R) (equiv q x) = CoordinateSL2.counit x := by
  obtain ⟨ha, hb, hc, hd⟩ := equiv_gen q
  refine DFunLike.congr_fun (f := OqSL2.counit.comp
    (equiv q : CoordinateSL2 q →ₐ[R] OqSL2 R q)) (g := CoordinateSL2.counit)
    (CoordinateSL2.algHom_ext fun x => ?_) x
  obtain rfl | rfl | rfl | rfl := x.eq_or <;>
    simp [CoordinateSL2.counit, CoordinateSL2.values, ha, hb, hc, hd]

variable {A : Type*} [Ring A] [Algebra R A] {a b c d : A} {q}

/-- Four elements of an algebra satisfy the relations of the one quantum coordinate algebra exactly
when the matrix of these elements satisfies those of the official one. -/
theorem rel_iff :
    (∀ ⦃x y⦄, Rel q a b c d x y → x = y) ↔
      c * a = q • (a * c) ∧ d * b = q • (b * d) ∧ b * a = q • (a * b) ∧ d * c = q • (c * d) ∧
        b * c = c * b ∧ a * d - q⁻¹ • (b * c) = 1 ∧ d * a - q • (c * b) = 1 := by
  constructor
  · intro h
    have hbc := (h .c_b).symm
    exact ⟨h .c_a, h .d_b, h .b_a, h .d_c, hbc, sub_eq_iff_eq_add.2 (h .a_d),
      sub_eq_iff_eq_add.2 (hbc ▸ h .d_a)⟩
  · rintro ⟨hca, hdb, hba, hdc, hbc, had, hda⟩ x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [hca, hdb, hba, hdc, hbc.symm, sub_eq_iff_eq_add.1 had,
      hbc ▸ sub_eq_iff_eq_add.1 hda]

/-- **The universal properties** agree: four elements that satisfy the relations give the same
homomorphism to their algebra. -/
theorem lift_eq (h : ∀ ⦃x y⦄, Rel q a b c d x y → x = y) :
    CoordinateSL2.lift a b c d h =
      (Published3.OqSL2.lift q ⟨!![a, b; c, d], rel_iff.1 h⟩).comp
        (equiv q : CoordinateSL2 q →ₐ[R] OqSL2 R q) := by
  obtain ⟨ha, hb, hc, hd⟩ := equiv_gen q
  refine CoordinateSL2.algHom_ext fun x => ?_
  obtain rfl | rfl | rfl | rfl := x.eq_or <;>
    simp [CoordinateSL2.values, Published3.OqSL2.lift, ha, hb, hc, hd]

end Published3.Links.CoordinateAlgebra
