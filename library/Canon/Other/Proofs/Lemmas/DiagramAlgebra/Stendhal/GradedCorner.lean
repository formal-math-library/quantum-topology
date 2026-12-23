import Canon.Other.Proofs.DiagramAlgebra.Stendhal.Projective
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.FiniteDimensional
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Homogeneous

/-!
# Homogeneous corners of the tensor product algebras

`T̃^lam` and `T^lam` are graded algebras. Over a field the diagrams from one triple to another
form a finite dimensional graded space, whose graded dimension is a Laurent polynomial; it is also
that of the maps between the projectives of the triples.

## Main definitions

* `Canon.TensorProductAlgebra.corner`: the homogeneous diagrams between two triples.
* `Canon.TensorProductAlgebra.gdim`: their graded dimension.
-/

noncomputable section

namespace Canon

universe u v

open CategoryTheory

variable {I : Type u} {D : CartanDatum I}

section graded

variable {k : Type v} [CommRing k] (P : KLRParameters D k) {ℓ : ℕ} (lam : Fin ℓ → I → ℕ)
  (ν : I →₀ ℕ)

instance : GradedRing (StendhalAlgebra.degreePiece P lam ν) :=
  { (Stendhal.isInternal_degreePiece P lam ν).chooseDecomposition,
    (inferInstance : SetLike.GradedMonoid (StendhalAlgebra.degreePiece P lam ν)) with }

instance : GradedRing (TensorProductAlgebra.degreePiece P lam ν) :=
  { (Stendhal.isInternal_quotient_degreePiece P lam ν).chooseDecomposition,
    (inferInstance : SetLike.GradedMonoid (TensorProductAlgebra.degreePiece P lam ν)) with }

end graded

namespace TensorProductAlgebra

open Stendhal

variable {k : Type v} [Field k] (P : KLRParameters D k) {ℓ : ℕ} (lam : Fin ℓ → I → ℕ)
  {ν : I →₀ ℕ}

/-- The diagrams of degree `n` in `T^lam` with `w` on top and `z` at the bottom. -/
def corner (w z : Triple ν ℓ) (n : ℤ) : Submodule k (TensorProductAlgebra P lam ν) where
  carrier := {x | x ∈ degreePiece P lam ν n ∧ e P lam w * x = x ∧ x * e P lam z = x}
  add_mem' := fun ha hb =>
    ⟨add_mem ha.1 hb.1, by rw [mul_add, ha.2.1, hb.2.1], by rw [add_mul, ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨zero_mem _, mul_zero _, zero_mul _⟩
  smul_mem' := fun c a ha =>
    ⟨Submodule.smul_mem _ c ha.1, by rw [mul_smul_comm, ha.2.1], by rw [smul_mul_assoc, ha.2.2]⟩

variable {P lam}

variable (P lam)

/-- Only finitely many degrees occur. -/
lemma finite_setOf_finrank_corner_ne_zero (w z : Triple ν ℓ) :
    {n : ℤ | Module.finrank k (corner P lam w z n) ≠ 0}.Finite := by
  refine (WellFoundedGT.finite_ne_bot_of_iSupIndep
    (isInternal_quotient_degreePiece P lam ν).submodule_iSupIndep).subset fun n hn h => hn ?_
  rw [show corner P lam w z n = ⊥ from eq_bot_iff.2 fun x hx => h.le hx.1, finrank_bot]

/-- The graded dimension of the diagrams with `w` on top and `z` at the bottom. -/
def gdim (w z : Triple ν ℓ) : LaurentPolynomial ℤ :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.onFinset
    (finite_setOf_finrank_corner_ne_zero P lam w z).toFinset
    (fun n => (Module.finrank k (corner P lam w z n) : ℤ))
    fun _ hn => (Set.Finite.mem_toFinset _).2 (Nat.cast_ne_zero.1 hn)

@[simp] lemma coeff_gdim (w z : Triple ν ℓ) (n : ℤ) :
    (gdim P lam w z).coeff n = Module.finrank k (corner P lam w z n) := rfl

/-- The maps of degree `n` between the projectives of two triples are the diagrams of degree `n`
between the triples. -/
def projectiveHomEquiv (w z : Triple ν ℓ) (n : ℤ) :
    ((GradedProjective.shift n).obj (projective P lam w) ⟶ projective P lam z) ≃ₗ[k]
      corner P lam w z n where
  toFun f := ⟨GradedProjective.matrix f () (), by
    have h := GradedProjective.matrix_mem f () ()
    have hdeg : ((GradedProjective.shift n).obj (projective P lam w)).deg () -
        (projective P lam z).deg () = n := by
      show (0 : ℤ) + n - 0 = n
      omega
    rw [hdeg] at h
    refine ⟨h, ?_, ?_⟩
    · have h' := congrFun₂ (GradedProjective.idem_mul_matrix f) () ()
      change ∑ _l : Unit, e P lam w * GradedProjective.matrix f () () = _ at h'
      simpa using h'
    · have h' := congrFun₂ (GradedProjective.matrix_mul_idem f) () ()
      change ∑ _l : Unit, GradedProjective.matrix f () () * e P lam z = _ at h'
      simpa using h'⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := GradedProjective.homMk (Matrix.of fun _ _ => (x : TensorProductAlgebra P lam ν))
    (fun _ _ => by
      show (x : TensorProductAlgebra P lam ν) ∈ degreePiece P lam ν (0 + n - 0)
      rw [zero_add, sub_zero]
      exact x.2.1)
    (Matrix.ext fun _ _ => by
      show ∑ _l : Unit, e P lam w * (x : TensorProductAlgebra P lam ν) = _
      simpa using x.2.2.1)
    (Matrix.ext fun _ _ => by
      show ∑ _l : Unit, (x : TensorProductAlgebra P lam ν) * e P lam z = _
      simpa using x.2.2.2)
  left_inv _ := GradedProjective.hom_ext (Matrix.ext fun _ _ => rfl)
  right_inv _ := rfl

lemma finrank_projective_hom (w z : Triple ν ℓ) (n : ℤ) :
    Module.finrank k ((GradedProjective.shift n).obj (projective P lam w) ⟶
      projective P lam z) = (gdim P lam w z).coeff n := by
  rw [coeff_gdim, (projectiveHomEquiv P lam w z n).finrank_eq]

end TensorProductAlgebra

end Canon

end
