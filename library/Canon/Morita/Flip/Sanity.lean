/-
Tests for the flip of a Morita context: the two actions on the flipped bimodules, the two
pairings, the flip of the flip, the flip of the inverse, the flip of the identity context of an
algebra (the identity context of the opposite algebra), matrices acting on the flipped
bimodule, the flip of the Morita context between the rational numbers and the rational
`2 × 2` matrices, the flip of a morphism, and the comparison with the conjugate of a Morita
context between an algebra and its opposite.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Matrix.ToLin
import Canon.Lemmas.Morita.MatrixContext
import Canon.Morita.Flip

namespace Morita.FlipSanity

open CategoryTheory Bicategory MulOpposite Matrix Bimodule

/-- The bimodules of the flip of a Morita context `(M, N, ε, η)` between `A` and `B` are `M` and
`N` with the two actions exchanged: `aᵒᵖ · m · bᵒᵖ = b · m · a` and `bᵒᵖ · n · aᵒᵖ = a · n · b`. -/
theorem flip_lsmul_rsmul (k : Type) [CommRing k] (A B : Alg2 k) (f : Context A B) (a : A)
    (b : B) (m : f.M.carrier) (n : f.N.carrier) :
    f.flip.M.str.lsmul (Alg2.opEquiv A a) (f.flip.M.str.rsmul (op (Alg2.opEquiv B b)) m) =
        f.M.str.rsmul (op a) (f.M.str.lsmul b m) ∧
      f.flip.N.str.lsmul (Alg2.opEquiv B b) (f.flip.N.str.rsmul (op (Alg2.opEquiv A a)) n) =
        f.N.str.rsmul (op b) (f.N.str.lsmul a n) :=
  ⟨rfl, rfl⟩

/-- The pairings of the flip of a Morita context `(M, N, ε, η)` are those of the context with
the two arguments exchanged, read in the opposite algebras: the counit is
`n ⊗ m ↦ η⁻¹ (m ⊗ n)` and the inverse of the unit is `m ⊗ n ↦ ε (n ⊗ m)`. -/
theorem flip_pairings (k : Type) [CommRing k] (A B : Alg2 k) (f : Context A B)
    (m : f.M.carrier) (n : f.N.carrier) :
    f.flip.counit.hom (tmul f.flip.N.str f.flip.M.str n m) =
        Alg2.opEquiv B (f.unit.inv (tmul f.M.str f.N.str m n)) ∧
      f.flip.unit.inv (tmul f.flip.M.str f.flip.N.str m n) =
        Alg2.opEquiv A (f.counit.hom (tmul f.N.str f.M.str n m)) :=
  ⟨rfl, rfl⟩

/-- The flip of the flip of a Morita context has the pairings of the context, read in the
opposite of the opposite algebra. -/
theorem flip_flip_pairings (k : Type) [CommRing k] (A B : Alg2 k) (f : Context A B)
    (m : f.M.carrier) (n : f.N.carrier) :
    f.flip.flip.counit.hom (tmul f.flip.flip.N.str f.flip.flip.M.str n m) =
        Alg2.opEquiv A.op (Alg2.opEquiv A (f.counit.hom (tmul f.N.str f.M.str n m))) ∧
      f.flip.flip.unit.inv (tmul f.flip.flip.M.str f.flip.flip.N.str m n) =
        Alg2.opEquiv B.op (Alg2.opEquiv B (f.unit.inv (tmul f.M.str f.N.str m n))) :=
  ⟨rfl, rfl⟩

/-- The flip of the inverse of a Morita context is the inverse of its flip. -/
theorem flip_symm (k : Type) [CommRing k] (A B : Alg2 k) (f : Context A B) :
    f.symm.flip = f.flip.symm :=
  rfl

/-- The flip of the identity Morita context of `A` is the identity Morita context of `Aᵒᵖ`:
the map `x ↦ xᵒᵖ` on both bimodules is an isomorphism of Morita contexts. -/
def flipRefl {k : Type} [CommRing k] (A : Alg2 k) : (Context.refl A).flip ≅ Context.refl A.op :=
  Context.isoMk (c := (Context.refl A).flip) (c' := Context.refl A.op)
    (BimoduleCat.isoMk (M := Alg2.flip (𝟙 A)) (N := 𝟙 A.op) (Alg2.opEquiv A)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    (BimoduleCat.isoMk (M := Alg2.flip (𝟙 A)) (N := 𝟙 A.op) (Alg2.opEquiv A)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    (Alg2.hom₂_ext₂ fun (_ : A.carrier) (_ : A.carrier) => rfl)
    (Alg2.hom₂_ext₂ fun (_ : A.carrier) (_ : A.carrier) => rfl)

/-- The isomorphism from the flip of the identity context of `A` to the identity context of
`Aᵒᵖ` is `x ↦ xᵒᵖ` on both bimodules. -/
theorem flipRefl_apply (k : Type) [CommRing k] (A : Alg2 k) (x : A.carrier) :
    (flipRefl A).hom.f x = Alg2.opEquiv A x ∧ (flipRefl A).hom.g x = Alg2.opEquiv A x :=
  ⟨rfl, rfl⟩

/-- The flip of the identity Morita context of an algebra `A` is the identity Morita context of
`Aᵒᵖ`, by the map `x ↦ xᵒᵖ` on both bimodules: an isomorphism of Morita contexts has these two
underlying maps. -/
theorem exists_iso_flip_refl (k : Type) [CommRing k] (A : Alg2 k) :
    ∃ e : (Context.refl A).flip ≅ Context.refl A.op,
      ∀ x : A.carrier, e.hom.f x = Alg2.opEquiv A x ∧ e.hom.g x = Alg2.opEquiv A x :=
  ⟨flipRefl A, fun _ => ⟨rfl, rfl⟩⟩

/-- In the flip of the identity context of the rational `2 × 2` matrices, `bᵒᵖ` acts on the
left by multiplication with `b` on the right, and the counit is `n ⊗ m ↦ (m * n)ᵒᵖ`. -/
theorem flip_refl_matrix (b m n : Matrix (Fin 2) (Fin 2) ℚ) :
    (Context.refl (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).flip.M.str.lsmul (op b) m = m * b ∧
      (Context.refl (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).flip.counit.hom
          (tmul (Context.refl (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).flip.N.str
            (Context.refl (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).flip.M.str n m) =
        op (m * n) :=
  ⟨rfl, rfl⟩

/-- On the flip of the identity context of the rational `2 × 2` matrices, the left action of
`bᵒᵖ` is not the multiplication with `b` on the left. -/
theorem flip_refl_matrix_lsmul_ne :
    ∃ b m : Matrix (Fin 2) (Fin 2) ℚ,
      (Context.refl (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).flip.M.str.lsmul (op b) m ≠ b * m := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], fun h => ?_⟩
  have h' : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) * !![0, 1; 0, 0] =
      !![0, 1; 0, 0] * !![1, 0; 0, 0] := h
  have h'' := congrFun (congrFun h' 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h''

/-- A flip that is not an identity context: the Morita context between `ℚ` and the rational
`2 × 2` matrices has the column vectors as `M`, the row vectors as `N`, `ε (v ⊗ w) = v ⬝ᵥ w`
and `η⁻¹ (w ⊗ v)` the matrix with entries `w i * v j`. Its flip is a Morita context between
the opposite of the matrix algebra and the opposite of `ℚ`: the counit sends `v ⊗ w` to the
opposite of the matrix with entries `w i * v j`, and the inverse of the unit sends `w ⊗ v` to
the opposite of `v ⬝ᵥ w`. -/
theorem flip_matrix_pairings (w v : Fin 2 → ℚ) :
    (Context.matrix ℚ (Fin 2)).flip.counit.hom
          (tmul (Context.matrix ℚ (Fin 2)).flip.N.str (Context.matrix ℚ (Fin 2)).flip.M.str
            v w) = op (vecMulVec w v) ∧
      (Context.matrix ℚ (Fin 2)).flip.unit.inv
          (tmul (Context.matrix ℚ (Fin 2)).flip.M.str (Context.matrix ℚ (Fin 2)).flip.N.str
            w v) = op (v ⬝ᵥ w) :=
  ⟨rfl, rfl⟩

/-- In the flip of the Morita context between `ℚ` and the rational `2 × 2` matrices, the
counit sends `(3, 4) ⊗ (1, 2)` to the opposite of `!![3, 4; 6, 8]`, and `Xᵒᵖ` acts on the
flipped column vectors from the right, by `X *ᵥ w`. -/
theorem flip_matrix_values (w : Fin 2 → ℚ) (X : Matrix (Fin 2) (Fin 2) ℚ) :
    (Context.matrix ℚ (Fin 2)).flip.counit.hom
          (tmul (Context.matrix ℚ (Fin 2)).flip.N.str (Context.matrix ℚ (Fin 2)).flip.M.str
            ![3, 4] ![1, 2]) = op !![3, 4; 6, 8] ∧
      (Context.matrix ℚ (Fin 2)).flip.M.str.rsmul (op (op X)) w = X *ᵥ w := by
  refine ⟨congrArg op ?_, rfl⟩
  show vecMulVec ![1, 2] ![3, 4] = (!![3, 4; 6, 8] : Matrix (Fin 2) (Fin 2) ℚ)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply] <;> norm_num

/-- The flip of a morphism of Morita contexts has the same two underlying maps. -/
theorem flipMap_apply (k : Type) [CommRing k] (A B : Alg2 k) (f f' : Context A B) (p : f ⟶ f')
    (m : f.M.carrier) (n : f.N.carrier) :
    (Context.flipMap p).f m = p.f m ∧ (Context.flipMap p).g n = p.g n :=
  ⟨rfl, rfl⟩

/-- For a Morita context `s` between `A` and `Aᵒᵖ`, the conjugate of `s` is the flip of `s`
with the opposite of `Aᵒᵖ` read as `A`: the two have the same actions on the two bimodules. -/
theorem conj_eq_flip (k : Type) [CommRing k] (A : Alg2 k) (s : Context A A.op) (a : A)
    (b : A.op) (m : s.M.carrier) (n : s.N.carrier) :
    s.conj.N.str.lsmul a n = s.flip.N.str.lsmul (Alg2.opEquiv A.op (Alg2.opEquiv A a)) n ∧
      s.conj.N.str.rsmul (op b) n = s.flip.N.str.rsmul (op b) n ∧
      s.conj.M.str.lsmul b m = s.flip.M.str.lsmul b m ∧
      s.conj.M.str.rsmul (op a) m =
        s.flip.M.str.rsmul (op (Alg2.opEquiv A.op (Alg2.opEquiv A a))) m :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- For a Morita context `s` between `A` and `Aᵒᵖ`, the conjugate of `s` and the flip of `s`
have the same pairings, with the opposite of `Aᵒᵖ` read as `A`. -/
theorem conj_eq_flip_pairings (k : Type) [CommRing k] (A : Alg2 k) (s : Context A A.op)
    (m : s.M.carrier) (n : s.N.carrier) :
    Alg2.opEquiv A.op (Alg2.opEquiv A
          (s.conj.counit.hom (tmul s.conj.N.str s.conj.M.str n m))) =
        s.flip.counit.hom (tmul s.flip.N.str s.flip.M.str n m) ∧
      s.conj.unit.inv (tmul s.conj.M.str s.conj.N.str m n) =
        s.flip.unit.inv (tmul s.flip.M.str s.flip.N.str m n) :=
  ⟨congrArg (Alg2.opEquiv A.op) ((Alg2.opEquiv A).apply_symm_apply _), rfl⟩

end Morita.FlipSanity
