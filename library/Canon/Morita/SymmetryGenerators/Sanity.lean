/-
Tests for the symmetry generators of a Morita context between an algebra and its opposite.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Canon.Lemmas.Morita.Involution
import Canon.Morita.SymmetryGenerators

/-!
# Tests for symmetry generators

* An isomorphism from a Morita context to its conjugate gives symmetry generators, its two
  components and their inverses; these are inverse to each other, and symmetry generators which
  are inverse to each other and preserve the two pairings come from exactly one isomorphism.
* For the matrix algebra with the transpose the four maps are the transpose, and the identity
  map of the matrices is not a map from the bimodule to its conjugate.
* For the ground field as an algebra over itself, symmetry generators are four independent
  scalars.
-/

namespace Morita.Context.SymmetryGenerators

open CategoryTheory Bicategory MulOpposite Bimodule

universe u

variable {k : Type u} [CommRing k] {A : Alg2.{u} k} {s : Context A A.op}

/-- The symmetry generators of an isomorphism `σ` from a Morita context to its conjugate: the two
components of `σ` and the two components of its inverse. -/
def ofIso (σ : s ≅ s.conj) : s.SymmetryGenerators where
  ofConj := σ.inv.g
  toConj := σ.hom.g
  toConjOp := σ.hom.f
  ofConjOp := σ.inv.f

/-- The symmetry generators of an isomorphism to the conjugate are inverse to each other. -/
theorem ofIso_comp (σ : s ≅ s.conj) :
    (ofIso σ).toConj ≫ (ofIso σ).ofConj = 𝟙 s.N ∧
      (ofIso σ).ofConj ≫ (ofIso σ).toConj = 𝟙 (Alg2.conj s.N) ∧
      (ofIso σ).toConjOp ≫ (ofIso σ).ofConjOp = 𝟙 s.M ∧
      (ofIso σ).ofConjOp ≫ (ofIso σ).toConjOp = 𝟙 (Alg2.conjOp s.M) :=
  ⟨congrArg Hom.g σ.hom_inv_id, congrArg Hom.g σ.inv_hom_id, congrArg Hom.f σ.hom_inv_id,
    congrArg Hom.f σ.inv_hom_id⟩

/-- An isomorphism to the conjugate is determined by its symmetry generators. -/
theorem ofIso_injective : Function.Injective (ofIso (s := s)) := fun _ _ h =>
  Iso.ext (Hom.ext (congrArg SymmetryGenerators.toConjOp h)
    (congrArg SymmetryGenerators.toConj h))

/-- Symmetry generators which are inverse to each other and preserve the two pairings of the
Morita context and of its conjugate are the symmetry generators of an isomorphism of Morita
contexts onto the conjugate. -/
theorem exists_ofIso_eq (G : s.SymmetryGenerators) (h₁ : G.toConj ≫ G.ofConj = 𝟙 s.N)
    (h₂ : G.ofConj ≫ G.toConj = 𝟙 (Alg2.conj s.N)) (h₃ : G.toConjOp ≫ G.ofConjOp = 𝟙 s.M)
    (h₄ : G.ofConjOp ≫ G.toConjOp = 𝟙 (Alg2.conjOp s.M))
    (hη : G.toConjOp ▷ s.N ≫ s.conj.M ◁ G.toConj ≫ s.conj.unit.inv = s.unit.inv)
    (hε : G.toConj ▷ s.M ≫ s.conj.N ◁ G.toConjOp ≫ s.conj.counit.hom = s.counit.hom) :
    ∃ σ : s ≅ s.conj, ofIso σ = G :=
  ⟨isoMk (c := s) (c' := s.conj) ⟨G.toConjOp, G.ofConjOp, h₃, h₄⟩ ⟨G.toConj, G.ofConj, h₁, h₂⟩
    hη hε, rfl⟩

/-- For the algebra of `2 × 2` rational matrices with the transpose, the symmetry generators of
the isomorphism of the transpose are four times the transpose. -/
theorem ofIso_transpose_apply (x : Matrix (Fin 2) (Fin 2) ℚ) :
    (ofIso (ofInvolution (A := Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        (Matrix.transposeAlgEquiv (Fin 2) ℚ ℚ) fun _ => rfl)).ofConj x = x.transpose ∧
      (ofIso (ofInvolution (A := Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        (Matrix.transposeAlgEquiv (Fin 2) ℚ ℚ) fun _ => rfl)).toConj x = x.transpose ∧
      (ofIso (ofInvolution (A := Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        (Matrix.transposeAlgEquiv (Fin 2) ℚ ℚ) fun _ => rfl)).toConjOp x = x.transpose ∧
      (ofIso (ofInvolution (A := Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        (Matrix.transposeAlgEquiv (Fin 2) ℚ ℚ) fun _ => rfl)).ofConjOp x = x.transpose :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- For the algebra of `2 × 2` rational matrices with the transpose, the identity map of the
matrices is not one of the symmetry generators: a map from the bimodule to its conjugate
exchanges the two actions. -/
theorem not_exists_toConj_eq_self :
    ¬ ∃ G : SymmetryGenerators (ofAlgEquiv (A := Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        (Matrix.transposeAlgEquiv (Fin 2) ℚ ℚ)),
      ∀ x : Matrix (Fin 2) (Fin 2) ℚ, G.toConj x = x := by
  rintro ⟨G, hG⟩
  have h := Alg2.map_lsmul G.toConj (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)
    (1 : Matrix (Fin 2) (Fin 2) ℚ)
  have h' : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) * 1 =
      1 * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ).transpose :=
    (hG _).symm.trans (h.trans (congrArg _ (hG 1)))
  have h'' := congrFun (congrFun h' 0) 1
  simp at h''

/-- The multiple `c • f` of a map `f` of bimodules by a scalar `c` of the ground ring. -/
def smulHom {B C : Alg2.{u} k} {M N : B ⟶ C} (c : k) (f : M ⟶ N) : M ⟶ N :=
  BimoduleCat.Hom.mk' (c • BimoduleCat.Hom.toLinearMap f)
    ⟨fun a x => by
        show c • f (M.str.lsmul a x) = N.str.lsmul a (c • f x)
        rw [Alg2.map_lsmul, map_smul],
      fun b x => by
        show c • f (M.str.rsmul b x) = N.str.rsmul b (c • f x)
        rw [Alg2.map_rsmul, map_smul]⟩

/-- For the rational numbers as an algebra over themselves, with the Morita context of the
identity, symmetry generators are four independent scalars: each of the four maps is determined
by its value at `1`, and all values occur.  So the four maps are subject to no relation. -/
theorem existsUnique_of_rat (a b c d : ℚ) :
    ∃! G : SymmetryGenerators (ofAlgEquiv (A := Alg2.of ℚ ℚ) (AlgEquiv.toOpposite ℚ ℚ)),
      G.ofConj (1 : ℚ) = a ∧ G.toConj (1 : ℚ) = b ∧ G.toConjOp (1 : ℚ) = c ∧
        G.ofConjOp (1 : ℚ) = d := by
  refine ⟨⟨smulHom a (ofInvolution (A := Alg2.of ℚ ℚ) (AlgEquiv.toOpposite ℚ ℚ) fun _ => rfl).inv.g,
    smulHom b (ofInvolution (A := Alg2.of ℚ ℚ) (AlgEquiv.toOpposite ℚ ℚ) fun _ => rfl).hom.g,
    smulHom c (ofInvolution (A := Alg2.of ℚ ℚ) (AlgEquiv.toOpposite ℚ ℚ) fun _ => rfl).hom.f,
    smulHom d (ofInvolution (A := Alg2.of ℚ ℚ) (AlgEquiv.toOpposite ℚ ℚ) fun _ => rfl).inv.f⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · show a • (1 : ℚ) = a
    exact mul_one a
  · show b • (1 : ℚ) = b
    exact mul_one b
  · show c • (1 : ℚ) = c
    exact mul_one c
  · show d • (1 : ℚ) = d
    exact mul_one d
  · rintro ⟨f₁, f₂, f₃, f₄⟩ ⟨h₁, h₂, h₃, h₄⟩
    have e₁ : ∀ x : ℚ, f₁ x = a * x := fun x =>
      (congrArg f₁ (mul_one x).symm).trans
        ((map_smul f₁ x (1 : ℚ)).trans ((congrArg (x • ·) h₁).trans (mul_comm x a)))
    have e₂ : ∀ x : ℚ, f₂ x = b * x := fun x =>
      (congrArg f₂ (mul_one x).symm).trans
        ((map_smul f₂ x (1 : ℚ)).trans ((congrArg (x • ·) h₂).trans (mul_comm x b)))
    have e₃ : ∀ x : ℚ, f₃ x = c * x := fun x =>
      (congrArg f₃ (mul_one x).symm).trans
        ((map_smul f₃ x (1 : ℚ)).trans ((congrArg (x • ·) h₃).trans (mul_comm x c)))
    have e₄ : ∀ x : ℚ, f₄ x = d * x := fun x =>
      (congrArg f₄ (mul_one x).symm).trans
        ((map_smul f₄ x (1 : ℚ)).trans ((congrArg (x • ·) h₄).trans (mul_comm x d)))
    congr 1
    · exact Alg2.hom₂_ext_apply e₁
    · exact Alg2.hom₂_ext_apply e₂
    · exact Alg2.hom₂_ext_apply e₃
    · exact Alg2.hom₂_ext_apply e₄

end Morita.Context.SymmetryGenerators
