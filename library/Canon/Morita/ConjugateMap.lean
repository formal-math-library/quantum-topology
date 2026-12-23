/-
Conjugates of morphisms of Morita contexts between an algebra and its opposite.
-/
import Canon.Morita.Conjugate

/-!
# Conjugation of morphisms of Morita contexts

Let `A` be an algebra over a commutative ring `k`, with opposite algebra `Aᵒᵖ`.

* `Morita.Context.conjMap`: the conjugate `p̄ : s̄ ⟶ s̄'` of a morphism `p : s ⟶ s'` of Morita
  contexts between `A` and `Aᵒᵖ`; it is compatible with identities and composition.
* `Morita.Context.conjConj`: the canonical isomorphism `s ≅ s̄̄` of a Morita context between `A`
  and `Aᵒᵖ` with the conjugate of its conjugate, given by the identity maps.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Alg2

variable {k : Type u} [CommRing k] {A : Alg2.{u} k}

/-- The identity map of an `(Aᵒᵖ, A)`-bimodule `M`, as an isomorphism from `M` to the conjugate
of its conjugate. -/
def conjOpConjOp (M : A.op ⟶ A) : M ≅ conjOp (conjOp M) :=
  BimoduleCat.isoMk (M := M) (N := conjOp (conjOp M)) (LinearEquiv.refl k M.carrier)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The identity map of an `(A, Aᵒᵖ)`-bimodule `N`, as an isomorphism from `N` to the conjugate
of its conjugate. -/
def conjConj (N : A ⟶ A.op) : N ≅ conj (conj N) :=
  BimoduleCat.isoMk (M := N) (N := conj (conj N)) (LinearEquiv.refl k N.carrier)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩

@[simp]
theorem conjOpConjOp_hom_apply (M : A.op ⟶ A) (x : M.carrier) : (conjOpConjOp M).hom x = x :=
  rfl

@[simp]
theorem conjConj_hom_apply (N : A ⟶ A.op) (x : N.carrier) : (conjConj N).hom x = x :=
  rfl

end Alg2

namespace Context

open Bimodule

variable {k : Type u} [CommRing k] {A : Alg2.{u} k}

/-- The conjugate `p̄ : s̄ ⟶ s̄'` of a morphism `p = (f, g) : s ⟶ s'` of Morita contexts between
`A` and `Aᵒᵖ`: the same two maps, as maps between the conjugate bimodules. -/
def conjMap {s s' : Context A A.op} (p : s ⟶ s') : s.conj ⟶ s'.conj :=
  homMk (c := s.conj) (c' := s'.conj) (Alg2.conjOpMap p.f) (Alg2.conjMap p.g)
    (Alg2.hom₂_ext₂ fun (m : s.M.carrier) (n : s.N.carrier) =>
      congrArg (Alg2.opEquiv A) (p.counit_apply n m))
    (Alg2.hom₂_ext₂ fun (n : s.N.carrier) (m : s.M.carrier) =>
      congrArg (Alg2.opEquiv A).symm (p.unit_inv_apply m n))

@[simp]
theorem conjMap_f {s s' : Context A A.op} (p : s ⟶ s') :
    Hom.f (conjMap p) = Alg2.conjOpMap p.f :=
  rfl

@[simp]
theorem conjMap_g {s s' : Context A A.op} (p : s ⟶ s') :
    Hom.g (conjMap p) = Alg2.conjMap p.g :=
  rfl

/-- The conjugate of an identity morphism is an identity morphism. -/
@[simp]
theorem conjMap_id (s : Context A A.op) : conjMap (𝟙 s) = 𝟙 s.conj :=
  Hom.ext (Alg2.hom₂_ext_apply fun _ => rfl) (Alg2.hom₂_ext_apply fun _ => rfl)

/-- The conjugate of a composite is the composite of the conjugates. -/
@[simp]
theorem conjMap_comp {s s' s'' : Context A A.op} (p : s ⟶ s') (q : s' ⟶ s'') :
    conjMap (p ≫ q) = conjMap p ≫ conjMap q :=
  Hom.ext (Alg2.hom₂_ext_apply fun _ => rfl) (Alg2.hom₂_ext_apply fun _ => rfl)

/-- The identity maps of the two bimodules preserve the pairing `η⁻¹` of a Morita context and
of the conjugate of its conjugate. -/
theorem conjConj_unit_inv (s : Context A A.op) :
    (Alg2.conjOpConjOp s.M).hom ▷ s.N ≫
        Alg2.conjOp (Alg2.conjOp s.M) ◁ (Alg2.conjConj s.N).hom ≫ s.conj.conj.unit.inv =
      s.unit.inv := by
  refine Alg2.hom₂_ext₂ fun (m : s.M.carrier) (n : s.N.carrier) => ?_
  show Alg2.opEquiv A ((Alg2.opEquiv A).symm (s.unit.inv (tmul s.M.str s.N.str m n))) =
    s.unit.inv (tmul s.M.str s.N.str m n)
  exact (Alg2.opEquiv A).apply_symm_apply _

/-- The identity maps of the two bimodules preserve the pairing `ε` of a Morita context and of
the conjugate of its conjugate. -/
theorem conjConj_counit (s : Context A A.op) :
    (Alg2.conjConj s.N).hom ▷ s.M ≫
        Alg2.conj (Alg2.conj s.N) ◁ (Alg2.conjOpConjOp s.M).hom ≫ s.conj.conj.counit.hom =
      s.counit.hom := by
  refine Alg2.hom₂_ext₂ fun (n : s.N.carrier) (m : s.M.carrier) => ?_
  show (Alg2.opEquiv A).symm (Alg2.opEquiv A (s.counit.hom (tmul s.N.str s.M.str n m))) =
    s.counit.hom (tmul s.N.str s.M.str n m)
  exact (Alg2.opEquiv A).symm_apply_apply _

/-- The canonical isomorphism `s ≅ s̄̄` of a Morita context between `A` and `Aᵒᵖ` with the
conjugate of its conjugate: the identity maps of the two bimodules. -/
def conjConj (s : Context A A.op) : s ≅ s.conj.conj :=
  isoMk (c := s) (c' := s.conj.conj) (Alg2.conjOpConjOp s.M) (Alg2.conjConj s.N)
    (conjConj_unit_inv s) (conjConj_counit s)

@[simp]
theorem conjConj_hom_f (s : Context A A.op) :
    Hom.f (conjConj s).hom = (Alg2.conjOpConjOp s.M).hom :=
  rfl

@[simp]
theorem conjConj_hom_g (s : Context A A.op) :
    Hom.g (conjConj s).hom = (Alg2.conjConj s.N).hom :=
  rfl

end Context

end Morita
