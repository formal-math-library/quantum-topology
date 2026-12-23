/-
Agreement of the algebras of internal endomorphisms.
-/
import Canon.Other.Proofs.Category.InternalEndAlgebra
import Canon.TensorCat.InternalHom

/-!
# The algebra of internal endomorphisms

A representation of the functor `c ↦ (c ⊙ X ⟶ X)` is an internal Hom from `X` to itself.  The
algebra structure of the representation is that of the internal endomorphisms.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat

namespace Published3.Links.InternalEndAlgebra

universe v u₁ u₂

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] {M : Type u₂} [Category.{v} M]
  [MonoidalLeftAction C M] {X : M} {A : C}

/-- The representation of an internal Hom. -/
def representation (H : InternalHom C X X) :
    ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy H.obj where
  homEquiv := (H.homEquiv _).symm
  homEquiv_comp {Z Z'} f g := by
    have h : (H.homEquiv Z).symm (f ≫ g) = f ⊵ₗ X ≫ (H.homEquiv Z').symm g := by
      rw [Equiv.symm_apply_eq, H.homEquiv_naturality, Equiv.apply_symm_apply]
    exact h

/-- The internal Hom of a representation. -/
def internalHom (e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A) :
    InternalHom C X X where
  obj := A
  homEquiv _ := e.homEquiv.symm
  homEquiv_naturality {Z Z'} f g := by
    refine (Equiv.symm_apply_eq e.homEquiv).2 ?_
    rw [e.homEquiv_comp]
    exact congrArg (f ⊵ₗ X ≫ ·) (e.homEquiv.apply_symm_apply g).symm

/-- The two structures of a monoid object with the same unit and the same product are equal. -/
theorem monObj_ext {m m' : MonObj A} (h₁ : m.one = m'.one) (h₂ : m.mul = m'.mul) : m = m' := by
  cases m
  cases m'
  obtain rfl := h₁
  obtain rfl := h₂
  rfl

/-- **The algebra structure of a representation** is that of the internal endomorphisms. -/
theorem monObj_eq (E : InternalEnd C X) :
    E.monObj = Canon.representableByMonObj (representation E.toInternalHom) :=
  monObj_ext E.mul_one_eq.2 E.mul_one_eq.1

/-- The internal endomorphisms given by a representation. -/
def internalEnd (e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A) :
    InternalEnd C X :=
  { internalHom e with
    monObj := Canon.representableByMonObj e
    mul_one_eq := ⟨rfl, rfl⟩ }

/-- An algebra structure on a representing object is that of composition if and only if it is the
structure of the representation. -/
theorem isCompositionRep_iff_eq [m : MonObj A]
    (e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A) :
    Canon.IsCompositionRep e ↔ m = Canon.representableByMonObj e := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact monObj_ext
      (Canon.internalEval_ext e (h₁.trans (Canon.symm_internalEval e _).symm))
      (Canon.internalEval_ext e (h₂.trans (Canon.symm_internalEval e _).symm))
  · rintro rfl
    exact ⟨Canon.symm_internalEval e _, Canon.symm_internalEval e _⟩

/-- **Composition.**  An algebra structure on an internal Hom from `X` to itself is that of
composition if and only if it makes it the internal endomorphisms of `X`. -/
theorem isCompositionRep_iff (H : InternalHom C X X) [m : MonObj H.obj] :
    Canon.IsCompositionRep (representation H) ↔ ∃ E : InternalEnd C X,
      (⟨E.toInternalHom, E.monObj⟩ : Σ H : InternalHom C X X, MonObj H.obj) = ⟨H, m⟩ := by
  rw [isCompositionRep_iff_eq]
  constructor
  · intro h
    exact ⟨internalEnd (representation H), Sigma.ext rfl (heq_of_eq h.symm)⟩
  · rintro ⟨E, h⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    exact (eq_of_heq h).symm.trans (monObj_eq E)

/-- **The algebra of internal endomorphisms.**  An algebra is that of composition on `Hom(X, X)` if
and only if it is the algebra of the internal endomorphisms of `X`. -/
theorem isCompositionAlgebra_iff (X : M) (A : C) [MonObj A] :
    Canon.IsCompositionAlgebra X A ↔ ∃ E : InternalEnd C X, (⟨E.obj⟩ : Mon C) = ⟨A⟩ := by
  constructor
  · rintro ⟨e, he⟩
    obtain rfl := (isCompositionRep_iff_eq e).1 he
    exact ⟨internalEnd e, rfl⟩
  · rintro ⟨E, h⟩
    obtain ⟨rfl, h⟩ := Mon.mk.inj h
    obtain rfl := eq_of_heq h
    exact ⟨representation E.toInternalHom, (isCompositionRep_iff_eq _).2 (monObj_eq E)⟩

end Published3.Links.InternalEndAlgebra
