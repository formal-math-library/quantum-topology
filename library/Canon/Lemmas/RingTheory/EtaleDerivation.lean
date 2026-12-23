/-
Derivations of étale algebras.
-/
import Canon.Lemmas.RingTheory.Connections
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Unramified.Basic

/-!
# Derivations of étale algebras

A derivation of an algebra has exactly one extension to a formally étale algebra over it.

## Main definitions

* `Derivation.etaleExtension`: the extension.

## Main results

* `Derivation.eq_of_formallyUnramified`: the uniqueness.
-/

noncomputable section

namespace Derivation

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B]

omit [Algebra k A] [IsScalarTower k A B] in
/-- Derivations of a formally unramified algebra with the same values on the base are equal. -/
theorem eq_of_formallyUnramified [Algebra.FormallyUnramified A B] {M : Type*} [AddCommGroup M]
    [Module k M] [Module B M] [IsScalarTower k B M] {D D' : Derivation k B M}
    (h : ∀ a : A, D (algebraMap A B a) = D' (algebraMap A B a)) : D = D' := by
  let _ := Module.compHom M (algebraMap A B)
  have : IsScalarTower A B M := .of_algebraMap_smul fun _ _ ↦ rfl
  let E : Derivation A B M := Derivation.mk'
    { toFun b := D b - D' b
      map_add' b c := by simp only [map_add]; abel
      map_smul' a b := by
        rw [Algebra.smul_def, leibniz, leibniz, h, RingHom.id_apply,
          ← algebraMap_smul B a (D b - D' b), smul_sub]
        abel }
    fun b c ↦ by
      change D (b * c) - D' (b * c) = b • (D c - D' c) + c • (D b - D' b)
      simp only [leibniz, smul_sub]
      abel
  have h0 : E = 0 := by
    rw [← E.liftKaehlerDifferential_comp]
    have : E.liftKaehlerDifferential = 0 := LinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    rw [this]
    rfl
  exact ext fun b ↦ sub_eq_zero.1 (congr_fun h0 b)

variable (B) [Algebra.FormallyEtale A B]

/-- The extension of a derivation to a formally étale algebra, as a derivation. -/
private theorem exists_extension (D : Derivation k A A) : ∃ D' : Derivation k B B,
    ∀ a, D' (algebraMap A B a) = algebraMap A B (D a) :=
  Algebra.FormallySmooth.exists_derivation ((Algebra.linearMap A B).compDer D)

/-- The extension of derivations to a formally étale algebra. -/
def etaleExtension : Derivation k A A →ₗ[k] Derivation k B B where
  toFun D := (exists_extension B D).choose
  map_add' D E := eq_of_formallyUnramified (A := A) fun a ↦ by
    rw [(exists_extension B (D + E)).choose_spec, add_apply, add_apply, map_add,
      (exists_extension B D).choose_spec, (exists_extension B E).choose_spec]
  map_smul' c D := eq_of_formallyUnramified (A := A) fun a ↦ by
    rw [(exists_extension B (c • D)).choose_spec, RingHom.id_apply, smul_apply, smul_apply,
      (exists_extension B D).choose_spec]
    exact (Algebra.linearMap A B).map_smul_of_tower c (D a)

@[simp]
theorem etaleExtension_algebraMap (D : Derivation k A A) (a : A) :
    etaleExtension B D (algebraMap A B a) = algebraMap A B (D a) :=
  (exists_extension B D).choose_spec a

variable {B}

/-- The extension is unique. -/
theorem etaleExtension_eq {D : Derivation k A A} {D' : Derivation k B B}
    (h : ∀ a, D' (algebraMap A B a) = algebraMap A B (D a)) : etaleExtension B D = D' :=
  eq_of_formallyUnramified (A := A) fun a ↦ by rw [etaleExtension_algebraMap, h]

/-- Extensions in two steps. -/
theorem etaleExtension_apply_algebraMap {C : Type*} [CommRing C] [Algebra k C] [Algebra A C]
    [Algebra B C] [IsScalarTower k A C] [IsScalarTower k B C] [IsScalarTower A B C]
    [Algebra.FormallyEtale A C] [Algebra.FormallyEtale B C] (D : Derivation k A A) (b : B) :
    etaleExtension C D (algebraMap B C b) = algebraMap B C (etaleExtension B D b) := by
  rw [etaleExtension_eq (D' := etaleExtension C (etaleExtension B D)) fun a ↦ by
    simp only [IsScalarTower.algebraMap_apply A B C, etaleExtension_algebraMap],
    etaleExtension_algebraMap]

/-- The extension vanishes at a point above a zero of the derivation. -/
theorem apply_etaleExtension_eq_zero {D : Derivation k A A} {p : B →ₐ[k] k}
    (h : ∀ a, p (algebraMap A B (D a)) = 0) (b : B) : p (etaleExtension B D b) = 0 := by
  let _ := Module.compHom k p.toRingHom
  have : IsScalarTower k B k := ⟨fun a b c ↦ by
    change p (a • b) * c = a * (p b * c)
    rw [_root_.map_smul, smul_eq_mul, mul_assoc]⟩
  let P : B →ₗ[B] k := { p.toRingHom with map_smul' := map_mul p }
  refine congr_fun (eq_of_formallyUnramified (A := A) (D := P.compDer (etaleExtension B D))
    (D' := 0) fun a ↦ ?_) b
  change p (etaleExtension B D (algebraMap A B a)) = 0
  rw [etaleExtension_algebraMap, h]

end Derivation

end
