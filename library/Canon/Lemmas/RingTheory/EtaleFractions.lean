/-
Rings of fractions of étale algebras in a field.
-/
import Canon.Lemmas.RingTheory.EssSmooth

/-!
# Fractions of étale algebras in a field

* `Algebra.FormallyEtale.of_forall_exists_mul_eq`: a ring of fractions of the image of an étale
  algebra in a field is étale.
* `Algebra.FormallyEtale.of_adjoin`: the same for the ring that an étale algebra over a subring and
  fractions of the base generate.
-/

open scoped TensorProduct

namespace Algebra.FormallyEtale

/-- A ring of fractions of the image of an étale algebra in a field is étale. -/
theorem of_forall_exists_mul_eq (k : Type*) {O B T L : Type*} [Field k] [CommRing O] [Algebra k O]
    [EssFiniteType k O] [FormallySmooth k O] [CommRing B] [Algebra O B] [EssFiniteType O B]
    [FormallyEtale O B] [CommRing T] [Algebra O T] [Field L] [Algebra T L] [FaithfulSMul T L]
    [Algebra O L] [IsScalarTower O T L] [FaithfulSMul O L] (f : B →ₐ[O] T)
    (h : ∀ y : T, ∃ u v, IsUnit (f v) ∧ y * f v = f u) : FormallyEtale O T := by
  have hTL : Function.Injective (algebraMap T L) := FaithfulSMul.algebraMap_injective T L
  let i : T →ₐ[O] L := IsScalarTower.toAlgHom O T L
  have h1 : FormallyEtale O (i.comp f).range := FormallyEtale.range k (i.comp f)
  let e : f.range ≃ₐ[O] (i.comp f).range := (f.range.equivMapOfInjective i hTL).trans
    (Subalgebra.equivOfEq _ _ (AlgHom.range_comp f i).symm)
  have : FormallyEtale O f.range := .of_equiv e.symm
  let M : Submonoid f.range := (IsUnit.submonoid T).comap f.range.val
  have : IsLocalization M T :=
    { map_units y := y.2
      surj y := by
        obtain ⟨u, v, hv, huv⟩ := h y
        exact ⟨(⟨f u, u, rfl⟩, ⟨⟨f v, v, rfl⟩, hv⟩), huv⟩
      exists_of_eq {a b} hab := ⟨1, by rw [Subtype.ext hab]⟩ }
  have : FormallyEtale f.range T := .of_isLocalization M
  exact .comp O f.range T

/-- Let `R` be étale over `H`.  A ring of fractions of what `R` and fractions of `O` generate in a
field is étale over `O`. -/
theorem of_adjoin (k : Type*) {H O R T L σ : Type*} [Field k] [CommRing H] [CommRing O]
    [Algebra k O] [EssFiniteType k O] [FormallySmooth k O] [Algebra H O] [CommRing R] [Algebra H R]
    [FormallyEtale H R] [EssFiniteType H R] [CommRing T] [Algebra H T] [Algebra O T]
    [IsScalarTower H O T] [Algebra R T] [IsScalarTower H R T] [Field L] [Algebra T L]
    [FaithfulSMul T L] [FaithfulSMul O T] {ξ : σ → T}
    (hξ : ∀ p, ∃ u v : O, IsUnit (algebraMap O T v) ∧ ξ p * algebraMap O T v = algebraMap O T u)
    (hT : ∀ y : T, ∃ u ∈ adjoin R (Set.range ξ), ∃ v ∈ adjoin R (Set.range ξ),
      IsUnit v ∧ y * v = u) : FormallyEtale O T := by
  let := ((algebraMap T L).comp (algebraMap O T)).toAlgebra
  have : IsScalarTower O T L := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul O L := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((FaithfulSMul.algebraMap_injective T L).comp (FaithfulSMul.algebraMap_injective O T))
  let f : O ⊗[H] R →ₐ[O] T := TensorProduct.lift (Algebra.ofId O T)
    (IsScalarTower.toAlgHom H R T) fun _ _ => .all _ _
  have hfO (a : O) : f (algebraMap O _ a) = algebraMap O T a := f.commutes a
  have hfR (x : R) : f (1 ⊗ₜ x) = algebraMap R T x := by simp [f]
  have hadj : ∀ y ∈ adjoin R (Set.range ξ), ∃ u v, IsUnit (f v) ∧ y * f v = f u := by
    intro y hy
    induction hy using adjoin_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      obtain ⟨u, v, hv, h⟩ := hξ p
      exact ⟨algebraMap O _ u, algebraMap O _ v, by rwa [hfO], by rw [hfO, hfO, h]⟩
    | algebraMap x => exact ⟨1 ⊗ₜ x, 1, by rw [map_one]; exact isUnit_one, by
        rw [map_one, mul_one, hfR]⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨u, v, hv, h⟩ := hy
      obtain ⟨u', v', hv', h'⟩ := hy'
      refine ⟨u * v' + u' * v, v * v', by rw [map_mul]; exact hv.mul hv', ?_⟩
      rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']
      ring
    | mul y y' _ _ hy hy' =>
      obtain ⟨u, v, hv, h⟩ := hy
      obtain ⟨u', v', hv', h'⟩ := hy'
      refine ⟨u * u', v * v', by rw [map_mul]; exact hv.mul hv', ?_⟩
      rw [map_mul, map_mul, ← h, ← h']
      ring
  refine .of_forall_exists_mul_eq k (L := L) f fun y => ?_
  obtain ⟨a, ha, s, hs, hs1, hy⟩ := hT y
  obtain ⟨u, v, hv, h⟩ := hadj a ha
  obtain ⟨u', v', hv', h'⟩ := hadj s hs
  refine ⟨u * v', u' * v, ?_, ?_⟩
  · rw [map_mul, ← h']
    exact (hs1.mul hv').mul hv
  · rw [map_mul, map_mul, ← h, ← h', ← hy]
    ring

end Algebra.FormallyEtale
