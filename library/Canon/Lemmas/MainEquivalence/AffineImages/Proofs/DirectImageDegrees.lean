import Canon.Lemmas.MainEquivalence.AffineImages.Proofs.LeftExact
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.AffineSpaceDirectImage

/-!
# Degrees of direct images along affine spaces

Let `S` be a polynomial ring in `d` variables over a smooth algebra `R` over a field of
characteristic zero. The direct image to `R` of a complex in degrees at most `a` lies in degrees at
most `a + d`. If it is, up to a shift by `2 d`, the direct image with compact support, and the
complex lies in degrees at least `a`, then the direct image lies in degrees at least `a + d`.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isLE_directImage`
* `SatakeTheory.CoarseFunctor.Joint.isGE_directImage`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry

/-- Iterated cones of endomorphisms keep upper bounds. -/
theorem CochainComplex.isStrictlyLE_iteratedCone {C : Type*} [Category* C] [Abelian C] (a : ℤ) :
    ∀ (n : ℕ) (L : CochainComplex C ℤ) (f : Fin n → (L ⟶ L)) (h : ∀ i j, f i ≫ f j = f j ≫ f i)
      [L.IsStrictlyLE a], (iteratedCone n L f h).IsStrictlyLE a
  | 0, _, _, _, h => h
  | n + 1, L, f, _, _ =>
    have : (mappingCone (f 0)).IsStrictlyLE a := (isStrictlyLE_iff _ _).2 fun i hi =>
      HomologicalComplex.homotopyCofiber.isZero_X (f 0) i (L.isZero_of_isStrictlyLE a i)
        fun j hj => L.isZero_of_isStrictlyLE a j (by simp only [ComplexShape.up_Rel] at hj; lia)
    isStrictlyLE_iteratedCone a n _ _ _

namespace SatakeTheory.CoarseFunctor.Joint

variable {k R S : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing S] [Algebra k S] {ι : Type*} [Finite ι]
  {f : R →ₐ[k] S} (e : MvPolynomial ι R ≃ₐ[k] S) (he : ∀ r, e (MvPolynomial.C r) = f r)
  {M : DerivedCategory (ModuleCat.{u} (differentialOperators k S))} {a : ℤ}

include he

/-- **Direct images along affine spaces** raise upper bounds by at most the number of variables. -/
theorem isLE_directImage (hM : M.IsLE a) : ((directImage f).obj M).IsLE (a + Nat.card ι) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let n := Nat.card ι
  let e' : MvPolynomial (Fin n) R ≃ₐ[R] S :=
    (MvPolynomial.renameEquiv R (Finite.equivFin ι).symm).trans
      (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) he)
  let b := (MvPolynomial.basisMonomials (Fin n) R).map e'.toLinearEquiv
  have hb : IsMonomialBasis b := ⟨by simp [b], fun m m' => by
    simp [b, ← map_mul, MvPolynomial.monomial_mul]⟩
  let D (i : Fin n) : Derivation R S S :=
    Derivation.mk' (e'.toLinearMap ∘ₗ (MvPolynomial.pderiv i).toLinearMap ∘ₗ
      e'.symm.toLinearMap) fun x y => by simp
  have hD (i j) : D i (b (.single j 1)) = if i = j then 1 else 0 := by
    have h : b (.single j 1) = e' (MvPolynomial.X j) := by simp [b, MvPolynomial.X]
    have h' : D i (e' (MvPolynomial.X j)) = e' (MvPolynomial.pderiv i (MvPolynomial.X j)) :=
      congrArg (fun x => e' (MvPolynomial.pderiv i x)) (e'.symm_apply_apply _)
    rw [h, h', MvPolynomial.pderiv_X, Pi.single_apply, apply_ite e', map_one, map_zero]
    simp only [eq_comm]
  obtain ⟨i⟩ := hb.nonempty_directImage_iso_koszul (k := k) n hD (f := f) fun _ => rfl
  obtain ⟨K, hK, ⟨j⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE M a
  let t := DerivedCategory.TStructure.t (C := ModuleCat.{u} (differentialOperators k R))
  have : ((hb.deRham k hD).obj K).IsStrictlyLE a :=
    CochainComplex.isStrictlyLE_iteratedCone a n _ _ _
  have : t.IsLE ((hb.deRham k hD ⋙ DerivedCategory.Q).obj K) a :=
    (DerivedCategory.isLE_Q_obj_iff ((hb.deRham k hD).obj K) a).2 inferInstance
  have h : t.IsLE (((directImage f).obj M)⟦(n : ℤ)⟧) a :=
    t.isLE_of_iso ((i.app K).symm ≪≫ (shiftFunctor _ _).mapIso ((directImage f).mapIso j.symm)) a
  exact (t.isLE_shift_iff _ _ _ _ (add_comm _ _)).1 h

/-- **Direct images along affine spaces** raise lower bounds by the number of variables, if they are
direct images with compact support. -/
theorem isGE_directImage
    {η : M ⟶ (derivedPullback f).obj (((directImage f).obj M)⟦(2 * Nat.card ι : ℤ)⟧)}
    (hη : (derivedPullback f).IsUniversalArrowTo η) (hM : M.IsGE a) :
    ((directImage f).obj M).IsGE (a + Nat.card ι) :=
  (DerivedCategory.TStructure.t.isGE_shift_iff _ _ _ _ (by ring)).1
    (isGE_of_derivedPullback e he hη (a := a))

end SatakeTheory.CoarseFunctor.Joint

end
