import Canon.Lemmas.ClassicalLanglands.LocalFrame.AdaptedSupport
import Canon.Lemmas.ClassicalLanglands.LocalFrame.OperatorProduct
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Slice
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferPresentation
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Transfer
import Mathlib.RingTheory.Kaehler.JacobiZariski

/-!
# Coordinates along smooth maps

Coordinates of an algebra `A` over `k` and of a smooth algebra `B` over `A` are together coordinates
of `B` over `k`.  So near each prime a smooth algebra over a smooth algebra `S` has coordinates over
`k` some of whose derivations form a frame of the derivations over `S`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Spencer.compCoordinates`: composition of coordinate systems.
* `SatakeTheory.CoarseFunctor.Spencer.exists_relative_coordinates`: coordinates near a prime.
-/

universe u

noncomputable section

open DerivedGeometry DerivedGeometry.SmoothCrystals KaehlerDifferential
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor.Spencer

section Composition

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra A B]
  [Algebra k B] [IsScalarTower k A B] {ι κ : Type*}

/-- Differentials pulled back to a formally smooth algebra stay independent. -/
theorem injective_mapBaseChange [Algebra.FormallySmooth A B] :
    Function.Injective (mapBaseChange k A B) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k A B x).1 hx
  rw [Subsingleton.elim y 0, map_zero]

variable (c : CoordinateSystem k A ι) (d : CoordinateSystem A B κ)

/-- The differentials of the coordinates over `k` split those over `A`. -/
theorem map_comp_constr_D :
    KaehlerDifferential.map k A B B ∘ₗ d.basis.constr B (fun j => D k B (d.coord j)) =
      LinearMap.id :=
  d.basis.ext fun j => by
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, map_D, LinearMap.id_apply, d.basis_apply]
    rfl

/-- Coordinates of `A` over `k` and of a smooth algebra `B` over `A` are together coordinates of `B`
over `k`. -/
def compCoordinates [Algebra.FormallySmooth A B] : CoordinateSystem k B (ι ⊕ κ) where
  coord := Sum.elim (fun i => algebraMap A B (c.coord i)) d.coord
  basis := ((c.basis.baseChange B).prod d.basis).map
    ((exact_mapBaseChange_map k A B).splitSurjectiveEquiv injective_mapBaseChange
      ⟨_, map_comp_constr_D d⟩).1.symm
  basis_apply i := by
    rw [Module.Basis.map_apply]
    rcases i with i | j
    · rw [Module.Basis.prod_apply, Sum.elim_inl]
      change (mapBaseChange k A B ∘ₗ LinearMap.fst B (B ⊗[A] Ω[A⁄k]) Ω[B⁄A] +
        d.basis.constr B (fun j => D k B (d.coord j)) ∘ₗ LinearMap.snd B (B ⊗[A] Ω[A⁄k]) Ω[B⁄A])
        (c.basis.baseChange B i, 0) = _
      simp [c.basis_apply]
    · rw [Module.Basis.prod_apply, Sum.elim_inr]
      change (mapBaseChange k A B ∘ₗ LinearMap.fst B (B ⊗[A] Ω[A⁄k]) Ω[B⁄A] +
        d.basis.constr B (fun j => D k B (d.coord j)) ∘ₗ LinearMap.snd B (B ⊗[A] Ω[A⁄k]) Ω[B⁄A])
        (0, d.basis j) = _
      simp

/-- The derivations over `A` are coordinate derivations over `k`. -/
theorem deriv_compCoordinates_inr [Algebra.FormallySmooth A B] (j : κ) (b : B) :
    (compCoordinates c d).deriv (.inr j) b = d.deriv j b := by
  classical
  have h : (compCoordinates c d).deriv (.inr j) = (d.deriv j).restrictScalars k :=
    (compCoordinates c d).derivation_ext fun i => by
      rw [CoordinateSystem.deriv_coord]
      rcases i with i | i
      · exact (if_neg Sum.inr_ne_inl).trans ((d.deriv j).map_algebraMap _).symm
      · refine Eq.trans ?_ (d.deriv_coord j i).symm
        simp
  rw [h]
  rfl

/-- Coordinates stay coordinates over an unramified extension of the base. -/
def changeBase {A' : Type*} [CommRing A'] [Algebra A A'] [Algebra A' B] [IsScalarTower A A' B]
    [Algebra.FormallyUnramified A A'] : CoordinateSystem A' B κ where
  coord := d.coord
  basis := d.basis.map (LinearEquiv.ofBijective (KaehlerDifferential.map A A' B B)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨y, rfl⟩ := (exact_mapBaseChange_map A A' B x).1 hx
      rw [Subsingleton.elim y 0, map_zero], KaehlerDifferential.map_surjective A A' B⟩)
  basis_apply i := by
    rw [Module.Basis.map_apply, d.basis_apply]
    exact map_D A A' B B _

/-- The coordinate derivations do not depend on the base. -/
theorem deriv_changeBase {A' : Type*} [CommRing A'] [Algebra A A'] [Algebra A' B]
    [IsScalarTower A A' B] [Algebra.FormallyUnramified A A'] (j : κ) (b : B) :
    (changeBase d (A' := A')).deriv j b = d.deriv j b := by
  classical
  have h : ((changeBase d (A' := A')).deriv j).restrictScalars A = d.deriv j :=
    d.derivation_ext fun i => by
      rw [d.deriv_coord]
      exact (changeBase d (A' := A')).deriv_coord j i
  rw [← h]
  rfl

end Composition

/-- A polynomial that vanishes with some variables set to zero is a combination of them. -/
theorem exists_sum_mul_X_inr {B ι κ : Type*} [CommRing B] [Fintype κ] {q : MvPolynomial (ι ⊕ κ) B}
    (hq : MvPolynomial.aeval (Sum.elim MvPolynomial.X fun _ => (0 : MvPolynomial ι B)) q = 0) :
    ∃ p : κ → MvPolynomial (ι ⊕ κ) B, ∑ j, p j * MvPolynomial.X (.inr j) = q := by
  let I : Ideal (MvPolynomial (ι ⊕ κ) B) :=
    Ideal.span (Set.range fun j => MvPolynomial.X (.inr j))
  have h : Ideal.Quotient.mkₐ B I = (Ideal.Quotient.mkₐ B I).comp ((MvPolynomial.rename .inl).comp
      (MvPolynomial.aeval (Sum.elim MvPolynomial.X fun _ => (0 : MvPolynomial ι B)))) :=
    MvPolynomial.algHom_ext fun i => by
      rcases i with i | j
      · simp
      · have hj : (MvPolynomial.X (.inr j) : MvPolynomial (ι ⊕ κ) B) ∈ I :=
          Ideal.subset_span ⟨j, rfl⟩
        simpa using Ideal.Quotient.eq_zero_iff_mem.2 hj
  have hqI : q ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 <|
    (DFunLike.congr_fun h q).trans <| by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hq, map_zero, map_zero]
  exact (Submodule.mem_span_range_iff_exists_fun _).1 hqI

section Local

variable {k S C : Type u} [Field k] [CharZero k] [CommRing S] [Algebra k S] [Algebra.Smooth k S]
  [CommRing C] [Algebra k C] [Algebra S C] [Algebra.Smooth S C]

/-- **Coordinates along a smooth map.**  Near each prime a smooth algebra over `S` has coordinates
`d` over `S`, whose derivations are some of the coordinate derivations over `k`; the operators that
vanish on `S` are the left ideal of these derivations. -/
theorem exists_relative_coordinates (p : Ideal C) [p.IsPrime] :
    ∃ f ∉ p, ∀ (B : Type u) [CommRing B] [Algebra C B] [Algebra k B] [Algebra S B]
      [IsScalarTower k C B] [IsScalarTower S C B] [IsScalarTower k S B] [IsLocalization.Away f B],
      ∃ (r n : ℕ) (d : CoordinateSystem S B (Fin r)) (c : CoordinateSystem k B (Fin n))
        (e : Fin r → Fin n), Function.Injective e ∧ (∀ l b, c.deriv (e l) b = d.deriv l b) ∧
        ∀ P : differentialOperators k B, (∀ s : S, P.1 (algebraMap S B s) = 0) →
          ∃ Q : Fin r → differentialOperators k B, P = ∑ l, Q l * c.derivOperator (e l) := by
  obtain ⟨f, hf, Hf⟩ := exists_coordinateSystem_away (k := S) p
  obtain ⟨g, hg, Hg⟩ := exists_coordinateSystem_away (k := k) (p.comap (algebraMap S C))
  refine ⟨f * algebraMap S C g, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hf hg,
    fun B _ _ _ _ _ _ _ _ => ?_⟩
  -- the coordinates over `S`
  let C₁ := Localization.Away f
  let : Algebra C₁ B := (IsLocalization.Away.lift (S := C₁) f (g := algebraMap C B)
    (IsLocalization.Away.isUnit_of_dvd (f * algebraMap S C g) (dvd_mul_right _ _))).toAlgebra
  have : IsScalarTower C C₁ B := .of_algebraMap_eq fun a =>
    (IsLocalization.Away.lift_eq (S := C₁) f (g := algebraMap C B) _ a).symm
  have : IsScalarTower S C₁ B := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply S C B, IsScalarTower.algebraMap_apply C C₁ B,
      ← IsScalarTower.algebraMap_apply S C C₁]
  have : IsLocalization.Away (algebraMap C C₁ (algebraMap S C g)) B :=
    IsLocalization.Away.away_algebraMap_of_mul f _
  obtain ⟨r, ⟨d₁⟩⟩ := Hf C₁
  let d := d₁.localization (Submonoid.powers (algebraMap C C₁ (algebraMap S C g))) B
  -- the coordinates of the base
  let S' := Localization.Away g
  let : Algebra S' B := (IsLocalization.Away.lift (S := S') g (g := algebraMap S B) (by
    rw [IsScalarTower.algebraMap_apply S C B]
    exact IsLocalization.Away.isUnit_of_dvd (f * algebraMap S C g) (dvd_mul_left _ _))).toAlgebra
  have : IsScalarTower S S' B := .of_algebraMap_eq fun a =>
    (IsLocalization.Away.lift_eq (S := S') g (g := algebraMap S B) _ a).symm
  have : IsScalarTower k S' B := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k S B, IsScalarTower.algebraMap_apply S S' B,
      ← IsScalarTower.algebraMap_apply k S S']
  obtain ⟨m, ⟨c₁⟩⟩ := Hg S'
  have : Algebra.FormallyEtale S S' := .of_isLocalization (Submonoid.powers g)
  have : Algebra.FormallySmooth C B :=
    .of_isLocalization (Submonoid.powers (f * algebraMap S C g))
  have : Algebra.FormallySmooth S B := .comp S C B
  have : Algebra.FormallySmooth S' B := .localization_base (Submonoid.powers g)
  let c₂ := compCoordinates c₁ (changeBase (A' := S') d)
  refine ⟨r, m + r, d, c₂.reindex finSumFinEquiv, fun l => finSumFinEquiv (.inr l),
    fun l l' h => Sum.inr_injective (finSumFinEquiv.injective h), fun l b => ?_, fun P hP => ?_⟩
  · rw [CoordinateSystem.deriv_reindex, Equiv.symm_apply_apply, deriv_compCoordinates_inr,
      deriv_changeBase]
  · obtain ⟨q, hq⟩ := c₂.mem_differentialOperators_iff.1 P.2
    have h : c₂.operator q ∘ₗ (IsScalarTower.toAlgHom k S' B).toLinearMap = 0 := by
      rw [hq]
      refine (restrictOperator_bijOn_operators (k := k) (R := S) (S := S') (N := B)).injOn
        (comp_algebraMap_mem_operators ((mem_operators k B B).2 P.2)) (zero_mem _)
        (LinearMap.ext fun s => ?_)
      exact (congrArg P.1 (IsScalarTower.algebraMap_apply S S' B s).symm).trans (hP s)
    obtain ⟨Q, hQ⟩ := exists_sum_mul_X_inr
      ((c₁.operator_comp_eq_zero_iff B c₂ (fun _ => rfl) q).1 h)
    refine ⟨fun l => ⟨c₂.operator (Q l), c₂.mem_differentialOperators_iff.2 ⟨_, rfl⟩⟩,
      Subtype.ext ?_⟩
    rw [← hq, ← hQ, map_sum, AddSubmonoidClass.coe_finsetSum]
    simp only [CoordinateSystem.operator_mul_X]
    refine Finset.sum_congr rfl fun l _ => congrArg (c₂.operator (Q l) * ·)
      (LinearMap.ext fun b => ?_)
    change c₂.deriv (.inr l) b = (c₂.reindex finSumFinEquiv).deriv (finSumFinEquiv (.inr l)) b
    rw [CoordinateSystem.deriv_reindex, Equiv.symm_apply_apply]

end Local

end SatakeTheory.CoarseFunctor.Spencer
