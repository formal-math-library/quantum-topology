import Canon.Lemmas.LanglandsStatement.Semipurity.AffineSpaceSupport
import Canon.Lemmas.SatakeTheory.OperatorRings
import Canon.Lemmas.SatakeTheory.SchubertCells.CoregularExt

/-!
# De Rham cohomology with supports in a cell

Let `U` be an affine open whose coordinates identify its functions with polynomials and `Y` the
linear subspace where `m` of them vanish, as a cell of a Schubert variety is in a suitable chart.
Then `Ext^q(O_Y, O)` vanishes above twice the codimension: the derivations along the cell act
onto the polynomials in its coordinates, so only the `m` transversal directions can raise degrees.
Together with semipurity, the cell has one class, in degree `2 m`.

## Main results

* `SatakeTheory.exists_pderiv_eq_of_pderiv_eq_zero`: integration in one variable.
* `SatakeTheory.subsingleton_ext_cell_of_gt`: vanishing above twice the codimension.
* `SatakeTheory.subsingleton_ext_cell_of_ne`: the cell has classes in degree `2 m` only.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement Monodromic Semipurity

open scoped ModuleCat

noncomputable section

namespace SatakeTheory

/-- A polynomial is the derivative in one variable of one killed by every other derivation that
kills it. -/
theorem exists_pderiv_eq_of_pderiv_eq_zero {k ι : Type*} [Field k] [CharZero k] (l : ι)
    (p : MvPolynomial ι k) :
    ∃ q, MvPolynomial.pderiv l q = p ∧
      ∀ i, i ≠ l → MvPolynomial.pderiv i p = 0 → MvPolynomial.pderiv i q = 0 := by
  classical
  refine ⟨∑ m ∈ p.support, MvPolynomial.monomial (m + Finsupp.single l 1)
    (p.coeff m / (m l + 1 : ℕ)), ?_, fun i hi hp => ?_⟩
  · conv_rhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.pderiv_monomial, add_tsub_cancel_right, Finsupp.add_apply,
      Finsupp.single_eq_same, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]
  · rw [map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmi : m i = 0 := by
      by_contra h0
      have hsplit : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0))
      have h := congrArg (MvPolynomial.coeff (m - Finsupp.single i 1)) hp
      rw [MvPolynomial.coeff_pderiv, hsplit, MvPolynomial.coeff_zero] at h
      rcases mul_eq_zero.1 h with h | h
      · exact MvPolynomial.mem_support_iff.1 hm h
      · exact Nat.cast_add_one_ne_zero _ h
    rw [MvPolynomial.pderiv_monomial, Finsupp.add_apply, Finsupp.single_eq_of_ne hi, hmi,
      add_zero, Nat.cast_zero, mul_zero, map_zero]

section Frame

variable {k R D : Type u} [CommRing R] {n m : ℕ} [Field k] [CharZero k] [Ring D] [Algebra k D]
  [HasExt.{u} (ModuleCat.{u} D)]
  (e : Fin m ↪ Fin n) {ψ : R →+* D} {δ : Fin n → D}
  (hΦ : ∃ Φ : DifferentialFrame R D n, (∀ a, Φ.coeff a = ψ a) ∧ ∀ i, Φ.op i = δ i)
  {φ : WeylAlgebra k (Fin n) →+* D} (hφ : ∀ i, φ (WeylAlgebra.D i) = δ i)
  {N : ModuleCat.{u} D} {ν : N} (hν : Function.Bijective fun r : R => ψ r • ν)
  (hν0 : ∀ i, δ i • ν = 0) {L : ModuleCat.{u} D}

include hΦ hφ hν hν0 in
/-- Over a ring with a differential frame the trivial connection has no extensions of degree above
`m` by a module that is the standard module of the coordinates other than `m` chosen ones. -/
theorem subsingleton_ext_of_standardModule
    (hL : Nonempty (Weyl.standardModule (k := k) (freeCoordinates e) ≅
      (ModuleCat.restrictScalars φ).obj L)) {i : ℕ} (hi : m < i) :
    Subsingleton (Ext.{u} N L i) := by
  classical
  obtain ⟨Φ, hψ, hδ⟩ := hΦ
  obtain rfl : Φ.coeff = ψ := RingHom.ext hψ
  obtain rfl : Φ.op = δ := funext hδ
  obtain ⟨F⟩ := hL
  let g := F.toLinearEquiv
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_embedding e
  have hcard : Fintype.card {l // l ∉ Set.range e} = n - m := by
    rw [Fintype.card_subtype_compl, Set.card_range_of_injective e.injective, Fintype.card_fin,
      Fintype.card_fin]
  let e' : Fin (n - m) ↪ Fin n :=
    ((Fintype.equivFinOfCardEq hcard).symm.toEmbedding).trans (Function.Embedding.subtype _)
  obtain ⟨hc, σ, hσ, -⟩ := exists_perm_castLE e'
  have hfree : ∀ l, freeCoordinates e (σ (Fin.castLE hc l)) = true := fun l =>
    (freeCoordinates_eq_true e).2 (hσ l ▸ ((Fintype.equivFinOfCardEq hcard).symm l).2)
  have : Projective (ModuleCat.of D D) :=
    (IsProjective.iff_projective (R := D) _).1 inferInstance
  -- the derivations along the subspace integrate in the standard module
  have hint : ∀ (l : Fin (n - m)) (ℓ : L),
      (∀ i, i < l → Φ.op (σ (Fin.castLE hc i)) • ℓ = 0) →
        ∃ ℓ' : L, (∀ i, i < l → Φ.op (σ (Fin.castLE hc i)) • ℓ' = 0) ∧
          Φ.op (σ (Fin.castLE hc l)) • ℓ' = ℓ := by
    intro l ℓ hℓ
    have hop : ∀ i (p : MvPolynomial (Fin n) k), Φ.op (σ (Fin.castLE hc i)) •
        (show L from g p) = g (MvPolynomial.pderiv (σ (Fin.castLE hc i)) p) := fun i p => by
      have h1 := g.map_smul (WeylAlgebra.D (σ (Fin.castLE hc i))) p
      have h2 : (WeylAlgebra.D (σ (Fin.castLE hc i)) : WeylAlgebra k (Fin n)) •
          (show Weyl.standardModule (k := k) (freeCoordinates e) from p) =
          (MvPolynomial.pderiv (σ (Fin.castLE hc i)) p : MvPolynomial (Fin n) k) := by
        change Weyl.standardAction _ _ p = _
        rw [Weyl.standardAction_D, hfree i]
        rfl
      rw [h2] at h1
      refine Eq.trans ?_ h1.symm
      exact congrArg (· • (show L from g p)) (hφ _).symm
    obtain ⟨p, rfl⟩ := g.surjective ℓ
    obtain ⟨q, hq, hq'⟩ := exists_pderiv_eq_of_pderiv_eq_zero (σ (Fin.castLE hc l))
      (p : MvPolynomial (Fin n) k)
    refine ⟨g q, fun i hi => ?_, (hop l q).trans (congrArg g hq)⟩
    have h := (hop i p).symm.trans (hℓ i hi)
    rw [hop i q, hq' _ (fun h' => hi.ne (Fin.castLE_injective hc (σ.injective h')))
      (g.map_eq_zero_iff.1 h)]
    exact map_zero g
  refine subsingleton_ext_quotient_of_coregular (k := k) (n - m) n hc (fun i => rightMul Φ (σ i))
    (fun i l => rightMul_comm Φ _ _) (toTrivial ν) (isRegularFamily_rightMul Φ hν hν0 σ) L 0
    (fun p hp => ?_) (fun l α hα => ?_) i (by omega)
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
    exact subsingleton_of_forall_eq 0 Ext.eq_zero_of_projective
  · let E := extOperatorsEquiv (k := k) L
    obtain ⟨ℓ', h', hl⟩ := hint l (E α) fun i hi => by
      rw [← extOperatorsEquiv_rightMul, hα i hi, map_zero]
    refine ⟨E.symm ℓ', fun i hi => E.injective ?_, E.injective ?_⟩
    · rw [extOperatorsEquiv_rightMul, E.apply_symm_apply, h' i hi, map_zero]
    · rw [extOperatorsEquiv_rightMul, E.apply_symm_apply, hl]

end Frame

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  (hpoly : Function.Bijective
    (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))
  {m : ℕ} (e : Fin m ↪ Fin n) [IsNoetherianRing Γ(X.left, U)]
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  {Y : Set X.left} (hY : IsLocallyClosed Y)
  (hYeq : Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))))

include hU hpoly hYeq in
/-- The sections of `O` have no extensions of degree above `m` into the local cohomology along a
coordinate subspace of codimension `m` of affine space. -/
theorem subsingleton_ext_sections_of_gt {i : ℕ} (hi : m < i) :
    Subsingleton (Ext.{u} ((sectionsAt U).obj (structureModule X))
      (localExtModule U hY (structureModule X) m) i) := by
  have h : ∀ r : Γ(X.left, U), functionOperators X U r •
      (show (structureModule X).val.obj (op U) from (1 : Γ(X.left, U))) = r := fun r =>
    (functionOperators_smul_self X r 1).trans (mul_one r)
  have hν : Function.Bijective fun r : Γ(X.left, U) => functionOperators X U r •
      (show (sectionsAt U).obj (structureModule X) from (1 : Γ(X.left, U))) :=
    ⟨fun r r' hrr => (h r).symm.trans (hrr.trans (h r')), fun r => ⟨_, h r⟩⟩
  obtain ⟨Φ, hΦ, hδ⟩ := exists_frame_of_eq
    ((rfl : _ = ((differentialOperatorSheaf X).obj.obj (op U)).ring).trans rfl)
    (differentialFrameOn X hU c)
  exact subsingleton_ext_of_standardModule (D := (differentialOperatorSheaf X).obj.obj (op U)) e
    (ψ := functionOperators X U) (δ := coordinateOperator X hU c)
    ⟨Φ, fun a => (hΦ a).trans (coe_differentialFrameOn_coeff X hU c a), hδ⟩
    (chartWeylHom_D X hU c) hν (fun i => coordinateOperator_one X hU c i)
    (exists_standardModule_equiv hU c hpoly e hY hYeq) hi

variable [Smooth X.hom]

include hU hpoly hYeq in
/-- De Rham cohomology with supports in a coordinate subspace of codimension `m` of affine space
vanishes above degree `2 m`. -/
theorem subsingleton_ext_cell_of_gt {q : ℕ} (hq : 2 * m < q) :
    Subsingleton (Ext.{u} ((extendByZero hY).obj (structureModule X)) (structureModule X) q) := by
  have := isNoetherianRing_differentialOperatorsOn U hU c
  have hgen := (exists_coordinateSocle_structureModule X hU c e hY hYeq).1.subsingleton
  have hYU : Y ⊆ U := hYeq ▸ Set.sdiff_subset
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ q by omega)
  obtain ⟨E⟩ := (chartConcentration U hY (structureModule X) m hU hYU hgen).nonempty_linearEquiv i _
    (isChartModule_structureModule hU)
  have := subsingleton_ext_sections_of_gt hU c hpoly e hY hYeq (i := i) (by omega)
  exact E.toEquiv.subsingleton

include hU hpoly hYeq in
/-- A coordinate subspace of affine space of codimension `m` has classes in degree `2 m` only. -/
theorem subsingleton_ext_cell_of_ne {q : ℕ} (hq : q ≠ 2 * m) :
    Subsingleton (Ext.{u} ((extendByZero hY).obj (structureModule X)) (structureModule X) q) :=
  hq.lt_or_gt.elim (subsingleton_ext_coordinateSubspace hU c e hY hYeq)
    (subsingleton_ext_cell_of_gt hU c hpoly e hY hYeq)

end SatakeTheory
