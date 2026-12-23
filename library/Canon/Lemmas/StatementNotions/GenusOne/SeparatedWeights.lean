/-
The quantum traces tell apart the weights that differ by roots of unity.
-/
import Canon.Lemmas.StatementNotions.GenusOne.AdditiveFunctions
import Canon.Lemmas.StatementNotions.GenusOne.FaithfulVerma
import Canon.Lemmas.StatementNotions.GenusOne.FixedFunctional
import Canon.Lemmas.StatementNotions.GenusOne.HighestTrace
import Canon.Lemmas.StatementNotions.GenusOne.InvariantRoots
import Canon.Lemmas.StatementNotions.GenusOne.WeightAction

/-!
# Weights that the quantum traces tell apart

A generic point `c` of the torus of `U`, with values in a domain `A`, has finitely many multiples by
`l`-th roots of unity.  The quantum traces of the double braiding take different values at the
highest vectors of these weights, since invariant functions tell apart the orbits of the Weyl group.
So baby Verma modules over `A` are faithful up to torsion over the centre of the quantum group.

## Main results

* `StatementNotions.GenusOne.exists_finsum_finrank_weight_ne`: the values differ.
* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_smul_sum_tmul_eq_zero`: the faithfulness.
-/

open Module Multiplicative

noncomputable section

namespace StatementNotions.GenusOne

open ChainFactorization QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- **Quantum traces tell weights apart**: two different multiples of a generic weight `c` by `l`-th
roots of unity give different values to some object. -/
theorem exists_finsum_finrank_weight_ne (G : ReductiveDatum I Λ) {q : ℂˣ} {A : Type*} [CommRing A]
    [IsDomain A] [Algebra ℂ A] (μ : Λ →+ ℤ) {l : ℕ} (hl : Odd l) (hq : q ^ l = 1)
    {c : Multiplicative Λ →* A} (hc : ∀ x ≠ 0, Transcendental ℂ (c (.ofAdd x)))
    {ε ε' : Multiplicative Λ →* ℂˣ} (hε : ε ^ l = 1) (hε' : ε' ^ l = 1) (hne : ε ≠ ε') :
    ∃ V : FreeLusztigRep G ℂ q,
      ∑ᶠ x, algebraMap ℂ A (finrank ℂ (V.obj.weight x) * (q ^ (-μ x) : ℂˣ)) *
          ((algebraMap ℂ A : ℂ →* A).comp ((Units.coeHom ℂ).comp ε) * c) (.ofAdd (-(2 • x))) ≠
        ∑ᶠ x, algebraMap ℂ A (finrank ℂ (V.obj.weight x) * (q ^ (-μ x) : ℂˣ)) *
          ((algebraMap ℂ A : ℂ →* A).comp ((Units.coeHom ℂ).comp ε') * c) (.ofAdd (-(2 • x))) := by
  classical
  by_contra! h
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  have := finite_closure_reflection (P := FurtherNotions.QuantumGroup.ReductiveDatum.rootDatum G)
  let κ := FractionRing A
  obtain ⟨f, hf⟩ : ∃ f : (Multiplicative Λ →* ℂˣ) → Multiplicative Λ →* A, ∀ ε x,
      f ε (.ofAdd x) = algebraMap ℂ A (q ^ (-μ x) : ℂˣ) *
        (algebraMap ℂ A (ε (.ofAdd (-(2 • x)))) * c (.ofAdd (-(2 • x)))) :=
    ⟨fun ε => (algebraMap ℂ A : ℂ →* A).comp
        ((Units.coeHom ℂ).comp ((zpowersHom ℂˣ q).comp (AddMonoidHom.toMultiplicative (-μ)))) *
      ((algebraMap ℂ A : ℂ →* A).comp ((Units.coeHom ℂ).comp ε) * c).comp
        (AddMonoidHom.toMultiplicative (-(2 • AddMonoidHom.id Λ))), fun ε x => rfl⟩
  let pt (ε : Multiplicative Λ →* ℂˣ) : Multiplicative Λ →* κˣ :=
    ((algebraMap A κ : A →* κ).comp (f ε)).toHomUnits
  have hval (ε : Multiplicative Λ →* ℂˣ) (V : FreeLusztigRep G ℂ q) :
      AddMonoidAlgebra.lift ℂ κ Λ ((Units.coeHom κ).comp (pt ε)) (repCharacter V) =
        algebraMap A κ (∑ᶠ x, algebraMap ℂ A (finrank ℂ (V.obj.weight x) * (q ^ (-μ x) : ℂˣ)) *
          ((algebraMap ℂ A : ℂ →* A).comp ((Units.coeHom ℂ).comp ε) * c)
            (.ofAdd (-(2 • x)))) := by
    rw [finsum_eq_sum_of_support_subset (s := (repCharacter V).coeff.support) _ fun x hx => ?_,
      map_sum, AddMonoidAlgebra.lift_apply]
    · refine Finset.sum_congr rfl fun x _ => ?_
      change (finrank ℂ (V.obj.weight x) : ℂ) • algebraMap A κ (f ε (.ofAdd x)) = _
      rw [hf, Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ A κ, ← map_mul, ← mul_assoc,
        ← map_mul]
      rfl
    · rw [Finset.mem_coe, Finsupp.mem_support_iff, coeff_repCharacter]
      intro h0
      rw [Function.mem_support, h0, zero_mul, map_zero, zero_mul] at hx
      exact hx rfl
  obtain ⟨w, hw, hw'⟩ := exists_movePoint_eq_of_lift (k := ℂ) (M := κ) (W := Subgroup.closure
    (Set.range (FurtherNotions.QuantumGroup.ReductiveDatum.rootDatum G).reflection))
    (c := pt ε) (d := pt ε') fun f hf => by
      refine LinearMap.eqOn_span' (f := (AddMonoidAlgebra.lift ℂ κ Λ
        ((Units.coeHom κ).comp (pt ε))).toLinearMap) (g := (AddMonoidAlgebra.lift ℂ κ Λ
        ((Units.coeHom κ).comp (pt ε'))).toLinearMap) ?_
        (mem_span_repCharacter q (mem_torusInvariants_iff.1 hf))
      rintro _ ⟨V, rfl⟩
      exact (hval ε V).trans ((congrArg _ (h V)).trans (hval ε' V).symm)
  have h1 (x : Λ) : f ε (.ofAdd (w.symm x)) = f ε' (.ofAdd x) := by
    have h := congrArg Units.val (DFunLike.congr_fun hw' (.ofAdd x))
    exact IsFractionRing.injective A κ h
  have h2 {ε : Multiplicative Λ →* ℂˣ} (hε : ε ^ l = 1) (x : Λ) :
      f ε (.ofAdd x) ^ l = c (.ofAdd (-(2 • x))) ^ l := by
    have h3 : (q ^ (-μ x)) ^ l = 1 := by
      rw [← zpow_natCast, zpow_comm, zpow_natCast, hq, one_zpow]
    have h4 : ε (.ofAdd (-(2 • x))) ^ l = 1 := DFunLike.congr_fun hε _
    rw [hf, mul_pow, mul_pow, ← map_pow (algebraMap ℂ A), ← map_pow (algebraMap ℂ A),
      ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, h3, h4, Units.val_one, map_one,
      one_mul, one_mul]
  have h3 (x : Λ) : w.symm x = x := by
    by_contra h0
    have h4 := congrArg (· ^ l) (h1 x)
    simp only [h2 hε, h2 hε'] at h4
    refine hc (x - w.symm x) (sub_ne_zero.mpr (Ne.symm h0)) (.of_pow (n := 2 * l)
      (Nat.mul_pos two_pos hl.pos) ?_)
    have h5 : ofAdd (x - w.symm x) ^ 2 = ofAdd (2 • x) * ofAdd (-(2 • w.symm x)) := by
      rw [← ofAdd_nsmul, ← ofAdd_add, smul_sub, sub_eq_add_neg]
    rw [pow_mul, ← map_pow, h5, map_mul, mul_pow, h4, ← mul_pow, ← map_mul, ← ofAdd_add,
      add_neg_cancel, ofAdd_zero, map_one, one_pow]
    exact isAlgebraic_one
  refine hne (MonoidHom.ext fun x => ?_)
  have h4 := h1 x.toAdd
  rw [h3, hf, hf] at h4
  have h5 (x : Multiplicative Λ) : IsUnit (c x) := (Group.isUnit x).map c
  have h6 := (FaithfulSMul.algebraMap_injective ℂ A) ((h5 _).mul_right_cancel
    ((((q ^ (-μ x.toAdd)).isUnit.map (algebraMap ℂ A)).mul_left_cancel h4)))
  rw [Units.val_inj, ofAdd_neg, map_inv, map_inv, inv_inj, ofAdd_nsmul, map_pow, map_pow,
    ← div_eq_one, ← div_pow] at h6
  have h7 : (ε x / ε' x) ^ l = 1 := by
    rw [div_pow, ← MonoidHom.pow_apply, ← MonoidHom.pow_apply, hε, hε', div_self']
  have h8 := pow_gcd_eq_one.2 ⟨h6, h7⟩
  rwa [hl.coprime_two_left, pow_one, div_eq_one] at h8

open LeadingExponent TensorProduct in
/-- **Baby Verma modules are faithful up to torsion** over a centre that contains the quantum traces
of the double braiding, if the torus part of their highest weight is generic at one prime ideal. -/
theorem HalfRMatrix.IsRMatrix.exists_smul_sum_tmul_eq_zero {I Λ : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}
    {P : HalfRMatrix G q} (hP : P.IsRMatrix) {l : ℕ} {w : List I} {X : Type*} [AddCommGroup X]
    {cl : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ) →+ X}
    {ρ : X → (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)}
    {div : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ) →
      (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)} (hC : G.cartan.IsFiniteType) (hl : 1 < l)
    (hodd : Odd l) (hd : ∀ i, l.Coprime (G.cartan.d i)) (hq : IsPrimitiveRoot (q : ℂ) l)
    (hg : Uq.IsGoodValue G.cartan q) (hw : G.cartan.IsLongestWord w)
    (b : Basis ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) ℂ
      (Uq.latticeSpecialization ℂ G.weightDatum q))
    (hb : ⇑b = Uq.latticeSpecialization.monomial G.weightDatum hC hg hw)
    (h : IsCentralLattice b l cl ρ div) {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (φ : AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) →ₐ[ℂ] A)
    (hφ : ∀ a x b, b ≠ 0 → φ (.single (a, x, b) 1) = 0) {c : Multiplicative Λ →* A}
    (hc : ∀ x, φ (.single (0, x, 0) 1) = c (.ofAdd x) ^ l)
    {Z₁ : Type} [CommRing Z₁] [Algebra Z₁ (Uq.latticeSpecialization ℂ G.weightDatum q)]
    [Algebra Z₁ A]
    (hZ₁ : ∀ f, ∃ z, algebraMap Z₁ (Uq.latticeSpecialization ℂ G.weightDatum q) z =
      h.latticeHom f ∧ algebraMap Z₁ A z = φ f) {μ : Λ →+ ℤ}
    (hμ : ∀ V, ∃ z, algebraMap Z₁ (Uq.latticeSpecialization ℂ G.weightDatum q) z =
      entriesOf (P.matrix V) (SmallHopf.quantumTrace μ V))
    {ξ : Ideal A} [ξ.IsPrime] (hξ : ∀ r, φ (.single (Pi.single r 1, 0, 0) 1) ∈ ξ)
    (hξc : ∀ x ≠ 0, Transcendental ℂ (Ideal.Quotient.mk ξ (c (.ofAdd x))))
    {Z : Type} [AddCommGroup Z] [Module A Z] [Module ℂ Z] [IsScalarTower ℂ A Z]
    (π : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] End A Z) {v : Z}
    (e : Basis (Fin w.length → Fin l) A Z)
    (hE : ∀ i, π (Uq.latticeSpecialization.E ℂ _ q i) v = 0)
    (hK : ∀ x, π (Uq.latticeSpecialization.K ℂ _ q x) v = c (.ofAdd x) • v)
    (he : ∀ a, e a =
      π (Uq.latticeSpecialization.monomial G.weightDatum hC hg hw (fun r => a r, 0, 0)) v)
    (hπ : ∀ z, π (algebraMap Z₁ _ z) = algebraMap A (End A Z) (algebraMap Z₁ A z))
    {ι : Type*} (t : Finset ι) (a : ι → A) (u : ι → Uq.latticeSpecialization ℂ G.weightDatum q)
    (h0 : ∑ i ∈ t, a i • π (u i) = 0) : ∃ s : A, s ≠ 0 ∧ s • ∑ i ∈ t, a i ⊗ₜ[Z₁] u i = 0 := by
  refine GenusOne.exists_smul_sum_tmul_eq_zero hC hl hodd hd hq hg hw
    (injective_rootSum_weightDatum G) b hb h φ hφ hc hZ₁ (fun ε ε' hε hε' hne => ?_) hξ
    (fun r hr => ?_) π e hE hK he hπ t a u h0
  · obtain ⟨V, hV⟩ := exists_finsum_finrank_weight_ne G μ hodd
      (IsPrimitiveRoot.coe_units_iff.1 hq).pow_eq_one
      (fun x hx h => hξc x hx (h.algHom (Ideal.Quotient.mkₐ ℂ ξ))) hε hε' hne
    obtain ⟨z, hz⟩ := hμ V
    exact ⟨z, _, fun hE hK => hz ▸ hP.apply_quantumTrace_matrix hE hK μ V, hV⟩
  · refine hξc (Uq.rootSum G.weightDatum (G.cartan.wordRoot w r))
      ((map_ne_zero_iff _ (injective_rootSum_weightDatum G)).2 (G.cartan.wordRoot_ne_zero w r))
      (.of_pow (n := l * 2) (by omega) ?_)
    have h1 := Ideal.Quotient.eq_zero_iff_mem.2 hr
    rw [map_sub, sub_eq_zero, hc, ← pow_mul, map_pow, map_one] at h1
    rw [h1]
    exact isAlgebraic_one

end StatementNotions.GenusOne

end
