/-
Baby Verma modules of the specialised form with the torus of a lattice.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeMonomials
import Canon.Lemmas.QuantumGroup.DCK.VermaReduction

/-!
# Baby Verma modules over a ring

Let `A` be an algebra over the central lattice of the specialised form, on which the `l`-th powers
of the positive root vectors vanish, and `c` a character of the torus with values in `A` that
extends the action of the central part of the torus.  The baby Verma module with highest weight `c`
is free over `A`, with the vectors `F^a v` with exponents below `l` as a basis.

## Main definitions

* `Uq.latticeSpecialization.vermaCoord`: the coordinates of the vectors `u v`.

## Main results

* `Uq.latticeSpecialization.exists_vermaModule`: the module and its basis.
-/

noncomputable section

open Finsupp LeadingExponent Module

universe u

namespace QuantumGroup.Uq.latticeSpecialization

variable {I Λ : Type*} [AddCommGroup Λ] {k : Type u} [Field k] {C : CartanDatum I}
  {R : LatticeDatum C Λ} {ζ : kˣ} {l : ℕ} {w : List I} {G : Type*} [AddCommGroup G]
  {cl : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ) →+ G}
  {ρ : G → (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)}
  {div : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ) →
    (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)} {A : Type u} [CommRing A] [Algebra k A]

section Coord

variable (b : Basis ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) k (latticeSpecialization k R ζ))
  (φ : AddMonoidAlgebra k ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) →ₐ[k] A)
  (c : Multiplicative Λ →* A) [NeZero l]

variable (l) in
/-- The coordinates of the vector `u v` of a baby Verma module over the vectors `F^a v` with
exponents below `l`, where `v` is the highest vector. -/
def vermaCoord : latticeSpecialization k R ζ →ₗ[k] (Fin w.length → Fin l) →₀ A :=
  b.constr k fun p => if p.2.2 = 0 then single (fun r => Fin.ofNat l (p.1 r))
    (φ (.single (fun r => p.1 r / l, 0, 0) 1) * c (.ofAdd p.2.1)) else 0

/-- The coordinates of `F^a K_x v`. -/
theorem vermaCoord_basis (a : Fin w.length → ℕ) (x : Λ) :
    vermaCoord l b φ c (b (a, x, 0)) = single (fun r => Fin.ofNat l (a r))
      (φ (.single (fun r => a r / l, 0, 0) 1) * c (.ofAdd x)) := by
  rw [vermaCoord, b.constr_basis, if_pos rfl]

/-- The coordinates of `F^a K_x E^d v` vanish, for `d ≠ 0`. -/
theorem vermaCoord_basis_of_ne (a : Fin w.length → ℕ) (x : Λ) {d : Fin w.length → ℕ}
    (hd : d ≠ 0) : vermaCoord l b φ c (b (a, x, d)) = 0 := by
  rw [vermaCoord, b.constr_basis, if_neg hd]

/-- The coordinates of `F^a v`, for exponents below `l`. -/
theorem vermaCoord_basis_fin (a : Fin w.length → Fin l) :
    vermaCoord l b φ c (b (fun r => a r, 0, 0)) = single a 1 := by
  have h1 : (fun r => (a r : ℕ) / l, 0, 0) =
      (0 : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) := by
    simp [funext_iff, Nat.div_eq_of_lt]
  rw [vermaCoord_basis, h1, ← AddMonoidAlgebra.one_def, map_one, ofAdd_zero, map_one, mul_one]
  simp

variable {b φ c}

/-- A central element acts on the coordinates by its value. -/
theorem vermaCoord_latticeHom_mul (h : IsCentralLattice b l cl ρ div)
    (hφ : ∀ a x b, b ≠ 0 → φ (.single (a, x, b) 1) = 0)
    (hc : ∀ x, φ (.single (0, x, 0) 1) = c (.ofAdd x) ^ l) (f) (u : latticeSpecialization k R ζ) :
    vermaCoord l b φ c (h.latticeHom f * u) = φ f • vermaCoord l b φ c u := by
  have hφmul p p' : φ (.single (p + p') 1) = φ (.single p 1) * φ (.single p' 1) := by
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, zero_mul, map_zero, zero_smul]
  | add f g hf hg => rw [map_add, map_add, add_mul, map_add, hf, hg, add_smul]
  | single s t =>
    have hs : φ (.single s t) = t • φ (.single s 1) := by
      rw [← map_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h.latticeHom_single, smul_mul_assoc, map_smul, hs, smul_assoc]
    congr 1
    refine LinearMap.congr_fun (b.ext (f₁ := vermaCoord l b φ c ∘ₗ LinearMap.mulLeft k (b (l • s)))
      (f₂ := φ (.single s 1) • vermaCoord l b φ c) fun p => ?_) u
    change vermaCoord l b φ c (b (l • s) * b p) = φ (.single s 1) • vermaCoord l b φ c (b p)
    obtain ⟨a', x', d'⟩ := s
    obtain ⟨a, x, d⟩ := p
    rw [h.nsmul_mul]
    change vermaCoord l b φ c (b (l • a' + a, l • x' + x, l • d' + d)) = _
    by_cases hd : l • d' + d = 0
    · obtain ⟨hd', rfl⟩ := add_eq_zero.1 hd
      obtain rfl := (smul_eq_zero_iff_right (NeZero.ne l)).1 hd'
      have e : (a', x', 0) = ((a', 0, 0) + (0, x', 0) :
        (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) := by simp
      have e' : (fun r => (l • a' + a) r / l, 0, 0) = ((a', 0, 0) + (fun r => a r / l, 0, 0) :
          (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) := by
        simp [funext_iff, Nat.mul_add_div (NeZero.pos l)]
      rw [hd, vermaCoord_basis, vermaCoord_basis, e, e', hφmul, hφmul, hc, smul_single, smul_eq_mul,
        ofAdd_add, ofAdd_nsmul, map_mul, map_pow, mul_mul_mul_comm]
      congr 2
      funext r
      simp [Fin.ext_iff]
    · rw [vermaCoord_basis_of_ne _ _ _ _ _ hd]
      by_cases hd' : d = 0
      · rw [hφ, zero_smul]
        rintro rfl
        simp [hd'] at hd
      · rw [vermaCoord_basis_of_ne _ _ _ _ _ hd', smul_zero]

variable [Fintype I] [DecidableEq I] {hC : C.IsFiniteType} {hg : IsGoodValue C ζ}
  {hw : C.IsLongestWord w} (hb : ⇑b = monomial R hC hg hw)
include hb

/-- A torus element on the right acts on the coordinates by its value. -/
theorem vermaCoord_mul_K (u : latticeSpecialization k R ζ) (x : Λ) :
    vermaCoord l b φ c (u * K k R ζ x) = c (.ofAdd x) • vermaCoord l b φ c u := by
  refine LinearMap.congr_fun (b.ext (f₁ := vermaCoord l b φ c ∘ₗ LinearMap.mulRight k (K k R ζ x))
    (f₂ := c (.ofAdd x) • vermaCoord l b φ c) ?_) u
  rintro ⟨a, y, d⟩
  change vermaCoord l b φ c (b (a, y, d) * K k R ζ x) =
    c (.ofAdd x) • vermaCoord l b φ c (b (a, y, d))
  have h : b (a, y, d) * K k R ζ x =
      ((ζ ^ (-R.rootForm (C.wordWeight w d) x) : kˣ) : k) • b (a, y + x, d) := by
    rw [hb, monomial_mul_K]
  rw [h, map_smul]
  by_cases hd : d = 0
  · rw [hd, map_zero, map_zero, AddMonoidHom.zero_apply, neg_zero, zpow_zero, Units.val_one,
      one_smul, vermaCoord_basis, vermaCoord_basis, smul_single, smul_eq_mul, add_comm, ofAdd_add,
      map_mul, mul_left_comm]
  · rw [vermaCoord_basis_of_ne _ _ _ _ _ hd, vermaCoord_basis_of_ne _ _ _ _ _ hd, smul_zero,
      smul_zero]

/-- A monomial is one without `E_β` times a monomial in the `E_β`. -/
theorem basis_eq_mul_ofRootLattice (a d : Fin w.length → ℕ) (x : Λ) :
    b (a, x, d) = b (a, x, 0) * ofRootLattice R (specMonomial hC hg hw (0, 0, d)) := by
  rw [hb, monomial, monomial, mul_assoc _ (ofRootLattice R _), ← map_mul, specMonomial_mul_pos]

/-- An element of the positive part on the right acts on the coordinates by its counit. -/
theorem vermaCoord_mul_ofRootLattice (u : latticeSpecialization k R ζ)
    {y : deConciniKacSpecialization k C ζ}
    (hy : y ∈ Algebra.adjoin k (Set.range (deConciniKacSpecialization.E k C ζ))) :
    vermaCoord l b φ c (u * ofRootLattice R y) =
      counitSpec k C ζ y • vermaCoord l b φ c u := by
  have hspan := SetLike.ext_iff.mp (adjoin_E_eq_span_specMonomial (k := k) hC hg hw)
  have h1 a x y (hy : y ∈ Algebra.adjoin k (Set.range (deConciniKacSpecialization.E k C ζ))) :
      vermaCoord l b φ c (b (a, x, 0) * ofRootLattice R y) =
        counitSpec k C ζ y • vermaCoord l b φ c (b (a, x, 0)) := by
    refine LinearMap.eqOn_span' (f := vermaCoord l b φ c ∘ₗ LinearMap.mulLeft k (b (a, x, 0)) ∘ₗ
        (ofRootLattice R).toLinearMap)
      (g := (counitSpec k C ζ).toLinearMap.smulRight (vermaCoord l b φ c (b (a, x, 0)))) ?_
      ((hspan y).mp hy)
    rintro _ ⟨d, rfl⟩
    change vermaCoord l b φ c (b (a, x, 0) * ofRootLattice R (specMonomial hC hg hw (0, 0, d))) =
      counitSpec k C ζ (specMonomial hC hg hw (0, 0, d)) • vermaCoord l b φ c (b (a, x, 0))
    rw [← basis_eq_mul_ofRootLattice hb]
    by_cases hd : d = 0
    · rw [hd, specMonomial_torus hC hg hw, counitSpec_K, one_smul]
    · rw [vermaCoord_basis_of_ne _ _ _ _ _ hd, counitSpec_specMonomial hC hg hw hd, zero_smul]
  refine LinearMap.congr_fun (b.ext
    (f₁ := vermaCoord l b φ c ∘ₗ LinearMap.mulRight k (ofRootLattice R y))
    (f₂ := counitSpec k C ζ y • vermaCoord l b φ c) ?_) u
  rintro ⟨a, x, d⟩
  change vermaCoord l b φ c (b (a, x, d) * ofRootLattice R y) =
    counitSpec k C ζ y • vermaCoord l b φ c (b (a, x, d))
  have hd : specMonomial hC hg hw (0, 0, d) ∈
      Algebra.adjoin k (Set.range (deConciniKacSpecialization.E k C ζ)) :=
    (hspan _).mpr (Submodule.subset_span ⟨d, rfl⟩)
  rw [basis_eq_mul_ofRootLattice hb, mul_assoc, ← map_mul, h1 _ _ _ (mul_mem hd hy), h1 _ _ _ hd,
    map_mul, smul_smul, mul_comm]

/-- The coordinates of `u u' v` are those of the `u F^a v`, with the coordinates of `u' v` as
coefficients. -/
theorem vermaCoord_mul (h : IsCentralLattice b l cl ρ div)
    (hφ : ∀ a x b, b ≠ 0 → φ (.single (a, x, b) 1) = 0)
    (hc : ∀ x, φ (.single (0, x, 0) 1) = c (.ofAdd x) ^ l) (u u' : latticeSpecialization k R ζ) :
    vermaCoord l b φ c (u * u') =
      linearCombination A (fun a => vermaCoord l b φ c (u * b (fun r => a r, 0, 0)))
        (vermaCoord l b φ c u') := by
  set L := linearCombination A fun a : Fin w.length → Fin l =>
    vermaCoord l b φ c (u * b (fun r => a r, 0, 0)) with hL
  refine LinearMap.congr_fun (b.ext (f₁ := vermaCoord l b φ c ∘ₗ LinearMap.mulLeft k u)
    (f₂ := L.restrictScalars k ∘ₗ vermaCoord l b φ c) ?_) u'
  rintro ⟨a, x, d⟩
  change vermaCoord l b φ c (u * b (a, x, d)) = L (vermaCoord l b φ c (b (a, x, d)))
  by_cases hd : d = 0
  · have e : b (a, x, d) = h.latticeHom (.single (fun r => a r / l, 0, 0) 1) *
        b (fun r => (Fin.ofNat l (a r) : ℕ), 0, 0) * K k R ζ x := by
      have e' : l • ((fun r => a r / l, 0, 0) : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) +
          (fun r => (Fin.ofNat l (a r) : ℕ), 0, 0) = (a, 0, 0) := by
        simp [funext_iff, Nat.div_add_mod]
      rw [h.latticeHom_single, one_smul, h.nsmul_mul, e', hb, monomial_mul_K, map_zero, map_zero,
        AddMonoidHom.zero_apply, neg_zero, zpow_zero, Units.val_one, one_smul, zero_add, hd]
    rw [e, ← mul_assoc, vermaCoord_mul_K hb, ← mul_assoc, ← (h.latticeHom_commute _ u).eq,
      mul_assoc, vermaCoord_latticeHom_mul h hφ hc, ← e, hd, vermaCoord_basis, hL,
      linearCombination_single, smul_smul, mul_comm]
  · rw [vermaCoord_basis_of_ne _ _ _ _ _ hd, map_zero, basis_eq_mul_ofRootLattice hb, ← mul_assoc,
      vermaCoord_mul_ofRootLattice hb _ ((SetLike.ext_iff.mp
        (adjoin_E_eq_span_specMonomial hC hg hw) _).mpr (Submodule.subset_span ⟨d, rfl⟩)),
      counitSpec_specMonomial hC hg hw hd, zero_smul]

end Coord

/-- **Baby Verma modules over a ring** `A` on which the `l`-th powers of the positive root vectors
vanish. -/
theorem exists_vermaModule [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) (hl : 1 < l)
    (hg : IsGoodValue C ζ) (hw : C.IsLongestWord w)
    (b : Basis ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) k (latticeSpecialization k R ζ))
    (hb : ⇑b = monomial R hC hg hw) (h : IsCentralLattice b l cl ρ div)
    (φ : AddMonoidAlgebra k ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) →ₐ[k] A)
    (hφ : ∀ a x b, b ≠ 0 → φ (.single (a, x, b) 1) = 0) (c : Multiplicative Λ →* A)
    (hc : ∀ x, φ (.single (0, x, 0) 1) = c (.ofAdd x) ^ l) :
    ∃ (Z : Type u) (_ : AddCommGroup Z) (_ : Module A Z) (_ : Module k Z) (_ : IsScalarTower k A Z)
      (π : latticeSpecialization k R ζ →ₐ[k] End A Z) (v : Z)
      (e : Basis (Fin w.length → Fin l) A Z),
      (∀ i, π (E k R ζ i) v = 0) ∧ (∀ x, π (K k R ζ x) v = c (.ofAdd x) • v) ∧
      (∀ f, π (h.latticeHom f) = algebraMap A (End A Z) (φ f)) ∧
      ∀ a, e a = π (monomial R hC hg hw (fun r => a r, 0, 0)) v := by
  have : NeZero l := ⟨by omega⟩
  have hmul := vermaCoord_mul hb h hφ hc
  let π : latticeSpecialization k R ζ →ₐ[k] End A ((Fin w.length → Fin l) →₀ A) :=
    AlgHom.ofLinearMap
      { toFun := fun u =>
          linearCombination A fun a => vermaCoord l b φ c (u * b (fun r => a r, 0, 0))
        map_add' := fun u u' => by
          ext a
          simp [add_mul]
        map_smul' := fun t u => by
          ext a
          simp }
      (by
        ext a : 2
        simp [vermaCoord_basis_fin])
      (fun u u' => by
        ext a : 2
        change linearCombination A _ (single a 1) = linearCombination A _
          (linearCombination A _ (single a 1))
        rw [linearCombination_single, linearCombination_single, one_smul, one_smul, mul_assoc,
          hmul])
  have hπ u : π u (vermaCoord l b φ c 1) = vermaCoord l b φ c u :=
    (hmul u 1).symm.trans (by rw [mul_one])
  refine ⟨(Fin w.length → Fin l) →₀ A, inferInstance, inferInstance, inferInstance, inferInstance,
    π, vermaCoord l b φ c 1, Finsupp.basisSingleOne, fun i => ?_, fun x => ?_, fun f => ?_,
    fun a => ?_⟩
  · rw [hπ, ← one_mul (E k R ζ i), ← ofRootLattice_E,
      vermaCoord_mul_ofRootLattice hb _ (Algebra.subset_adjoin ⟨i, rfl⟩), counitSpec_E, zero_smul]
  · rw [hπ, ← one_mul (K k R ζ x), vermaCoord_mul_K hb]
  · ext a : 2
    simp [π, vermaCoord_latticeHom_mul h hφ hc, vermaCoord_basis_fin]
  · rw [hπ, ← hb, vermaCoord_basis_fin, Finsupp.coe_basisSingleOne]

end QuantumGroup.Uq.latticeSpecialization

end
