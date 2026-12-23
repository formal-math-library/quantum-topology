/-
Lusztig's quantum group at complex numbers that are not roots of unity.
-/
import Canon.Lemmas.Supplements.QuantumGroup.FullForm
import Canon.Lemmas.QuantumGroup.FullForm.Shift
import Canon.Lemmas.QuantumGroup.RestrictedCommutation
import Canon.QuantumGroup.Hopf

/-!
# Lusztig's quantum group away from the roots of unity

* `Supplements.LusztigUq.E_mul_E`, `Supplements.LusztigUq.F_mul_F`: the products of the divided
  powers of one `E_i` or `F_i` in Lusztig's quantum group at any `q`.
* `Supplements.LusztigUq.ofUq`: for a `q` that is not a root of unity, the map of bialgebras from
  the quantum group at `q` to Lusztig's quantum group at `q`.
* `Supplements.LusztigUq.ofUq_bijective`: this map is an isomorphism.
-/

open QuantumGroup TensorProduct

noncomputable section

namespace Supplements.LusztigUq

open QuantumGroup.LusztigUq Specialisation

variable {I : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)
  (q : ℂˣ)

/-- `E_i^(m) E_i^(n) = [m + n choose m] E_i^(m + n)`, with the Gaussian binomial at `q ^ d_i`. -/
theorem E_mul_E (i : I) (m n : ℕ) :
    E R q i m * E R q i n = QuantumGroup.qBinomial (q ^ C.d i) (m + n) m • E R q i (m + n) := by
  rw [← ofRestricted_E, ← ofRestricted_E, ← ofRestricted_E, ← map_mul, RestrictedUq.E_mul_E,
    map_smul]

/-- `F_i^(m) F_i^(n) = [m + n choose m] F_i^(m + n)`, with the Gaussian binomial at `q ^ d_i`. -/
theorem F_mul_F (i : I) (m n : ℕ) :
    F R q i m * F R q i n = QuantumGroup.qBinomial (q ^ C.d i) (m + n) m • F R q i (m + n) := by
  rw [← ofRestricted_F, ← ofRestricted_F, ← ofRestricted_F, ← map_mul, RestrictedUq.F_mul_F,
    map_smul]

variable {q} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- The map from the quantum group at `q` to the restricted quantum group at `q`, as a map of
bialgebras. -/
def toRestricted : Uq ℂ q R →ₐc[ℂ] RestrictedUq R ℂ q :=
  let f := RestrictedUq.ofUq R ℂ q fun i => by
    rw [Units.val_inv_eq_inv_val]
    refine KBinomial.sub_inv_ne_zero fun n hn => ?_
    rw [← pow_mul]
    exact hq _ (mul_ne_zero (C.d_pos i).ne' hn)
  .ofAlgHom f
    (by
      obtain ⟨h, h'⟩ := (Uq.uniqueHopfAlgebra ℂ q R).default.2.2
      refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_
      · exact (congrArg Coalgebra.counit (RestrictedUq.ofUq_E R ℂ q _ i)).trans
          ((RestrictedUq.counit_E R ℂ q i 1).trans (h' i).2.2.1.symm)
      · exact (congrArg Coalgebra.counit (RestrictedUq.ofUq_F R ℂ q _ i)).trans
          ((RestrictedUq.counit_F R ℂ q i 1).trans (h' i).2.2.2.1.symm)
      · exact (congrArg Coalgebra.counit (RestrictedUq.ofUq_K R ℂ q _ μ)).trans
          ((RestrictedUq.counit_K R ℂ q μ).trans (h μ).2.1.symm))
    (by
      obtain ⟨h, h'⟩ := (Uq.uniqueHopfAlgebra ℂ q R).default.2.2
      refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_
      · refine (congrArg (Algebra.TensorProduct.map f f) (h' i).1).trans (Eq.trans ?_
          (congrArg Coalgebra.comul (RestrictedUq.ofUq_E R ℂ q _ i)).symm)
        rw [RestrictedUq.comul_E_one, map_add, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.map_tmul, map_one, RestrictedUq.ofUq_E, RestrictedUq.ofUq_K]
      · refine (congrArg (Algebra.TensorProduct.map f f) (h' i).2.1).trans (Eq.trans ?_
          (congrArg Coalgebra.comul (RestrictedUq.ofUq_F R ℂ q _ i)).symm)
        rw [RestrictedUq.comul_F_one, map_add, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.map_tmul, map_one, RestrictedUq.ofUq_F, RestrictedUq.ofUq_K]
      · refine (congrArg (Algebra.TensorProduct.map f f) (h μ).1).trans (Eq.trans ?_
          (congrArg Coalgebra.comul (RestrictedUq.ofUq_K R ℂ q _ μ)).symm)
        rw [RestrictedUq.comul_K, Algebra.TensorProduct.map_tmul, RestrictedUq.ofUq_K])

/-- For a `q` that is not a root of unity, the map of bialgebras from the quantum group at `q` to
Lusztig's quantum group at `q`. -/
def ofUq : Uq ℂ q R →ₐc[ℂ] LusztigUq R q :=
  (ofRestricted R q).comp (toRestricted R hq)

theorem ofUq_E (i : I) : ofUq R hq (Uq.E ℂ q R i) = E R q i 1 :=
  (congrArg (ofRestricted R q) (RestrictedUq.ofUq_E R ℂ q _ i)).trans (ofRestricted_E R q i 1)

theorem ofUq_F (i : I) : ofUq R hq (Uq.F ℂ q R i) = F R q i 1 :=
  (congrArg (ofRestricted R q) (RestrictedUq.ofUq_F R ℂ q _ i)).trans (ofRestricted_F R q i 1)

theorem ofUq_K (μ : Λ) : ofUq R hq (Uq.K ℂ q R μ) = K R q μ :=
  (congrArg (ofRestricted R q) (RestrictedUq.ofUq_K R ℂ q _ μ)).trans (ofRestricted_K R q μ)

/-- The element `E_i` of the integral form becomes the first divided power. -/
theorem exists_of_E (i : I) : ∃ h, of R q ⟨Uq.E _ _ R i, h⟩ = E R q i 1 := by
  have h := KBinomial.dividedPower_one (genericParameter ℚ ^ C.d i)
    (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i)
  exact ⟨h ▸ Uq.lusztigFormOver_le_fullFormOver (Uq.dividedPower_E_mem_lusztigForm i 1),
    congrArg (of R q) (Subtype.ext h.symm)⟩

/-- The element `F_i` of the integral form becomes the first divided power. -/
theorem exists_of_F (i : I) : ∃ h, of R q ⟨Uq.F _ _ R i, h⟩ = F R q i 1 := by
  have h := KBinomial.dividedPower_one (genericParameter ℚ ^ C.d i)
    (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i)
  exact ⟨h ▸ Uq.lusztigFormOver_le_fullFormOver (Uq.dividedPower_F_mem_lusztigForm i 1),
    congrArg (of R q) (Subtype.ext h.symm)⟩

/-- **Lusztig's quantum group away from the roots of unity.**  If `q` is not a root of unity, the
map from the quantum group at `q` to Lusztig's quantum group at `q` is an isomorphism. -/
theorem ofUq_bijective : Function.Bijective (ofUq R hq) := by
  let := fieldSpecializationAlgebra ℚ ℂ q
  have : IsScalarTower (genericLaurent ℚ) ℂ (Uq ℂ q R) := Uq.isScalarTower _ q R
  obtain ⟨⟨Φ, hF, hK, hE⟩, hs⟩ := exists_algHom_fullForm R (A := genericLaurent ℚ)
    (Q := genericParameter ℚ) (u := laurentUnit ℚ ℚ) (Units.ext rfl)
    (map_fieldSpecialization_laurentUnit ℚ ℂ q) hq
  constructor
  · let Ψ : LusztigUq R q →ₐ[ℂ] Uq ℂ q R :=
      Algebra.TensorProduct.lift (Algebra.ofId ℂ _) Φ fun z x => Algebra.commutes z (Φ x)
    have hΨ (x) : Ψ (of R q x) = Φ x := (Algebra.TensorProduct.lift_tmul _ _ _ 1 x).trans
      ((congrArg (· * _) (map_one _)).trans (one_mul _))
    have h : Ψ.comp (ofUq R hq : Uq ℂ q R →ₐ[ℂ] LusztigUq R q) = AlgHom.id ℂ _ :=
      Uq.hom_ext
        (fun i => (congrArg Ψ ((ofUq_E R hq i).trans (exists_of_E R i).choose_spec.symm)).trans
          ((hΨ _).trans (hE i _)))
        (fun i => (congrArg Ψ ((ofUq_F R hq i).trans (exists_of_F R i).choose_spec.symm)).trans
          ((hΨ _).trans (hF i _)))
        fun μ => (congrArg Ψ (ofUq_K R hq μ)).trans ((hΨ _).trans (hK μ _))
    exact Function.LeftInverse.injective (AlgHom.congr_fun h)
  · let S := (ofUq R hq : Uq ℂ q R →ₐ[ℂ] LusztigUq R q).range
    have hS {x : Uq (RatFunc ℚ) (genericParameter ℚ) R}
        (hx : x ∈ Algebra.adjoin (genericLaurent ℚ) (generators R (genericParameter ℚ))) :
        ∃ h, ofFullForm R q ⟨x, h⟩ ∈ S := by
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with (⟨i, rfl⟩ | ⟨μ, rfl⟩) | ⟨i, rfl⟩
        · exact (exists_of_F R i).imp fun _ h => ⟨_, (ofUq_F R hq i).trans h.symm⟩
        · exact ⟨Uq.lusztigFormOver_le_fullFormOver (Uq.K_mem_lusztigForm μ), _, ofUq_K R hq μ⟩
        · exact (exists_of_E R i).imp fun _ h => ⟨_, (ofUq_E R hq i).trans h.symm⟩
      | algebraMap a =>
        have e := ofFullForm_smul R q a 1
        rw [map_one, ← Algebra.algebraMap_eq_smul_one] at e
        exact ⟨Subalgebra.algebraMap_mem _ a, e ▸ S.smul_mem (one_mem S) _⟩
      | add x y _ _ hx hy =>
        obtain ⟨h, hx⟩ := hx
        obtain ⟨h', hy⟩ := hy
        exact ⟨add_mem h h', map_add (ofFullForm R q) ⟨x, h⟩ ⟨y, h'⟩ ▸ add_mem hx hy⟩
      | mul x y _ _ hx hy =>
        obtain ⟨h, hx⟩ := hx
        obtain ⟨h', hy⟩ := hy
        exact ⟨mul_mem h h', map_mul (ofFullForm R q) ⟨x, h⟩ ⟨y, h'⟩ ▸ mul_mem hx hy⟩
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact zero_mem S
    | add y y' h h' => exact add_mem (S := Subalgebra ℂ (LusztigUq R q)) (s := S) h h'
    | tmul z x =>
      obtain ⟨s, hs, h⟩ := hs x.1 x.2
      obtain ⟨_, h⟩ := hS h
      refine (?_ : (z * (algebraMap (genericLaurent ℚ) ℂ s)⁻¹) • ofFullForm R q (s • x) =
        z ⊗ₜ[genericLaurent ℚ] x) ▸ S.smul_mem h _
      rw [ofFullForm_smul, smul_smul, inv_mul_cancel_right₀ hs]
      exact (TensorProduct.smul_tmul' z (1 : ℂ) x).trans
        (congrArg (· ⊗ₜ[genericLaurent ℚ] x) (mul_one z))

end Supplements.LusztigUq
