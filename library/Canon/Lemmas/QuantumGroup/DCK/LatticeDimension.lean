/-
The projective dimension of the trivial module of the quantum group of a lattice.
-/
import Canon.Lemmas.Algebra.LeadingKoszul.Dimension
import Canon.Lemmas.QuantumGroup.DCK.KoszulInstance
import Canon.Lemmas.QuantumGroup.DCK.LatticeLeading

/-!
# The specialised form with the torus of a lattice has finite global dimension

The monomials `F^a E^b`, followed by a torus element, are a basis with leading products, so the
trivial module has a finite resolution.

## Main definitions

* `Uq.latticeSpecialization.leadingPBW`: the leading basis over the torus.

## Main results

* `Uq.latticeSpecialization.hasProjectiveDimensionLT_augmentationModule`
-/

noncomputable section

open CategoryTheory

namespace QuantumGroup.Uq.latticeSpecialization

variable {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ] {C : CartanDatum I}
  {R : LatticeDatum C Λ} {k : Type} [Field k] {ζ : kˣ} (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)
  {w : List I} (hw : C.IsLongestWord w)

/-- The basis of monomials without torus followed by a torus element. -/
theorem exists_basis_monomial_mul_K (hR : Function.Injective (rootSum R)) {τ : Type}
    (e : (τ → ℤ) ≃+ Λ) :
    ∃ b : Module.Basis ((Fin (w.length + w.length) → ℕ) × (τ → ℤ)) k
        (latticeSpecialization k R ζ),
      ∀ p, b p = monomial R hC hg hw ((koszulIndex w p.1).1, 0, (koszulIndex w p.1).2.2) *
        K k R ζ (e p.2) := by
  obtain ⟨b, hb⟩ := exists_basis_monomial hC hg hw hR
  let f : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ) ≃
      (Fin (w.length + w.length) → ℕ) × (τ → ℤ) :=
    { toFun := fun q => (Fin.append q.1 q.2.2, e.symm q.2.1)
      invFun := fun p => (fun r => p.1 (Fin.castAdd w.length r), e p.2,
        fun r => p.1 (Fin.natAdd w.length r))
      left_inv := fun q => Prod.ext (funext fun r => Fin.append_left _ _ r)
        (Prod.ext (e.apply_symm_apply q.2.1) (funext fun r => Fin.append_right _ _ r))
      right_inv := fun p => Prod.ext
        (funext fun r => Fin.addCases (fun i => Fin.append_left _ _ i)
          (fun i => Fin.append_right _ _ i) r)
        (e.symm_apply_apply p.2) }
  refine ⟨(b.unitsSMul fun q => ζ ^ (-R.rootForm (C.wordWeight w q.2.2) q.2.1)).reindex f,
    fun p => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.unitsSMul_apply, hb, Units.smul_def, monomial_mul_K,
    zero_add]
  rfl

/-- **The specialised form with the torus of a lattice has a leading basis over its torus.** -/
def leadingPBW (hR : Function.Injective (rootSum R)) {τ : Type} (e : (τ → ℤ) ≃+ Λ) :
    LeadingPBW k (latticeSpecialization k R ζ) (Fin (w.length + w.length)) τ
      (ℤ ×ₗ Lex (Fin w.length → ℤ) ×ₗ Lex (Fin w.length → ℤ) ×ₗ
        Lex (Fin (Fintype.card I) → ℤ)) where
  ord := (specLeadingPBW hC hg hw).ord
  ord_injective := (specLeadingPBW hC hg hw).ord_injective
  ord_zero_le := (specLeadingPBW hC hg hw).ord_zero_le
  wellFounded := (specLeadingPBW hC hg hw).wellFounded
  x α := monomial R hC hg hw ((koszulIndex w α).1, 0, (koszulIndex w α).2.2)
  K :=
    { toFun := fun μ => K k R ζ (e μ.toAdd)
      map_one' := by rw [toAdd_one, map_zero, K_zero]
      map_mul' := fun μ ν => by rw [toAdd_mul, map_add, K_mul_K] }
  twist μ α :=
    ((ζ ^ (-R.rootForm (C.wordWeight w (koszulIndex w α).1) (e μ) +
      R.rootForm (C.wordWeight w (koszulIndex w α).2.2) (e μ)) : kˣ) : k)
  x_zero := by
    have h := ofRootLattice_specMonomial (R := R) hC hg hw (koszulIndex w 0)
    have h' : specMonomial hC hg hw (koszulIndex w 0) = 1 := (specLeadingPBW hC hg hw).x_zero
    rw [h', map_one] at h
    rw [h]
    simp [koszulIndex]
  K_mul_x μ α := by
    change K k R ζ (e μ) * monomial R hC hg hw (_, 0, _) =
      _ • (monomial R hC hg hw (_, 0, _) * K k R ζ (e μ))
    rw [K_mul_monomial, monomial_mul_K, smul_smul, ← Units.val_mul, ← zpow_add, add_zero, zero_add,
      add_neg_cancel_right]
  basis := (exists_basis_monomial_mul_K hC hg hw hR e).choose
  basis_apply p := (exists_basis_monomial_mul_K hC hg hw hR e).choose_spec p
  x_mul α β := by
    refine ⟨((ζ ^ R.monomialTwist w ((koszulIndex w α).1, 0, (koszulIndex w α).2.2)
      ((koszulIndex w β).1, 0, (koszulIndex w β).2.2) : kˣ) : k), Units.ne_zero _, ?_⟩
    have h := monomial_mul_sub_mem (R := R) hC hg hw ((koszulIndex w α).1, 0, (koszulIndex w α).2.2)
      ((koszulIndex w β).1, 0, (koszulIndex w β).2.2)
    simp only [Prod.mk_add_mk, add_zero] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨⟨a, y, b⟩, hc, rfl⟩
    let γ : Fin (w.length + w.length) → ℕ := Fin.append a b
    have hγ : koszulIndex w γ = (a, 0, b) := Prod.ext (funext fun r => Fin.append_left _ _ r)
      (Prod.ext rfl (funext fun r => Fin.append_right _ _ r))
    have hb := (exists_basis_monomial_mul_K hC hg hw hR e).choose_spec (γ, e.symm y)
    rw [e.apply_symm_apply, hγ, monomial_mul_K, zero_add, ← Units.smul_def, eq_comm,
      ← eq_inv_smul_iff] at hb
    rw [SetLike.mem_coe, hb, Units.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(γ, e.symm y), ?_, rfl⟩)
    change dckOrd C w (koszulIndex w γ) < dckOrd C w (koszulIndex w (α + β))
    rw [hγ]
    exact dckOrd_lt_of_isDckLower hc

include hC hg in
/-- **The trivial module** has a projective dimension at most the number of roots plus the rank of
the lattice. -/
theorem hasProjectiveDimensionLT_augmentationModule [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hR : Function.Injective (rootSum R)) (hw : C.IsLongestWord w)
    (ε : latticeSpecialization k R ζ →ₐ[k] k) (hε : ∀ x, ε (K k R ζ x) = 1) :
    HasProjectiveDimensionLT ε.augmentationModule (2 * w.length + Module.finrank ℤ Λ + 1) := by
  have h := (leadingPBW hC hg hw hR
    (Module.finBasis ℤ Λ).equivFun.symm.toAddEquiv).hasProjectiveDimensionLT_augmentationModule ε
    fun _ => hε _
  rwa [Fintype.card_fin, Fintype.card_fin, ← two_mul] at h

end QuantumGroup.Uq.latticeSpecialization
