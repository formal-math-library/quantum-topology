/-
The leading terms of products of PBW monomials with the torus of a lattice.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeMonomials
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationLeading

/-!
# The specialised form with the torus of a lattice has a leading basis

The product of two monomials `F^a K_x E^b` is a power of `ζ` times the monomial of the sum of the
indices, modulo monomials of smaller order.

## Main definitions

* `CartanDatum.monomialOrd`: the order of an index, over an injective map of the lattice to a
  linearly ordered group.
* `LatticeDatum.monomialTwist`: the exponent of `ζ` in the leading coefficient.

## Main results

* `Uq.latticeSpecialization.monomial_mul_sub_mem`: the straightening.
* `Uq.latticeSpecialization.isLeadingBasis_monomial`: the leading basis.
-/

noncomputable section

open LeadingExponent

namespace QuantumGroup

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

/-- The exponent of `ζ` in the leading coefficient of a product of two monomials. -/
def LatticeDatum.monomialTwist (R : LatticeDatum C Λ) (w : List I)
    (p p' : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) : ℤ :=
  C.wordTwist w p.1 p'.1 + C.wordTwist w p.2.2 p'.2.2 -
    R.rootForm (C.wordWeight w p'.1) p.2.1 - R.rootForm (C.wordWeight w p.2.2) p'.2.1

variable [Fintype I]

variable (C) in
/-- The order of an index of the monomials: the order of the two exponents, then the lattice
component. -/
def CartanDatum.monomialOrd {Γ : Type*} [AddCommGroup Γ] (w : List I) (o : Λ →+ Γ) :
    (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ) →+
      (ℤ ×ₗ Lex (Fin w.length → ℤ) ×ₗ Lex (Fin w.length → ℤ) ×ₗ
        Lex (Fin (Fintype.card I) → ℤ)) ×ₗ Γ where
  toFun p := toLex (Uq.dckOrd C w (p.1, 0, p.2.2), o p.2.1)
  map_zero' := by
    rw [Prod.fst_zero, Prod.snd_zero, Prod.fst_zero, Prod.snd_zero, map_zero, Prod.mk_zero_zero,
      Prod.mk_zero_zero, map_zero]
    rfl
  map_add' p p' := by
    have h : (((p + p').1, 0, (p + p').2.2) :
        (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) =
        (p.1, 0, p.2.2) + (p'.1, 0, p'.2.2) := by
      simp
    rw [h, map_add, Prod.snd_add, Prod.fst_add, map_add]
    rfl

namespace Uq

variable {k : Type*} [Field k] {R : LatticeDatum C Λ} {ζ : kˣ} [DecidableEq I]
  (hC : C.IsFiniteType) (hg : IsGoodValue C ζ) {w : List I} (hw : C.IsLongestWord w)

namespace latticeSpecialization

/-- A monomial of `U_ζ` times a torus element. -/
theorem ofRootLattice_specMonomial_mul_K
    (p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) (x : Λ) :
    ofRootLattice R (specMonomial hC hg hw p) * K k R ζ x =
      ((ζ ^ (-R.rootForm (C.wordWeight w p.2.2) x) : kˣ) : k) •
        monomial R hC hg hw (p.1, rootSum R p.2.1 + x, p.2.2) := by
  rw [ofRootLattice_specMonomial, monomial_mul_K]

/-- **The straightening of a product of two monomials.** -/
theorem monomial_mul_sub_mem (p p' : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) :
    monomial R hC hg hw p * monomial R hC hg hw p' -
      ((ζ ^ R.monomialTwist w p p' : kˣ) : k) • monomial R hC hg hw (p + p') ∈
    Submodule.span k (monomial R hC hg hw ''
      {c | IsDckLower C w (c.1, 0, c.2.2) ((p + p').1, 0, (p + p').2.2)}) := by
  obtain ⟨a, x, b⟩ := p
  obtain ⟨a', x', b'⟩ := p'
  have key := specMonomial_mul_sub_mem hC hg hw (a, 0, b) (a', 0, b')
  have hspan (z) (hz : z ∈ Submodule.span k (specMonomial hC hg hw ''
      {c | IsDckLower C w c ((a, 0, b) + (a', 0, b'))})) :
      ofRootLattice R z * K k R ζ (x + x') ∈ Submodule.span k (monomial R hC hg hw ''
        {c | IsDckLower C w (c.1, 0, c.2.2) (a + a', 0, b + b')}) := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨c, hc, rfl⟩ := hz
      rw [ofRootLattice_specMonomial_mul_K]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
      exact hc
    | zero => rw [map_zero, zero_mul]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add, add_mul]; exact add_mem hy hz
    | smul c y _ hy => rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ _ hy
  have h1 (a b : Fin w.length → ℕ) (x : Λ) : monomial R hC hg hw (a, x, b) =
      ((ζ ^ R.rootForm (C.wordWeight w b) x : kˣ) : k) •
        (ofRootLattice R (specMonomial hC hg hw (a, 0, b)) * K k R ζ x) := by
    rw [ofRootLattice_specMonomial_mul_K, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel,
      zpow_zero, Units.val_one, one_smul, map_zero, zero_add]
  have h2 := K_mul_ofRootLattice (R := R) hg (specMonomial_mem_specPart hC hg hw (a', 0, b')) x
  set N := R.rootForm (C.wordWeight w b) x + R.rootForm (C.wordWeight w b') x' +
    R.rootForm (C.wordWeight w b' - C.wordWeight w a') x with hN
  have h3 : monomial R hC hg hw (a, x, b) * monomial R hC hg hw (a', x', b') =
      ((ζ ^ N : kˣ) : k) • (ofRootLattice R (specMonomial hC hg hw (a, 0, b) *
        specMonomial hC hg hw (a', 0, b')) * K k R ζ (x + x')) := by
    rw [h1 a, h1 a', smul_mul_smul_comm, mul_assoc, ← mul_assoc (K k R ζ x), h2, smul_mul_assoc,
      mul_assoc (ofRootLattice R _) (K k R ζ x), K_mul_K, mul_smul_comm, ← mul_assoc, ← map_mul,
      smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
  have h4 : ((ζ ^ R.monomialTwist w (a, x, b) (a', x', b') : kˣ) : k) •
      monomial R hC hg hw (a + a', x + x', b + b') =
      ((ζ ^ N : kˣ) : k) • (((ζ ^ dckTwist C w (a, 0, b) (a', 0, b') : kˣ) : k) •
        (ofRootLattice R (specMonomial hC hg hw (a + a', 0, b + b')) * K k R ζ (x + x'))) := by
    rw [h1 (a + a'), smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add,
      ← zpow_add]
    congr 3
    simp only [hN, LatticeDatum.monomialTwist, dckTwist, map_add, map_sub, map_zero,
      AddMonoidHom.add_apply, AddMonoidHom.sub_apply]
    ring
  have h5 := Submodule.smul_mem _ ((ζ ^ N : kˣ) : k) (hspan _ key)
  rw [map_sub, sub_mul, smul_sub, ← h3, map_smul, smul_mul_assoc] at h5
  exact h4 ▸ h5

/-- **The monomials are a leading basis.** -/
theorem isLeadingBasis_monomial {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] {o : Λ →+ Γ}
    (ho : Function.Injective o)
    (b : Module.Basis ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) k
      (latticeSpecialization k R ζ)) (hb : ⇑b = monomial R hC hg hw) :
    IsLeadingBasis b (C.monomialOrd w o) fun p p' =>
      ((ζ ^ R.monomialTwist w p p' : kˣ) : k) where
  ord_injective p p' h := by
    have h' : dckOrd C w (p.1, 0, p.2.2) = dckOrd C w (p'.1, 0, p'.2.2) ∧ o p.2.1 = o p'.2.1 := by
      simpa [CartanDatum.monomialOrd] using h
    have h1 := dckOrd_injective w h'.1
    simp only [Prod.mk.injEq, true_and] at h1
    exact Prod.ext h1.1 (Prod.ext (ho h'.2) h1.2)
  coeff_ne_zero _ _ := Units.ne_zero _
  mul_sub_mem p p' := by
    rw [hb, ← map_add]
    refine Submodule.span_mono ?_ (monomial_mul_sub_mem hC hg hw p p')
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨c, Prod.Lex.toLex_lt_toLex.2 (Or.inl (dckOrd_lt_of_isDckLower hc)), congrFun hb c⟩

end latticeSpecialization

end Uq

end QuantumGroup

end
