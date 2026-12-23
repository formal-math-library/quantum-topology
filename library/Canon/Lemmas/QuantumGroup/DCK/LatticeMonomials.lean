/-
The PBW basis of the specialised form with the torus of a lattice.
-/
import Canon.Lemmas.QuantumGroup.DCK.DepthGrading
import Canon.Lemmas.QuantumGroup.DCK.Finite
import Canon.Lemmas.QuantumGroup.DCK.LatticeRelations
import Canon.Lemmas.QuantumGroup.DCK.MonomialDegrees
import Canon.Lemmas.QuantumGroup.SimplyConnected

/-!
# The PBW basis of the specialised form with the torus of a lattice

The specialised form `U_ζ` of the root lattice lies in the one of a lattice datum `R`, and there
`K_x y = ζ ^ B(γ, x) • y K_x` for `y` of degree `γ`.  The monomials `F^a K_x E^b` are a basis, with
`x` in the lattice of `R`.

## Main definitions

* `LatticeDatum.rootForm`: the pairing `B` of the root lattice with the lattice of a datum.
* `Uq.latticeSpecialization.ofRootLattice`: the inclusion of `U_ζ`.
* `Uq.latticeSpecialization.monomial`: the monomials of a longest word.

## Main results

* `Uq.latticeSpecialization.K_mul_ofRootLattice`: the commutation with homogeneous elements.
* `Uq.latticeSpecialization.exists_basis_monomial`: the basis.
-/

noncomputable section

namespace QuantumGroup

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

/-- The pairing of the root lattice with the lattice of a datum that extends the pairings with the
simple roots. -/
def LatticeDatum.rootForm (R : LatticeDatum C Λ) : (I →₀ ℤ) →+ Λ →+ ℤ :=
  Finsupp.liftAddHom fun i => zmultiplesHom (Λ →+ ℤ) (R.pairing i)

/-- The pairing with a simple root. -/
@[simp]
theorem LatticeDatum.rootForm_single (R : LatticeDatum C Λ) (i : I) (x : Λ) :
    R.rootForm (Finsupp.single i 1) x = R.pairing i x := by
  simp [rootForm]

namespace Uq

variable {k : Type*} [Field k] {R : LatticeDatum C Λ} {ζ : kˣ}

namespace latticeSpecialization

variable (R) in
/-- The specialised form of the root lattice in the one of `R`. -/
def ofRootLattice : deConciniKacSpecialization k C ζ →ₐ[k] latticeSpecialization k R ζ :=
  map (R := RootDatum.rootLattice C) (rootSum R) (rootSum_root R) (pairing_rootSum R)

/-- The inclusion sends `E_i` to `E_i`. -/
@[simp]
theorem ofRootLattice_E (i : I) :
    ofRootLattice R (deConciniKacSpecialization.E k C ζ i) = E k R ζ i :=
  map_E (R := RootDatum.rootLattice C) _ _ _ i

/-- The inclusion sends `F_i` to `F_i`. -/
@[simp]
theorem ofRootLattice_F (i : I) :
    ofRootLattice R (deConciniKacSpecialization.F k C ζ i) = F k R ζ i :=
  map_F (R := RootDatum.rootLattice C) _ _ _ i

/-- The inclusion sends `K_μ` to `K_μ`. -/
@[simp]
theorem ofRootLattice_K (μ : I →₀ ℤ) :
    ofRootLattice R (deConciniKacSpecialization.K k C ζ μ) = K k R ζ (rootSum R μ) :=
  map_K (R := RootDatum.rootLattice C) _ _ _ μ

/-- **A torus element commutes with a homogeneous element up to a power of `ζ`.** -/
theorem K_mul_ofRootLattice (hg : IsGoodValue C ζ) {γ : I →₀ ℤ}
    {y : deConciniKacSpecialization k C ζ} (hy : y ∈ specPart hg γ) (x : Λ) :
    K k R ζ x * ofRootLattice R y =
      ((ζ ^ R.rootForm γ x : kˣ) : k) • (ofRootLattice R y * K k R ζ x) := by
  obtain ⟨y, hy, rfl⟩ := hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    rw [← hl]
    clear hl
    induction l with
    | nil => simp
    | cons s l ih =>
      have hs : K k R ζ x *
            ofRootLattice R (specHom hg (generator k ζ (RootDatum.rootLattice C) s)) =
          ((ζ ^ R.rootForm (symbolDegree (RootDatum.rootLattice C) s) x : kˣ) : k) •
            (ofRootLattice R (specHom hg (generator k ζ (RootDatum.rootLattice C) s)) *
              K k R ζ x) := by
        rcases s with i | i | μ
        · show _ * ofRootLattice R (specHom hg (Uq.E _ _ _ i)) =
            ((ζ ^ R.rootForm (Finsupp.single i 1) x : kˣ) : k) •
              (ofRootLattice R (specHom hg (Uq.E _ _ _ i)) * _)
          rw [specHom_E, ofRootLattice_E, K_mul_E, R.rootForm_single]
        · show _ * ofRootLattice R (specHom hg (Uq.F _ _ _ i)) =
            ((ζ ^ R.rootForm (-Finsupp.single i 1) x : kˣ) : k) •
              (ofRootLattice R (specHom hg (Uq.F _ _ _ i)) * _)
          rw [specHom_F, ofRootLattice_F, K_mul_F, map_neg, AddMonoidHom.neg_apply,
            R.rootForm_single]
        · show _ * ofRootLattice R (specHom hg (Uq.K _ _ _ μ)) = ((ζ ^ R.rootForm 0 x : kˣ) : k) •
              (ofRootLattice R (specHom hg (Uq.K _ _ _ μ)) * _)
          rw [specHom_K, ofRootLattice_K, K_mul_K, K_mul_K, add_comm]
          simp
      rw [AlgHom.toLinearMap_apply] at ih ⊢
      rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, map_mul, map_mul,
        ← mul_assoc, hs, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, map_add,
        AddMonoidHom.add_apply, zpow_add, Units.val_mul, mul_assoc]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, mul_add, add_mul, smul_add, hy, hz]
  | smul c y _ hy => rw [map_smul, map_smul, mul_smul_comm, smul_mul_assoc, hy, smul_comm]

end latticeSpecialization

section Monomials

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) (hg : IsGoodValue C ζ) {w : List I}
  (hw : C.IsLongestWord w)

/-- The degree of a monomial. -/
theorem specMonomial_mem_specPart (p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    specMonomial hC hg hw p ∈ specPart hg (C.wordWeight w p.2.2 - C.wordWeight w p.1) := by
  obtain ⟨b, hb⟩ := exists_basis_specMonomial hC hg hw
  have hp : specMonomial hC hg hw p ∈ iSup (specPart hg) := by
    rw [iSup_specPart]
    trivial
  obtain ⟨f, hf, hfp⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hp
  have hrepr (γ) (r) (hr : C.wordWeight w r.2.2 - C.wordWeight w r.1 ≠ γ) : b.repr (f γ) r = 0 := by
    have h1 := specPart_le_span_specMonomial hC hg hw γ (hf γ)
    rw [← hb, Module.Basis.mem_span_image] at h1
    by_contra h
    exact hr (h1 (Finsupp.mem_support_iff.2 h))
  set γ₀ := C.wordWeight w p.2.2 - C.wordWeight w p.1 with hγ₀
  suffices h : f γ₀ = specMonomial hC hg hw p from h ▸ hf γ₀
  refine b.repr.injective (Finsupp.ext fun r => ?_)
  by_cases hr : C.wordWeight w r.2.2 - C.wordWeight w r.1 = γ₀
  · rw [← hfp, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    refine (Finset.sum_eq_single γ₀ (fun γ _ h => hrepr γ r fun h' => h (h'.symm.trans hr))
      fun h => ?_).symm
    rw [Finsupp.notMem_support_iff.1 h, map_zero, Finsupp.zero_apply]
  · rw [hrepr γ₀ r hr, ← hb, b.repr_self, Finsupp.single_eq_of_ne fun h => hr (by rw [h])]

/-- A monomial is the product of its three parts. -/
theorem specMonomial_eq_mul_K_mul (a b : Fin w.length → ℕ) (μ : I →₀ ℤ) :
    specMonomial hC hg hw (a, μ, b) = specMonomial hC hg hw (a, 0, 0) *
      deConciniKacSpecialization.K k C ζ μ * specMonomial hC hg hw (0, 0, b) := by
  obtain ⟨f, x, -, h⟩ := exists_specMonomial_eq_prod hC hg hw
  have h0 : deConciniKacSpecialization.K k C ζ 0 = 1 := by
    rw [← specHom_K hg, K_zero, map_one]
  simp [h, h0, List.prod_eq_one]

namespace latticeSpecialization

variable (R) in
/-- The monomial `F^a K_x E^b` of a longest word. -/
def monomial (p : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) : latticeSpecialization k R ζ :=
  ofRootLattice R (specMonomial hC hg hw (p.1, 0, 0)) * K k R ζ p.2.1 *
    ofRootLattice R (specMonomial hC hg hw (0, 0, p.2.2))

/-- The monomials of `U_ζ`. -/
theorem ofRootLattice_specMonomial (p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    ofRootLattice R (specMonomial hC hg hw p) =
      monomial R hC hg hw (p.1, rootSum R p.2.1, p.2.2) := by
  rw [monomial, ← ofRootLattice_K, ← map_mul, ← map_mul, ← specMonomial_eq_mul_K_mul hC hg hw]

/-- A torus element moved into a monomial from the left. -/
theorem K_mul_monomial (x y : Λ) (a b : Fin w.length → ℕ) :
    K k R ζ x * monomial R hC hg hw (a, y, b) =
      ((ζ ^ (-R.rootForm (C.wordWeight w a) x) : kˣ) : k) •
        monomial R hC hg hw (a, x + y, b) := by
  have h := K_mul_ofRootLattice (R := R) hg (specMonomial_mem_specPart hC hg hw (a, 0, 0)) x
  rw [map_zero, zero_sub, map_neg, AddMonoidHom.neg_apply] at h
  rw [monomial, monomial, ← mul_assoc, ← mul_assoc, h, smul_mul_assoc, smul_mul_assoc,
    mul_assoc (ofRootLattice R _) (K k R ζ x), K_mul_K]

/-- A torus element moved into a monomial from the right. -/
theorem monomial_mul_K (x y : Λ) (a b : Fin w.length → ℕ) :
    monomial R hC hg hw (a, y, b) * K k R ζ x =
      ((ζ ^ (-R.rootForm (C.wordWeight w b) x) : kˣ) : k) •
        monomial R hC hg hw (a, y + x, b) := by
  have h := congrArg (((ζ ^ (-R.rootForm (C.wordWeight w b) x) : kˣ) : k) • ·)
    (K_mul_ofRootLattice (R := R) hg (specMonomial_mem_specPart hC hg hw (0, 0, b)) x)
  rw [map_zero, sub_zero, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one, one_smul] at h
  rw [monomial, monomial, mul_assoc, ← h, mul_smul_comm, ← mul_assoc,
    mul_assoc (ofRootLattice R _) (K k R ζ y), K_mul_K]

/-- **The monomials `F^a K_x E^b` are a basis**, `x` in the lattice of the datum. -/
theorem exists_basis_monomial (hR : Function.Injective (rootSum R)) :
    ∃ b : Module.Basis ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) k
      (latticeSpecialization k R ζ), ⇑b = monomial R hC hg hw := by
  obtain ⟨b, hb⟩ := exists_basis_specMonomial hC hg hw
  let s : Λ ⧸ (rootSum R).range → Λ := Quotient.out
  have hs (c) : (s c : Λ ⧸ (rootSum R).range) = c := QuotientAddGroup.out_eq' c
  have hr (μ) : ((rootSum R μ : Λ) : Λ ⧸ (rootSum R).range) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 ⟨μ, rfl⟩
  let e := LinearEquiv.ofBijective _ (bijective_sumMap (k := k) (R := RootDatum.rootLattice C)
    (rootSum R) (rootSum_root R) (pairing_rootSum R) ζ hR hs)
  let b' : Module.Basis _ k (latticeSpecialization k (RootDatum.rootLattice C) ζ) := b
  let E : (Σ _ : Λ ⧸ (rootSum R).range, (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ≃
      (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ) :=
    Equiv.ofBijective (fun p => (p.2.1, rootSum R p.2.2.1 + s p.1, p.2.2.2)) (by
      constructor
      · rintro ⟨c, a, μ, a'⟩ ⟨c', b, ν, b'⟩ h
        obtain ⟨rfl, h', rfl⟩ : a = b ∧ rootSum R μ + s c = rootSum R ν + s c' ∧ a' = b' := by
          simpa using h
        have hc : c = c' := by
          simpa [hs, hr] using congrArg (fun x : Λ => (x : Λ ⧸ (rootSum R).range)) h'
        subst hc
        rw [hR (add_right_cancel h')]
      · rintro ⟨a, x, a'⟩
        obtain ⟨μ, hμ⟩ : x - s x ∈ (rootSum R).range := by
          rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hs, sub_self]
        exact ⟨⟨x, a, μ, a'⟩, by simp [hμ]⟩)
  refine ⟨(((Finsupp.basis fun _ => b').map e).reindex E).unitsSMul fun p =>
    ζ ^ R.rootForm (C.wordWeight w p.2.2) (s p.2.1), ?_⟩
  funext p
  obtain ⟨⟨c, a, μ, a'⟩, rfl⟩ := E.surjective p
  have hc : ((rootSum R μ + s c : Λ) : Λ ⧸ (rootSum R).range) = c := by
    rw [QuotientAddGroup.mk_add, hr, zero_add, hs]
  have he : e (Finsupp.single c (b' (a, μ, a'))) =
      ofRootLattice R (specMonomial hC hg hw (a, μ, a')) * K k R ζ (s c) := by
    rw [← hb]
    exact sumMap_single (R := RootDatum.rootLattice C) _ _ _ ζ s c _
  rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
    Module.Basis.map_apply, Finsupp.coe_basis]
  change ζ ^ R.rootForm (C.wordWeight w a') (s ((rootSum R μ + s c : Λ) : Λ ⧸ _)) •
    e (Finsupp.single c (b' (a, μ, a'))) = monomial R hC hg hw (a, rootSum R μ + s c, a')
  rw [he, ofRootLattice_specMonomial, monomial_mul_K, hc, Units.smul_def, smul_smul,
    ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]

end latticeSpecialization

end Monomials

end Uq

end QuantumGroup

end
