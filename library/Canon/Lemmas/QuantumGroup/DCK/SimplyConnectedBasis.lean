/-
The leading basis of the specialised simply connected form.
-/
import Canon.Lemmas.QuantumGroup.DCK.BracketWeight
import Canon.Lemmas.QuantumGroup.DCK.SimplyConnected
import Canon.Lemmas.QuantumGroup.DCK.WeightRadical

/-!
# The leading basis of the specialised simply connected form

Let `x_(a,b)` be the monomials of a longest word in the root vectors.  At a good value `ζ` of the
parameter the products `x_(a,b) K_λ`, for `λ` in the weight lattice, are a leading basis of the
specialised simply connected form.  At a primitive `l`-th root of unity, `l > 1` odd and prime to
every `d_i`, those with all exponents divisible by `l` form a central lattice.

## Main definitions

* `Uq.simplyConnectedSpecialization.monomial`: the products `x_(a,b) K_λ`.

## Main results

* `Uq.simplyConnectedSpecialization.K_mul_ofAdjoint`: `K_λ` commutes with a homogeneous element up
  to a power of `ζ`.
* `Uq.simplyConnectedSpecialization.exists_basis_monomial`: the monomials are a basis.
* `Uq.simplyConnectedSpecialization.isLeadingBasis_monomial`: they are a leading basis.
* `Uq.simplyConnectedSpecialization.isCentralLattice_monomial`: the central lattice.
-/

noncomputable section

open LeadingExponent

namespace QuantumGroup

namespace Uq

/-- A group-like generator commutes with a homogeneous element of the quantum group of the root
lattice up to the power of `q` given by the pairing. -/
theorem K_mul_ofRootLattice_of_mem_gradedPart {I k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}
    {γ : I →₀ ℤ} {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ gradedPart k q (RootDatum.rootLattice C) γ) (lam : I →₀ ℤ) :
    K k q C.weightDatum lam * ofRootLattice q C.weightDatum x =
      ((q ^ C.weightPairing γ lam : kˣ) : k) •
        (ofRootLattice q C.weightDatum x * K k q C.weightDatum lam) := by
  have hp : ∀ i, C.weightDatum.pairing i lam = C.weightPairing (Finsupp.single i 1) lam :=
    fun i => by
      rw [C.weightPairing_single_left, one_mul]
      rfl
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    rw [← hl]
    clear hl
    induction l with
    | nil =>
      rw [List.map_nil, List.map_nil, List.sum_nil, List.prod_nil, map_zero,
        AddMonoidHom.zero_apply, zpow_zero, Units.val_one, one_smul, map_one, mul_one, one_mul]
    | cons s l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, map_mul, ← mul_assoc,
        map_add, AddMonoidHom.add_apply, zpow_add, Units.val_mul]
      have hs : K k q C.weightDatum lam *
          ofRootLattice q C.weightDatum (generator k q (RootDatum.rootLattice C) s) =
          ((q ^ C.weightPairing (symbolDegree (RootDatum.rootLattice C) s) lam : kˣ) : k) •
            (ofRootLattice q C.weightDatum (generator k q (RootDatum.rootLattice C) s) *
              K k q C.weightDatum lam) := by
        rcases s with i | i | ν
        · show _ * ofRootLattice q C.weightDatum (E _ _ _ i) =
            _ • (ofRootLattice q C.weightDatum (E _ _ _ i) * _)
          rw [ofRootLattice_E, K_mul_E, hp]
          rfl
        · show _ * ofRootLattice q C.weightDatum (F _ _ _ i) =
            _ • (ofRootLattice q C.weightDatum (F _ _ _ i) * _)
          rw [ofRootLattice_F, K_mul_F, hp, ← AddMonoidHom.neg_apply, ← map_neg]
          rfl
        · show _ * ofRootLattice q C.weightDatum (K _ _ _ ν) =
            ((q ^ C.weightPairing 0 lam : kˣ) : k) •
              (ofRootLattice q C.weightDatum (K _ _ _ ν) * _)
          rw [map_zero, AddMonoidHom.zero_apply, zpow_zero, Units.val_one, one_smul,
            ofRootLattice_K, K_comm]
      rw [hs, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, mul_assoc]
  | zero => rw [map_zero, mul_zero, zero_mul, smul_zero]
  | add y z _ _ hy hz => rw [map_add, mul_add, hy, hz, add_mul, smul_add]
  | smul c y _ hy => rw [map_smul, mul_smul_comm, hy, smul_mul_assoc, smul_comm]

namespace simplyConnectedSpecialization

variable {I k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}
  {hζ' : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1}

/-- **`K_λ` commutes with a homogeneous element** up to a power of `ζ`. -/
theorem K_mul_ofAdjoint {γ : I →₀ ℤ} {x : dckLocalForm k C ζ}
    (hx : (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∈
      gradedPart (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) γ) (lam : I →₀ ℤ) :
    K k C ζ hζ' lam * ofAdjoint k C ζ hζ' (dckLocalMk k C ζ x) =
      ((ζ ^ C.weightPairing γ lam : kˣ) : k) •
        (ofAdjoint k C ζ hζ' (dckLocalMk k C ζ x) * K k C ζ hζ' lam) := by
  obtain ⟨p, hp, hpx⟩ := exists_smul_mem_formBase x.2
  rw [dckLocalMk_apply, dckLocalMkFun_eq x hp ⟨_, hpx⟩ rfl, map_smul, ofAdjoint_mk, mul_smul_comm,
    smul_mul_assoc, smul_comm (_ : k) (_ : k)]
  congr 1
  rw [← deConciniKacSpecialization.evalAt_zpow, K, ← map_mul, ← map_mul]
  exact mk_smul k C ζ hζ' _ _ _
    (K_mul_ofRootLattice_of_mem_gradedPart (Submodule.smul_mem _ _ hx) lam)

end simplyConnectedSpecialization

section Monomial

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] {C : CartanDatum I}

/-- The monomials are homogeneous. -/
theorem dckMonomial_mem_gradedPart {q : kˣ} (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsReducedWord w)
    (p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    dckMonomial hC hq w p ∈ gradedPart k q (RootDatum.rootLattice C)
      (C.wordWeight w p.2.2 - C.wordWeight w p.1) := by
  have hF : monomialSpan k q C (F k q (RootDatum.rootLattice C)) (C.wordWeight w p.1) ≤
      gradedPart k q (RootDatum.rootLattice C) (-C.wordWeight w p.1) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, hl, rfl⟩
    rw [← hl]
    exact prod_F_mem_gradedPart l
  have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
    (hF (chevalleyHom_mem_monomialSpan_F (monoInc_mem_monomialSpan_E hC hq hw p.1)))
    (K_mem_gradedPart k q (RootDatum.rootLattice C) p.2.1)) (monoInc_mem_gradedPart hC hq w p.2.2)
  rwa [add_zero, neg_add_eq_sub] at h

variable {ζ : kˣ} (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ)

/-- The torus component of a monomial can be moved to the right. -/
theorem specMonomial_eq_smul_mul_K {w : List I} (hw : C.IsLongestWord w)
    (a b : Fin w.length → ℕ) (μ : I →₀ ℤ) :
    specMonomial hC hζ hw (a, μ, b) = ((ζ ^ C.latticeForm (C.wordWeight w b) μ : kˣ) : k) •
      (specMonomial hC hζ hw (a, 0, b) * deConciniKacSpecialization.K k C ζ μ) := by
  obtain ⟨t, ht, ht'⟩ := exists_regularAt_zpow ζ (C.latticeForm (C.wordWeight w b) μ)
  rw [← ht', specMonomial, specMonomial, ← dckLocalMk_localK, ← map_mul, ← dckLocalMk_localSMul]
  congr 1
  apply Subtype.ext
  rw [coe_localSMul, MulMemClass.coe_mul, coe_localK, ht]
  simp only [dckMonomial, K_zero, mul_one]
  rw [mul_assoc, K_mul_of_mem_gradedPart (monoInc_mem_gradedPart hC _ w b), mul_smul_comm,
    mul_assoc]

namespace simplyConnectedSpecialization

variable (hζ' : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1)

/-- The monomials `x_(a,b) K_λ` of the specialised simply connected form. -/
def monomial {w : List I} (hw : C.IsLongestWord w)
    (p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    simplyConnectedSpecialization k C ζ hζ' :=
  ofAdjoint k C ζ hζ' (specMonomial hC hζ hw (p.1, 0, p.2.2)) * K k C ζ hζ' p.2.1

/-- `K_λ` commutes with the image of a monomial up to a power of `ζ`. -/
theorem K_mul_ofAdjoint_specMonomial {w : List I} (hw : C.IsLongestWord w)
    (p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) (lam : I →₀ ℤ) :
    K k C ζ hζ' lam * ofAdjoint k C ζ hζ' (specMonomial hC hζ hw p) =
      ((ζ ^ C.weightPairing (C.wordWeight w p.2.2 - C.wordWeight w p.1) lam : kˣ) : k) •
        (ofAdjoint k C ζ hζ' (specMonomial hC hζ hw p) * K k C ζ hζ' lam) :=
  K_mul_ofAdjoint (dckMonomial_mem_gradedPart hC _ hw.1 p) lam

/-- The image of a monomial times a `K_λ` is a multiple of a monomial. -/
theorem ofAdjoint_specMonomial_mul_K {w : List I} (hw : C.IsLongestWord w)
    (p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) (lam : I →₀ ℤ) :
    ofAdjoint k C ζ hζ' (specMonomial hC hζ hw p) * K k C ζ hζ' lam =
      ((ζ ^ C.latticeForm (C.wordWeight w p.2.2) p.2.1 : kˣ) : k) • monomial hC hζ hζ' hw
        (p.1, Finsupp.equivFunOnFinite.symm (rootSum C.weightDatum p.2.1) + lam, p.2.2) := by
  obtain ⟨a, μ, b⟩ := p
  rw [specMonomial_eq_smul_mul_K, map_smul, map_mul, ofAdjoint_K, smul_mul_assoc, mul_assoc,
    (K_relations k C ζ hζ').2]
  rfl

/-- The product of two monomials. -/
theorem monomial_mul_monomial {w : List I} (hw : C.IsLongestWord w)
    (p p' : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    monomial hC hζ hζ' hw p * monomial hC hζ hζ' hw p' =
      ((ζ ^ C.weightPairing (C.wordWeight w p'.2.2 - C.wordWeight w p'.1) p.2.1 : kˣ) : k) •
        (ofAdjoint k C ζ hζ' (specMonomial hC hζ hw (p.1, 0, p.2.2) *
          specMonomial hC hζ hw (p'.1, 0, p'.2.2)) * K k C ζ hζ' (p.2.1 + p'.2.1 : I →₀ ℤ)) := by
  rw [monomial, monomial, mul_assoc, ← mul_assoc (K k C ζ hζ' _), K_mul_ofAdjoint_specMonomial,
    smul_mul_assoc, mul_smul_comm, mul_assoc, (K_relations k C ζ hζ').2, ← mul_assoc, ← map_mul,
    Finsupp.coe_add]

/-- The monomials span. -/
theorem span_monomial {w : List I} (hw : C.IsLongestWord w) :
    Submodule.span k (Set.range (monomial hC hζ hζ' hw)) = ⊤ := by
  rw [eq_top_iff, ← span_ofAdjoint_mul_K k C ζ hζ']
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, lam, rfl⟩
  have hx : x ∈ Submodule.span k (Set.range (specMonomial hC hζ hw)) := by
    rw [span_specMonomial hC hζ hw]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, rfl⟩ := hy
    have h := ofAdjoint_specMonomial_mul_K hC hζ hζ' hw p (Finsupp.equivFunOnFinite.symm lam)
    rw [Finsupp.coe_equivFunOnFinite_symm] at h
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | zero => rw [map_zero, zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add, add_mul]; exact add_mem hy hz
  | smul c y _ hy => rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ c hy

/-- The monomials are linearly independent. -/
theorem linearIndependent_monomial (hinj : Function.Injective (rootSum C.weightDatum))
    {w : List I} (hw : C.IsLongestWord w) :
    LinearIndependent k (monomial hC hζ hζ' hw) := by
  let _ : Module (deConciniKacSpecialization k C ζ) (simplyConnectedSpecialization k C ζ hζ') :=
    Module.compHom _ (ofAdjoint k C ζ hζ').toRingHom
  have hsmul : ∀ (x : deConciniKacSpecialization k C ζ)
    (y : simplyConnectedSpecialization k C ζ hζ'), x • y = ofAdjoint k C ζ hζ' x * y :=
      fun _ _ => rfl
  have : IsScalarTower k (deConciniKacSpecialization k C ζ)
      (simplyConnectedSpecialization k C ζ hζ') :=
    ⟨fun r x y => by rw [hsmul, hsmul, map_smul, smul_mul_assoc]⟩
  have hK : LinearIndependent (deConciniKacSpecialization k C ζ)
      fun c : (I → ℤ) ⧸ (rootSum C.weightDatum).range => K k C ζ hζ' c.out := by
    rw [linearIndependent_iff']
    intro s g hg
    refine eq_zero_of_sum_ofAdjoint_mul_K_eq_zero hinj s (fun c => c.out) (fun i _ j _ h => ?_) g hg
    rw [← QuotientAddGroup.out_eq' i, ← QuotientAddGroup.out_eq' j, QuotientAddGroup.eq,
      neg_add_eq_sub, ← neg_sub, neg_mem_iff]
    exact h
  have hex : ∀ lam : I → ℤ, ∃ μ, rootSum C.weightDatum μ +
      (lam : (I → ℤ) ⧸ (rootSum C.weightDatum).range).out = lam := fun lam => by
    obtain ⟨μ, hμ⟩ := QuotientAddGroup.eq.mp
      (QuotientAddGroup.out_eq' (lam : (I → ℤ) ⧸ (rootSum C.weightDatum).range))
    exact ⟨μ, by rw [hμ]; abel⟩
  choose μ hμ using hex
  have h := ((linearIndependent_smul (linearIndependent_specMonomial hC hζ hw) hK).comp
    (fun p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) =>
      ((p.1, μ p.2.1, p.2.2), (p.2.1 : (I → ℤ) ⧸ (rootSum C.weightDatum).range)))
    fun p p' h => ?_).units_smul
      fun p => (ζ ^ C.latticeForm (C.wordWeight w p.2.2) (μ p.2.1))⁻¹
  · convert h using 1
    funext p
    have h1 := ofAdjoint_specMonomial_mul_K hC hζ hζ' hw (p.1, μ p.2.1, p.2.2)
      (Finsupp.equivFunOnFinite.symm (p.2.1 : (I → ℤ) ⧸ (rootSum C.weightDatum).range).out)
    have h2 : Finsupp.equivFunOnFinite.symm (rootSum C.weightDatum (μ p.2.1)) +
        Finsupp.equivFunOnFinite.symm (p.2.1 : (I → ℤ) ⧸ (rootSum C.weightDatum).range).out =
        p.2.1 := DFunLike.coe_injective (hμ p.2.1)
    rw [h2, Finsupp.coe_equivFunOnFinite_symm] at h1
    refine ((inv_smul_eq_iff (g := ζ ^ C.latticeForm (C.wordWeight w p.2.2) (μ p.2.1))).mpr ?_).symm
    exact h1
  · simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    have h5 := hμ p.2.1
    rw [h2, h4, hμ] at h5
    exact Prod.ext h1 (Prod.ext (DFunLike.coe_injective h5.symm) h3)

/-- **The monomials are a basis** of the specialised simply connected form. -/
theorem exists_basis_monomial (hinj : Function.Injective (rootSum C.weightDatum))
    {w : List I} (hw : C.IsLongestWord w) :
    ∃ b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) k
      (simplyConnectedSpecialization k C ζ hζ'), ⇑b = monomial hC hζ hζ' hw :=
  ⟨Module.Basis.mk (linearIndependent_monomial hC hζ hζ' hinj hw) (span_monomial hC hζ hζ' hw).ge,
    Module.Basis.coe_mk _ _⟩

/-- **The monomials are a leading basis** of the specialised simply connected form. -/
theorem isLeadingBasis_monomial {w : List I} (hw : C.IsLongestWord w)
    (b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) k
      (simplyConnectedSpecialization k C ζ hζ')) (hb : ⇑b = monomial hC hζ hζ' hw) :
    IsLeadingBasis b (dckOrd C w) fun p p' => ((ζ ^ weightTwist C w p p' : kˣ) : k) where
  ord_injective := dckOrd_injective w
  coeff_ne_zero _ _ := Units.ne_zero _
  mul_sub_mem p p' := by
    have h := specMonomial_mul_sub_mem hC hζ hw (p.1, 0, p.2.2) (p'.1, 0, p'.2.2)
    have e : monomial hC hζ hζ' hw p * monomial hC hζ hζ' hw p' -
        ((ζ ^ weightTwist C w p p' : kˣ) : k) • monomial hC hζ hζ' hw (p + p') =
        ((ζ ^ C.weightPairing (C.wordWeight w p'.2.2 - C.wordWeight w p'.1) p.2.1 : kˣ) : k) •
          (ofAdjoint k C ζ hζ' (specMonomial hC hζ hw (p.1, 0, p.2.2) *
            specMonomial hC hζ hw (p'.1, 0, p'.2.2) -
              ((ζ ^ dckTwist C w (p.1, 0, p.2.2) (p'.1, 0, p'.2.2) : kˣ) : k) •
                specMonomial hC hζ hw ((p.1, 0, p.2.2) + (p'.1, 0, p'.2.2))) *
            K k C ζ hζ' (p.2.1 + p'.2.1 : I →₀ ℤ)) := by
      have ht : weightTwist C w p p' =
          C.weightPairing (C.wordWeight w p'.2.2 - C.wordWeight w p'.1) p.2.1 +
            dckTwist C w (p.1, 0, p.2.2) (p'.1, 0, p'.2.2) := by
        simp only [weightTwist, dckTwist, map_zero, sub_zero]
        ring
      have h0 : (p.1, (0 : I →₀ ℤ), p.2.2) + (p'.1, 0, p'.2.2) =
          (p.1 + p'.1, 0, p.2.2 + p'.2.2) := by
        rw [Prod.mk_add_mk, Prod.mk_add_mk, add_zero]
      rw [monomial_mul_monomial, map_sub (ofAdjoint k C ζ hζ'), map_smul, sub_mul, smul_sub,
        smul_mul_assoc, smul_smul, ← Units.val_mul, ← zpow_add, ← ht, h0]
      rfl
    rw [hb, e]
    refine Submodule.smul_mem _ _ ?_
    generalize specMonomial hC hζ hw (p.1, 0, p.2.2) * specMonomial hC hζ hw (p'.1, 0, p'.2.2) -
      ((ζ ^ dckTwist C w (p.1, 0, p.2.2) (p'.1, 0, p'.2.2) : kˣ) : k) •
        specMonomial hC hζ hw ((p.1, 0, p.2.2) + (p'.1, 0, p'.2.2)) = x at h
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, hc, rfl⟩ := hy
      rw [ofAdjoint_specMonomial_mul_K, ← hb]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
      rw [← map_add]
      exact dckOrd_lt_of_isDckLower hc
    | zero => rw [map_zero, zero_mul]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add, add_mul]; exact add_mem hy hz
    | smul c y _ hy => rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ c hy

/-- **The monomials with exponents divisible by `l` form a central lattice.** -/
theorem isCentralLattice_monomial {l : ℕ} (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hprim : IsPrimitiveRoot (ζ : k) l) [NeZero l] {w : List I}
    (hw : C.IsLongestWord w)
    (b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) k
      (simplyConnectedSpecialization k C ζ hζ')) (hb : ⇑b = monomial hC hζ hζ' hw) :
    IsCentralLattice b l (dckClass l w) (dckRep l w) (dckDiv l w) := by
  obtain ⟨b', hb'⟩ := exists_basis_specMonomial hC hζ hw
  have hQ := isCentralLattice_specMonomial hC hl hodd hd hprim hζ hw b' hb'
  have hone : ∀ n : ℤ, ((ζ ^ (l • n) : kˣ) : k) = 1 := fun n => by
    rw [nsmul_eq_mul, zpow_mul, zpow_natCast,
      (IsPrimitiveRoot.coe_units_iff.mp hprim).pow_eq_one, one_zpow, Units.val_one]
  have hs : ∀ s : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ),
      l • (s.1, (0 : I →₀ ℤ), s.2.2) = ((l • s).1, 0, (l • s).2.2) := fun s => by
    rw [Prod.smul_mk, Prod.smul_mk, smul_zero]
    rfl
  have hadd : ∀ s p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ),
      (s.1, (0 : I →₀ ℤ), s.2.2) + (p.1, 0, p.2.2) = ((s + p).1, 0, (s + p).2.2) := fun s p => by
    rw [Prod.mk_add_mk, Prod.mk_add_mk, add_zero]
    rfl
  refine
    { cl_nsmul := hQ.cl_nsmul
      cl_rep := hQ.cl_rep
      nsmul_div_add := hQ.nsmul_div_add
      div_nsmul_add := hQ.div_nsmul_add
      basis_zero := ?_
      nsmul_mul := fun s p => ?_
      mul_nsmul := fun s p => ?_ }
  · have h0 : ofAdjoint k C ζ hζ' (b' 0) * K k C ζ hζ' 0 = 1 := by
      rw [hQ.basis_zero, map_one, one_mul, (K_relations k C ζ hζ').1]
    rw [hb'] at h0
    rw [hb]
    exact h0
  · have h := hQ.nsmul_mul (s.1, 0, s.2.2) (p.1, 0, p.2.2)
    rw [hb', hs, hadd] at h
    rw [hb, monomial_mul_monomial, h, Prod.smul_snd, Prod.smul_fst, map_nsmul, hone, one_smul]
    rfl
  · have h := hQ.mul_nsmul (s.1, 0, s.2.2) (p.1, 0, p.2.2)
    rw [hb', hs, hadd] at h
    have e : C.weightPairing (C.wordWeight w (l • s).2.2 - C.wordWeight w (l • s).1) p.2.1 =
        l • C.weightPairing (C.wordWeight w s.2.2 - C.wordWeight w s.1) p.2.1 := by
      rw [Prod.smul_snd, Prod.smul_snd, Prod.smul_fst, map_nsmul, map_nsmul, ← nsmul_sub,
        map_nsmul, AddMonoidHom.nsmul_apply]
    rw [hb, monomial_mul_monomial, h, add_comm p.2.1, e, hone, one_smul]
    rfl

end simplyConnectedSpecialization

end Monomial

end Uq

end QuantumGroup
