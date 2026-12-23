/-
The bracket of homogeneous elements with the torus.
-/
import Canon.Lemmas.QuantumGroup.DCK.BracketCenter
import Canon.Lemmas.QuantumGroup.DCK.BracketPos
import Canon.Lemmas.QuantumGroup.DCK.LCenterBasis
import Canon.Lemmas.QuantumGroup.DCK.StraightenPos
import Canon.Lemmas.QuantumGroup.CartanIndependent

/-!
# The torus measures the degree

## Main results

* `Uq.K_mul_of_mem_gradedPart`: `K_μ x = q ^ (γ, μ) x K_μ` for `x` of degree `γ`.
* `Uq.dckPoisson_K_of_mem_gradedPart`: `{x, K_μ} = -((γ, μ) / ζ) x K_μ` for such `x`, when
  `ζ ^ (γ, μ) = 1`.
* `Uq.centreBracket_rootVector_pow_K`: the powers `E_β ^ l`, `F_β ^ l` are eigenvectors of the
  brackets with the `K_(lν)`.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

section Degree

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- A torus element commutes with a homogeneous element up to the power given by the form. -/
theorem K_mul_of_mem_gradedPart {γ : I →₀ ℤ} {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ gradedPart k q (RootDatum.rootLattice C) γ) (μ : I →₀ ℤ) :
    K k q (RootDatum.rootLattice C) μ * x =
      ((q ^ C.latticeForm γ μ : kˣ) : k) • (x * K k q (RootDatum.rootLattice C) μ) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    rw [← hl]
    clear hl
    induction l with
    | nil =>
      rw [List.map_nil, List.map_nil, List.sum_nil, List.prod_nil, map_zero,
        AddMonoidHom.zero_apply, zpow_zero, Units.val_one, one_smul, mul_one, one_mul]
    | cons s l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, ← mul_assoc, map_add,
        AddMonoidHom.add_apply, zpow_add, Units.val_mul]
      have hs : K k q (RootDatum.rootLattice C) μ * generator k q (RootDatum.rootLattice C) s =
          ((q ^ C.latticeForm (symbolDegree (RootDatum.rootLattice C) s) μ : kˣ) : k) •
            (generator k q (RootDatum.rootLattice C) s * K k q (RootDatum.rootLattice C) μ) := by
        rcases s with i | i | ν
        · show _ * E _ _ _ i = _ • (E _ _ _ i * _)
          rw [K_mul_E, ← latticeForm_single_left_eq_pairing]
          rfl
        · show _ * F _ _ _ i = _ • (F _ _ _ i * _)
          rw [K_mul_F, ← latticeForm_single_left_eq_pairing, ← AddMonoidHom.neg_apply, ← map_neg]
          rfl
        · show _ * K _ _ _ ν = ((q ^ C.latticeForm 0 μ : kˣ) : k) • (K _ _ _ ν * _)
          rw [map_zero, AddMonoidHom.zero_apply, zpow_zero, Units.val_one, one_smul, K_comm]
      rw [hs, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, mul_assoc]
  | zero => rw [mul_zero, zero_mul, smul_zero]
  | add y z _ _ hy hz => rw [mul_add, hy, hz, add_mul, smul_add]
  | smul c y _ hy => rw [mul_smul_comm, hy, smul_mul_assoc, smul_comm]

end Degree

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}

/-- **The bracket of a homogeneous element with a torus element.** -/
theorem dckPoisson_K_of_mem_gradedPart {γ : I →₀ ℤ} {x : dckLocalForm k C ζ}
    (hx : (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∈
      gradedPart (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) γ) (μ : I →₀ ℤ)
    (hμ : ζ ^ C.latticeForm γ μ = 1) :
    dckPoisson x (localK C ζ μ) =
      (-((C.latticeForm γ μ : ℤ) : k) * ((ζ⁻¹ : kˣ) : k)) •
        (dckLocalMk k C ζ x * deConciniKacSpecialization.K k C ζ μ) := by
  obtain ⟨s, hs, hs'⟩ := exists_regularAt_one_sub_zpow hμ
  rw [← dckLocalMk_localK, ← map_mul, ← hs', ← dckLocalMk_localSMul]
  refine dckPoisson_eq ?_
  rw [coe_localSMul, MulMemClass.coe_mul, coe_localK, smul_smul, ← hs,
    K_mul_of_mem_gradedPart hx, sub_smul, one_smul]

variable [Fintype I] [DecidableEq I] {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
  (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
include hC hl hodd hd hζ

/-- **The powers of the root vectors are eigenvectors of the brackets with the torus.** -/
theorem centreBracket_rootVector_pow_K (w : List I) (r : Fin w.length)
    (ν : I →₀ ℤ) :
    centreBracket (deConciniKacSpecialization.posRootVector k C ζ w r ^ l)
        (deConciniKacSpecialization.K k C ζ ((l : ℤ) • ν)) =
      (-(((l : ℤ) * l * C.latticeForm (C.wordRoot w r) ν : ℤ) : k) * ((ζ⁻¹ : kˣ) : k)) •
        (deConciniKacSpecialization.posRootVector k C ζ w r ^ l *
          deConciniKacSpecialization.K k C ζ ((l : ℤ) • ν)) ∧
    centreBracket (deConciniKacSpecialization.negRootVector k C ζ w r ^ l)
        (deConciniKacSpecialization.K k C ζ ((l : ℤ) • ν)) =
      ((((l : ℤ) * l * C.latticeForm (C.wordRoot w r) ν : ℤ) : k) * ((ζ⁻¹ : kˣ) : k)) •
        (deConciniKacSpecialization.negRootVector k C ζ w r ^ l *
          deConciniKacSpecialization.K k C ζ ((l : ℤ) • ν)) := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  have hK : dckLocalMk k C ζ (localK C ζ ((l : ℤ) • ν)) ∈
      Subalgebra.center k (deConciniKacSpecialization k C ζ) := by
    rw [dckLocalMk_localK]
    exact lCenter_le_center hC hl hodd hd hζ w (K_smul_mem_lCenter hgood w ν)
  have key : ∀ (γ : I →₀ ℤ) (x : dckLocalForm k C ζ),
      (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∈
        gradedPart (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) γ →
      dckLocalMk k C ζ x ^ l ∈
        Subalgebra.center k (deConciniKacSpecialization k C ζ) →
      centreBracket (dckLocalMk k C ζ x ^ l)
          (deConciniKacSpecialization.K k C ζ ((l : ℤ) • ν)) =
        (-(((l : ℤ) * l * C.latticeForm γ ν : ℤ) : k) * ((ζ⁻¹ : kˣ) : k)) •
          (dckLocalMk k C ζ x ^ l *
            deConciniKacSpecialization.K k C ζ ((l : ℤ) • ν)) := by
    intro γ x hx hxc
    have hxl : ((x ^ l : dckLocalForm k C ζ) :
        Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∈
          gradedPart (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) (l • γ) := by
      rw [SubmonoidClass.coe_pow]
      exact SetLike.pow_mem_graded l hx
    have hform : C.latticeForm (l • γ) ((l : ℤ) • ν) = (l : ℤ) * l * C.latticeForm γ ν := by
      rw [map_zsmul, map_nsmul, AddMonoidHom.nsmul_apply, smul_eq_mul, nsmul_eq_mul]
      ring
    rw [← map_pow] at hxc ⊢
    conv_lhs => rw [← dckLocalMk_localK, centreBracket_mk hxc hK]
    rw [dckPoisson_K_of_mem_gradedPart hxl, hform]
    rw [hform, mul_assoc, zpow_mul, zpow_natCast,
      (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one, one_zpow]
  have hcen := fun z hz => lCenter_le_center hC hl hodd hd hζ w (x := z) hz
  obtain ⟨x, hx, hx'⟩ := (specRootVector_eq hgood hC w r).1
  have hxdeg : (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∈
      gradedPart (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) (C.wordRoot w r) := by
    have h := monoInc_mem_gradedPart (k := RatFunc k) (q := genericParameter k) hC
      genericParameter_not_root w (Pi.single r 1)
    rw [CartanDatum.wordWeight_apply, Finset.sum_eq_single r (fun s _ hs => by
        rw [Pi.single_eq_of_ne hs]; simp) (fun h => absurd (Finset.mem_univ r) h),
      Pi.single_eq_same, OrderedMonomial.monoInc_single] at h
    rw [hx, (rootVector_eq_foldr_braid hC (genericParameter_not_root (k := k)) w r).1]
    rw [one_smul] at h
    exact h
  obtain ⟨c, -, hc⟩ := exists_negRootVector_eq_smul hC hgood w r
  have hy : ((⟨_, chevalleyHom_mem_dckLocalForm _ x.2⟩ : dckLocalForm k C ζ) :
      Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∈
        gradedPart (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)
          (-C.wordRoot w r) := by
    show chevalleyHom _ _ _ (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∈ _
    refine Submodule.span_induction (fun y hy => ?_) (by rw [map_zero]; exact zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
      (fun a y _ hy => by rw [map_smul]; exact Submodule.smul_mem _ a hy) hxdeg
    obtain ⟨L, hL, rfl⟩ := hy
    rw [map_list_prod, ← hL]
    refine Submodule.subset_span ⟨L.map (fun s => match s with
      | Sum.inl i => Sum.inr (Sum.inl i)
      | Sum.inr (Sum.inl i) => Sum.inl i
      | Sum.inr (Sum.inr ν') => Sum.inr (Sum.inr (-ν'))), ?_, ?_⟩
    · clear hL
      induction L with
      | nil => simp
      | cons s L ih =>
        rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, neg_add,
          ih]
        rcases s with i | i | ν' <;> simp [symbolDegree]
    · rw [List.map_map, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
      rcases s with i | i | ν' <;> simp [generator]
  have hposc := hcen _ (rootVector_pow_mem_lCenter_self (k := k) (C := C) (ζ := ζ) (l := l) w r).1
  refine ⟨?_, ?_⟩
  · rw [← hx'] at hposc ⊢
    exact key _ x hxdeg hposc
  · have hm : deConciniKacSpecialization.negRootVector k C ζ w r ^ l =
        c ^ l • dckLocalMk k C ζ ⟨_, chevalleyHom_mem_dckLocalForm _ x.2⟩ ^ l := by
      rw [hc, ← hx', chevalleySpec_mk, smul_pow]
    have hω : dckLocalMk k C ζ ⟨_, chevalleyHom_mem_dckLocalForm _ x.2⟩ ^ l ∈
        Subalgebra.center k (deConciniKacSpecialization k C ζ) := by
      rw [← chevalleySpec_mk, ← map_pow, hx']
      exact chevalleySpec_mem_center hposc
    rw [hm, centreBracket_smul_left _ hω (dckLocalMk_localK (k := k) (ζ := ζ) _ ▸ hK),
      key _ _ hy hω, map_neg, AddMonoidHom.neg_apply, mul_neg, Int.cast_neg, neg_neg,
      smul_mul_assoc, smul_comm]

end Uq

end QuantumGroup
