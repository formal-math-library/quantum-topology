/-
The intertwining property of a universal K-matrix.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.Basic
import Canon.Lemmas.QuantumGroup.KMatrix.GeneratorImages
import Canon.Lemmas.QuantumGroup.HighestWeight.GradedAction
import Canon.Lemmas.QuantumGroup.SymmetricPair.AntiFixed

/-!
# `K b = φ(b) K`

Let `ξ` be the function on the weights of `exists_kMatrixScalar`, `Υ` a quasi-K-matrix for the
parameters moved by `φ = τ₀ τ`, and `T`, `T₀` the operators of `w_X` and `w₀`.  Then
`K = Υ ξ T⁻¹ T₀⁻¹` satisfies `K b = φ(b) K` on `B_{c,s}`.

## Main results

* `QuantumGroup.OIntRep.diag_mul_rho`: moving `ξ` past a homogeneous element.
* `QuantumGroup.OIntRep.kMatrix_mul_ofUq`: the intertwining property.
-/

universe u

namespace QuantumGroup.OIntRep

open Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q : kˣ} [Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

omit [DecidableEq I] in
/-- An element of degree `ν` raises the weights by `ν`. -/
theorem apply_mem_weightPiece_of_mem_gradedPart {M : OIntRep C q} {ν : I →₀ ℤ}
    {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ Uq.gradedPart k q (RootDatum.rootLattice C) ν) {x : I → ℤ} {v : M.V}
    (hv : v ∈ M.weightPiece x) : M.ρ u v ∈ M.weightPiece (x + C.toWeight ν) := by
  classical
  exact Uq.smul_mem_weightSpace_of_mem_gradedPart (V := RepModule M.ρ) hu hv

omit [DecidableEq I] in
/-- A function with `ξ (x + ν) = ξ x ξ ν q ^ (-(x, ν + Θ ν))` as an operator, moved past an
element of degree `ν`. -/
theorem diag_mul_rho {Θ : (I →₀ ℤ) →+ (I →₀ ℤ)} {ξ : (I → ℤ) → kˣ}
    (hξ : ∀ x (ν : I →₀ ℤ), ξ (x + C.toWeight ν) =
      ξ x * ξ (C.toWeight ν) * q ^ (-C.weight x (ν + Θ ν)))
    (M : OIntRep C q) {ν : I →₀ ℤ} {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ Uq.gradedPart k q (RootDatum.rootLattice C) ν) :
    diag M (fun x => (ξ x : k)) * M.ρ u =
      M.ρ ((ξ (C.toWeight ν) : k) •
        (u * Uq.K k q (RootDatum.rootLattice C) (-(ν + Θ ν)))) *
          diag M (fun x => (ξ x : k)) :=
  ext_weightPiece fun x v hv => by
    rw [Module.End.mul_apply, Module.End.mul_apply,
      diag_apply _ (apply_mem_weightPiece_of_mem_gradedPart hu hv), diag_apply _ hv, map_smul,
      map_smul, map_mul, LinearMap.smul_apply, Module.End.mul_apply, mem_weightPiece.1 hv,
      map_smul, smul_smul, smul_smul, hξ, Units.val_mul, Units.val_mul, map_neg]

section KMatrix

variable {X : Set I} {τ τ₀ : Equiv.Perm I} {w w₀ : List I}

variable {c t : {i // i ∉ X} → k} {σ' : RatFunc ℚ →+* k}

/-- **The intertwining property.** With `ξ`, a quasi-K-matrix `Υ` for the parameters moved by
`φ = τ₀ τ` and operators `T`, `T₀` implementing `T_(w_X)`, `T_(w₀)`, the element
`K = Υ ξ T⁻¹ T₀⁻¹` satisfies `K b = φ(b) K` for `b` in `B_{c,s}`. -/
theorem kMatrix_mul_ofUq (hC : C.IsFiniteType) (hσ' : σ' RatFunc.X = q)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    (hct : C.IsWordAdmissibleParameters X τ w c t)
    (hinv : Function.Involutive τ₀)
    (hX : ∀ i, τ₀ i ∈ X ↔ i ∈ X) (hcomm : ∀ i, τ₀ (τ i) = τ (τ₀ i))
    (hneg : ∀ i, C.wordProd w₀ (single i 1) = -single (τ₀ i) 1)
    (hE : ∀ j, Uq.braidWord k q hC hq.out w₀ (Uq.E k q (RootDatum.rootLattice C) j) =
      -(Uq.F k q _ (τ₀ j) * Uq.K k q _ (single (τ₀ j) 1)))
    (hF : ∀ j, Uq.braidWord k q hC hq.out w₀ (Uq.F k q (RootDatum.rootLattice C) j) =
      -(Uq.K k q _ (single (τ₀ j) (-1)) * Uq.E k q _ (τ₀ j)))
    (hbraid : ∀ x, Uq.braidWord k q hC hq.out w₀ (Uq.braidWord k q hC hq.out w x) =
      Uq.braidWord k q hC hq.out w (Uq.braidWord k q hC hq.out w₀ x))
    (hφ : C.IsFormAutomorphism (τ₀.trans τ))
    (hΘφ : ∀ μ : I →₀ ℤ, C.thetaWord τ w (μ.mapDomain (τ₀.trans τ)) =
      (C.thetaWord τ w μ).mapDomain (τ₀.trans τ))
    {cφ tφ : {i // i ∉ X} → k}
    (hcφ : ∀ (i : {i // i ∉ X}) (h : (τ₀.trans τ) i ∉ X), cφ i = c ⟨_, h⟩)
    (htφ : ∀ (i : {i // i ∉ X}) (h : (τ₀.trans τ) i ∉ X), tφ i = t ⟨_, h⟩)
    {γ : I → kˣ} (hγX : ∀ j ∈ X, γ j = 1)
    (hγ : ∀ (i : {i // i ∉ X}), (γ i : k) = -cφ i)
    {ξ : (I → ℤ) → kˣ}
    (hξ : ∀ x (ν : I →₀ ℤ), ξ (x + C.toWeight ν) = ξ x * ξ (C.toWeight ν) *
      q ^ (-C.weight x (ν + C.thetaWord τ w ν)))
    (hξpos : ∀ i, ξ (C.toWeight (single i 1 : I →₀ ℤ)) = γ i *
      q ^ (-(RootDatum.rootLattice C).pairing i (C.thetaWord τ w (single i 1))))
    (hξneg : ∀ i, ξ (C.toWeight (-single i 1 : I →₀ ℤ)) = (γ i)⁻¹ *
      q ^ (-(RootDatum.rootLattice C).pairing i (single i 1)))
    (hξΘ : ∀ i ∉ X, ξ (C.toWeight (-C.thetaWord τ w (single i 1) : I →₀ ℤ)) =
      γ (τ i) * q ^ (-(RootDatum.rootLattice C).pairing i (C.thetaWord τ w (single i 1))))
    {Υ T T₀ : completion C q} (hT : IsUnit T) (hT₀ : IsUnit T₀)
    (hTmul : ∀ u, T * ofUq C q u = ofUq C q (Uq.braidWord k q hC hq.out w u) * T)
    (hT₀mul : ∀ u, T₀ * ofUq C q u = ofUq C q (Uq.braidWord k q hC hq.out w₀ u) * T₀)
    (hΥB : ∀ i, ofUq C q (Uq.coidealGen k q C X τ w cφ tφ i) * Υ =
      Υ * ofUq C q (Uq.coidealGenBar k q C X τ w cφ tφ i))
    (hΥK : ∀ β, C.thetaWord τ w β = β →
      Commute Υ (ofUq C q (Uq.K k q (RootDatum.rootLattice C) β)))
    (hΥE : ∀ j ∈ X, Commute Υ (ofUq C q (Uq.E k q (RootDatum.rootLattice C) j)))
    {b : Uq k q (RootDatum.rootLattice C)}
    (hb : b ∈ Uq.wordSubalgebra k q C X τ w c t) :
    Υ * diagonal C q (fun x => (ξ x : k)) * Ring.inverse T * Ring.inverse T₀ * ofUq C q b =
      ofUq C q (Uq.diagramHom k q (τ₀.trans τ) hφ.toIsDiagramAutomorphism hφ.d_apply b) *
        (Υ * diagonal C q (fun x => (ξ x : k)) * Ring.inverse T * Ring.inverse T₀) := by
  set Θ := C.thetaWord τ w with hΘdef
  set G := fun u => (Uq.braidWord k q hC hq.out w).symm
    ((Uq.braidWord k q hC hq.out w₀).symm u) with hG
  set φb := Uq.diagramHom k q (τ₀.trans τ) hφ.toIsDiagramAutomorphism hφ.d_apply with hφb
  set Ξ := diagonal C q (fun x => (ξ x : k)) with hΞ
  have hinvMul : ∀ (S : completion C q) (A : Uq k q (RootDatum.rootLattice C) ≃ₐ[k] _),
      IsUnit S → (∀ u, S * ofUq C q u = ofUq C q (A u) * S) →
      ∀ u, Ring.inverse S * ofUq C q u = ofUq C q (A.symm u) * Ring.inverse S :=
    fun S A hS h u => by
    obtain ⟨S, rfl⟩ := hS
    rw [Ring.inverse_unit, Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h, A.apply_symm_apply,
      Units.mul_inv_cancel_right]
  -- moving `ξ` past a homogeneous element
  have hΞ' : ∀ (ν : I →₀ ℤ) u, u ∈ Uq.gradedPart k q (RootDatum.rootLattice C) ν →
      Ξ * ofUq C q u = ofUq C q ((ξ (C.toWeight ν) : k) •
        (u * Uq.K k q (RootDatum.rootLattice C) (-(ν + Θ ν)))) * Ξ :=
    fun ν u hu => Subtype.ext (funext fun M => diag_mul_rho hξ M hu)
  -- it suffices to treat the image of each generator
  suffices h : ∀ b, b ∈ Uq.wordSubalgebra k q C X τ w c t →
      Υ * (Ξ * ofUq C q (G b)) = ofUq C q (φb b) * (Υ * Ξ) by
    calc Υ * Ξ * Ring.inverse T * Ring.inverse T₀ * ofUq C q b
        = Υ * (Ξ * ofUq C q (G b)) * Ring.inverse T * Ring.inverse T₀ := by
          rw [mul_assoc _ (Ring.inverse T₀), hinvMul T₀ _ hT₀ hT₀mul, ← mul_assoc,
            mul_assoc _ (Ring.inverse T), hinvMul T _ hT hTmul]
          simp only [mul_assoc, hG]
      _ = _ := by rw [h b hb]; simp only [mul_assoc]
  intro b hb
  have hone : ξ (C.toWeight (0 : I →₀ ℤ)) = 1 := by
    have h0 := hξ (C.toWeight (0 : I →₀ ℤ)) 0
    simp only [Finsupp.coe_zero, CartanDatum.toWeight_zero, add_zero, map_zero, neg_zero,
      zpow_zero, mul_one, left_eq_mul] at h0
    rw [Finsupp.coe_zero, CartanDatum.toWeight_zero, h0]
  have hK : ∀ β, Θ β = β → Υ * (Ξ * ofUq C q (G (Uq.K k q _ β))) =
      ofUq C q (φb (Uq.K k q _ β)) * (Υ * Ξ) := fun β hβ => by
    have hβ' : Θ (β.mapDomain (τ₀.trans τ)) = β.mapDomain (τ₀.trans τ) := by rw [hΘφ, hβ]
    have hG' : G (Uq.K k q _ β) = Uq.K k q _ (β.mapDomain (τ₀.trans τ)) := by
      rw [hG]
      dsimp only
      rw [Uq.twist_symm_K hC hq.out hadm hw hinv hneg, hβ']
    rw [hG', hΞ' 0 _ (Uq.K_mem_gradedPart k q _ _), hφb, Uq.diagramHom_K, hone, Units.val_one,
      one_smul, map_zero, add_zero, neg_zero, Uq.K_zero, mul_one, ← mul_assoc,
      (hΥK _ hβ').eq, mul_assoc]
  -- the terms of `B_i`
  induction hb using Algebra.adjoin_induction with
  | algebraMap r =>
    simp only [hG, Algebra.algebraMap_eq_smul_one,
      map_smul, map_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  | add x y _ _ hx hy =>
    have e : G (x + y) = G x + G y := by simp only [hG, map_add]
    rw [e, map_add, map_add, map_add, mul_add, mul_add, hx, hy, add_mul]
  | mul x y _ _ hx hy =>
    have e : G (x * y) = G x * G y := by simp only [hG, map_mul]
    calc Υ * (Ξ * ofUq C q (G (x * y)))
        = Υ * (Ξ * ofUq C q (G x)) * ofUq C q (G y) := by rw [e, map_mul]; simp only [mul_assoc]
      _ = ofUq C q (φb x) * (Υ * (Ξ * ofUq C q (G y))) := by rw [hx]; simp only [mul_assoc]
      _ = _ := by rw [hy, map_mul, map_mul, mul_assoc]
  | mem x hx =>
    rcases hx with (⟨j, hj, rfl | rfl | rfl | rfl⟩ | ⟨β, hβ, rfl⟩) | ⟨i, rfl⟩
    · have hm : τ (τ₀ j) ∈ X := (hadm.apply_mem_iff _).2 ((hX j).2 hj)
      have h1 := (Uq.twist_symm_E_F_of_mem hC hq.out hσ' hadm hw hinv hneg hE hF hX hj).1
      rw [show G (Uq.E k q _ j) = _ from h1, map_smul, mul_smul_comm,
        hΞ' (single (τ (τ₀ j)) 1) _ (by
          simpa using SetLike.mul_mem_graded (Uq.E_mem_gradedPart k q _ (τ (τ₀ j)))
            (Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) _)),
        hΘdef, hadm.thetaWord_single_of_mem hw hm, hξpos, hγX _ hm, one_mul,
        hadm.thetaWord_single_of_mem hw hm, mul_assoc, Uq.K_mul_K, add_neg_cancel, Uq.K_zero,
        mul_one, map_smul, ← smul_mul_assoc, smul_smul, ← Units.val_mul, ← zpow_add,
        add_neg_cancel, zpow_zero, Units.val_one, one_smul, hφb, Uq.diagramHom_E, ← mul_assoc,
        (hΥE _ hm).eq, mul_assoc]
      rfl
    · have hm : τ (τ₀ j) ∈ X := (hadm.apply_mem_iff _).2 ((hX j).2 hj)
      have h1 := (Uq.twist_symm_E_F_of_mem hC hq.out hσ' hadm hw hinv hneg hE hF hX hj).2
      have h2 := hΥB (τ (τ₀ j))
      rw [Uq.coidealGen_of_mem hm, Uq.coidealGenBar_of_mem hm] at h2
      rw [show G (Uq.F k q _ j) = _ from h1, map_smul, mul_smul_comm,
        hΞ' (-single (τ (τ₀ j)) 1) _ (by
          simpa using SetLike.mul_mem_graded (Uq.F_mem_gradedPart k q _ (τ (τ₀ j)))
            (Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) _)),
        hΘdef, map_neg, hadm.thetaWord_single_of_mem hw hm, hξneg, hγX _ hm, inv_one, one_mul,
        mul_assoc, Uq.K_mul_K, Finsupp.single_neg, add_neg_cancel, Uq.K_zero,
        mul_one, map_smul, ← smul_mul_assoc, smul_smul, ← Units.val_mul, ← zpow_add,
        add_neg_cancel, zpow_zero, Units.val_one, one_smul, hφb, Uq.diagramHom_F, ← mul_assoc,
        ← h2, mul_assoc]
      rfl
    · exact hK _ (hadm.thetaWord_single_of_mem hw hj)
    · refine hK _ ?_
      rw [Finsupp.single_neg, map_neg, hadm.thetaWord_single_of_mem hw hj]
    · exact hK _ hβ
    · obtain ⟨i, hi⟩ := i
      set m := τ (τ₀ i) with hm
      have hmX : m ∉ X := fun h => hi ((hX i).1 ((hadm.apply_mem_iff _).1 h))
      have hτm : τ m = τ₀ i := hadm.involutive _
      have hτmX : τ m ∉ X := fun h => hmX ((hadm.apply_mem_iff m).1 h)
      have hφm : (τ₀.trans τ) m = i := by
        rw [Equiv.trans_apply, hm, hcomm, hinv, hadm.involutive]
      have hφτm : (τ₀.trans τ) (τ m) = τ i := by rw [Equiv.trans_apply, hτm, hinv]
      have hcm : cφ ⟨m, hmX⟩ = c ⟨i, hi⟩ := by
        rw [hcφ ⟨m, hmX⟩ (by rw [hφm]; exact hi)]
        exact congrArg c (Subtype.ext hφm)
      have htm : tφ ⟨m, hmX⟩ = t ⟨i, hi⟩ := by
        rw [htφ ⟨m, hmX⟩ (by rw [hφm]; exact hi)]
        exact congrArg t (Subtype.ext hφm)
      -- the images of the three terms
      have hT1 : G (Uq.F k q _ i) = -(Uq.coidealBarRoot k q C τ w m *
          Uq.K k q _ (-Θ (single m 1))) :=
        Uq.twist_symm_F hC hq.out hadm hinv hneg hE hF hw i
      have hT2 : G (Uq.braidImageE k q C w (τ i)) =
          -(Uq.K k q _ (single m (-1)) * Uq.F k q _ m) :=
        Uq.twist_symm_braidImageE hC hq.out hinv hcomm hneg hE hF hbraid i
      have hT3 : G (Uq.K k q _ (single i (-1))) = Uq.K k q _ (-Θ (single m 1)) := by
        rw [hG]
        dsimp only
        rw [Uq.twist_symm_K hC hq.out hadm hw hinv hneg, Finsupp.mapDomain_single,
          Finsupp.single_neg, map_neg]
        rfl
      have hY : Uq.coidealBarRoot k q C τ w m ∈
          Uq.gradedPart k q (RootDatum.rootLattice C) (-Θ (single m 1)) := by
        rw [Uq.coidealBarRoot, Uq.braidImageE_eq_braidWord hC hq.out, hΘdef,
          C.thetaWord_apply, neg_neg, Finsupp.mapDomain_single, hw.wordProd_eq hw.reverse]
        exact Uq.sigma_mem_gradedPart (Uq.braidWord_mem_gradedPart hC hq.out _
          (Uq.E_mem_gradedPart k q _ (τ m)))
      have hY' : Uq.coidealBarRoot k q C τ w m * Uq.K k q _ (-Θ (single m 1)) ∈
          Uq.gradedPart k q (RootDatum.rootLattice C) (-Θ (single m 1)) := by
        simpa using SetLike.mul_mem_graded hY (Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) _)
      have hF' : Uq.F k q (RootDatum.rootLattice C) m * Uq.K k q _ (-single m 1 + -Θ (single m 1)) ∈
          Uq.gradedPart k q (RootDatum.rootLattice C) (-single m 1) := by
        simpa using SetLike.mul_mem_graded (Uq.F_mem_gradedPart k q _ m)
          (Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) _)
      -- the three terms after moving `ξ`
      have e1 : Ξ * ofUq C q (G (Uq.F k q _ i)) =
          ofUq C q (Uq.coidealBarCoeff k q C X τ w cφ m •
            (Uq.coidealBarRoot k q C τ w m * Uq.K k q _ (single m 1))) * Ξ := by
        rw [hT1, ← neg_one_smul k, map_smul, mul_smul_comm, hΞ' _ _ hY', hξΘ m hmX, mul_assoc,
          Uq.K_mul_K,
          map_neg Θ, hadm.thetaWord_thetaWord hw, ← smul_mul_assoc, ← map_smul, smul_smul,
          show -Θ (single m 1) + -(-Θ (single m 1) + -single m 1) = single m 1 by abel,
          Units.val_mul, hγ ⟨τ m, hτmX⟩, Uq.coidealBarCoeff_of_notMem hτmX]
        congr 2
        rw [hΘdef]
        ring_nf
      have e2 : Ξ * ofUq C q (c ⟨i, hi⟩ • G (Uq.braidImageE k q C w (τ i) *
          Uq.K k q _ (single i (-1)))) = ofUq C q (Uq.F k q _ m) * Ξ := by
        have e : G (Uq.braidImageE k q C w (τ i) * Uq.K k q _ (single i (-1))) =
            G (Uq.braidImageE k q C w (τ i)) * G (Uq.K k q _ (single i (-1))) := by
          simp only [hG, map_mul]
        rw [e, hT2, hT3, Uq.K_single_mul_F', neg_mul, smul_mul_assoc, mul_assoc, Uq.K_mul_K,
          Finsupp.single_neg, ← smul_neg, smul_smul, smul_neg, ← neg_smul, map_smul,
          mul_smul_comm, hΞ' _ _ hF', hξneg, map_neg Θ, mul_assoc, Uq.K_mul_K,
          show (-single m 1 + -Θ (single m 1)) + -(-single m 1 + -Θ (single m 1)) =
            (0 : I →₀ ℤ) from add_neg_cancel _,
          Uq.K_zero, mul_one, map_smul, ← smul_mul_assoc, smul_smul]
        refine congrArg (· * Ξ) ((congrArg (· • _) ?_).trans (one_smul k _))
        rw [Units.val_mul, Units.val_inv_eq_inv_val, hγ ⟨m, hmX⟩, hcm]
        simp only [neg_one_mul, neg_neg, zpow_neg, Units.val_inv_eq_inv_val]
        field_simp [hct.1 ⟨i, hi⟩, Units.ne_zero]
      have e3 : Ξ * ofUq C q (t ⟨i, hi⟩ • G (Uq.K k q _ (single i (-1)))) =
          ofUq C q (tφ ⟨m, hmX⟩ • Uq.K k q _ (single m 1)) * Ξ := by
        rw [hT3, map_smul, mul_smul_comm, hΞ' 0 _ (Uq.K_mem_gradedPart k q _ _), hone,
          Units.val_one, one_smul, map_zero, add_zero, neg_zero, Uq.K_zero, mul_one,
          ← smul_mul_assoc, ← map_smul, htm]
        by_cases ht : t ⟨i, hi⟩ = 0
        · rw [ht, zero_smul, zero_smul]
        obtain ⟨⟨hτi, horth⟩, -⟩ := hct.2.2 ⟨i, hi⟩ ht
        have hτm' : τ m = m := by rw [hτm, hm, ← hcomm, hτi]
        have hfix : Θ (single m 1) = -single m 1 := by
          rw [hΘdef, C.thetaWord_apply, Finsupp.mapDomain_single, hτm',
            C.wordProd_single_of_orthogonal fun l hl => ?_]
          rw [C.cartan_eq_zero_iff]
          have hl' : (τ₀.trans τ) l ∈ X := (hadm.apply_mem_iff _).2 ((hX l).2 (hw.1 l hl))
          have h0 := horth _ hl'
          rwa [← hφ.cartan_apply m l, hφm]
        rw [hfix, neg_neg]
      have hgen : φb (Uq.F k q _ i + c ⟨i, hi⟩ • (Uq.braidImageE k q C w (τ i) *
          Uq.K k q _ (single i (-1))) + t ⟨i, hi⟩ • Uq.K k q _ (single i (-1))) =
          Uq.coidealGen k q C X τ w cφ tφ m := by
        rw [Uq.coidealGen_of_notMem hmX, hφb, map_add, map_add, map_smul, map_smul, map_mul,
          Uq.diagramHom_F, Uq.diagramHom_K, Finsupp.mapDomain_single,
          Uq.diagramHom_braidImageE hφ hC hq.out, hcm, htm]
        have hwφ : C.IsLongestWordIn X (w.map (τ₀.trans τ)) :=
          hw.map hφ.toIsDiagramAutomorphism fun l => (hadm.apply_mem_iff _).trans (hX l)
        rw [Uq.braidImageE_eq_of_isLongestWordIn hσ' hC hwφ hw]
        simp only [Equiv.trans_apply, ← hm, hcomm]
      have key := hΥB m
      rw [hgen, Uq.coidealGenBar_of_notMem hmX] at *
      have eG : G (Uq.F k q _ i + c ⟨i, hi⟩ • (Uq.braidImageE k q C w (τ i) *
          Uq.K k q _ (single i (-1))) + t ⟨i, hi⟩ • Uq.K k q _ (single i (-1))) =
          G (Uq.F k q _ i) + c ⟨i, hi⟩ • G (Uq.braidImageE k q C w (τ i) *
            Uq.K k q _ (single i (-1))) + t ⟨i, hi⟩ • G (Uq.K k q _ (single i (-1))) := by
        simp only [hG, map_add, map_smul]
      rw [eG, ← mul_assoc (ofUq C q _) Υ, key, map_add, map_add, mul_add Ξ, mul_add Ξ, e1, e2, e3,
        ← add_mul, ← add_mul, ← map_add, ← map_add, mul_assoc]
      congr 3
      abel

end KMatrix

end QuantumGroup.OIntRep
