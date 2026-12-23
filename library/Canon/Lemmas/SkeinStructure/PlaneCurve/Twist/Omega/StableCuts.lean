/-
Functions of nilpotent pairs in the type strata.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.CutPoly
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.NormalForm
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.Value
import Canon.Lemmas.SymmetricFunction.SchurBasis
import Canon.Lemmas.Young.Covers
import Mathlib.Data.Finsupp.Weight

/-!
# Functions of nilpotent pairs

A nilpotent pair is a good pair of a diagram with strings killed by the covector, so its sum over
the type strata is the monomial of the strings times that of the good pair.  Read in the
monomials of the strings and in the Schur functions this is a triangular system with signs on the
diagonal, so every function of the pair invariant under changes of coordinates is an integral
combination of the Euler characteristics of the type strata.

## Main results

* `SkeinStructure.PlaneCurve.exists_coeff_typeCut`.
-/

open Set Module MvPolynomial
open SymmetricFunction (complete schur schurBasis schurBasis_apply)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- A triangular system with unit diagonal has a solution for every right-hand side. -/
theorem exists_sum_mul_eq {K : Type*} [DecidableEq K] (S : Finset K) (deg : K → ℕ) (M : K → K → ℤ)
    (hdiag : ∀ k ∈ S, M k k * M k k = 1)
    (hoff : ∀ k ∈ S, ∀ k' ∈ S, k' ≠ k → M k' k ≠ 0 → deg k < deg k') (f : K → ℤ) :
    ∃ c : K → ℤ, ∀ k ∈ S, ∑ k' ∈ S, c k' * M k' k = f k := by
  suffices h : ∀ (N : ℕ) (f : K → ℤ), (∀ k ∈ S, N ≤ deg k → f k = 0) →
      ∃ c : K → ℤ, ∀ k ∈ S, ∑ k' ∈ S, c k' * M k' k = f k from
    h (S.sup deg + 1) f fun k hk hd => by have := Finset.le_sup (f := deg) hk; lia
  intro N
  induction N with
  | zero => exact fun f hf => ⟨0, fun k hk => by simp [hf k hk (Nat.zero_le _)]⟩
  | succ N ih =>
    intro f hf
    set c₁ : K → ℤ := fun k => if deg k = N then f k * M k k else 0 with hc₁
    obtain ⟨c, hc⟩ := ih (fun k => f k - ∑ k' ∈ S, c₁ k' * M k' k) fun k hk hd => by
      have hne : ∀ k' ∈ S, k' ≠ k → c₁ k' * M k' k = 0 := fun k' hk' hne => by
        by_contra h0
        have hlt := hoff k hk k' hk' hne (right_ne_zero_of_mul h0)
        have hN : deg k' = N := by
          by_contra h1
          exact left_ne_zero_of_mul h0 (if_neg h1)
        lia
      rw [Finset.sum_eq_single_of_mem k hk hne]
      rcases eq_or_lt_of_le hd with h | h
      · simp only [hc₁, if_pos h.symm, mul_assoc, hdiag k hk, mul_one, sub_self]
      · simp only [hc₁, if_neg (by lia : ¬deg k = N), zero_mul, sub_zero, hf k hk h]
    refine ⟨c + c₁, fun k hk => ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hc k hk, sub_add_cancel]

/-- The type of an operator is one of the types of its dimension. -/
theorem blockProd_mem_typeSet {κ : Type} [Fintype κ] (a : End ℂ (κ → ℂ)) :
    blockProd (fun k => complete ℤ k) a ∈ typeSet (Fintype.card κ) := by
  classical
  have h : (⊤ : Submodule ℂ (κ → ℂ)) ≤ (⊤ : Submodule ℂ (κ → ℂ)).comap a := fun _ _ => trivial
  rw [← blockProd_of_linearEquiv _ (a := a) (Submodule.topEquiv (R := ℂ) (M := κ → ℂ)).symm
    (a' := a.restrict h) fun v => Subtype.ext rfl]
  exact (types_mem_typeSet h).1

/-- The type of a nilpotent operator is a monomial. -/
theorem exists_blockProd_eq_monomial {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {a : End ℂ V} (ha : IsNilpotent a) :
    ∃ m : ℕ →₀ ℕ, blockProd (fun k => complete ℤ k) a = monomial m 1 := by
  obtain ⟨p, L, b, hL, hb⟩ := exists_stringBasis a ha
  refine ⟨∑ i, Finsupp.single (L i - 1) 1, ?_⟩
  rw [blockProd_stringBasis _ hL b hb, MvPolynomial.monomial_sum_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Nat.succ_pred_eq_of_pos (hL i)]
  exact complete_natCast_succ _

variable {n : ℕ}

/-- A pair is the pattern of `ν` with strings killed by the covector of monomial `m`. -/
def IsCutModel (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ))
    (k : YoungDiagram × (ℕ →₀ ℕ)) : Prop :=
  ∃ (q : ℕ) (a₂ : End ℂ (Fin q → ℂ)) (e : (Fin n → ℂ) ≃ₗ[ℂ] (k.1.cells → ℂ) × (Fin q → ℂ)),
    IsNilpotent a₂ ∧ blockProd (fun j => complete ℤ j) a₂ = monomial k.2 1 ∧
      (∀ v, e (a v) = (cellOp k.1 (e v).1, a₂ (e v).2)) ∧ ∀ v, η v = cellDual k.1 (e v).1

/-- The diagrams and the monomials of the strings in dimension `n`. -/
def cutKeys (n : ℕ) : Finset (YoungDiagram × (ℕ →₀ ℕ)) := by
  classical
  exact ((Finset.range (n + 1)).biUnion YoungDiagram.ofCard) ×ˢ
    ((Finset.range (n + 1)).biUnion fun j => (typeSet j).biUnion MvPolynomial.support)

/-- Every nilpotent pair is a model. -/
theorem exists_isCutModel {a : End ℂ (Fin n → ℂ)} (ha : IsNilpotent a)
    (η : Dual ℂ (Fin n → ℂ)) : ∃ k ∈ cutKeys n, IsCutModel a η k := by
  classical
  have hgrade : ∀ r : ZMod 1, gradePiece (ι := Fin n) (fun _ => 0) r = ⊤ := fun r => by
    refine eq_top_iff.2 fun v _ => ?_
    simp only [gradePiece, Submodule.mem_iInf]
    exact fun i hi => absurd (Subsingleton.elim _ _) hi
  obtain ⟨ν, p, k, d, b, hl, hr⟩ := exists_normalForm (D := 1) (fun _ => 0) 0 a η ha
    (fun r => by simp [hgrade]) fun r hr => absurd (Subsingleton.elim r 0) hr
  obtain ⟨e, hea, heη⟩ := exists_prod_of_normalForm b (fun c => ⟨(hl c).1, (hl c).2.1⟩)
    fun q => ⟨(hr q).1, (hr q).2.1⟩
  set q := Fintype.card (Σ i : Fin p, Fin (k i))
  set u := LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFin (Σ i : Fin p, Fin (k i))).symm with hu
  set a₂ := u.toLinearMap ∘ₗ stringOp k ∘ₗ u.symm.toLinearMap with ha₂
  have hcomm : ∀ v, u (stringOp k v) = a₂ (u v) := fun v => by simp [ha₂]
  have hn₂ : IsNilpotent a₂ := (isNilpotent_stringOp k).map u.conjRingEquiv
  obtain ⟨m, hm⟩ := exists_blockProd_eq_monomial hn₂
  have hcard := e.finrank_eq
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Fintype.card_coe] at hcard
  refine ⟨(ν, m), ?_, q, a₂, e.trans (LinearEquiv.prodCongr (LinearEquiv.refl ℂ _) u), hn₂, hm,
    fun v => ?_, fun v => heη v⟩
  · simp only [cutKeys, Finset.mem_product, Finset.mem_biUnion, Finset.mem_range,
      YoungDiagram.mem_ofCard]
    have hmem := blockProd_mem_typeSet a₂
    rw [Fintype.card_fin, hm] at hmem
    refine ⟨⟨_, by lia, rfl⟩, q, by lia, _, hmem, ?_⟩
    simp [MvPolynomial.mem_support_iff]
  · simp [hea, hcomm]

/-- Two pairs of one model differ by a change of coordinates. -/
theorem IsCutModel.exists_conj {a a' : End ℂ (Fin n → ℂ)} {η η' : Dual ℂ (Fin n → ℂ)}
    {k : YoungDiagram × (ℕ →₀ ℕ)} (h : IsCutModel a η k) (h' : IsCutModel a' η' k) :
    ∃ e : (Fin n → ℂ) ≃ₗ[ℂ] Fin n → ℂ, e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap = a' ∧
      η ∘ₗ e.symm.toLinearMap = η' := by
  obtain ⟨q, a₂, e, hn, hm, ha, hη⟩ := h
  obtain ⟨q', a₂', e', hn', hm', ha', hη'⟩ := h'
  obtain ⟨u, hu⟩ := exists_conj_of_blockProd_eq hn hn' (hm.trans hm'.symm)
  set g := e.trans ((LinearEquiv.prodCongr (LinearEquiv.refl ℂ _) u).trans e'.symm) with hg
  have hg' : ∀ v, e' (g v) = ((e v).1, u (e v).2) := fun v => by simp [hg]
  refine ⟨g, LinearMap.ext fun w => ?_, LinearMap.ext fun w => ?_⟩ <;>
    obtain ⟨v, rfl⟩ := g.surjective w
  · refine e'.injective ?_
    simp [hg', ha, ha', hu]
  · simp [hη, hη', hg']

/-- The sum over the type strata of a model. -/
theorem IsCutModel.cutPoly_eq {a : End ℂ (Fin n → ℂ)} {η : Dual ℂ (Fin n → ℂ)}
    {k : YoungDiagram × (ℕ →₀ ℕ)} (h : IsCutModel a η k) :
    cutPoly a η = monomial k.2 1 * cutPoly (cellOp k.1) (cellDual k.1) := by
  classical
  obtain ⟨q, a₂, e, hn, hm, ha, hη⟩ := h
  rw [cutPoly_eq_mul e ha hη, cutPoly_zero hn, hm, map_monomial, map_one, mul_comm]

/-- The coefficient at the monomial `k.2` and the Schur function of `k.1`. -/
def cutCoeff (k : YoungDiagram × (ℕ →₀ ℕ)) :
    MvPolynomial ℕ (MvPolynomial ℕ ℤ) →+ ℤ where
  toFun P := (schurBasis ℤ).repr (coeff k.2 P) k.1
  map_zero' := by simp
  map_add' P Q := by simp

/-- **FB: functions of nilpotent pairs in the type strata.** -/
theorem exists_coeff_typeCut (n : ℕ) (φ : End ℂ (Fin n → ℂ) → Dual ℂ (Fin n → ℂ) → ℤ)
    (hφ : ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] Fin n → ℂ) a η,
      φ (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) (η ∘ₗ e.symm.toLinearMap) = φ a η) :
    ∃ c : MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ →₀ ℤ, ∀ a η, IsNilpotent a →
      φ a η = c.sum fun xy r => r * subspaceChi (typeCutSet a η xy.1 xy.2) := by
  classical
  let f : YoungDiagram × (ℕ →₀ ℕ) → ℤ := fun k =>
    if h : ∃ p : End ℂ (Fin n → ℂ) × Dual ℂ (Fin n → ℂ), IsCutModel p.1 p.2 k then
      φ h.choose.1 h.choose.2 else 0
  set P : YoungDiagram → MvPolynomial ℕ (MvPolynomial ℕ ℤ) := fun ν =>
    cutPoly (cellOp ν) (cellDual ν)
  set M : YoungDiagram × (ℕ →₀ ℕ) → YoungDiagram × (ℕ →₀ ℕ) → ℤ := fun k' k =>
    cutCoeff k' (monomial k.2 1 * P k.1) with hM
  have h0 : ∀ ν, coeff 0 (P ν) = schurSign ν • schur ℤ ν := fun ν => by
    rw [← MvPolynomial.constantCoeff_eq, constantCoeff_cutPoly (isGoodBasis_cellOp ν).isNilpotent,
      omega_of_isGoodBasis (isGoodBasis_cellOp ν)]
  have hsame : ∀ k' k : YoungDiagram × (ℕ →₀ ℕ), k'.2 = k.2 →
      M k' k = if k.1 = k'.1 then schurSign k.1 else 0 := fun k' k h => by
    simp only [hM, cutCoeff, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h, coeff_monomial_mul', le_rfl,
      if_true, tsub_self, h0, one_mul, map_zsmul, ← schurBasis_apply, Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  obtain ⟨c, hc⟩ := exists_sum_mul_eq (cutKeys n) (fun k => Finsupp.degree k.2) M
    (fun k _ => by
      rw [hsame k k rfl, if_pos rfl, schurSign, ← mul_pow]
      simp)
    (fun k _ k' _ hne hMne => by
      have hle : k.2 ≤ k'.2 := by
        by_contra hle
        exact hMne (by simp [hM, cutCoeff, coeff_monomial_mul', hle])
      rcases eq_or_ne k'.2 k.2 with heq | heq
      · rw [hsame k' k heq, if_neg fun h => hne (Prod.ext h.symm heq)] at hMne
        exact absurd rfl hMne
      · obtain ⟨r, hr⟩ := exists_add_of_le hle
        rw [hr, map_add]
        have : Finsupp.degree r ≠ 0 := fun h => heq (by
          rw [hr, (Finsupp.degree_eq_zero_iff r).1 h, add_zero])
        lia) f
  refine ⟨Finsupp.indicator (typeSet n ×ˢ typeSet n) fun p _ =>
    ∑ k ∈ cutKeys n, c k * cutCoeff k (cutHom p.1 * C p.2), fun a η ha => ?_⟩
  rw [Finsupp.sum_of_support_subset _ (Finsupp.support_indicator_subset _ _) _
      fun p _ => zero_mul _,
    Finset.sum_congr rfl fun p hp => by rw [Finsupp.indicator_of_mem hp]]
  obtain ⟨k₀, hk₀, hmodel⟩ := exists_isCutModel ha η
  have hval : φ a η = f k₀ := by
    have hex : ∃ p : End ℂ (Fin n → ℂ) × Dual ℂ (Fin n → ℂ), IsCutModel p.1 p.2 k₀ :=
      ⟨(a, η), hmodel⟩
    obtain ⟨e, he, he'⟩ := hmodel.exists_conj hex.choose_spec
    simp only [f, dif_pos hex, ← he, ← he', hφ]
  rw [hval, ← hc k₀ hk₀]
  have hM₀ : ∀ k, M k k₀ = ∑ p ∈ typeSet n ×ˢ typeSet n,
      subspaceChi (typeCutSet a η p.1 p.2) * cutCoeff k (cutHom p.1 * C p.2) := fun k => by
    show cutCoeff k (monomial k₀.2 1 * cutPoly (cellOp k₀.1) (cellDual k₀.1)) = _
    rw [← hmodel.cutPoly_eq, cutPoly, map_sum, Fintype.card_fin]
    exact Finset.sum_congr rfl fun p _ => by rw [map_zsmul, smul_eq_mul]
  simp only [hM₀, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by ring

end SkeinStructure.PlaneCurve

end
