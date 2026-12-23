import Canon.Lemmas.QuantumAffine.Borel.TensorModule
import Canon.Lemmas.QuantumAffine.CategoryO.Weights
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Category O is closed under tensor products

A tensor product of modules of category `O` has a basis of tensors of weight vectors, so its weights
lie below finitely many and its weight spaces are of finite dimension.

## Main statements

* `QuantumGroup.QuantumAffine.Loop.isCategoryO_of_isTensorProduct`.
* `QuantumGroup.QuantumAffine.Loop.exists_borelTensor_isCategoryO`.
-/

open Module TensorProduct
open scoped ModuleCat

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

namespace CategoryO

omit [DecidableEq I] in
/-- The character of a sum is the product. -/
theorem map_prod_rootShift {ι : Type*} (S : Finset ι) (μ : ι → I → ℤ) :
    rootShift C q (∑ r ∈ S, μ r) = ∏ r ∈ S, rootShift C q (μ r) := by
  classical
  induction S using Finset.induction_on with
  | empty => funext i; simp [rootShift, C.toWeight_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, rootShift_add, ih]

/-- A weight space is spanned by the members of that weight of a basis of weight vectors. -/
theorem weightSpace_eq_span {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
    [IsScalarTower ℂ (borel C q) V] {κ : Type*} (b : Basis κ ℂ V) (wt : κ → I → ℂˣ)
    (hb : ∀ p, b p ∈ Borel.weightSpace C q V (wt p)) (χ : I → ℂˣ) :
    Borel.weightSpace C q V χ = Submodule.span ℂ (b '' {p | wt p = χ}) := by
  refine le_antisymm ?_ (Submodule.span_le.2 (by rintro _ ⟨p, rfl, rfl⟩; exact hb p))
  set G : (I → ℂˣ) → Submodule ℂ V := fun ω => Submodule.span ℂ (b '' {p | wt p = ω}) with hG
  have hle : ∀ ω, G ω ≤ Borel.weightSpace C q V ω := fun ω =>
    Submodule.span_le.2 (by rintro _ ⟨p, rfl, rfl⟩; exact hb p)
  have htop : ⨆ ω, G ω = ⊤ := by
    rw [eq_top_iff, ← b.span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    exact Submodule.mem_iSup_of_mem (wt p) (Submodule.subset_span ⟨p, rfl, rfl⟩)
  intro v hv
  have hv' : v ∈ G χ ⊔ ⨆ ω, ⨆ _ : ω ≠ χ, G ω := by
    rw [← iSup_split_single G χ, htop]
    trivial
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hv'
  have hc0 : c = 0 := (Submodule.disjoint_def.1 (iSupIndep_weightSpace (C := C) (q := q) χ)) c
    (by simpa using sub_mem hv (hle χ ha))
    (iSup_mono (fun ω => iSup_mono fun _ => hle ω) hc)
  rwa [hc0, add_zero]

/-- A module with weight spaces that span it has a basis of weight vectors. -/
theorem exists_weightBasis {V : Type} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
    [IsScalarTower ℂ (borel C q) V] (h : (⨆ ω, Borel.weightSpace C q V ω) = ⊤)
    (hfin : ∀ ω, Module.Finite ℂ (Borel.weightSpace C q V ω)) :
    ∃ (κ : Type) (b : Basis κ ℂ V) (wt : κ → I → ℂˣ),
      (∀ p, b p ∈ Borel.weightSpace C q V (wt p)) ∧ ∀ χ, {p | wt p = χ}.Finite := by
  classical
  have hint : DirectSum.IsInternal fun ω : I → ℂˣ => Borel.weightSpace C q V ω :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨iSupIndep_weightSpace, h⟩
  refine ⟨_, hint.collectedBasis fun ω =>
    Module.Free.chooseBasis ℂ (Borel.weightSpace C q V ω), Sigma.fst,
    fun p => hint.collectedBasis_mem _ p, fun χ => ?_⟩
  have : Module.Finite ℂ (Borel.weightSpace C q V χ) := hfin χ
  refine (Set.finite_range (fun a : Module.Free.ChooseBasisIndex ℂ
    (Borel.weightSpace C q V χ) => (⟨χ, a⟩ : Σ ω, Module.Free.ChooseBasisIndex ℂ
      (Borel.weightSpace C q V ω)))).subset ?_
  rintro ⟨ω, a⟩ (rfl : ω = χ)
  exact ⟨a, rfl⟩

end CategoryO

namespace Loop

open CategoryO

variable (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
include hC hq

/-- **A tensor product of modules of category O lies in category O.** -/
theorem isCategoryO_of_isTensorProduct {n : ℕ} {M : Fin n → ModuleCat.{0} (borel C q)}
    (hM : ∀ r, Borel.IsCategoryO C q (M r)) {T : ModuleCat.{0} (borel C q)}
    (hT : Borel.IsTensorProduct C q M T) : Borel.IsCategoryO C q T := by
  classical
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  choose κ b wt hb hfin using fun r => exists_weightBasis (hM r).1 (hM r).2.1
  choose S hS using fun r => (hM r).2.2
  obtain ⟨φ, hφ⟩ := hT
  let B : Basis ((r : Fin n) → κ r) ℂ T := (Basis.piTensorProduct b).map φ
  let W : ((r : Fin n) → κ r) → I → ℂˣ := fun p => ∏ r, wt r (p r)
  have hB : ∀ p, B p ∈ Borel.weightSpace C q T (W p) := by
    intro p
    rw [mem_weightSpace]
    intro i
    simp only [B, Basis.map_apply, Basis.piTensorProduct_apply]
    rw [(hφ _).1 1 i, ← map_smul, show (fun r => Borel.k C q 1 i • b r (p r)) =
      fun r => (wt r (p r) i : ℂ) • b r (p r) from funext fun r => mem_weightSpace.1 (hb r (p r)) i,
      MultilinearMap.map_smul_univ]
    simp [W, Finset.prod_apply]
  have hlow : ∀ r (a : κ r), ∃ x : {t // t ∈ S r} × (I → ℕ),
      wt r a = lowerWeight C q x.1 x.2 := by
    intro r a
    obtain ⟨top, htop, m, hm⟩ := hS r (wt r a) fun h => (b r).ne_zero a
      ((Submodule.mem_bot ℂ).1 (h ▸ hb r a))
    exact ⟨⟨⟨top, htop⟩, m⟩, hm.trans (lowerWeight_eq_prod top m).symm⟩
  choose x hx using hlow
  have hprod : ∀ p, W p = lowerWeight C q (∏ r, ((x r (p r)).1 : I → ℂˣ)) (∑ r, (x r (p r)).2) := by
    intro p
    simp only [W, hx, lowerWeight, Finset.prod_mul_distrib]
    congr 1
    rw [show (fun i => ((∑ r, (x r (p r)).2) i : ℤ)) = ∑ r, fun i => ((x r (p r)).2 i : ℤ) from
      funext fun i => by simp [Finset.sum_apply], ← Finset.sum_neg_distrib]
    exact (map_prod_rootShift _ _).symm
  refine ⟨?_, fun χ => ?_, Finset.univ.image fun t : (r : Fin n) → {t // t ∈ S r} =>
    ∏ r, (t r : I → ℂˣ), fun χ hne => ?_⟩
  · rw [eq_top_iff, ← B.span_eq, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact Submodule.mem_iSup_of_mem (W p) (hB p)
  · rw [weightSpace_eq_span B W hB χ]
    refine Module.Finite.span_of_finite ℂ (Set.Finite.image _ ?_)
    -- the possible totals of the lowerings
    let tot : ((r : Fin n) → {t // t ∈ S r}) → I → ℕ := fun t =>
      if h : ∃ β, χ = lowerWeight C q (∏ r, (t r : I → ℂˣ)) β then h.choose else 0
    have hbox : ∀ r, {a : κ r | ∃ (t : (r : Fin n) → {t // t ∈ S r}) (γ : I → ℕ),
        γ ≤ tot t ∧ wt r a = lowerWeight C q (t r) γ}.Finite := by
      intro r
      refine (Set.finite_iUnion fun t : (r : Fin n) → {t // t ∈ S r} =>
        (Set.finite_Iic (tot t)).biUnion fun γ _ =>
          hfin r (lowerWeight C q (t r : I → ℂˣ) γ)).subset ?_
      rintro a ⟨t, γ, hle, ha⟩
      exact Set.mem_iUnion.2 ⟨t, Set.mem_biUnion hle ha⟩
    refine (Set.Finite.pi' hbox).subset fun p hp r => ?_
    refine ⟨fun r => (x r (p r)).1, (x r (p r)).2, ?_, hx r (p r)⟩
    have h : ∃ β, χ = lowerWeight C q (∏ r, ((x r (p r)).1 : I → ℂˣ)) β :=
      ⟨_, (hp : W p = χ).symm.trans (hprod p)⟩
    simp only [tot, dif_pos h]
    rw [lowerWeight_injective hC hqi _ (h.choose_spec.symm.trans ((hp : W p = χ).symm.trans
      (hprod p)))]
    exact Finset.single_le_sum (f := fun r => (x r (p r)).2) (fun _ _ _ => Nat.zero_le _)
      (Finset.mem_univ r)
  · obtain ⟨p, hp⟩ : ∃ p, W p = χ := by
      by_contra h
      push Not at h
      refine hne ?_
      rw [weightSpace_eq_span B W hB χ, show {p | W p = χ} = ∅ from
        Set.eq_empty_of_forall_notMem fun p hp => h p hp, Set.image_empty, Submodule.span_empty]
    exact ⟨_, Finset.mem_image.2 ⟨fun r => (x r (p r)).1, Finset.mem_univ _, rfl⟩,
      ∑ r, (x r (p r)).2, by rw [← hp, hprod, lowerWeight_eq_prod]⟩

/-- **Tensor products exist in category O.** -/
theorem exists_borelTensor_isCategoryO (hind : C.IsIndecomposable) {n : ℕ}
    (M : Fin n → ModuleCat.{0} (borel C q)) (hM : ∀ r, Borel.IsCategoryO C q (M r)) :
    ∃ T, Borel.IsTensorProduct C q M T ∧ Borel.IsCategoryO C q T := by
  obtain ⟨T, hT⟩ := exists_borelTensor hC hind hq M
  exact ⟨T, hT, isCategoryO_of_isTensorProduct hC hq hM hT⟩

end Loop

end QuantumGroup.QuantumAffine
