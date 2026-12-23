/-
Independence of the leading terms of pairings on pairs of integrable modules.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Sewing

/-!
# Independence of leading terms

For each label let a pairing take a pair of vectors of two integrable modules to a form on a fixed
space, and let any two finite jets of loops, acting on the two vectors, act on the form through
one operator of that space for all labels.  If the weights of the first modules differ, the values
of the pairings on non-zero tensors of the top levels are independent: when their sum vanishes,
the pairings vanish.

## Main results

* `FarTopology.ConformalBlocks.eq_zero_of_pairing_highest`.
* `FarTopology.ConformalBlocks.eq_zero_of_sum_pairing_top`.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

variable {n K : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm}

/-- Each vector of an integrable module is killed by the loops of high order. -/
theorem exists_forall_op_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    {ρ : LevelModule hκ hκs (K : ℂ) M} {a : Fin (n + 1) → ℕ} {v : M}
    (h : IsIntegrableModule ρ a v) (w : M) :
    ∃ N : ℤ, ∀ f, VanishesBelow N f → ∀ x, op ρ f x w = 0 := by
  obtain ⟨N, hN⟩ := isSmoothModule_of_cyclic h.pos h.gen w
  exact ⟨N, fun f hf x => hN f x hf⟩

variable {α : Type*} {M M' : α → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
  [∀ a, AddCommGroup (M' a)] [∀ a, Module ℂ (M' a)]
  {ρ : ∀ a, LevelModule hκ hκs (K : ℂ) (M a)} {ρ' : ∀ a, LevelModule hκ hκs (K : ℂ) (M' a)}
  {lam lam' : α → Fin (n + 1) → ℕ} {v : ∀ a, M a} {v' : ∀ a, M' a}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

variable (ρ ρ') in
/-- Finite jets of loops on the two vectors of a pair act on the forms through one operator. -/
def HasJetOperators (F : ∀ a, M a ⊗[ℂ] M' a →ₗ[ℂ] Module.Dual ℂ V) : Prop :=
  ∀ (N : ℤ) (f h : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), ∃ T : Module.End ℂ V,
    ∀ a (m : M a) (m' : M' a), (∀ k, VanishesBelow N k → ∀ y, op (ρ a) k y m = 0) →
      (∀ k, VanishesBelow N k → ∀ y, op (ρ' a) k y m' = 0) →
        F a (op (ρ a) f x m ⊗ₜ m' + m ⊗ₜ op (ρ' a) h x m') = F a (m ⊗ₜ m') ∘ₗ T

variable {F : ∀ a, M a ⊗[ℂ] M' a →ₗ[ℂ] Module.Dual ℂ V} (hF : HasJetOperators ρ ρ' F)
  (hM : ∀ a, IsIntegrableModule (ρ a) (lam a) (v a))
  (hM' : ∀ a, IsIntegrableModule (ρ' a) (lam' a) (v' a))

include hF hM hM'

/-- A pairing is zero once it is zero at the two highest vectors. -/
theorem eq_zero_of_pairing_highest (a : α) (h : F a (v a ⊗ₜ v' a) = 0) : F a = 0 := by
  let S : Submodule ℂ (M a) :=
    LinearMap.ker ((F a) ∘ₗ (TensorProduct.mk ℂ (M a) (M' a)).flip (v' a))
  have hS : S = ⊤ := eq_top_of_op_mem (ρ a) (hM a).gen S h fun f x m hm => by
    obtain ⟨N, hN⟩ := exists_forall_op_eq_zero (hM a) m
    obtain ⟨N', hN'⟩ := exists_forall_op_eq_zero (hM' a) (v' a)
    obtain ⟨T, hT⟩ := hF (max N N') f 0 x
    have e := hT a m (v' a) (fun k hk => hN k fun i hi => hk i (lt_of_lt_of_le hi (le_max_left _ _)))
      fun k hk => hN' k fun i hi => hk i (lt_of_lt_of_le hi (le_max_right _ _))
    simp only [op, TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply,
      TensorProduct.tmul_zero, add_zero] at e
    rw [show F a (m ⊗ₜ v' a) = 0 from hm,
      LinearMap.zero_comp] at e
    exact e
  let S' : Submodule ℂ (M' a) := ⨅ m : M a, LinearMap.ker (F a ∘ₗ TensorProduct.mk ℂ _ _ m)
  have hS' : ∀ m', m' ∈ S' ↔ ∀ m, F a (m ⊗ₜ m') = 0 := fun m' => by simp [S']
  have htop : S' = ⊤ := eq_top_of_op_mem (ρ' a) (hM' a).gen S'
    ((hS' _).2 fun m => (hS.ge Submodule.mem_top : m ∈ S)) fun f x m' hm' => (hS' _).2 fun m => by
    obtain ⟨N, hN⟩ := exists_forall_op_eq_zero (hM a) m
    obtain ⟨N', hN'⟩ := exists_forall_op_eq_zero (hM' a) m'
    obtain ⟨T, hT⟩ := hF (max N N') 0 f x
    have e := hT a m m' (fun k hk => hN k fun i hi => hk i (lt_of_lt_of_le hi (le_max_left _ _)))
      fun k hk => hN' k fun i hi => hk i (lt_of_lt_of_le hi (le_max_right _ _))
    simp only [op, TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply, zero_add] at e
    rwa [(hS' m').1 hm' m, LinearMap.zero_comp] at e
  exact TensorProduct.ext' fun m m' => (hS' m').1 (htop.ge Submodule.mem_top) m

/-- **Independence of leading terms.**  When the weights of the first modules differ and the sum
of the pairings at non-zero tensors of the top levels vanishes, the pairings vanish. -/
theorem eq_zero_of_sum_pairing_top
    (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace)
    (hlam : Function.Injective lam) (s : Finset α)
    (z : ∀ a, topSpace (ρ a) ⊗[ℂ] topSpace (ρ' a)) (hz : ∀ a ∈ s, z a ≠ 0)
    (h : ∑ a ∈ s, F a (topInclusion (ρ a) (ρ' a) (z a)) = 0) : ∀ a ∈ s, F a = 0 := by
  classical
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro b hb
    let A : sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆
        Module.End ℂ (∀ a : s, topSpace (ρ a) ⊗[ℂ] topSpace (ρ' a)) :=
      { toFun := fun p => LinearMap.pi fun a =>
          topPairAction (ρ a) (ρ' a) p ∘ₗ LinearMap.proj a
        map_add' := fun p q => LinearMap.ext fun w => funext fun a => by simp
        map_smul' := fun r p => LinearMap.ext fun w => funext fun a => by simp
        map_lie' := fun {p q} => LinearMap.ext fun w => funext fun a =>
          rep_lie_apply (topPairAction (ρ a) (ρ' a)) p q (w a) }
    have := fun a : s => finite_topSpace htr (hM a)
    have := fun a : s => finite_topSpace htr (hM' a)
    let U : Submodule ℂ (∀ a : s, topSpace (ρ a) ⊗[ℂ] topSpace (ρ' a)) :=
      LinearMap.ker (∑ a : s, (F a ∘ₗ topInclusion (ρ a) (ρ' a)) ∘ₗ LinearMap.proj a)
    have hU : ∀ w, w ∈ U ↔ ∑ a : s, F a (topInclusion (ρ a) (ρ' a) (w a)) = 0 := fun w => by
      simp [U, LinearMap.sum_apply]
    have hst : ∀ p, ∀ w ∈ U, A p w ∈ U := by
      intro p w hw
      obtain ⟨x, y⟩ := p
      obtain ⟨T, hT⟩ := hF 1 1 0 x
      obtain ⟨T', hT'⟩ := hF 1 0 1 y
      have key : ∀ (a : α) (u : topSpace (ρ a) ⊗[ℂ] topSpace (ρ' a)),
          F a (topInclusion (ρ a) (ρ' a) (topPairAction (ρ a) (ρ' a) (x, y) u)) =
            F a (topInclusion (ρ a) (ρ' a) u) ∘ₗ (T + T') := fun a u => by
        induction u with
        | zero => simp
        | tmul m m' =>
          have e := hT a (m : M a) (m' : M' a) (mem_topSpace.1 m.2) (mem_topSpace.1 m'.2)
          have e' := hT' a (m : M a) (m' : M' a) (mem_topSpace.1 m.2) (mem_topSpace.1 m'.2)
          simp only [op, TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply,
            TensorProduct.tmul_zero, add_zero, zero_add] at e e'
          rw [LinearMap.comp_add]
          simp only [topPairAction, factorsAction_tmul, topInclusion, map_add,
            TensorProduct.map_tmul, Submodule.subtype_apply, topAction_coe]
          exact congrArg₂ (· + ·) e e'
        | add p q hp hq => simp only [map_add, hp, hq, LinearMap.add_comp]
      rw [hU] at hw ⊢
      show ∑ a : s, F a (topInclusion (ρ a) (ρ' a) (topPairAction (ρ a) (ρ' a) (x, y) (w a))) = 0
      simp only [key]
      refine Eq.trans ?_ (map_zero (LinearMap.lcomp ℂ ℂ (T + T')))
      rw [← hw, map_sum]
      rfl
    have hzU : (fun a : s => z a) ∈ U := (hU _).2 <|
      (Finset.sum_coe_sort s fun a => F a (topInclusion (ρ a) (ρ' a) (z a))).trans h
    have hne : U ≠ ⊥ := fun h0 => by
      rw [h0, Submodule.mem_bot] at hzU
      exact hz b hb (congrFun hzU ⟨b, hb⟩)
    obtain ⟨u, hu, hu0, hur, c, d, hcd⟩ := exists_raised_weight (A := A) hne
      (fun i j hij _ w hw => ⟨hst _ w hw, hst _ w hw⟩) fun p _ q _ w hw => hst _ w hw
    have hline : ∀ a : s, u a ∈ Submodule.span ℂ {(⟨v a, highest_mem_topSpace (hM a)⟩ :
        topSpace (ρ a)) ⊗ₜ[ℂ] (⟨v' a, highest_mem_topSpace (hM' a)⟩ : topSpace (ρ' a))} :=
      fun a => mem_span_of_raised_pair htr (hM a) (hM' a)
        (mem_raised.2 fun i j hij hlt => ⟨congrFun (mem_raised.1 hur i j hij hlt).1 a,
          congrFun (mem_raised.1 hur i j hij hlt).2 a⟩)
        (c := c) (d := d) fun i => ⟨congrFun (hcd i).1 a, congrFun (hcd i).2 a⟩
    have hweight : ∀ a : s, u a ≠ 0 → c = lam a := fun a ha => by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hline a)
      have hr0 : r ≠ 0 := left_ne_zero_of_smul (hr.symm ▸ ha)
      refine (IsPairWeight.unique (A := topPairAction (ρ a) (ρ' a)) (b := d)
        (highest_tmul_ne_zero (hM a) (hM' a)) (fun i => ?_)
        (highest_tmul_mem_raised (hM a) (hM' a)).2).1
      have h1 := congrFun (hcd i).1 a
      have h2 := congrFun (hcd i).2 a
      change topPairAction (ρ a) (ρ' a) _ (u a) = (c i : ℂ) • u a at h1
      change topPairAction (ρ a) (ρ' a) _ (u a) = (d i : ℂ) • u a at h2
      rw [← hr, map_smul, smul_comm] at h1 h2
      exact ⟨smul_right_injective _ hr0 h1, smul_right_injective _ hr0 h2⟩
    obtain ⟨a₀, ha₀⟩ : ∃ a, u a ≠ 0 := by_contra fun h' => hu0 (funext fun a => by_contra fun ha => h' ⟨a, ha⟩)
    have hone : ∀ a : s, a ≠ a₀ → u a = 0 := fun a ha => by_contra fun hua =>
      ha (Subtype.ext (hlam ((hweight a hua).symm.trans (hweight a₀ ha₀))))
    have hFa : F a₀ = 0 := by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hline a₀)
      rw [hU, Finset.sum_eq_single a₀ (fun a _ ha => by rw [hone a ha, map_zero, map_zero])
        (fun ha => (ha (Finset.mem_univ _)).elim), ← hr, map_smul, map_smul, smul_eq_zero] at hu
      refine eq_zero_of_pairing_highest hF hM hM' a₀
        (hu.resolve_left (left_ne_zero_of_smul (hr.symm ▸ ha₀)))
    have hrest := ih (s.erase a₀) (Finset.erase_ssubset a₀.2)
      (fun a ha => hz a (Finset.mem_of_mem_erase ha))
      (by rw [← h, ← Finset.add_sum_erase _ _ a₀.2, hFa, LinearMap.zero_apply, zero_add])
    rcases eq_or_ne b a₀ with rfl | hba
    · exact hFa
    · exact hrest b (Finset.mem_erase.2 ⟨hba, hb⟩)

end FarTopology.ConformalBlocks
