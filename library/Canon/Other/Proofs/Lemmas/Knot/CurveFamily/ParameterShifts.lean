import Canon.Other.Proofs.Knot.Diagram.Plane
import Canon.Other.Proofs.Lemmas.Analysis.PeriodicExtension

/-!
# Changes of parameter that move listed parameters

Distinct parameters of closed curves are moved by small given amounts by changes of parameter
that fix given sets of parameters apart from them.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

variable {n : ℕ} {C : Type*}

/-- Reparametrisations that move listed parameters by given amounts and fix given sets. -/
theorem exists_shifts [Fintype C] (a : C × Bool → Fin n × ℝ)
    (hinj : ∀ x y, SameParam (a x) (a y) → x = y) (W : Fin n → Set ℝ)
    (hWper : ∀ i, ∀ t ∈ W i, ∀ k : ℤ, t + k ∈ W i)
    (hWa : ∀ x, (a x).2 ∉ closure (W (a x).1)) :
    ∃ h : (C × Bool → ℝ) → Fin n → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ fun z : (C × Bool → ℝ) × ℝ => h z.1 i z.2) ∧
      (∀ w i t (k : ℤ), h w i (t + k) = h w i t + k) ∧ (∀ i t, h 0 i t = t) ∧
      (∀ w i, ∀ t ∈ W i, h w i t = t) ∧ ∀ w x, h w (a x).1 (a x).2 = (a x).2 + w x := by
  classical
  let K : C × Bool → Set ℝ := fun x => closure (W (a x).1) ∪
    ⋃ y ∈ {y | y ≠ x ∧ (a y).1 = (a x).1}, {t | ∃ k : ℤ, t + k ∈ Icc (a y).2 (a y).2}
  have hβ : ∀ x, ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Function.Periodic β 1 ∧ EqOn β 0 (K x) ∧
      β (a x).2 = 1 := fun x => by
    have hper : ∀ t ∈ K x, ∀ k : ℤ, t + k ∈ K x := fun t ht k => by
      rcases ht with ht | ht
      · exact Or.inl (map_mem_closure (f := fun u : ℝ => u + k) (by fun_prop) ht
          fun u hu => hWper _ u hu k)
      · simp only [mem_iUnion, Set.mem_ofPred_eq] at ht
        obtain ⟨y, hy, m, hm⟩ := ht
        exact Or.inr (mem_biUnion hy ⟨m - k, by push_cast; convert hm using 1; ring⟩)
    have hdis : Disjoint (Icc (a x).2 (a x).2) (K x) := by
      rw [Set.disjoint_left]
      rintro t ht (hK | hK)
      · rw [Icc_self, mem_singleton_iff] at ht
        exact hWa x (ht ▸ hK)
      · simp only [mem_iUnion, Set.mem_ofPred_eq, Icc_self, mem_singleton_iff] at hK ht
        obtain ⟨y, ⟨hy, hc⟩, m, hm⟩ := hK
        exact hy (hinj y x ⟨hc, -m, by push_cast; linarith⟩)
    obtain ⟨v, h₁, h₂, h₃, h₄⟩ := exists_periodic_eventuallyEq le_rfl (lt_add_one (a x).2)
      (isClosed_closure.union (Set.Finite.isClosed_biUnion (Set.toFinite _) fun y _ =>
        isClosed_setOf_exists_int_mem_Icc _ _)) hper hdis (g := fun _ => 1) contDiff_const
    exact ⟨v, h₁, h₂, h₃, (h₄ _ ⟨le_rfl, le_rfl⟩).self_of_nhds⟩
  choose β hβs hβp hβK hβ1 using hβ
  refine ⟨fun w i t => t + ∑ x, if (a x).1 = i then w x * β x t else 0, fun i => ?_,
    fun w i t k => ?_, fun i t => by simp, fun w i t ht => ?_, fun w x => ?_⟩
  · refine contDiff_snd.add (ContDiff.sum fun x _ => ?_)
    split_ifs
    · exact ((contDiff_apply ℝ ℝ x).comp contDiff_fst).mul ((hβs x).comp contDiff_snd)
    · exact contDiff_const
  · simp only [show ∀ x, β x (t + k) = β x t from fun x => by
      simpa using (hβp x).int_mul k t]
    ring
  · simp only [add_eq_left]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hx
    · simp [hβK x (Or.inl (subset_closure (hx ▸ ht)))]
    · rfl
  · simp only [add_right_inj]
    rw [Finset.sum_eq_single x (fun y _ hy => ?_) (by simp), if_pos rfl, hβ1, mul_one]
    split_ifs with hc
    · have : β y (a x).2 = 0 := hβK y (Or.inr (mem_biUnion
        (show x ∈ {x' | x' ≠ y ∧ _} from ⟨Ne.symm hy, hc.symm⟩) ⟨0, by simp⟩))
      simp [this]
    · rfl

end Canon
