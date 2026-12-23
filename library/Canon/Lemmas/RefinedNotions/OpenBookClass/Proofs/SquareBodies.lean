/-
Handlebodies in which two circles are exchanged for dual ones.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ExchangeDescent

/-!
# Two exchanges side by side

Two disjoint circles and two disjoint dual ones, with further circles, give four handlebodies. After
surgery on the first circle there are two of them, which differ by the exchange of the second one.

## Main results

* `RefinedNotions.exists_squareBodies`: the four handlebodies after surgery.
-/

noncomputable section

open Set Canon FurtherProofs.FloerNaturality
open scoped Manifold ContDiff

namespace RefinedNotions

variable {F : BasedSurface} {W W₁ W₂ W₃ : Body F} {g : ℕ}
  {μ ν : Fin 2 → SimpleClosedCurve (𝓡 2) F} {c : Fin g → SimpleClosedCurve (𝓡 2) F}

/-- **The four handlebodies after surgery on the first circle**: two, each with a handle over which
the circle or its dual one bounds. -/
theorem exists_squareBodies
    (h : ∀ k, (ν k).IsTransverse (μ k) ∧ ∃ x, (ν k).range ∩ (μ k).range = {x})
    (h₀ : W.IsCompleteSystem (Fin.cons (μ 0) (Fin.cons (μ 1) c) : Fin (g + 2) → _))
    (h₁ : W₁.IsCompleteSystem (Fin.cons (ν 0) (Fin.cons (μ 1) c) : Fin (g + 2) → _))
    (h₂ : W₂.IsCompleteSystem (Fin.cons (μ 0) (Fin.cons (ν 1) c) : Fin (g + 2) → _))
    (h₃ : W₃.IsCompleteSystem (Fin.cons (ν 0) (Fin.cons (ν 1) c) : Fin (g + 2) → _)) :
    ∃ (K : Cut F) (e : K.Dual) (x y : Body K.base)
      (a a' : Fin (g + 1) → SimpleClosedCurve (𝓡 2) K.base), K.curve = μ 0 ∧ e.curve = ν 0 ∧
        IsExchangeSystem ⊤ x y a a' ∧ K.addCut y = W ∧ K.addDual e y = W₁ ∧ K.addCut x = W₂ ∧
          K.addDual e x = W₃ := by
  have d₀ := h₀.isOfSystem.1
  have d₁ := h₁.isOfSystem.1
  have d₂ := h₂.isOfSystem.1
  have d₃ := h₃.isOfSystem.1
  have ht : ∀ γ : SimpleClosedCurve (𝓡 2) F, Body.Bounds (⊤ : Body F) γ := fun γ =>
    let ⟨z, hz⟩ := Body.exists_loopRepresents γ
    Body.bounds_iff.2 ⟨z, Subgroup.mem_top z, hz⟩
  have hE : IsExchangeSystem ⊤ W₂ W₁
      (Fin.cons (μ 0) (Fin.cons (ν 1) c) : Fin (g + 2) → SimpleClosedCurve (𝓡 2) F)
      (Fin.cons (ν 0) (Fin.cons (μ 1) c)) := by
    refine ⟨h₂, h₁, fun i j hij => ?_, Fin.cases ?_ (Fin.cases ?_ fun _ => .inl rfl)⟩
    · induction i using Fin.cases with
      | zero =>
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hij.symm
        exact d₀ hij
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          induction i using Fin.cases with
          | zero => exact d₃ hij
          | succ i => exact d₁ hij
        | succ j =>
          induction i using Fin.cases with
          | zero =>
            obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 fun h => hij (congrArg Fin.succ h.symm)
            exact d₃ hij
          | succ i => exact d₀ hij
    · exact .inr ⟨ht _, (h 0).1.symm, (h 0).2.imp fun z hz => (inter_comm _ _).trans hz⟩
    · exact .inr ⟨ht _, h 1⟩
  obtain ⟨K, e, x, y, a, a', hK, he, ha, ha', hxy, hx, hy⟩ := hE.exists_cut (by omega)
    (h 0).1.symm ((h 0).2.imp fun z hz => (inter_comm _ _).trans hz)
  have h1 : ∀ i : Fin (g + 1), Disjoint
      ((Fin.cons (μ 1) c : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F) i).range K.curve.range :=
    fun i => hK ▸ d₀ (Fin.succ_ne_zero i)
  have h2 : ∀ i : Fin (g + 1), Disjoint
      ((Fin.cons (ν 1) c : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F) i).range
        (K.curve.range ∪ e.curve.range) :=
    fun i => disjoint_union_right.2 ⟨hK ▸ d₂ (Fin.succ_ne_zero i), he ▸ d₃ (Fin.succ_ne_zero i)⟩
  refine ⟨K, e, x, y, a, a', hK, he, hxy, ?_, hy, hx, ?_⟩
  · rw [Cut.addCut_eq_add]
    exact (K.isOfSystem_add none hxy.right.isOfSystem
      (fun i => disjoint_union_right.2 ⟨h1 i, h1 i⟩) fun i => (ha' i).symm).eq_of_range_eq
        h₀.isOfSystem (Fin.cases (congrArg _ hK) fun _ => rfl)
  · exact (K.isOfSystem_add (some e) hxy.left.isOfSystem h2 fun i => (ha i).symm).eq_of_range_eq
      h₃.isOfSystem (Fin.cases (congrArg _ he) fun _ => rfl)

end RefinedNotions

end
