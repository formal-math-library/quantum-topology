/-
Bounded primitives on a convex set times the circle.
-/
import Canon.Lemmas.AlgebraicTopology.SimplexLift
import Canon.Lemmas.SingularHomology.Bounded.Cochain
import Canon.Lemmas.SingularHomology.Bounded.ConvexCone
import Canon.Lemmas.SingularHomology.Bounded.InvariantMean
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Bounded primitives on a convex set times the circle

Let `C` be a convex subset of a normed space and `A ⊆ C` a convex subset, possibly empty.  A
bounded cocycle of positive degree on `C × S¹` that vanishes on the simplices in `A × S¹` has a
bounded primitive that vanishes there.

Route: pull back to the convex set `C × ℝ`, take the cone from a point of `A × ℝ`, and average
over the deck translations with an invariant mean on `ℤ`.

## Main results

* `SingularSubdivision.hasBoundedPrimitives_prod_circle`: the bounded primitives.
-/

noncomputable section

open Set Topology

namespace SingularSubdivision

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {n : ℕ}

/-- The simplex of `C × S¹` under a simplex of `C × ℝ`. -/
def downSimplex (ρ : C(Splx n, E × ℝ)) (h : ∀ t, (ρ t).1 ∈ C) : C(Splx n, ↥C × Circle) :=
  ⟨fun t => (⟨(ρ t).1, h t⟩, Circle.exp (ρ t).2),
    ((continuous_fst.comp ρ.continuous).subtype_mk h).prodMk
      (Circle.exp.continuous.comp (continuous_snd.comp ρ.continuous))⟩

omit [NormedSpace ℝ E] in
/-- Every simplex of `C × S¹` comes from one of `C × ℝ`. -/
theorem exists_downSimplex_eq (σ : C(Splx n, ↥C × Circle)) :
    ∃ ρ : C(Splx n, E × ℝ), ∃ h : ∀ t, (ρ t).1 ∈ C, downSimplex ρ h = σ := by
  obtain ⟨θ, hθ⟩ := Circle.isCoveringMap_exp.exists_stdSimplex_lift Circle.exp_surjective
    (⟨fun t => (σ t).2, continuous_snd.comp σ.continuous⟩ : C(Splx n, Circle))
  refine ⟨⟨fun t => (((σ t).1 : E), θ t), ?_⟩, fun t => (σ t).1.2, ?_⟩
  · exact (continuous_subtype_val.comp (continuous_fst.comp σ.continuous)).prodMk θ.continuous
  · exact ContinuousMap.ext fun t => Prod.ext (Subtype.ext rfl) (hθ t)

omit [NormedSpace ℝ E] in
/-- Two simplices of `C × ℝ` over one simplex differ by a deck translation. -/
theorem exists_translate_eq_of_downSimplex_eq {ρ ρ' : C(Splx n, E × ℝ)} {h : ∀ t, (ρ t).1 ∈ C}
    {h' : ∀ t, (ρ' t).1 ∈ C} (he : downSimplex ρ h = downSimplex ρ' h') :
    ∃ k : ℤ, ρ' = translate ((0 : E), (k : ℝ) * (2 * Real.pi)) ρ := by
  let t₀ : Splx n := stdSimplex.vertex 0
  have hsnd : ∀ t, Circle.exp (ρ' t).2 = Circle.exp (ρ t).2 := fun t =>
    (congrArg (fun σ : C(Splx n, ↥C × Circle) => (σ t).2) he).symm
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hsnd t₀)
  have : PreconnectedSpace (Splx n) := by
    exact Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
  have key : (fun t => (ρ' t).2) = fun t => (ρ t).2 + (k : ℝ) * (2 * Real.pi) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (continuous_snd.comp ρ'.continuous)
      ((continuous_snd.comp ρ.continuous).add continuous_const) (funext fun t => ?_) t₀ hk
    change Circle.exp (ρ' t).2 = Circle.exp ((ρ t).2 + _)
    exact (hsnd t).trans (Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩)
  refine ⟨k, ContinuousMap.ext fun t => Prod.ext ?_ (congrFun key t)⟩
  change (ρ' t).1 = (ρ t).1 + 0
  rw [add_zero]
  exact (congrArg (fun σ : C(Splx n, ↥C × Circle) => ((σ t).1 : E)) he).symm

/-- **Bounded primitives on a convex set times the circle**, relative to a convex subset. -/
theorem hasBoundedPrimitives_prod_circle {A : Set E} (hC : Convex ℝ C) (hA : Convex ℝ A)
    (hAC : A ⊆ C) :
    HasBoundedPrimitives (univ : Set (↥C × Circle)) {p | (p.1 : E) ∈ A} := by
  classical
  intro n f hf hcyc
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, .zero _,
      fun σ _ => absurd (σ (stdSimplex.vertex 0)).1.2 (notMem_empty _)⟩
  obtain ⟨L, hLb, hLc, hLa, hLm, hLs⟩ := Int.exists_invariantMean
  obtain ⟨B, hB⟩ := hf.exists_bound
  -- the base point, in `A` if possible
  obtain ⟨x, hxC, hxA⟩ : ∃ x ∈ C, A.Nonempty → x ∈ A := by
    rcases A.eq_empty_or_nonempty with hAe | ⟨a, ha⟩
    · exact ⟨hne.some, hne.some_mem, fun h => absurd hAe h.ne_empty⟩
    · exact ⟨a, hAC ha, fun _ => ha⟩
  set S : Set (E × ℝ) := C ×ˢ univ
  have hS : Convex ℝ S := hC.prod convex_univ
  -- the pulled back cocycle and its cone
  let pull : ∀ {m}, (C(Splx m, ↥C × Circle) → ℝ) → C(Splx m, E × ℝ) → ℝ := fun g ρ =>
    if h : ∀ t, (ρ t).1 ∈ C then g (downSimplex ρ h) else 0
  let k : C(Splx n, E × ℝ) → ℝ := fun ρ => pull f (convexCone (x, (0 : ℝ)) ρ)
  have hpull : ∀ ρ, |pull f ρ| ≤ |B| := fun ρ => by
    simp only [pull]
    split_ifs with h
    · exact (hB _).trans (le_abs_self B)
    · simp
  choose lift hliftC hlift using fun σ : C(Splx n, ↥C × Circle) => exists_downSimplex_eq σ
  let deck : ℤ → E × ℝ := fun m => (0, (m : ℝ) * (2 * Real.pi))
  let g : C(Splx n, ↥C × Circle) → ℝ := fun σ => L fun m => k (translate (deck m) (lift σ))
  have hg : ∀ (σ : C(Splx n, ↥C × Circle)) (ρ : C(Splx n, E × ℝ)) (h : ∀ t, (ρ t).1 ∈ C),
      downSimplex ρ h = σ → g σ = L fun m => k (translate (deck m) ρ) := by
    intro σ ρ h hρ
    obtain ⟨j, hj⟩ := exists_translate_eq_of_downSimplex_eq (hρ.trans (hlift σ).symm)
    refine Eq.trans ?_ (hLs j _ ⟨|B|, fun m => hpull _⟩)
    refine congrArg L (funext fun m => congrArg k ?_)
    rw [hj]
    refine ContinuousMap.ext fun t => ?_
    simp only [translate, ContinuousMap.coe_mk, deck, add_assoc, Prod.mk_add_mk, add_zero,
      Int.cast_add, add_mul]
    rw [add_comm ((m : ℝ) * (2 * Real.pi))]
  refine ⟨g, ⟨⟨|B|, fun σ => hLb _ _ fun m => hpull _⟩, fun σ hσ => ?_⟩, fun σ _ => ?_⟩
  · have hne' : A.Nonempty := ⟨_, hσ ⟨stdSimplex.vertex 0, rfl⟩⟩
    have hzero : ∀ m, k (translate (deck m) (lift σ)) = 0 := fun m => by
      have hmem : range (convexCone (x, (0 : ℝ)) (translate (deck m) (lift σ))) ⊆
          A ×ˢ (univ : Set ℝ) := by
        refine convexCone_mem (S := A ×ˢ (univ : Set ℝ)) (hA.prod convex_univ)
          ⟨hxA hne', mem_univ _⟩ ?_
        rintro _ ⟨t, rfl⟩
        refine ⟨?_, mem_univ _⟩
        change (lift σ t).1 + 0 ∈ A
        rw [add_zero]
        have h := congrArg (fun τ : C(Splx n, ↥C × Circle) => ((τ t).1 : E)) (hlift σ)
        change (lift σ t).1 = _ at h
        rw [h]
        exact hσ ⟨t, rfl⟩
      simp only [k, pull]
      rw [dif_pos fun t => hAC (hmem ⟨t, rfl⟩).1]
      refine hf.eq_zero _ ?_
      rintro _ ⟨t, rfl⟩
      exact (hmem ⟨t, rfl⟩).1
    change L _ = 0
    simp only [hzero]
    exact hLc 0
  -- the coboundary of the average
  obtain ⟨ρ, hρC, rfl⟩ := exists_downSimplex_eq σ
  have hface : ∀ i, g ((downSimplex ρ hρC).comp (face n i)) =
      L fun m => k ((translate (deck m) ρ).comp (face n i)) := fun i =>
    hg _ (ρ.comp (face n i)) (fun t => hρC _) rfl
  have hsum : ∀ (s : Finset (Fin (n + 2))) (F : Fin (n + 2) → ℤ → ℝ),
      (∀ i, ∃ D, ∀ m, |F i m| ≤ D) →
      L (fun m => ∑ i ∈ s, F i m) = ∑ i ∈ s, L (F i) := by
    intro s F hF
    choose D hD using hF
    induction s using Finset.induction_on with
    | empty => simpa using hLc 0
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [hLa _ _ ⟨D a, hD a⟩ ⟨∑ i ∈ s, D i, fun m =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hD i m)⟩, ih]
  calc cobdry _ n g (downSimplex ρ hρC)
      = ∑ i : Fin (n + 2), L fun m =>
          (-1 : ℝ) ^ (i : ℕ) * k ((translate (deck m) ρ).comp (face n i)) :=
        Finset.sum_congr rfl fun i _ => by rw [hface i, hLm _ _ ⟨|B|, fun m => hpull _⟩]
    _ = L fun m => cobdry _ n k (translate (deck m) ρ) :=
        (hsum _ _ fun i => ⟨|B|, fun m => by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hpull _⟩).symm
    _ = L fun _ => f (downSimplex ρ hρC) := ?_
    _ = f (downSimplex ρ hρC) := hLc _
  refine congrArg L (funext fun m => ?_)
  set η := translate (deck m) ρ
  have hηC : ∀ t, (η t).1 ∈ C := fun t => by
    change (ρ t).1 + 0 ∈ C
    rw [add_zero]
    exact hρC t
  have hη : downSimplex η hηC = downSimplex ρ hρC := by
    refine ContinuousMap.ext fun t => Prod.ext (Subtype.ext (add_zero _)) ?_
    exact Circle.exp_eq_exp.2 ⟨m, rfl⟩
  have hcone : ∀ t, (convexCone (x, (0 : ℝ)) η t).1 ∈ C := fun t =>
    (convexCone_mem hS ⟨hxC, mem_univ _⟩
      (range_subset_iff.2 fun s => ⟨hηC s, mem_univ _⟩) ⟨t, rfl⟩).1
  have h0 : cobdry _ (n + 1) (pull f) (convexCone (x, (0 : ℝ)) η) = 0 := by
    refine Eq.trans ?_ (hcyc (downSimplex (convexCone (x, (0 : ℝ)) η) hcone) (subset_univ _))
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [pull]
    split_ifs with h
    · rfl
    · exact absurd (fun t => hcone (face (n + 1) i t)) h
  rw [cobdry, Fin.sum_univ_succ] at h0
  simp only [Fin.val_zero, pow_zero, one_mul, convexCone_comp_face_zero, Fin.val_succ, pow_succ,
    mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib, convexCone_comp_face_succ] at h0
  have hfirst : pull f η = f (downSimplex ρ hρC) := by
    simp only [pull]
    rw [dif_pos hηC, hη]
  rw [hfirst] at h0
  change ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) * k (η.comp (face n i)) = _
  simp only [k]
  linarith

end SingularSubdivision
