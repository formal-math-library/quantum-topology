/-
Paths of edges of a triangulated space as curves, and spines made of them.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.ChordCell
import Canon.Lemmas.Triangulation.StdSimplexMap

/-!
# Paths of edges as curves

A path of edges through different vertices of a triangulated space is a simple curve.  A map
which carries such a curve onto the curve of a path with the same labels in a second triangulation
carries every edge of the one onto the edge with its labels, point by point.

## Main results

* `DiscMoves.exists_isPathCurve`: the curve of a path of edges.
* `DiscMoves.IsPathCurve.apply_edge_eq`: edges follow their paths.
-/

open Set Function AbstractSimplicialComplex

noncomputable section

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {V X : Type*} [TopologicalSpace X] {n n₂ m : ℕ}
  {L : AbstractSimplicialComplex (Fin n)} {L₂ : AbstractSimplicialComplex (Fin n₂)}
  {h : L.stdRealization ≃ₜ X} {h₂ : L₂.stdRealization ≃ₜ X}

/-- The broken line of a path of edges lies in the space of the complex. -/
theorem pathPoint_mem_stdRealization (hm : 0 < m) {v : Fin (m + 1) → Fin n}
    (hedge : ∀ a : Fin m, ({v a.castSucc, v a.succ} : Finset (Fin n)) ∈ L.faces) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : pathPoint v t ∈ L.stdRealization := by
  obtain ⟨a, s, hs, hts⟩ := exists_param hm ht
  let z : stdSimplex ℝ (Fin 2) := ⟨![1 - s, s],
    Fin.forall_fin_two.2 ⟨by simp [hs.2], by simp [hs.1]⟩, by simp⟩
  have e : (stdSimplex.map ![v a.castSucc, v a.succ] z : Fin n → ℝ) = pathPoint v t := by
    rw [pathPoint_eq v a hs hts]
    have hz : (z : Fin 2 → ℝ) = Pi.single 0 (1 - s) + Pi.single 1 s := by
      funext k
      fin_cases k
      · simp [z]
        rfl
      · simp [z]
        rfl
    show affineImage _ (z : Fin 2 → ℝ) = _
    rw [hz, affineImage_add, affineImage_single, affineImage_single]
    simp
  exact e ▸ L.map_mem_realization _ (hedge a) (fun k => by fin_cases k <;> simp) z

/-- **The curve of a path of edges**: continuous, and simple if the vertices differ. -/
theorem exists_isPathCurve (h : L.stdRealization ≃ₜ X) (hm : 0 < m) {v : Fin (m + 1) → Fin n}
    (hv : Injective v)
    (hedge : ∀ a : Fin m, ({v a.castSucc, v a.succ} : Finset (Fin n)) ∈ L.faces) :
    ∃ α, IsPathCurve h v α ∧ ContinuousOn α (Icc 0 1) ∧ InjOn α (Icc 0 1) := by
  have hmem : ∀ t : Icc (0 : ℝ) 1, pathPoint v t ∈ L.stdRealization := fun t =>
    pathPoint_mem_stdRealization hm hedge t.2
  let g : Icc (0 : ℝ) 1 → X := fun t => h ⟨_, hmem t⟩
  have hg : Continuous g :=
    h.continuous.comp (((continuous_pathPoint v).comp continuous_subtype_val).subtype_mk _)
  refine ⟨IccExtend zero_le_one g, fun t ht => ⟨hmem ⟨t, ht⟩, IccExtend_of_mem _ _ ht⟩,
    hg.Icc_extend'.continuousOn, fun s hs t ht e => ?_⟩
  rw [IccExtend_of_mem _ _ hs, IccExtend_of_mem _ _ ht] at e
  exact injOn_pathPoint hv hm hs ht (congrArg Subtype.val (h.injective e))

/-- The start of the curve of a path. -/
theorem IsPathCurve.apply_zero {v : Fin (m + 1) → Fin n} {α : ℝ → X} (hα : IsPathCurve h v α) :
    ∃ hy : Pi.single (v 0) (1 : ℝ) ∈ L.stdRealization, α 0 = h ⟨_, hy⟩ :=
  let ⟨hy, e⟩ := hα 0 (left_mem_Icc.2 zero_le_one)
  ⟨pathPoint_zero v ▸ hy, e.trans (congrArg h (Subtype.ext (pathPoint_zero v)))⟩

/-- The end of the curve of a path. -/
theorem IsPathCurve.apply_one {v : Fin (m + 1) → Fin n} {α : ℝ → X} (hα : IsPathCurve h v α) :
    ∃ hy : Pi.single (v (Fin.last m)) (1 : ℝ) ∈ L.stdRealization, α 1 = h ⟨_, hy⟩ :=
  let ⟨hy, e⟩ := hα 1 (right_mem_Icc.2 zero_le_one)
  ⟨pathPoint_one v ▸ hy, e.trans (congrArg h (Subtype.ext (pathPoint_one v)))⟩

/-- **Edges follow their paths**: a map carrying the curve of a path onto that of a path with the
same labels carries each edge onto the edge with its labels. -/
theorem IsPathCurve.apply_edge_eq [DecidableEq V] {v : Fin (m + 1) → Fin n}
    {v₂ : Fin (m + 1) → Fin n₂} {α β : ℝ → X} (hα : IsPathCurve h v α)
    (hβ : IsPathCurve h₂ v₂ β) {F : X → X} (hF : ∀ t ∈ Icc (0 : ℝ) 1, F (α t) = β t)
    {ρ : Fin n → V} {ρ₂ : Fin n₂ → V} (hρ : Injective ρ) (hρ₂ : Injective ρ₂)
    (hlab : ∀ a, ρ (v a) = ρ₂ (v₂ a)) {i j : Fin n} {i' j' : Fin n₂} (hi : ρ i = ρ₂ i')
    (hj : ρ j = ρ₂ j')
    (hij : ∃ a : Fin m, ρ i = ρ (v a.castSucc) ∧ ρ j = ρ (v a.succ) ∨
      ρ i = ρ (v a.succ) ∧ ρ j = ρ (v a.castSucc))
    (z : stdSimplex ℝ (Fin 2))
    (hz : (stdSimplex.map ![i, j] z : Fin n → ℝ) ∈ L.stdRealization)
    (hz' : (stdSimplex.map ![i', j'] z : Fin n₂ → ℝ) ∈ L₂.stdRealization) :
    F (h ⟨_, hz⟩) = h₂ ⟨_, hz'⟩ := by
  obtain ⟨a, hcase⟩ := hij
  have hm' : (0 : ℝ) < m := by exact_mod_cast a.pos
  have ha : ((a : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast a.isLt
  have hsum : (z : Fin 2 → ℝ) 0 + (z : Fin 2 → ℝ) 1 = 1  :=
    (Fin.sum_univ_two (f := (z : Fin 2 → ℝ))).symm.trans z.2.2
  have h0 : ∀ k, 0 ≤ (z : Fin 2 → ℝ) k := z.2.1
  have hmap : ∀ {k : ℕ} (x y : Fin k), (stdSimplex.map ![x, y] z : Fin k → ℝ) =
      Pi.single x ((z : Fin 2 → ℝ) 0) + Pi.single y ((z : Fin 2 → ℝ) 1) := fun x y => by
    have e : (z : Fin 2 → ℝ) =
        Pi.single 0 ((z : Fin 2 → ℝ) 0) + Pi.single 1 ((z : Fin 2 → ℝ) 1) := by
      funext k
      fin_cases k <;> simp
    show affineImage _ (z : Fin 2 → ℝ) = _
    rw [e, affineImage_add, affineImage_single, affineImage_single]
    simp
  -- the parameter of the point
  obtain ⟨s, hs, h1, h2⟩ : ∃ s ∈ Icc (0 : ℝ) 1,
      (stdSimplex.map ![i, j] z : Fin n → ℝ) =
        Pi.single (v a.castSucc) (1 - s) + Pi.single (v a.succ) s ∧
      (stdSimplex.map ![i', j'] z : Fin n₂ → ℝ) =
        Pi.single (v₂ a.castSucc) (1 - s) + Pi.single (v₂ a.succ) s := by
    rcases hcase with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · have hsub : 1 - (z : Fin 2 → ℝ) 1 = (z : Fin 2 → ℝ) 0 := by linarith
      refine ⟨(z : Fin 2 → ℝ) 1, ⟨h0 1, by linarith [h0 0]⟩, ?_, ?_⟩
      · rw [hmap, hρ e₁, hρ e₂, hsub]
      · rw [hmap, hρ₂ (hi.symm.trans (e₁.trans (hlab _))),
          hρ₂ (hj.symm.trans (e₂.trans (hlab _))), hsub]
    · have hsub : 1 - (z : Fin 2 → ℝ) 0 = (z : Fin 2 → ℝ) 1 := by linarith
      refine ⟨(z : Fin 2 → ℝ) 0, ⟨h0 0, by linarith [h0 1]⟩, ?_, ?_⟩
      · rw [hmap, hρ e₁, hρ e₂, hsub, add_comm]
      · rw [hmap, hρ₂ (hi.symm.trans (e₁.trans (hlab _))),
          hρ₂ (hj.symm.trans (e₂.trans (hlab _))), hsub, add_comm]
  have ht : ((a : ℕ) + s) / (m : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hs.1) hm'.le,
      (div_le_one hm').2 (by linarith [hs.2])⟩
  obtain ⟨hy, eα⟩ := hα _ ht
  obtain ⟨hy', eβ⟩ := hβ _ ht
  have hmt : (m : ℝ) * (((a : ℕ) + s) / m) = (a : ℕ) + s := mul_div_cancel₀ _ hm'.ne'
  calc F (h ⟨_, hz⟩) = F (α (((a : ℕ) + s) / m)) := by
        rw [eα]
        exact congrArg F (congrArg h (Subtype.ext (h1.trans (pathPoint_eq v a hs hmt).symm)))
    _ = β (((a : ℕ) + s) / m) := hF _ ht
    _ = h₂ ⟨_, hz'⟩ := by
        rw [eβ]
        exact congrArg h₂ (Subtype.ext ((pathPoint_eq v₂ a hs hmt).trans h2.symm))

end ShortProofs.TuraevViroExtended.DiscMoves
