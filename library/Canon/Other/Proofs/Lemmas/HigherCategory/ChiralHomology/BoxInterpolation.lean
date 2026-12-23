import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxesPieces

/-!
# Interpolating between nested boxes

A map of boxes with an invertible map of indices carries, over each vertex, a box into a larger
one over the same point of the parameters of the family. Moving the ends affinely gives boxes over
an interval which begin with the smaller, end with the larger and always contain the smaller.

## Main results

* `Canon.Bordism.FamilyBoxes.exists_interpolate`
-/

open CategoryTheory Opposite Set Simplicial

namespace Canon.Bordism.FamilyBoxes

variable {n m : ℕ} {k : MultiSimplex n} {a : SimplexCategory} {Y : SegalGamma}
  {σ : BordismFamily n m (fun i ↦ (k i).len) a.len}

/-- A number between two numbers of an open interval, at a position in `[0, 1]`, lies in it. -/
theorem lineMap_mem_Ioo {x y lo hi t : ℝ} (hx : x ∈ Ioo lo hi) (hy : y ∈ Ioo lo hi)
    (ht : t ∈ Icc (0 : ℝ) 1) : AffineMap.lineMap x y t ∈ Ioo lo hi :=
  (convex_Ioo lo hi).lineMap_mem hx hy ht

/-- The united pieces over the ends of nested boxes are the ends of united pieces over an
interval, whose members all contain the first. -/
theorem exists_interpolate (f : SegalGamma.mk m ⟶ Y) {X X' : FamilyBoxes k σ.intervals}
    (u : X ⟶ X') [IsIso u.index] (v : ⦋0⦌ ⟶ X.base) :
    ∃ (Z : FamilyBoxes k σ.intervals)
        (τ : C(TopologicalSimplex 1, TopologicalSimplex Z.base.len)),
      (∀ s, TopologicalSimplex.map Z.toParam s =
        TopologicalSimplex.map X.toParam (TopologicalSimplex.map v point₀)) ∧
      fibre (⋃ γ, member σ f Z γ) (τ (stdSimplex.vertex 0)) =
        fibre (⋃ γ, member σ f X γ) (TopologicalSimplex.map v point₀) ∧
      fibre (⋃ γ, member σ f Z γ) (τ (stdSimplex.vertex 1)) =
        fibre (⋃ γ, member σ f X' γ) (TopologicalSimplex.map (v ≫ u.base) point₀) ∧
      ∀ s, fibre (⋃ γ, member σ f X γ) (TopologicalSimplex.map v point₀) ⊆
        fibre (⋃ γ, member σ f Z γ) s := by
  obtain ⟨base', toParam', index', over'', left', right', hlr', hl', hr', hord'⟩ := X'
  obtain ⟨g, θ, hg, hθ, hnest⟩ := u
  have hiso : ∀ i, IsIso (θ i) := fun i ↦
    ⟨⟨inv θ i, congrFun (IsIso.hom_inv_id θ) i, congrFun (IsIso.inv_hom_id θ) i⟩⟩
  obtain rfl : index' = X.index :=
    funext fun i ↦ SimplexCategory.skeletal ⟨@asIso _ _ _ _ (θ i) (hiso i)⟩
  obtain rfl : θ = 𝟙 X.index :=
    funext fun i ↦ @SimplexCategory.eq_id_of_isIso _ (θ i) (hiso i)
  change g ≫ toParam' = X.toParam at hg
  change 𝟙 X.index ≫ X.over = over'' at hθ
  rw [Category.id_comp] at hθ
  subst hθ
  let pt := TopologicalSimplex.map v point₀
  have hpt : ∀ s, TopologicalSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ v ≫ g ≫ toParam') s =
      TopologicalSimplex.map X.toParam pt := fun s ↦ by
    simp only [← hg, TopologicalSimplex.map_comp, ContinuousMap.comp_apply]
    rw [eq_point₀ (TopologicalSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) s)]
  have hpX : TopologicalSimplex.map toParam' (TopologicalSimplex.map g pt) =
      TopologicalSimplex.map X.toParam pt := by
    simp [← hg]
  have hcover : ∀ i e, SegalGamma.Covers ((𝟙 X.index : X.index ⟶ X.index) i) e e := fun i e ↦
    ⟨le_rfl, Nat.lt_succ_self _⟩
  have hsub : ∀ i e, left' i e (TopologicalSimplex.map g pt) ≤ X.left i e pt ∧
      X.right i e pt ≤ right' i e (TopologicalSimplex.map g pt) :=
    fun i e ↦ hnest i e e (hcover i e) pt
  let L : ∀ i, Fin (X.index i).len → C(TopologicalSimplex 1, ℝ) := fun i e ↦
    ⟨fun s ↦ AffineMap.lineMap (X.left i e pt) (left' i e (TopologicalSimplex.map g pt))
      ((s : Fin 2 → ℝ) 1), by
      have hs : Continuous fun s : TopologicalSimplex 1 ↦ (s : Fin 2 → ℝ) 1 :=
        (continuous_apply 1).comp continuous_subtype_val
      exact (AffineMap.lineMap_continuous).comp hs⟩
  let R : ∀ i, Fin (X.index i).len → C(TopologicalSimplex 1, ℝ) := fun i e ↦
    ⟨fun s ↦ AffineMap.lineMap (X.right i e pt) (right' i e (TopologicalSimplex.map g pt))
      ((s : Fin 2 → ℝ) 1), by
      have hs : Continuous fun s : TopologicalSimplex 1 ↦ (s : Fin 2 → ℝ) 1 :=
        (continuous_apply 1).comp continuous_subtype_val
      exact (AffineMap.lineMap_continuous).comp hs⟩
  have ht : ∀ s : TopologicalSimplex 1, (s : Fin 2 → ℝ) 1 ∈ Icc (0 : ℝ) 1 := fun s ↦
    mem_Icc_of_mem_stdSimplex s.2 1
  have hin : ∀ i e s, L i e s ≤ X.left i e pt ∧ X.right i e pt ≤ R i e s := fun i e s ↦
    ⟨(convex_Iic (X.left i e pt)).lineMap_mem self_mem_Iic (hsub i e).1 (ht s),
      (convex_Ici (X.right i e pt)).lineMap_mem self_mem_Ici (hsub i e).2 (ht s)⟩
  let Z : FamilyBoxes k σ.intervals :=
    { base := ⦋1⦌
      toParam := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ v ≫ g ≫ toParam'
      index := X.index
      over := X.over
      left := L
      right := R
      left_lt_right := fun i e s ↦
          (hin i e s).1.trans_lt ((X.left_lt_right i e pt).trans_le (hin i e s).2)
      left_mem := fun i e s ↦ by
        rw [hpt s]
        exact lineMap_mem_Ioo (X.left_mem i e pt) (hpX ▸ hl' i e _) (ht s)
      right_mem := fun i e s ↦ by
        rw [hpt s]
        exact lineMap_mem_Ioo (X.right_mem i e pt) (hpX ▸ hr' i e _) (ht s)
      ordered := fun i e e' he s ↦ by
        have h₁ := X.ordered i e e' he pt
        have h₂ := hord' i e e' he (TopologicalSimplex.map g pt)
        have hc : Convex ℝ (Ioi (0 : ℝ)) := convex_Ioi 0
        have := hc.lineMap_mem (x := X.left i e' pt - X.right i e pt)
          (y := left' i e' (TopologicalSimplex.map g pt) - right' i e (TopologicalSimplex.map g pt))
          (sub_pos.2 h₁) (sub_pos.2 h₂) (ht s)
        simp only [mem_Ioi, AffineMap.lineMap_apply_module, smul_eq_mul] at this
        simp only [L, R, ContinuousMap.coe_mk, AffineMap.lineMap_apply_module, smul_eq_mul]
        linarith }
  refine ⟨Z, ContinuousMap.id _, fun s ↦ ?_, Set.ext fun e ↦ ?_,
    Set.ext fun e ↦ ?_, fun s e he ↦ ?_⟩
  · exact hpt s
  · simp only [fibre, Set.mem_iUnion, member, Set.mem_ofPred_eq, box, timeParam, Z, L, R,
      ContinuousMap.coe_mk, hpt]
    simp [pt]
  · simp only [fibre, Set.mem_iUnion, member, Set.mem_ofPred_eq, box, timeParam, Z, L, R,
      ContinuousMap.coe_mk, hpt]
    simp only [TopologicalSimplex.map_comp, ContinuousMap.comp_apply]
    rw [show TopologicalSimplex.map toParam' (TopologicalSimplex.map g
      (TopologicalSimplex.map v point₀)) = _ from hpX]
    simp [pt]
  · obtain ⟨γ, hbox, δ, hf, hδ⟩ := mem_iUnion.1 he
    refine mem_iUnion.2 ⟨γ,
      fun i ↦ ⟨(hin i _ s).1.trans_lt (hbox i).1, (hbox i).2.trans_le (hin i _ s).2⟩, δ, hf, ?_⟩
    show (e, TopologicalSimplex.map Z.toParam s) ∈ σ.part δ
    rwa [show TopologicalSimplex.map Z.toParam s = _ from hpt s]

end Canon.Bordism.FamilyBoxes
