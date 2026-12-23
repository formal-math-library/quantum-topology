import Canon.Lemmas.InfinityCat.CoherentNerveInitial
import Canon.Lemmas.InfinityCat.Cylinder

/-!
# Cylinders that start at an initial object

In the nerve of a category, or the coherent nerve of a simplicial one, a family of edges out of a
strictly initial object is determined by the family of its targets.

## Main results

* `RefinedNotions.cylinder_ext_of_start`: a criterion on simplices.
* `RefinedNotions.nerve_cylinder_ext_of_start`: for initial objects of categories.
* `RefinedNotions.simplicialNerve_cylinder_ext_of_start`: for initial objects of simplicial categories.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  SimplicialCategory

namespace RefinedNotions

/-- Let the simplices of `S` with first vertex `s₀` be determined by their faces that avoid it.
Then cylinders that start at `s₀` are determined by their ends. -/
theorem cylinder_ext_of_start {S K : SSet.{u}} {s₀ : S _⦋0⦌}
    (h : ∀ (n : ℕ) (x y : S _⦋n⦌), S.map (⦋0⦌.const ⦋n⦌ 0).op x = s₀ →
      S.map (⦋0⦌.const ⦋n⦌ 0).op y = s₀ → (∀ m, n = m + 1 → ∀ e : ⦋m⦌ ⟶ ⦋n⦌,
        (∀ i, e.toOrderHom i ≠ 0) → S.map e.op x = S.map e.op y) → x = y)
    {w w' : K ⊗ Δ[1] ⟶ S} (h₀ : ι₀ ≫ w = SSet.const s₀) (h₀' : ι₀ ≫ w' = SSet.const s₀)
    (h₁ : ι₁ ≫ w = ι₁ ≫ w') : w = w' := by
  have hw {v : K ⊗ Δ[1] ⟶ S} (hv : ι₀ ≫ v = SSet.const s₀) {n : ℕ} (k : K _⦋n⦌)
      (a : (Δ[1] : SSet.{u}) _⦋n⦌) (ha : a 0 = 0) :
      S.map (⦋0⦌.const ⦋n⦌ 0).op (v.app _ (k, a)) = s₀ := by
    have e : (K ⊗ Δ[1]).map (⦋0⦌.const ⦋n⦌ 0).op (k, a) =
        (ι₀ : K ⟶ K ⊗ Δ[1]).app _ (K.map (⦋0⦌.const ⦋n⦌ 0).op k) :=
      Prod.ext rfl (stdSimplex.ext _ _ fun i => by
        refine Eq.trans ?_ ha
        rfl)
    refine (NatTrans.naturality_apply v _ _).symm.trans ((congrArg (v.app _) e).trans ?_)
    exact (congrArg (fun φ : K ⟶ S => φ.app (op ⦋0⦌) (K.map (⦋0⦌.const ⦋n⦌ 0).op k)) hv).trans
      (const_app_vertex _ _)
  have key (n : ℕ) : ∀ (k : K _⦋n⦌) (a : (Δ[1] : SSet.{u}) _⦋n⦌),
      w.app _ (k, a) = w'.app _ (k, a) := by
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    intro k a
    by_cases ha : a 0 = 0
    · refine h n _ _ (hw h₀ k a ha) (hw h₀' k a ha) fun m hm e _ => ?_
      let z : (K ⊗ Δ[1]) _⦋n⦌ := (k, a)
      exact (NatTrans.naturality_apply w e.op z).symm.trans
        ((ih m (by omega) (K.map e.op k) (Δ[1].map e.op a)).trans
          (NatTrans.naturality_apply w' e.op z))
    · have : (k, a) = (ι₁ : K ⟶ K ⊗ Δ[1]).app _ k := Prod.ext rfl (stdSimplex.ext _ _ fun i => by
        have : a 0 ≤ a i := (stdSimplex.asOrderHom a).monotone (Fin.zero_le i)
        exact (Fin.eq_one_of_ne_zero _ fun h => ha (Fin.le_zero_iff.1 (h ▸ this))).trans
          (ι₁_app_snd_apply k i).symm)
      rw [this]
      exact congrArg (fun φ => φ.app _ k) h₁
  ext d z
  exact key d.unop.len z.1 z.2

/-- Cylinders in a nerve that start at an initial object are determined by their ends. -/
theorem nerve_cylinder_ext_of_start {D : Type u} [Category.{v} D] {i : D} (hi : Limits.IsInitial i)
    {K : SSet.{max u v}} {w w' : K ⊗ Δ[1] ⟶ nerve D} (h₀ : ι₀ ≫ w = SSet.const (nerveEquiv.symm i))
    (h₀' : ι₀ ≫ w' = SSet.const (nerveEquiv.symm i)) (h₁ : ι₁ ≫ w = ι₁ ≫ w') : w = w' := by
  refine cylinder_ext_of_start (fun n x y hx hy h => ?_) h₀ h₀' h₁
  replace hx : x.obj 0 = i := congrArg (fun z : (nerve D) _⦋0⦌ => z.obj 0) hx
  replace hy : y.obj 0 = i := congrArg (fun z : (nerve D) _⦋0⦌ => z.obj 0) hy
  cases n with
  | zero => exact ComposableArrows.ext₀ (hx.trans hy.symm)
  | succ n =>
    exact ComposableArrows.ext_succ (hx.trans hy.symm)
      (h n rfl (SimplexCategory.δ 0) fun i => Fin.succ_ne_zero i)
      ((hi.ofIso (eqToIso hx.symm)).hom_ext _ _)

/-- Cylinders in a coherent nerve that start at an object with trivial mapping objects out of it are
determined by their ends. -/
theorem simplicialNerve_cylinder_ext_of_start {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {i : C} (hi : ∀ (y : C) (d : SimplexCategoryᵒᵖ), Subsingleton ((sHom i y).obj d))
    {s₀ : (SimplicialNerve C) _⦋0⦌} (hs₀ : EnrichedFunctor.obj s₀ ⟨ULift.up 0⟩ = i)
    {K : SSet.{max u v}} {w w' : K ⊗ Δ[1] ⟶ SimplicialNerve C} (h₀ : ι₀ ≫ w = SSet.const s₀)
    (h₀' : ι₀ ≫ w' = SSet.const s₀) (h₁ : ι₁ ≫ w = ι₁ ≫ w') : w = w' := by
  have hobj {n : ℕ} (x : (SimplicialNerve C) _⦋n⦌)
      (hx : (SimplicialNerve C).map (⦋0⦌.const ⦋n⦌ 0).op x = s₀) :
      EnrichedFunctor.obj x ⟨ULift.up 0⟩ = i :=
    (congrArg (fun z : (SimplicialNerve C) _⦋0⦌ => EnrichedFunctor.obj z ⟨ULift.up 0⟩) hx).trans hs₀
  exact cylinder_ext_of_start (fun n x y hx hy h => CoherentNerve.eq_of_face_initial hi x y
    (hobj x hx) (hobj y hy) h) h₀ h₀' h₁

end RefinedNotions
