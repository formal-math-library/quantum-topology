/-
The graph of flat numbers over an immersed flow category.
-/
import Canon.Lemmas.StatementNotions.FlowCategory.Composites
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Immersed
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Join
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The graph of flat numbers over an immersed flow category

Let `ι` be an immersion of a flow category with a frame, and `κ` a family of flat numbers for its
morphisms. Then `(ι, t κ)` is an immersion for every `t`. It has the frame that consists of the old
vectors and of the unit vectors of the new coordinates.
-/

universe u

open CategoryTheory Finset Burnside
open scoped ContDiff Topology

namespace StatementNotions.KhovanovFlow

variable {n N b : ℕ} {d e : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}

/-- A smooth frame of an immersed flow category that is additive for the composition. Its vectors
are linearly independent modulo the tangent space. -/
structure IsFrame (b : ℕ)
    (ι : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → FlowSpace d)
    (φ : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → (Σ i : Fin N, Fin (d i)) →
      FlowSpace d) : Prop where
  eventually_contDiffAt : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (k : Σ i : Fin N, Fin (d i)),
    ∀ᶠ p in 𝓝 (f.2 : Fin n → ℝ), ContDiffAt ℝ ∞ (fun p => φ f.1 p k) p
  comp : ∀ ⦃x y z : FlowCategory F⦄ (f : x ⟶ z) (h : z ⟶ y) (k : Σ i : Fin N, Fin (d i)),
    φ (f ≫ h).1 (f ≫ h).2 k = φ f.1 f.2 k + φ h.1 h.2 k
  isBetween : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (k : Σ i : Fin N, Fin (d i)),
    (φ f.1 f.2 k).IsBetween (b + y.vertex.weight) (b + x.vertex.weight)
  eq_zero : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (k : Σ i : Fin N, Fin (d i)),
    ¬ (b + y.vertex.weight ≤ k.1 ∧ k.1 < b + x.vertex.weight) → φ f.1 f.2 k = 0
  eq_zero_of_sum : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (c : (Σ i : Fin N, Fin (d i)) → ℝ),
    ∀ τ ∈ tangent (dropped x.vertex y.vertex), ∑ k, c k • φ f.1 f.2 k = fderiv ℝ (ι f.1) f.2 τ →
      ∀ k : Σ i : Fin N, Fin (d i), b + y.vertex.weight ≤ k.1 → k.1 < b + x.vertex.weight → c k = 0

/-- The point with the further coordinates `t κ`. -/
noncomputable def graphPoint
    (ι : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → FlowSpace d)
    (κ : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → (Σ i : Fin N, Fin (e i)) → ℝ) (t : ℝ)
    ⦃x y : FlowCategory F⦄ (γ : x.Sheet y) (p : Fin n → ℝ) : FlowSpace fun i => d i + e i :=
  join (ι γ p) (t • κ γ p)

/-- The frame of the graph: the old vectors, and the unit vectors of the new coordinates. -/
noncomputable def graphFrame (b : ℕ)
    (φ : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → (Σ i : Fin N, Fin (d i)) →
      FlowSpace d) ⦃x y : FlowCategory F⦄ (γ : x.Sheet y) (p : Fin n → ℝ)
    (k : Σ i : Fin N, Fin (d i + e i)) : FlowSpace fun i => d i + e i :=
  Fin.append (fun j => join (φ γ p ⟨k.1, j⟩) 0)
    (fun j => join 0 (unit (b + y.vertex.weight) (b + x.vertex.weight) ⟨k.1, j⟩)) k.2

variable {ι : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → FlowSpace d}
  {φ : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → (Σ i : Fin N, Fin (d i)) → FlowSpace d}
  {κ : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → (Σ i : Fin N, Fin (e i)) → ℝ}
  {x y : FlowCategory F}

theorem fderiv_graphPoint (hι : IsImmersed b ι) (hκ : IsFlat b ι κ) (f : x ⟶ y) (t : ℝ)
    (τ : Fin n → ℝ) : fderiv ℝ (graphPoint ι κ t f.1) f.2 τ =
      join (fderiv ℝ (ι f.1) f.2 τ) (t • fderiv ℝ (κ f.1) f.2 τ) := by
  have h₁ := ((hι.contDiffAt f).differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((hκ.contDiffAt f).differentiableAt (by simp)).hasFDerivAt
  have h₃ := joinL.hasFDerivAt.comp (f.2 : Fin n → ℝ) (h₁.prodMk (h₂.const_smul t))
  exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] FlowSpace fun i => d i + e i => L τ) h₃.fderiv

/-- The graph is immersed. -/
theorem IsImmersed.graph (hι : IsImmersed b ι) (hκ : IsFlat b ι κ) (t : ℝ) :
    IsImmersed b (graphPoint ι κ t) where
  eventually_contDiffAt x y f := by
    filter_upwards [hι.eventually_contDiffAt f, hκ.eventually_contDiffAt f] with p h₁ h₂
    exact joinL.contDiff.contDiffAt.comp p (h₁.prodMk (h₂.const_smul t))
  comp x y z f h := by
    rw [graphPoint, hι.comp, hκ.comp, smul_add, join_add]
    rfl
  isBetween x y f := isBetween_join (hι.isBetween f) fun k hk => by
    rw [Pi.smul_apply, hκ.eq_zero _ _ _ hk, smul_zero]
  eq_zero x y f τ hτ h := by
    rw [fderiv_graphPoint hι hκ, ← join_zero, join_eq_join] at h
    exact hι.eq_zero f τ hτ h.1
  exists_eq_single x y z f h i hi hzy hxz := by
    obtain ⟨τ, hτ, h'⟩ := hι.exists_eq_single f h i hi hzy hxz
    refine ⟨τ, hτ, ?_⟩
    have h0 : ι (f ≫ h).1 (f ≫ h).2 (.inl i) = 0 := by
      rw [hι.comp, PiLp.add_apply, (hι.isBetween f).1 i (by omega),
        (hι.isBetween h).1 i (by omega), add_zero]
    rw [fderiv_graphPoint hι hκ, h', hκ.fderiv_eq_zero _ i τ h0 hτ h', smul_zero]
    exact ext_coordinates (fun j => by simp [PiLp.single_apply]) (fun j k => by simp)
      fun j k => by simp
  nonneg x y f i := hι.nonneg f i
  exists_comp_eq x y f i := hι.exists_comp_eq f i

/-- Flat numbers are flat for the graph of other ones. -/
theorem IsFlat.graph {e' : Fin N → ℕ}
    {κ' : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → (Σ i : Fin N, Fin (e' i)) → ℝ}
    (hκ' : IsFlat b ι κ') (hι : IsImmersed b ι) (hκ : IsFlat b ι κ) (t : ℝ) :
    IsFlat b (graphPoint ι κ t) κ' where
  eventually_contDiffAt := hκ'.eventually_contDiffAt
  comp := hκ'.comp
  eq_zero := hκ'.eq_zero
  fderiv_eq_zero x y f i τ h0 hτ h := by
    refine hκ'.fderiv_eq_zero f i τ h0 hτ ?_
    rw [fderiv_graphPoint hι hκ] at h
    ext l
    rcases l with j | ⟨j, k⟩
    · have h₁ := congrArg (fun v : FlowSpace fun i => d i + e i => v (.inl j)) h
      simpa [PiLp.single_apply] using h₁
    · have h₁ := congrArg (fun v : FlowSpace fun i => d i + e i => v (.inr ⟨j, Fin.castAdd _ k⟩)) h
      simpa [PiLp.single_apply] using h₁

theorem graphFrame_castAdd (γ : x.Sheet y) (p : Fin n → ℝ) (i : Fin N) (j : Fin (d i)) :
    graphFrame b φ γ p (⟨i, Fin.castAdd (e i) j⟩ : Σ i : Fin N, Fin (d i + e i)) =
      join (φ γ p ⟨i, j⟩) 0 :=
  Fin.append_left (fun j => join (φ γ p ⟨i, j⟩) (0 : (Σ i : Fin N, Fin (e i)) → ℝ))
    (fun j : Fin (e i) => join 0 (unit (b + y.vertex.weight) (b + x.vertex.weight) ⟨i, j⟩)) j

theorem graphFrame_natAdd (γ : x.Sheet y) (p : Fin n → ℝ) (i : Fin N) (j : Fin (e i)) :
    graphFrame b φ γ p ⟨i, Fin.natAdd _ j⟩ =
      join 0 (unit (b + y.vertex.weight) (b + x.vertex.weight) ⟨i, j⟩) :=
  Fin.append_right (fun j => join (φ γ p ⟨i, j⟩) (0 : (Σ i : Fin N, Fin (e i)) → ℝ))
    (fun j => join 0 (unit (b + y.vertex.weight) (b + x.vertex.weight) ⟨i, j⟩)) j

/-- A combination of the vectors of the frame. -/
theorem sum_graphFrame (γ : x.Sheet y) (p : Fin n → ℝ)
    (c : (Σ i : Fin N, Fin (d i + e i)) → ℝ) : ∑ k, c k • graphFrame b φ γ p k =
      join (∑ k, old c k • φ γ p k)
        (∑ k, new c k • unit (b + y.vertex.weight) (b + x.vertex.weight) k) := by
  have h (i : Fin N) : ∑ j, c ⟨i, j⟩ • graphFrame b φ γ p ⟨i, j⟩ =
      join (∑ j, old c ⟨i, j⟩ • φ γ p ⟨i, j⟩)
          (∑ j : Fin (d i), (0 : (Σ i : Fin N, Fin (e i)) → ℝ)) +
        join (∑ j : Fin (e i), (0 : FlowSpace d))
          (∑ j, new c ⟨i, j⟩ • unit (b + y.vertex.weight) (b + x.vertex.weight) ⟨i, j⟩) := by
    rw [Fin.sum_univ_add, join_sum, join_sum]
    refine congrArg₂ _ (sum_congr rfl fun j _ => ?_) (sum_congr rfl fun j _ => ?_)
    · rw [graphFrame_castAdd, ← join_smul, smul_zero]
      rfl
    · rw [graphFrame_natAdd, ← join_smul, smul_zero]
      rfl
  rw [Fintype.sum_sigma, sum_congr rfl fun i _ => h i, sum_add_distrib, ← join_sum, ← join_sum,
    ← join_add]
  simp only [sum_const_zero, zero_add, add_zero, Fintype.sum_sigma]

/-- The frame of the graph is a frame. -/
theorem IsFrame.graph (hι : IsImmersed b ι) (hφ : IsFrame b ι φ) (hκ : IsFlat b ι κ) (t : ℝ) :
    IsFrame b (graphPoint ι κ t) (graphFrame b φ) where
  eventually_contDiffAt x y f k := by
    obtain ⟨i, j⟩ := k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [graphFrame_castAdd]
      filter_upwards [hφ.eventually_contDiffAt f ⟨i, j⟩] with p h
      exact joinL.contDiff.contDiffAt.comp p (h.prodMk contDiffAt_const)
    · simp only [graphFrame_natAdd]
      exact .of_forall fun _ => contDiffAt_const
  comp x y z f h k := by
    obtain ⟨i, j⟩ := k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [graphFrame_castAdd, graphFrame_castAdd, graphFrame_castAdd, hφ.comp, ← join_add, add_zero]
    · have h₁ := FlowCategory.card_dropped_add_weight f.1.1
      have h₂ := FlowCategory.card_dropped_add_weight h.1.1
      rw [graphFrame_natAdd, graphFrame_natAdd, graphFrame_natAdd, ← join_add, add_zero,
        unit_add_unit (by omega) (by omega)]
  isBetween x y f k := by
    obtain ⟨i, j⟩ := k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [graphFrame_castAdd]
      exact isBetween_join (hφ.isBetween f ⟨i, j⟩) fun _ _ => rfl
    · rw [graphFrame_natAdd]
      exact isBetween_join ⟨fun _ _ => rfl, fun _ _ => rfl⟩ fun l hl => unit_apply_eq_zero _ hl
  eq_zero x y f k hk := by
    obtain ⟨i, j⟩ := k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [graphFrame_castAdd, hφ.eq_zero f ⟨i, j⟩ hk, join_zero]
    · rw [graphFrame_natAdd, unit, if_neg hk, join_zero]
  eq_zero_of_sum x y f c τ hτ h := by
    rw [sum_graphFrame, fderiv_graphPoint hι hκ, join_eq_join] at h
    have hold := hφ.eq_zero_of_sum f _ τ hτ h.1
    -- the direction is zero
    obtain rfl : τ = 0 := by
      refine hι.eq_zero f τ hτ (h.1.symm.trans (sum_eq_zero fun k _ => ?_))
      by_cases hk : b + y.vertex.weight ≤ k.1 ∧ k.1 < b + x.vertex.weight
      · rw [hold k hk.1 hk.2, zero_smul]
      · rw [hφ.eq_zero f k hk, smul_zero]
    have h0 := h.2.trans ((congrArg (t • ·) (fderiv ℝ (κ f.1) f.2).map_zero).trans (smul_zero t))
    rintro ⟨i, j⟩ h₁ h₂
    refine Fin.addCases (fun j => hold ⟨i, j⟩ h₁ h₂) (fun j => ?_) j
    exact (if_pos ⟨h₁, h₂⟩).symm.trans (congrFun ((sum_smul_unit _ _ _).symm.trans h0) ⟨i, j⟩)

end StatementNotions.KhovanovFlow
