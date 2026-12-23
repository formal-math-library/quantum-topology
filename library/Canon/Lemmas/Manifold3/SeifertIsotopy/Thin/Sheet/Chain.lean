/-
A chain of sheets along arcs of one level is met once by short orbits of a raising flow.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Sheet.Flow
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Sheet.Path
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Sweep

/-!
# Chains of arcs of one level with corners on the knot

Finitely many arcs of one level, each thickened to a sheet whose end lines are the knot, form a
chain when their interiors are apart and off the knot and they cut off stretches of the knot with
disjoint interiors. If a raising flow crosses each sheet at both ends and each corner at a shared
end, short orbits meet the sheets near the arcs once, and so they do with any paths in the sheets
along the arcs.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsSheetChain`
* `Manifold3.SeifertIsotopy.Thin.IsSeparation`

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsSheetChain.exists_isSeparation`
* `Manifold3.SeifertIsotopy.Thin.IsSeparation.eq_of_sweep_eq`
* `Manifold3.SeifertIsotopy.Thin.IsSeparation.linearIndependent_path`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : Type*} {h : M → ℝ} {γ : ℝ → M} {t : ℝ} {Θ : ℝ → M → M} {V : Set M} {δ u₀ : ℝ}
  {A B : ι → ℝ} {S : ι → ℝ × ℝ → M}

/-- A sheet along an arc of the level `t` whose end lines are the knot at `A` and at `B`. -/
structure IsEndSheet (h : M → ℝ) (γ : ℝ → M) (t A B : ℝ) (S : ℝ × ℝ → M) : Prop where
  lt : A < B
  smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ S
  left : ∀ τ, S (-1, τ) = γ (A + τ)
  right : ∀ τ, S (1, τ) = γ (B + τ)
  level : ∀ y ∈ Icc (-1 : ℝ) 1, h (S (y, 0)) = t
  off : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ v, S (y, 0) ≠ γ v
  injOn : InjOn (fun y => S (y, 0)) (Ioo (-1) 1)
  velocity : ∀ y ∈ Icc (-1 : ℝ) 1, sheetDifferential S (y, 0) (1, 0) ≠ 0

/-- Sheets along arcs of one level in a window of the knot, crossed at their ends and at their
corners by a flow raising the height. -/
structure IsSheetChain (h : M → ℝ) (γ : ℝ → M) (t : ℝ) (Θ : ℝ → M → M) (V : Set M) (δ u₀ : ℝ)
    (A B : ι → ℝ) (S : ι → ℝ × ℝ → M) : Prop where
  knot_period : Periodic γ 1
  knot_injective : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k
  sheet : ∀ i, IsEndSheet h γ t (A i) (B i) (S i)
  window : ∀ i, u₀ ≤ A i ∧ B i ≤ u₀ + 1
  order : ∀ i j, i ≠ j → B i ≤ A j ∨ B j ≤ A i
  apart : ∀ i j, i ≠ j → ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ y' ∈ Ioo (-1 : ℝ) 1, S i (y, 0) ≠ S j (y', 0)
  flow : IsRaisingFlow h Θ V δ
  mem : ∀ i, ∀ y ∈ Icc (-1 : ℝ) 1, S i (y, 0) ∈ V
  crossing : ∀ i (y : ℝ), y = -1 ∨ y = 1 → LinearIndependent ℝ
    ![sheetDifferential (S i) (y, 0) (1, 0), sheetDifferential (S i) (y, 0) (0, 1),
      curveVelocity (fun s => Θ s (S i (y, 0))) 0]
  corner : ∀ i j, (∃ k : ℤ, B i = A j + k) → ∃ P θ R : ℝ,
    sheetDifferential (S j) (-1, 0) (1, 0) = sheetDifferential (S i) (1, 0) (-P, θ) +
      R • curveVelocity (fun s => Θ s (S i (1, 0))) 0 ∧ (0 < θ ∨ θ = 0 ∧ P < 0)

/-- A point which is on the arc unless near its ends. -/
def IsNearArc (η : ℝ) (p : ℝ × ℝ) : Prop :=
  |p.1| ≤ 1 ∧ (p.2 ≠ 0 → 1 - η ≤ |p.1|)

/-- Two points of the sheets with orbits which meet are one or lie at a corner. -/
def IsOnePoint (A B : ι → ℝ) (i j : ι) (p q : (ℝ × ℝ) × ℝ) : Prop :=
  (i = j ∧ p = q) ∨ ((∃ k : ℤ, B i = A j + k) ∧ 0 < p.1.1 ∧ q.1.1 < 0 ∧
      (p.1.2 ≤ 0 → 0 ≤ q.1.2 → p.1 = (1, 0) ∧ q.1 = (-1, 0) ∧ p.2 = q.2)) ∨
    ((∃ k : ℤ, B j = A i + k) ∧ 0 < q.1.1 ∧ p.1.1 < 0 ∧
      (q.1.2 ≤ 0 → 0 ≤ p.1.2 → q.1 = (1, 0) ∧ p.1 = (-1, 0) ∧ p.2 = q.2))

/-- Within `σ` of the arcs short orbits meet the sheets once, and the sheets are crossed near their
ends. -/
structure IsSeparation (Θ : ℝ → M → M) (V : Set M) (A B : ι → ℝ) (S : ι → ℝ × ℝ → M) (η σ δ : ℝ) :
    Prop where
  width_mem : η ∈ Ioo (0 : ℝ) 1
  pos : 0 < σ
  le : σ ≤ δ
  one : ∀ i j, ∀ p q : (ℝ × ℝ) × ℝ, IsNearArc η p.1 → IsNearArc η q.1 → |p.1.2| ≤ σ →
    |p.2| ≤ σ → |q.1.2| ≤ σ → |q.2| ≤ σ → flowSheet Θ (S i) p = flowSheet Θ (S j) q →
    IsOnePoint A B i j p q
  immersed : ∀ i, ∀ p : (ℝ × ℝ) × ℝ, |p.1.1| ≤ 1 → 1 - η ≤ |p.1.1| → |p.1.2| ≤ σ → |p.2| ≤ σ →
    Injective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (flowSheet Θ (S i)) p)
  mem : ∀ i, ∀ p : ℝ × ℝ, |p.1| ≤ 1 → |p.2| ≤ σ → S i p ∈ V

/-- An open set about the arc holds a box about it. -/
theorem eventually_box_subset {W : Set ((ℝ × ℝ) × ℝ)} (hW : IsOpen W)
    (hK : ∀ y ∈ Icc (-1 : ℝ) 1, ((y, 0), 0) ∈ W) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ p : (ℝ × ℝ) × ℝ, |p.1.1| ≤ 1 → |p.1.2| ≤ σ → |p.2| ≤ σ → p ∈ W := by
  obtain ⟨ρ, hρ, hsub⟩ := (isCompact_Icc.image
    (show Continuous fun y : ℝ => (((y, 0), 0) : (ℝ × ℝ) × ℝ) by fun_prop)
      ).exists_thickening_subset_open hW (image_subset_iff.2 hK)
  filter_upwards [Ioo_mem_nhdsGT hρ] with σ hσ p h1 h2 h3
  refine hsub (Metric.mem_thickening_iff.2 ⟨((p.1.1, 0), 0),
    mem_image_of_mem _ (abs_le.1 h1), ?_⟩)
  simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero, max_lt_iff]
  exact ⟨⟨hρ, h2.trans_lt hσ.2⟩, h3.trans_lt hσ.2⟩

/-- Near an end of the arc an open set holds the points of the arc. -/
theorem eventually_end_mem {W : Set ((ℝ × ℝ) × ℝ)} {e : ℝ} (he : e = -1 ∨ e = 1)
    (hW : W ∈ 𝓝 ((e, 0), 0)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ y : ℝ, |y| ≤ 1 → 1 - η ≤ e * y → ((y, 0), 0) ∈ interior W := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    ((show Continuous fun y : ℝ => (((y, 0), 0) : (ℝ × ℝ) × ℝ) by fun_prop).continuousAt
      |>.preimage_mem_nhds (interior_mem_nhds.2 hW))
  filter_upwards [Ioo_mem_nhdsGT hρ] with η hη y hy hy'
  refine hball ?_
  rw [Metric.mem_ball, Real.dist_eq]
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  rcases he with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith [hη.2]

/-- The differential of a sheet in moved coordinates. -/
theorem sheetDifferential_comp {φ : ℝ × ℝ → M} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ φ)
    {f : ℝ × ℝ → ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} {p : ℝ × ℝ} (hf : HasFDerivAt f L p) (v : ℝ × ℝ) :
    sheetDifferential (φ ∘ f) p v = sheetDifferential φ (f p) (L v) := by
  have h := ((hφ.mdifferentiableAt (by simp)).hasMFDerivAt.comp p hf.hasMFDerivAt).mfderiv
  exact congrArg (fun A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v) h

namespace IsRaisingFlow

/-- The velocity of the flow raises the height at unit speed. -/
theorem mfderiv_velocity (F : IsRaisingFlow h Θ V δ) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {x : M}
    (hx : x ∈ V) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (curveVelocity (fun s => Θ s x) 0) = (1 : ℝ) := by
  have hΘ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Θ s x) 0 :=
    (F.smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have he : (fun s => h (Θ s x)) =ᶠ[𝓝 0] fun s => h x + s :=
    eventually_of_mem (Metric.closedBall_mem_nhds (0 : ℝ) F.pos) fun s hs =>
      F.height x hx s (by simpa using hs)
  have hline : HasDerivAt (fun s : ℝ => h x + s) 1 0 :=
    ((hasDerivAt_const (0 : ℝ) (h x)).add (hasDerivAt_id' (0 : ℝ))).congr_deriv (zero_add 1)
  have h1 : HasDerivAt (fun s => h (Θ s x)) 1 0 := hline.congr_of_eventuallyEq he
  have h2 := (hh.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ) hΘ.hasMFDerivAt
  rw [hasMFDerivAt_iff_hasFDerivAt] at h2
  set L : ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (Θ 0 x)).comp
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Θ s x) 0)
  have h3 : HasFDerivAt (fun s => h (Θ s x)) L 0 := h2
  have h5 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (Θ 0 x) (curveVelocity (fun s => Θ s x) 0) = (1 : ℝ) :=
    h3.hasDerivAt.unique h1
  rwa [F.map_zero] at h5

end IsRaisingFlow

namespace IsSheetChain

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] (C : IsSheetChain h γ t Θ V δ u₀ A B S)
include C

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Arcs which begin, or end, at one point of the knot are one. -/
theorem eq_of_end {i j : ι} {k : ℤ} (h : A i = A j + k ∨ B i = B j + k) : i = j := by
  by_contra hne
  have := (C.sheet i).lt
  have := (C.sheet j).lt
  have := C.window i
  have := C.window j
  rcases h with h | h
  · have h' := eq_of_eq_add_int h (by linarith) (by linarith)
    rcases C.order i j hne with h1 | h1 <;> linarith
  · have h' := eq_of_eq_add_int h (by linarith) (by linarith)
    rcases C.order i j hne with h1 | h1 <;> linarith

omit [T2Space M] in
/-- Orbits meet two sheets near a corner once. -/
theorem eventually_corner_point {i j : ι} (hk : ∃ k : ℤ, B i = A j + k) :
    ∀ᶠ z : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) in 𝓝 (((1, 0), 0), ((-1, 0), 0)),
      flowSheet Θ (S i) z.1 = flowSheet Θ (S j) z.2 → |z.1.1.1| ≤ 1 → |z.2.1.1| ≤ 1 →
        z.1.1.2 ≤ 0 → 0 ≤ z.2.1.2 → z.1.1 = (1, 0) ∧ z.2.1 = (-1, 0) ∧ z.1.2 = z.2.2 := by
  obtain ⟨P, θ, R, hd, hsign⟩ := C.corner i j hk
  obtain ⟨k, hk⟩ := hk
  set f₁ : ℝ × ℝ → ℝ × ℝ := fun p => (1 - p.1, p.2)
  set f₂ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - 1, p.2)
  have hf₁ : HasFDerivAt f₁ ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (0 : ℝ × ℝ) :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).const_sub 1).prodMk hasFDerivAt_snd
  have hf₂ : HasFDerivAt f₂ ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (0 : ℝ × ℝ) :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).sub_const 1).prodMk hasFDerivAt_snd
  have h1 : f₁ 0 = (1, 0) := by simp [f₁]
  have h2 : f₂ 0 = (-1, 0) := by simp [f₂]
  set ψ₁ := S i ∘ f₁
  set ψ₂ := S j ∘ f₂
  have hψ₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ₁ :=
    (C.sheet i).smooth.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contMDiff
  have hψ₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ₂ :=
    (C.sheet j).smooth.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contMDiff
  have hD₁ : ∀ v, sheetDifferential ψ₁ 0 v =
      sheetDifferential (S i) (1, 0) (-v.1, v.2) := fun v => by
    rw [sheetDifferential_comp (C.sheet i).smooth hf₁, h1]
    rfl
  have hD₂ : ∀ v, sheetDifferential ψ₂ 0 v = sheetDifferential (S j) (-1, 0) v := fun v => by
    rw [sheetDifferential_comp (C.sheet j).smooth hf₂, h2]
    rfl
  have hψ0 : ψ₁ 0 = S i (1, 0) := congrArg (S i) h1
  have hc := eventually_corner C.flow.smooth C.flow.map_zero C.flow.map_add hψ₁ hψ₂
    (fun τ => by
      show S j (f₂ (0, τ)) = S i (f₁ (0, τ))
      rw [show f₂ (0, τ) = (-1, τ) by simp [f₂], show f₁ (0, τ) = (1, τ) by simp [f₁],
        (C.sheet j).left, (C.sheet i).right, hk, add_right_comm]
      simpa using (C.knot_period.int_mul k (A j + τ)).symm)
    (P := P) (θ := θ) (S := R)
    (by
      refine Fintype.linearIndependent_iff.2 fun g hg l => ?_
      rw [hψ0, hD₁, hD₁] at hg
      have := Fintype.linearIndependent_iff.1 (C.crossing i 1 (Or.inr rfl)) ![-g 0, g 1, g 2] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg ⊢
        rw [show ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) by simp, map_neg, smul_neg] at hg
        simpa [neg_smul, neg_zero] using hg)
      fin_cases l
      · exact neg_eq_zero.1 (this 0)
      · exact this 1
      · exact this 2)
    (by rw [hD₁, hD₂, hψ0]; exact hd) hsign
  have hZ : Tendsto (fun z : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) =>
      (((1 - z.1.1.1, z.1.1.2), z.1.2), ((z.2.1.1 + 1, z.2.1.2), z.2.2)))
      (𝓝 (((1, 0), 0), ((-1, 0), 0))) (𝓝 0) :=
    (show Continuous fun z : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) =>
      (((1 - z.1.1.1, z.1.1.2), z.1.2), ((z.2.1.1 + 1, z.2.1.2), z.2.2)) by fun_prop).tendsto' _ _
        (by simp)
  filter_upwards [hZ.eventually hc] with z hz he a b c d
  obtain ⟨e1, e2, e3, e4⟩ := hz (by
      simpa [flowSheet, ψ₁, ψ₂, f₁, f₂] using he)
    (by linarith [(abs_le.1 a).2]) (by linarith [(abs_le.1 b).1]) c d
  exact ⟨Prod.ext (by linarith) (by linarith), Prod.ext (by linarith) (by linarith), e4⟩

/-- **Short orbits meet a chain of sheets once near its arcs.** -/
theorem exists_isSeparation [Finite ι] : ∃ η σ, IsSeparation Θ V A B S η σ δ := by
  have hF := fun i => contMDiff_flowSheet C.flow.smooth (C.sheet i).smooth
  have hF0 : ∀ i y, flowSheet Θ (S i) ((y, 0), 0) = S i (y, 0) := fun i y => C.flow.map_zero _
  -- near the ends
  have hend : ∀ i (e : ℝ), e = -1 ∨ e = 1 → ∃ U ∈ 𝓝 (((e, 0), 0) : (ℝ × ℝ) × ℝ),
      InjOn (flowSheet Θ (S i)) U ∧
        ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (flowSheet Θ (S i)) z) := by
    intro i e he
    obtain ⟨U, hU, hUi⟩ := exists_injOn_flowSheet C.flow.smooth C.flow.map_zero (C.sheet i).smooth
      (C.crossing i e he)
    exact ⟨_, inter_mem hU (eventually_injective_mfderiv_flowSheet C.flow.smooth C.flow.map_zero
      (C.sheet i).smooth (C.crossing i e he)), hUi.mono inter_subset_left, fun z hz => hz.2⟩
  choose U hUn hUi hUd using hend
  have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) 1 ∧ ∀ i (e : ℝ) (he : e = -1 ∨ e = 1),
      ∀ y : ℝ, |y| ≤ 1 → 1 - η ≤ e * y → ((y, 0), 0) ∈ interior (U i e he) := by
    refine Filter.Eventually.and (Ioo_mem_nhdsGT one_pos) ?_
    refine eventually_all.2 fun i => ?_
    filter_upwards [eventually_end_mem (Or.inl rfl) (hUn i (-1) (Or.inl rfl)),
      eventually_end_mem (Or.inr rfl) (hUn i 1 (Or.inr rfl))] with η h1 h2 e he
    rcases he with rfl | rfl
    · exact h1
    · exact h2
  obtain ⟨η, hη01, hηU⟩ := hη.exists
  have hηU' : ∀ i y, |y| ≤ 1 → 1 - η ≤ |y| → ∃ W : Set ((ℝ × ℝ) × ℝ),
      InjOn (flowSheet Θ (S i)) W ∧ ((y, 0), 0) ∈ interior W ∧
      ∀ z ∈ W, Injective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (flowSheet Θ (S i)) z) := by
    intro i y hy hy'
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at hy'
      exact ⟨_, hUi i 1 (Or.inr rfl), hηU i 1 (Or.inr rfl) y hy (by rwa [one_mul]), hUd i 1 _⟩
    · rw [abs_of_nonpos h] at hy'
      exact ⟨_, hUi i (-1) (Or.inl rfl), hηU i (-1) (Or.inl rfl) y hy (by rwa [neg_one_mul]),
        hUd i (-1) _⟩
  set K : Set ((ℝ × ℝ) × ℝ) := (fun y : ℝ => (((y, 0), 0) : (ℝ × ℝ) × ℝ)) '' Icc (-1) 1
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  -- meeting points are one point or a corner
  have hpair : ∀ i j, ∀ p ∈ K, ∀ q ∈ K, flowSheet Θ (S i) p = flowSheet Θ (S j) q →
      ∀ᶠ z in 𝓝 (p, q), flowSheet Θ (S i) z.1 = flowSheet Θ (S j) z.2 →
        IsNearArc η z.1.1 → IsNearArc η z.2.1 → IsOnePoint A B i j z.1 z.2 := by
    rintro i j _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ he
    rw [hF0, hF0] at he
    have hsame : ∀ (l : ι) (x : ℝ), x ∈ Icc (-1 : ℝ) 1 →
        ∀ᶠ z in 𝓝 (((((x, 0), 0) : (ℝ × ℝ) × ℝ)), (((x, 0), 0) : (ℝ × ℝ) × ℝ)),
          flowSheet Θ (S l) z.1 = flowSheet Θ (S l) z.2 →
            IsNearArc η z.1.1 → IsNearArc η z.2.1 → IsOnePoint A B l l z.1 z.2 := by
      intro l x hx
      by_cases hxη : 1 - η ≤ |x|
      · obtain ⟨W, hWi, hW, -⟩ := hηU' l x (abs_le.2 hx) hxη
        filter_upwards [prod_mem_nhds (mem_interior_iff_mem_nhds.1 hW)
          (mem_interior_iff_mem_nhds.1 hW)] with z hz h _ _
        exact Or.inl ⟨rfl, hWi hz.1 hz.2 h⟩
      · have hx' : ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 ((x, 0), 0), |z.1.1| < 1 - η ∧ |z.2| ≤ δ :=
          ((continuous_fst.fst.abs.continuousAt).eventually (gt_mem_nhds (not_le.1 hxη))).and
            (((continuous_snd.abs.continuousAt).eventually
              (gt_mem_nhds (show |((((x, 0), 0) : (ℝ × ℝ) × ℝ)).2| < δ by
                simpa using C.flow.pos))).mono fun z hz => hz.le)
        filter_upwards [Filter.Eventually.prod_nhds hx' hx'] with z hz he' hn hn'
        obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := hz
        have hτ : z.1.1.2 = 0 := by_contra fun hne => absurd (hn.2 hne) (not_le.2 h1)
        have hτ' : z.2.1.2 = 0 := by_contra fun hne => absurd (hn'.2 hne) (not_le.2 h2)
        have hI : ∀ w : (ℝ × ℝ) × ℝ, |w.1.1| < 1 - η → w.1.1 ∈ Ioo (-1 : ℝ) 1 := fun w hw =>
          abs_lt.1 (hw.trans_le (by linarith [hη01.1]))
        have hpt : ∀ w : (ℝ × ℝ) × ℝ, w.1.2 = 0 → flowSheet Θ (S l) w = Θ w.2 (S l (w.1.1, 0)) :=
          fun w hw => by rw [flowSheet, show w.1 = (w.1.1, 0) from Prod.ext rfl hw]
        rw [hpt _ hτ, hpt _ hτ'] at he'
        have hm := Ioo_subset_Icc_self (hI _ h1)
        have hm' := Ioo_subset_Icc_self (hI _ h2)
        have hs : z.1.2 = z.2.2 := by
          have hh := congrArg h he'
          rw [C.flow.height _ (C.mem l _ hm) _ h1', C.flow.height _ (C.mem l _ hm') _ h2',
            (C.sheet l).level _ hm, (C.sheet l).level _ hm'] at hh
          linarith
        have hp := congrArg (Θ (-z.1.2)) he'
        rw [← C.flow.map_add, ← C.flow.map_add, ← hs, neg_add_cancel, C.flow.map_zero,
          C.flow.map_zero] at hp
        exact Or.inl ⟨rfl, Prod.ext (Prod.ext ((C.sheet l).injOn (hI _ h1) (hI _ h2) hp)
          (hτ.trans hτ'.symm)) hs⟩
    have hoff : ∀ (l l' : ι) (x : ℝ), x ∈ Ioo (-1 : ℝ) 1 → ∀ x' : ℝ, x' = -1 ∨ x' = 1 →
        S l (x, 0) ≠ S l' (x', 0) := by
      rintro l l' x hx x' (rfl | rfl)
      · rw [(C.sheet l').left]
        exact (C.sheet l).off x hx _
      · rw [(C.sheet l').right]
        exact (C.sheet l).off x hx _
    have hcase : ∀ x : ℝ, x ∈ Icc (-1 : ℝ) 1 → x ∈ Ioo (-1 : ℝ) 1 ∨ x = -1 ∨ x = 1 := fun x hx => by
      rcases hx.1.eq_or_lt with h | h
      · exact Or.inr (Or.inl h.symm)
      rcases hx.2.eq_or_lt with h' | h'
      · exact Or.inr (Or.inr h')
      · exact Or.inl ⟨h, h'⟩
    rcases hcase y hy with h1 | h1 <;> rcases hcase y' hy' with h2 | h2
    · obtain rfl : i = j := by_contra fun hne => C.apart i j hne y h1 y' h2 he
      obtain rfl := (C.sheet i).injOn h1 h2 he
      exact hsame i y hy
    · exact absurd he (hoff i j y h1 y' h2)
    · exact absurd he.symm (hoff j i y' h2 y h1)
    · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
        simp only [(C.sheet _).left, (C.sheet _).right, add_zero] at he <;>
        obtain ⟨k, hk⟩ := C.knot_injective _ _ he
      · obtain rfl := C.eq_of_end (Or.inl hk : A j = A i + k ∨ B j = B i + k)
        exact hsame _ _ (by simp)
      · have hk' : ∃ k : ℤ, B j = A i + k := ⟨k, hk⟩
        filter_upwards [(continuous_swap.tendsto' _ _ rfl).eventually
            (C.eventually_corner_point hk'),
          (continuous_fst.fst.fst.continuousAt).eventually (gt_mem_nhds (show (-1 : ℝ) < 0 by
            norm_num)), (continuous_snd.fst.fst.continuousAt).eventually
              (lt_mem_nhds one_pos)] with z hz h3 h4 h hn hn'
        refine Or.inr (Or.inr ⟨hk', h4, h3, fun e1 e2 => ?_⟩)
        obtain ⟨e3, e4, e5⟩ := hz h.symm hn'.1 hn.1 e1 e2
        exact ⟨e3, e4, e5.symm⟩
      · have hk' : ∃ k : ℤ, B i = A j + k := ⟨-k, by push_cast; linarith⟩
        filter_upwards [C.eventually_corner_point hk',
          (continuous_fst.fst.fst.continuousAt).eventually (lt_mem_nhds one_pos),
          (continuous_snd.fst.fst.continuousAt).eventually (gt_mem_nhds (show (-1 : ℝ) < 0 by
            norm_num))] with z hz h3 h4 h hn hn'
        exact Or.inr (Or.inl ⟨hk', h3, h4, fun e1 e2 => hz h hn.1 hn'.1 e1 e2⟩)
      · obtain rfl := C.eq_of_end (Or.inr hk : A j = A i + k ∨ B j = B i + k)
        exact hsame _ _ (by simp)
  -- a uniform distance
  have hopen : ∀ i j, ∃ W₁ W₂ : Set ((ℝ × ℝ) × ℝ), IsOpen W₁ ∧ IsOpen W₂ ∧ K ⊆ W₁ ∧ K ⊆ W₂ ∧
      ∀ p ∈ W₁, ∀ q ∈ W₂, flowSheet Θ (S i) p = flowSheet Θ (S j) q →
        IsNearArc η p.1 → IsNearArc η q.1 → IsOnePoint A B i j p q := fun i j =>
    exists_open_of_pairs (hF i).continuous (hF j).continuous hK hK (hpair i j)
  choose W₁ W₂ hW₁ hW₂ hK₁ hK₂ hW using hopen
  have hσ : ∀ᶠ σ in 𝓝[>] (0 : ℝ), (0 < σ ∧ σ ≤ δ) ∧
      (∀ i j, ∀ p : (ℝ × ℝ) × ℝ, |p.1.1| ≤ 1 → |p.1.2| ≤ σ → |p.2| ≤ σ →
        p ∈ W₁ i j ∧ p ∈ W₂ i j) ∧
      (∀ i (e : ℝ) (he : e = -1 ∨ e = 1), ∀ p : (ℝ × ℝ) × ℝ, |p.1.1| ≤ 1 → 1 - η ≤ e * p.1.1 →
        |p.1.2| ≤ σ → |p.2| ≤ σ → p ∈ U i e he) ∧
      ∀ i, ∀ p : (ℝ × ℝ) × ℝ, |p.1.1| ≤ 1 → |p.1.2| ≤ σ → |p.2| ≤ σ → S i p.1 ∈ V := by
    refine Filter.Eventually.and (Ioc_mem_nhdsGT C.flow.pos)
      (Eventually.and ?_ (Eventually.and ?_ ?_))
    · refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      filter_upwards [eventually_box_subset (hW₁ i j) fun y hy => hK₁ i j ⟨y, hy, rfl⟩,
        eventually_box_subset (hW₂ i j) fun y hy => hK₂ i j ⟨y, hy, rfl⟩] with σ h1 h2 p a b c
      exact ⟨h1 p a b c, h2 p a b c⟩
    · refine eventually_all.2 fun i => ?_
      have hkey : ∀ (e : ℝ) (he : e = -1 ∨ e = 1), ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ p : (ℝ × ℝ) × ℝ,
          |p.1.1| ≤ 1 → 1 - η ≤ e * p.1.1 → |p.1.2| ≤ σ → |p.2| ≤ σ → p ∈ U i e he := by
        intro e he
        filter_upwards [eventually_box_subset (W := interior (U i e he) ∪
            {p : (ℝ × ℝ) × ℝ | e * p.1.1 < 1 - η})
          (isOpen_interior.union (isOpen_lt (by fun_prop) continuous_const)) fun y hy => by
            rcases le_or_gt (1 - η) (e * y) with h | h
            · exact Or.inl (hηU i e he y (abs_le.2 hy) h)
            · exact Or.inr h] with σ hσ p a b c d
        exact (hσ p a c d).elim (fun h => interior_subset h) fun h => absurd b (not_le.2 h)
      filter_upwards [hkey (-1) (Or.inl rfl), hkey 1 (Or.inr rfl)] with σ h1 h2 e he
      rcases he with rfl | rfl
      · exact h1
      · exact h2
    · exact eventually_all.2 fun i => eventually_box_subset
        (C.flow.isOpen.preimage ((C.sheet i).smooth.continuous.comp continuous_fst))
        fun y hy => C.mem i y hy
  obtain ⟨σ, ⟨hσ0, hσδ⟩, hσW, hσU, hσV⟩ := hσ.exists
  refine ⟨η, σ, hη01, hσ0, hσδ, fun i j p q hp hq a b c d he => hW i j p (hσW i j p hp.1 a b).1 q
    (hσW i j q hq.1 c d).2 he hp hq, fun i p a b c d => ?_,
    fun i p a b => hσV i (p, 0) a b (by simpa using hσ0.le)⟩
  rcases le_total 0 p.1.1 with h | h
  · rw [abs_of_nonneg h] at b
    exact hUd i 1 (Or.inr rfl) p (hσU i 1 (Or.inr rfl) p a (by rwa [one_mul]) c d)
  · rw [abs_of_nonpos h] at b
    exact hUd i (-1) (Or.inl rfl) p (hσU i (-1) (Or.inl rfl) p a (by rwa [neg_one_mul]) c d)

end IsSheetChain

/-- The parameter is on the stretch cut off by an arc or, near it, beyond a free end. -/
def IsBeside (A B : ι → ℝ) (σ : ℝ) (i : ι) (u : ℝ) : Prop :=
  u ∈ Icc (A i) (B i) ∨ (u ∈ Ico (A i - σ) (A i) ∧ ∀ j, ∀ k : ℤ, B j ≠ A i + k) ∨
    (u ∈ Ioc (B i) (B i + σ) ∧ ∀ j, ∀ k : ℤ, B i ≠ A j + k)

variable {η σ : ℝ} {c : ι → ℝ → ℝ × ℝ} {u₁ u₂ : ι → ℝ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Beside its stretch a path is near the arc. -/
theorem IsBeside.path_spec (hc : ∀ i, IsSheetPath (A i) (B i) η σ (c i) (u₁ i) (u₂ i)) {i : ι}
    {u : ℝ} (hu : IsBeside A B σ i u) :
    IsNearArc η (c i u) ∧ |(c i u).2| ≤ σ := by
  refine ⟨⟨(hc i).abs_fst_le u, (hc i).near_ends u⟩, ?_⟩
  rcases hu with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact (hc i).small u h
  · rw [(hc i).apply_of_le u (by linarith [(hc i).left, h.2]), abs_le]
    constructor <;> linarith [h.1, h.2]
  · rw [(hc i).apply_of_ge u (by linarith [(hc i).right, h.1]), abs_le]
    constructor <;> linarith [h.1, h.2]

/-- **Short orbits meet paths along the arcs once**, up to the period. -/
theorem IsSeparation.eq_of_sweep_eq (H : IsSeparation Θ V A B S η σ δ)
    (hc : ∀ i, IsSheetPath (A i) (B i) η σ (c i) (u₁ i) (u₂ i)) {i j : ι} {u v s r : ℝ}
    (hu : IsBeside A B σ i u) (hv : IsBeside A B σ j v) (hs : |s| ≤ σ) (hr : |r| ≤ σ)
    (he : Θ s (S i (c i u)) = Θ r (S j (c j v))) : s = r ∧ ∃ k : ℤ, v = u + k := by
  -- the two points of a corner are its two ends
  have corner : ∀ {i j : ι} {u v : ℝ}, IsBeside A B σ i u → IsBeside A B σ j v →
      ∀ k : ℤ, B i = A j + k → 0 < (c i u).1 → (c j v).1 < 0 →
        ((c i u).2 ≤ 0 → 0 ≤ (c j v).2 → c i u = (1, 0) ∧ c j v = (-1, 0) ∧ s = r) →
        s = r ∧ v = u + (-k : ℤ) := by
    intro i j u v hu hv k hk hpos hneg hcon
    have hu' : u ∈ Icc (A i) (B i) := hu.resolve_right fun h => by
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · rw [(hc i).apply_of_le u (by linarith [(hc i).left, h.2])] at hpos
        norm_num at hpos
      · exact h j k hk
    have hv' : v ∈ Icc (A j) (B j) := hv.resolve_right fun h => by
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · exact h i k hk
      · rw [(hc j).apply_of_ge v (by linarith [(hc j).right, h.1])] at hneg
        norm_num at hneg
    obtain ⟨e1, e2, e3⟩ := hcon (((hc i).sign u hu').2 hpos.le) (((hc j).sign v hv').1 hneg.le)
    have e4 : u = B i := (hc i).injective (e1.trans (by
      simp [(hc i).apply_of_ge (B i) (hc i).right.le]))
    have e5 : v = A j := (hc j).injective (e2.trans (by
      simp [(hc j).apply_of_le (A j) (hc j).left.le]))
    refine ⟨e3, ?_⟩
    push_cast
    linarith
  obtain ⟨hn, hτ⟩ := hu.path_spec hc
  obtain ⟨hn', hτ'⟩ := hv.path_spec hc
  rcases H.one i j (c i u, s) (c j v, r) hn hn' hτ hs hτ' hr he with ⟨rfl, h⟩ |
    ⟨⟨k, hk⟩, hp, hq, hcon⟩ | ⟨⟨k, hk⟩, hp, hq, hcon⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact ⟨h2, 0, by simp [(hc i).injective h1]⟩
  · exact ⟨(corner hu hv k hk hp hq hcon).1, _, (corner hu hv k hk hp hq hcon).2⟩
  · have := corner hv hu k hk hp hq fun a b => by
      obtain ⟨e1, e2, e3⟩ := hcon a b
      exact ⟨e1, e2, e3⟩
    refine ⟨this.1, k, ?_⟩
    rw [this.2]
    push_cast
    ring

/-- **A path along an arc crosses the flow.** -/
theorem IsSeparation.linearIndependent_path (H : IsSeparation Θ V A B S η σ δ)
    (C : IsSheetChain h γ t Θ V δ u₀ A B S) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hc : ∀ i, IsSheetPath (A i) (B i) η σ (c i) (u₁ i) (u₂ i)) {i : ι} {u : ℝ}
    (hu : IsBeside A B σ i u) :
    LinearIndependent ℝ ![curveVelocity (fun r => S i (c i r)) u,
      curveVelocity (fun s => Θ s (S i (c i u))) 0] := by
  obtain ⟨⟨hle, -⟩, hτ⟩ := hu.path_spec hc
  have hS := (C.sheet i).smooth
  have hcd := ((hc i).smooth.differentiable (by simp) u).hasDerivAt
  have hvel : curveVelocity (fun r => S i (c i r)) u =
      sheetDifferential (S i) (c i u) (deriv (c i) u) :=
    curveVelocity_comp (k := c i) (hS.mdifferentiableAt (by simp)) hcd
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  by_cases hη : 1 - η ≤ |(c i u).1|
  · have hinj := H.immersed i (c i u, 0) hle hη hτ (by simpa using H.pos.le)
    have h0 := @hinj (a • deriv (c i) u, b) 0 (by
      rw [map_zero]
      refine (mfderiv_flowSheet_apply C.flow.smooth C.flow.map_zero hS (c i u) _).trans ?_
      rw [map_smul, ← hvel]
      exact hab)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h0
    exact ⟨(smul_eq_zero.1 h1).resolve_right ((hc i).velocity u), h2⟩
  · -- on the arc the velocity is horizontal
    have hev : ∀ᶠ r in 𝓝 u, (c i r).2 = 0 :=
      (((hc i).smooth.continuous.fst.abs.continuousAt).eventually
        (gt_mem_nhds (not_le.1 hη))).mono fun r hr =>
          by_contra fun hne => absurd ((hc i).near_ends r hne) (not_le.2 hr)
    have hτ0 : deriv (c i) u = ((deriv (c i) u).1, 0) := by
      refine Prod.ext rfl ?_
      have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := c i u)).comp_hasDerivAt u hcd
      exact h1.unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev)
    have hy : (c i u).1 ∈ Icc (-1 : ℝ) 1 := abs_le.1 hle
    have hpt : c i u = ((c i u).1, 0) := Prod.ext rfl hev.self_of_nhds
    have hne : curveVelocity (fun r => S i (c i r)) u ≠ 0 := by
      have h1 : ((deriv (c i) u).1, (0 : ℝ)) = (deriv (c i) u).1 • ((1 : ℝ), (0 : ℝ)) := by simp
      rw [hvel, hτ0, hpt, h1, map_smul, smul_ne_zero_iff]
      exact ⟨fun h0 => (hc i).velocity u (by rw [hτ0, h0]; rfl), (C.sheet i).velocity _ hy⟩
    have hD : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (S i (c i u))
        (curveVelocity (fun r => S i (c i r)) u) = (0 : ℝ) := by
      have hconst : (fun r => h (S i (c i r))) =ᶠ[𝓝 u] fun _ => t := hev.mono fun r hr => by
        exact (congrArg (fun q => h (S i q))
          (show c i r = ((c i r).1, 0) from Prod.ext rfl hr)).trans
            ((C.sheet i).level _ (abs_le.1 ((hc i).abs_fst_le r)))
      have h2 := ((hh.mdifferentiableAt (by simp)).hasMFDerivAt.comp u
        ((hS.mdifferentiableAt (by simp)).comp u
          (hcd.differentiableAt.mdifferentiableAt)).hasMFDerivAt)
      rw [hasMFDerivAt_iff_hasFDerivAt] at h2
      set L : ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (S i (c i u))).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => S i (c i r)) u)
      have h3 : HasFDerivAt (fun r => h (S i (c i r))) L u := h2
      exact h3.hasDerivAt.unique ((hasDerivAt_const u t).congr_of_eventuallyEq hconst)
    set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (S i (c i u))
    have hX : D (curveVelocity (fun s => Θ s (S i (c i u))) 0) = 1 :=
      C.flow.mfderiv_velocity hh (H.mem i _ hle hτ)
    have hD' : D (curveVelocity (fun r => S i (c i r)) u) = 0 := hD
    have hb := congrArg D hab
    rw [map_add, map_smul, map_smul, hD', hX, map_zero, smul_eq_mul, smul_eq_mul, mul_zero,
      mul_one, zero_add] at hb
    rw [hb, zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.1 hab).resolve_right hne, hb⟩

end Manifold3.SeifertIsotopy.Thin
