/-
Families of tame perturbations that separate irreducible paths.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Obstruction
import Canon.Lemmas.MonopoleFloer.Reducible.IrreducibleFamily

/-!
# Separating irreducible paths

Variations along a path of irreducible pairs may grow where the path tends to a reducible pair, if
their products with the norm of the spinor are integrable.  So the perturbations that are to
separate them are made from a function which vanishes at the reducible pairs, and at the given gauge
classes.

## Main result

* `MonopoleFloer.separatesIrreducibly`: families with these perturbations separate the paths.
-/

open scoped Manifold ContDiff Real
open Set Manifold MeasureTheory SeibergWitten FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **Families that separate irreducible paths.**  The functions `H` and `N` vanish exactly on `C`
and at the reducible pairs. -/
theorem separatesIrreducibly
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {C : Set (Field Y)}
    (hC : ∀ x ∈ C, IsSmoothField x ∧ ∀ g ∈ gaugeGroup Y, gaugeField he u g x ∈ C)
    {H N : Field Y → ℝ} (hH : IsCosineFamily e fun _ : ℝ × ℝ => H)
    (hH0 : ∀ x, IsSmoothField x → (H x = 0 ↔ x ∈ C)) (hN : IsCosineFamily e fun _ : ℝ × ℝ => N)
    (hN0 : ∀ x, IsSmoothField x → (N x = 0 ↔ x.2 = 0)) (P : PhaseAtlas e) (V : DenseCurve Y P.Test)
    {p : ℕ → ℝ × ℝ} (hp : Icc 0 1 ×ˢ Icc (-π) π ⊆ closure (range p)) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : TameFamily he u E}
    (hQ : ∀ j, ∃ ε, IsGradientOf e (fun x => H x * H x * (N x * N x * P.wave he u V (p j) x))
      (Q.map ε)) : Q.SeparatesIrreducibly C := by
  intro x hx y hy z w hz hw hzx hzy hzC hinj himm hi horth t
  choose ε hε using hQ
  have hNH := hN.mul he hH
  have hzs := fun t => isSmoothField_slice hz t
  refine P.exists_eq_timeDeriv_add_of_fieldInner he ⟨hu, hu0⟩ hNH V hp (q := fun j => Q.map (ε j))
    (fun j => ?_) hz hw (hC x hx).1 (hC y hy).1 hzx hzy ?_ (fun j => horth _) hinj himm (hzC t).1
      (mul_ne_zero (fun h => (hzC t).1 ((hN0 _ (hzs t)).1 h)) fun h => (hzC t).2
        ((hH0 _ (hzs t)).1 h)) fun g hg => ⟨fun h => (hzC t).2 (h ▸ (hC x hx).2 g hg),
          fun h => (hzC t).2 (h ▸ (hC y hy).2 g hg)⟩
  · convert hε j using 2
    ring
  -- the function is bounded by the norm of the spinor
  obtain ⟨K, hK⟩ := exists_forall_fieldNorm_le he hz (hC x hx).1 (hC y hy).1 hzx hzy 0
  obtain ⟨B, hB⟩ := hH.exists_abs_le
  obtain ⟨L, hL, hNL⟩ := hN.exists_abs_sub_le he (isCompact_singleton (x := 0)) K
  have hc : Continuous fun t => N (z t) * H (z t) :=
    (hNH.contDiff he (s := fun _ => 0) contDiff_const hz).continuous
  refine (hi.const_mul (L * B)).mono' (hc.mul
    (continuous_fieldNorm_family he hw 0)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have h0 : IsSmoothField ((z t).1, 0) := ⟨(hzs t).1, contMDiff_const⟩
  have hn (x : Field Y) : 0 ≤ fieldNorm e 0 x := Real.sqrt_nonneg _
  have h2 : fieldNorm e 0 ((z t).1, 0) ≤ fieldNorm e 0 (z t) := by
    refine (sq_le_sq₀ (hn _) (hn _)).1 ?_
    have h3 : Continuous fun y => ∑ i, (z t).1 y i ^ 2 := continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (hzs t).1.continuous).pow 2
    rw [fieldNorm_zero_sq, fieldNorm_zero_sq]
    exact integral_mono (integrable_frameVolume he (by simpa using h3)) (integrable_frameVolume he
      (((hzs t).2.continuous.norm.pow 2).add h3)) fun y => by simp
  have h3 := hNL 0 rfl _ _ (hzs t) h0 (hK t) (h2.trans (hK t))
  rw [(hN0 _ h0).2 rfl, sub_zero, show z t - ((z t).1, 0) = (0, (z t).2) from
    Prod.ext (sub_self _) (sub_zero _)] at h3
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (hn _), ← mul_assoc, mul_right_comm L]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h3 (hB 0 _ (hzs t)) (abs_nonneg _)
    (mul_nonneg hL (hn _))) (hn _)

end MonopoleFloer
