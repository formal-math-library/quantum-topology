/-
The waves of a least bottom disc.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.CircleCuts
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Waves
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.NullLoop

/-!
# Waves of a least bottom disc

The circle of an essential disc of the bottom side, cut by a bottom circle with fewest crossings,
has two segments that return to the two classes of spots, both along the meridian and with
disjoint interiors.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_waves`
-/

open Set Function Topology Metric MarkedSurface
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' D F E : Set M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- The circle of a disc, run once in unit time. -/
theorem exists_circle_param (hE : IsProperDiscRel L E) :
    ∃ (g : C(ℝ, closedBall (0 : ℂ) 1)) (k : C(closedBall (0 : ℂ) 1, M)), Periodic g 1 ∧
      (∀ z, k z ∈ E) ∧ range (k ∘ g) = E ∩ L ∧ ∀ x, InjOn (k ∘ g) (Ico x (x + 1)) := by
  obtain ⟨f, hf, hfE, hfL⟩ := hE
  let g : C(ℝ, closedBall (0 : ℂ) 1) :=
    Circle.toClosedBall.comp ⟨fun t => Circle.exp (2 * π * t), by fun_prop⟩
  have hval : ∀ t, (g t : ℂ) = Circle.exp (2 * π * t) := fun t => rfl
  refine ⟨g, ⟨f, hf.continuous⟩, fun t => Subtype.ext ?_, fun z => hfE ▸ mem_range_self z, ?_,
    fun x s hs t ht h => ?_⟩
  · rw [hval, hval, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨hfE ▸ mem_range_self _, hfL.ge (show ‖(g t : ℂ)‖ = 1 by rw [hval, Circle.norm_coe])⟩
    · rintro ⟨hy, hyL⟩
      obtain ⟨z, rfl⟩ := hfE.ge hy
      have hz : ‖(z : ℂ)‖ = 1 := hfL.le hyL
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
      refine ⟨θ / (2 * π), congrArg f (Subtype.ext ?_)⟩
      rw [hval, show 2 * π * (θ / (2 * π)) = θ by field_simp, hθ]
  · have h' : Circle.exp (2 * π * s) = Circle.exp (2 * π * t) :=
      Subtype.ext (by rw [← hval, ← hval, hf.injective h])
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h'
    have hst : s - t = m := by
      have := Real.two_pi_pos
      nlinarith
    have hm1 : |(m : ℝ)| < 1 := by
      rw [← hst, abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm1)
    rw [this, Int.cast_zero] at hst
    linarith

namespace LevelBlocks

/-- **Two waves.** The circle of a bottom disc, cut by a least bottom circle, has two disjoint
segments that return to the two classes of spots along the meridian. -/
theorem exists_waves (X : LevelBlocks o L A A') (hE : IsSideDisc L A E) (hDF : X.IsFramed D F)
    (Φ : LevelFrame L A A' D F X.α X.β)
    (hleast : ∀ D₁ F₁, X.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard)
    (hne : (D ∩ E ∩ L).Nonempty) :
    ∃ γ : ℝ → M, Continuous γ ∧ Periodic γ 1 ∧ range γ = E ∩ L ∧
      (∀ x, InjOn γ (Ico x (x + 1))) ∧ ∃ (a b a' b' : ℝ) (c c' : ℝ → ℂ),
        b ≤ a + 1 ∧ b' ≤ a' + 1 ∧ γ a ∈ D ∧ γ b ∈ D ∧ γ a' ∈ D ∧ γ b' ∈ D ∧
        (∀ t ∈ Ioo a b, γ t ∉ D) ∧ (∀ t ∈ Ioo a' b', γ t ∉ D) ∧
        Disjoint (γ '' Ioo a b) (γ '' Ioo a' b') ∧
        Φ.IsReturn γ a b c ∧ Φ.IsReturn γ a' b' c' ∧
        latticeClass (c a) = latticeClass 0 ∧ latticeClass (c' a') = latticeClass (1 / 2 : ℝ) ∧
        (c b = c a + (X.β 0 + X.α 0 * Complex.I) ∨ c b = c a - (X.β 0 + X.α 0 * Complex.I)) ∧
        (c' b' = c' a' + (X.β 0 + X.α 0 * Complex.I) ∨
          c' b' = c' a' - (X.β 0 + X.α 0 * Complex.I)) := by
  obtain ⟨g, k, hg, hkE, hrange, hinj⟩ := exists_circle_param hE.1.1
  have hL : ∀ t, k (g t) ∈ L := fun t => (hrange.le (mem_range_self t)).2
  obtain ⟨fD, hfD, hfDD, -⟩ := hDF.1.1.1.1
  have hDc : IsClosed D := hfDD ▸ (isCompact_range hfD.continuous).isClosed
  obtain ⟨hfin, htr⟩ := X.transverse_of_least hDF.1.1.1 hE.1 fun h _ hh =>
    hleast _ _ (hh (D, F) hDF)
  have hfinT : {t ∈ Ico (0 : ℝ) 1 | (k ∘ g) t ∈ D}.Finite := by
    refine Finite.of_finite_image (hfin.subset ?_) ((hinj 0).mono fun t ht => by simpa using ht.1)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨ht.2, hkE _⟩, hL t⟩
  have hneT : ∃ t, (k ∘ g) t ∈ D := by
    obtain ⟨x, ⟨hxD, hxE⟩, hxL⟩ := hne
    obtain ⟨t, rfl⟩ := hrange.ge ⟨hxE, hxL⟩
    exact ⟨t, hxD⟩
  have hper : Periodic (k ∘ g) 1 := fun t => congrArg k (hg t)
  obtain ⟨n, ν, hn, hν, hνn, -, hν1, -, hνD, hνoff⟩ := exists_cut_times hper hfinT hneT
  obtain ⟨-, j, j', hj, hj', c, c', hc, hc', hcl, hcl', hzero⟩ :=
    Φ.exists_returns X.hasPlaneCharts hDc g k hg (fun z => hE.2 (hkE z)) hL (fun t => hkE _)
      (by simpa using hinj 0) (fun x hxE hxD => htr.1 x ⟨hxE, hxD⟩ (notMem_empty _)) hn hν hνn
      hνD hνoff
  have hle : ∀ i < n, ν (i + 1) ≤ ν i + 1 := fun i _ =>
    hνn i ▸ hν.monotone (by omega)
  have hin : ∀ {i}, i < n → Ioo (ν i) (ν (i + 1)) ⊆ Ico (ν 0) (ν 0 + 1) := fun {i} hi t ht =>
    ⟨(hν.monotone (Nat.zero_le i)).trans ht.1.le,
      ht.2.trans_le (hνn 0 ▸ hν.monotone (by omega))⟩
  have hhalf : latticeClass 0 ≠ latticeClass (1 / 2 : ℝ) := fun h => by
    obtain ⟨u, v, huv⟩ := latticeClass_eq_iff.1 h
    have := congrArg Complex.re huv
    simp at this
    have : (1 : ℤ) = 2 * u := by exact_mod_cast (show (1 : ℝ) = 2 * u by linarith)
    omega
  have hjj : j ≠ j' := by
    rintro rfl
    have heq : EqOn (latticeClass ∘ c) (latticeClass ∘ c') (Icc (ν j) (ν (j + 1))) := by
      refine EqOn.of_subset_closure (fun t ht => ?_)
        (continuous_latticeClass.comp_continuousOn hc.continuousOn)
        (continuous_latticeClass.comp_continuousOn hc'.continuousOn) Ioo_subset_Icc_self
        (closure_Ioo hc.lt.ne).ge
      exact latticeClass_eq_iff.2 ((Φ.chart_eq_iff _ (hc.lift t ht).1 _ (hc'.lift t ht).1).1
        ((hc.lift t ht).2.trans (hc'.lift t ht).2.symm))
    have h0 := heq (left_mem_Icc.2 hc.lt.le)
    simp only [comp_apply] at h0
    rw [hcl, hcl'] at h0
    exact hhalf h0
  have hdisj : Disjoint ((k ∘ g) '' Ioo (ν j) (ν (j + 1)))
      ((k ∘ g) '' Ioo (ν j') (ν (j' + 1))) := by
    refine disjoint_left.2 fun _ ⟨s, hs, hse⟩ ⟨t, ht, hte⟩ => ?_
    obtain rfl := hinj (ν 0) (hin hj hs) (hin hj' ht) (hse.trans hte.symm)
    rcases Nat.lt_or_ge j j' with h | h
    · linarith [hν.monotone (show j + 1 ≤ j' by omega), hs.2, ht.1]
    · linarith [hν.monotone (show j' + 1 ≤ j by omega), hs.1, ht.2]
  have hi : ∀ i < n, InjOn (k ∘ g) (Ioo (ν i) (ν (i + 1))) := fun i hi =>
    (hinj (ν 0)).mono (hin hi)
  have hn0 : ∀ {i} {d : ℝ → ℂ}, Φ.IsReturn (k ∘ g) (ν i) (ν (i + 1)) d →
      d (ν i) ≠ d (ν (i + 1)) := fun {i d} hd =>
    X.ne_of_segment_of_least Φ hDF.1.1.1 hE.1 (fun h _ hh => hleast _ _ (hh (D, F) hDF))
      (e := ⟨k ∘ g, k.continuous.comp g.continuous⟩) hper (by simpa using hinj 0) hrange hd.lt
      (hνD i) (hνD _) (hνoff i) hd.continuousOn hd.mem_start hd.lift
  have hcop := X.blocks.isCoprime 0
  have hcls : latticeClass (c (ν j)) ≠ latticeClass (c' (ν j')) := by
    rw [hcl, hcl']
    exact hhalf
  refine ⟨k ∘ g, k.continuous.comp g.continuous, hper, hrange, hinj, ν j, ν (j + 1), ν j',
    ν (j' + 1), c, c', hle j hj, hle j' hj', hνD _, hνD _, hνD _, hνD _, hνoff j, hνoff j', hdisj,
    hc, hc', hcl, hcl', ?_⟩
  rcases hzero with ⟨i, l, hv, h0⟩ | ⟨i, l, hv, h0⟩
  · have h1 := hc.eq_meridian (hi j hj) hcop (hn0 hc) hv h0
    exact ⟨h1, hc.eq_meridian_of_disjoint hc' (hi j' hj') hdisj hcls hcop h1 (hn0 hc')⟩
  · have h1 := hc'.eq_meridian (hi j' hj') hcop (hn0 hc') hv h0
    exact ⟨hc'.eq_meridian_of_disjoint hc (hi j hj) hdisj.symm hcls.symm hcop h1 (hn0 hc), h1⟩

end LevelBlocks

end Manifold3.SeifertIsotopy

end
