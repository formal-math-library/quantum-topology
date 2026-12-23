/-
The bicollar of a compact hypersurface with an equation.
-/
import Canon.Lemmas.Manifold.EquationCollar
import Canon.Lemmas.Manifold.LevelBicollar.Fields

/-!
# The bicollar of a compact hypersurface with an equation

Let a smooth function vanish on a compact hypersurface in the interior of a manifold, with nonzero
differential there.  The flow of a field along which the function grows with speed one gives a
bicollar of the hypersurface: near it, the function is the first coordinate.

## Main results

* `Manifold.exists_bicollar_of_equation`: the bicollar.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [CompactSpace N]

/-- **The bicollar of a compact hypersurface with an equation.**  The compact hypersurface `j` in
the interior of `M` has the equation `F`.  Then it has a bicollar on whose middle part `F` is the
first coordinate. -/
theorem exists_bicollar_of_equation {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) {j : N → M}
    (hj : ContMDiff J I ∞ j) (hinj : Injective j) (hjd : ∀ x, Injective (mfderiv J I j x))
    (hd : Module.finrank ℝ E = Module.finrank ℝ E' + 1) (hjF : ∀ x, F (j x) = 0)
    (hF0 : ∀ x, mfderiv I 𝓘(ℝ, ℝ) F (j x) ≠ 0) (hint : ∀ x, I.IsInteriorPoint (j x)) {O : Set M}
    (hO : IsOpen O) (hjO : ∀ x, j x ∈ O) :
    ∃ (c : ℝ × N → M) (ε : ℝ), 0 < ε ∧ IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I ∞ c ∧
      (∀ x, c (0, x) = j x) ∧ InjOn c {p | |p.1| < ε} ∧
      ∀ p : ℝ × N, |p.1| < ε → c p ∈ O ∧ F (c p) = p.1 := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hreg : IsOpen {x | mfderiv I 𝓘(ℝ, ℝ) F x ≠ 0} := isOpen_setOf_mfderiv_ne_zero hF
  have hjc := isCompact_range hj.continuous
  obtain ⟨K, hK, hjK, hKO⟩ := exists_compact_between hjc
    ((hO.inter (I.isOpen_interior (M := M) (n := ∞) (by simp))).inter hreg)
    (range_subset_iff.2 fun x => ⟨⟨hjO x, hint x⟩, hF0 x⟩)
  obtain ⟨A, hA, hjA, hAK⟩ := exists_compact_between hjc isOpen_interior hjK
  obtain ⟨Y, hY, hY1⟩ := exists_field_mfderiv_eq_one hF hK.isClosed fun x hx => (hKO hx).2
  -- the field is cut off
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n := (⊤ : ℕ∞))
    (isOpen_interior (s := K)).isClosed_compl hA.isClosed
    (disjoint_left.2 fun y hy hyA => hy (hAK hyA))
  have hW : ContMDiff I I.tangent ∞ (fun y => (⟨y, χ y • Y y⟩ : TangentBundle I M)) :=
    χ.contMDiff.smul_section hY
  obtain ⟨Θ, hΘ, hΘ0, hΘW, hΘg, -⟩ := exists_contMDiff_flow hW hK (fun x hx => (hKO hx).1.2)
    fun x hx => by
      rw [hχ0 fun h => hx (interior_subset h)]
      exact zero_smul ℝ _
  have hW1 : ∀ x ∈ A, mfderiv I 𝓘(ℝ, ℝ) F x (χ x • Y x) = (1 : ℝ) := fun x hx => by
    rw [map_smul, hY1 x (interior_subset (hAK hx)), hχ1 hx]
    exact one_smul ℝ (1 : ℝ)
  -- for a short time the points of the hypersurface stay where the function grows with speed one
  obtain ⟨ε, hε, hεA⟩ : ∃ ε > 0, ∀ t, |t| < ε → ∀ x, Θ t (j x) ∈ A := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set N), Θ t (j x) ∈ A :=
      isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
        (hΘ.continuous.comp (continuous_fst.prodMk
          (hj.continuous.comp continuous_snd))).continuousAt (x := ((0 : ℝ), x)) |>.eventually_mem
            (by
              rw [comp_apply, hΘ0]
              exact mem_interior_iff_mem_nhds.1 (hjA ⟨x, rfl⟩))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨ε, hε, fun t ht x => h2 (by simpa using ht) x (mem_univ x)⟩
  have hFΘ : ∀ t, |t| < ε → ∀ x, F (Θ t (j x)) = t := fun t ht x => by
    have h1 : ∀ s ∈ Ioo (-ε) ε, HasDerivAt (fun s => F (Θ s (j x)) - s) 0 s := fun s hs => by
      have h2 := (hasDerivAt_comp_of_hasMFDerivAt (hF.mdifferentiableAt (by simp))
        (hΘW (j x) s)).sub (hasDerivAt_id s)
      exact h2.congr_deriv (by rw [hW1 _ (hεA s (abs_lt.2 hs) x), sub_self])
    have h3 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (h1 s hs).differentiableAt.differentiableWithinAt) (fun s hs => (h1 s hs).deriv)
      (abs_lt.1 ht) ⟨neg_neg_of_pos hε, hε⟩
    simp only [hΘ0, hjF, sub_self] at h3
    exact sub_eq_zero.1 h3
  refine ⟨fun p => Θ p.1 (j p.2), ε, hε, fun p => ?_, fun x => hΘ0 _, ?_, fun p hp =>
    ⟨(hKO (interior_subset (hAK (hεA _ hp _)))).1.1, hFΘ _ hp _⟩⟩
  · have h1 := isLocalDiffeomorphAt_flow hF hj hd hjF hΘ hΘ0 hΘW hΘg one_ne_zero p (hjd p.2) (by
      rw [hW1 _ (interior_subset (hjA ⟨p.2, rfl⟩))]
      exact one_ne_zero (α := ℝ))
    simpa only [mul_one] using h1
  · rintro ⟨s, x⟩ hs ⟨t, y⟩ ht he
    dsimp only at he
    obtain rfl : s = t := by rw [← hFΘ s hs x, he, hFΘ t ht y]
    have h1 := congrArg (Θ (-s)) he
    rw [← hΘg, ← hΘg, neg_add_cancel, hΘ0, hΘ0] at h1
    exact Prod.ext rfl (hinj h1)

end Manifold
