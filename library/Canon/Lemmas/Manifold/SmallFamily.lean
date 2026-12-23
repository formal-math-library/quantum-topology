/-
Small members of a family of self-maps through the identity are diffeomorphisms.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Small members of a family through the identity

Let `Φ t`, `t ∈ ℝ`, be a jointly smooth family of self-maps of a compact manifold, possibly with
boundary, with `Φ 0` the identity, all of which fix the points outside a compact set of interior
points.  Then `Φ t` is a diffeomorphism for all small `t`.

## Main results

* `Manifold.exists_forall_diffeomorph_of_family`: the diffeomorphisms.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- **Small members of a family through the identity are diffeomorphisms.** -/
theorem exists_forall_diffeomorph_of_family {Φ : ℝ → M → M}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => Φ q.1 q.2) (h0 : ∀ x, Φ 0 x = x)
    {K : Set M} (hK : IsCompact K) (hKi : ∀ x ∈ K, I.IsInteriorPoint x)
    (hid : ∀ t, ∀ x ∉ K, Φ t x = x) :
    ∃ ε > (0 : ℝ), ∀ t, |t| < ε → ∃ f : M ≃ₘ^∞⟮I, I⟯ M, ⇑f = Φ t := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let P : ℝ × M → ℝ × M := fun q => (q.1, Φ q.1 q.2)
  have hP : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ P := contMDiff_fst.prodMk hΦ
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hslice : ∀ t, ContMDiff I I ∞ (Φ t) := fun t =>
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  -- near a point of `K` the family is a local diffeomorphism
  have hPl : ∀ x ∈ K, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ P (0, x) := by
    intro x hx
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_
      (Eventually.of_forall fun q => hP q) ?_
    · show ((0 : ℝ), x) ∈ (𝓘(ℝ, ℝ).prod I).interior (ℝ × M)
      rw [ModelWithCorners.interior_prod]
      exact ⟨BoundarylessManifold.isInteriorPoint, hKi x hx⟩
    · have hinj : Injective (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) P (0, x)) := by
        rw [injective_mfderiv_iff_of_fst_eq (hP.mdifferentiableAt (by simp)) fun q => rfl]
        show Injective (mfderiv I I (Φ 0) x)
        rw [show Φ 0 = id from funext h0, mfderiv_id]
        exact fun v w h => h
      exact bijective_mfderiv_of_injective (I := 𝓘(ℝ, ℝ).prod I) hinj
  have hout : ∀ x ∉ K, ∀ t, Φ t =ᶠ[𝓝 x] id := fun x hx t =>
    eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hid t y hy
  have hlocal : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set M), IsLocalDiffeomorphAt I I ∞ (Φ t) x := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    by_cases hx : x ∈ K
    · have h1 : ∀ᶠ q in 𝓝 ((0 : ℝ), x),
          Bijective (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) P q) := by
        refine eventually_bijective_mfderiv ((hP.of_le (by simp)).contMDiffAt) ?_
        rw [← (hPl x hx).mfderivToContinuousLinearEquiv_coe (by simp)]
        exact ((hPl x hx).mfderivToContinuousLinearEquiv (by simp)).bijective
      have h2 : ∀ᶠ q in 𝓝 ((0 : ℝ), x), I.IsInteriorPoint q.2 :=
        continuous_snd.continuousAt.eventually
          ((I.isOpen_interior (n := ∞) (by simp)).mem_nhds (hKi x hx))
      filter_upwards [h1, h2] with q hq hqi
      refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hqi
        (Eventually.of_forall fun y => hslice q.1 y) ?_
      have hinj : Injective (mfderiv I I (Φ q.1) q.2) :=
        (injective_mfderiv_iff_of_fst_eq (hP.mdifferentiableAt (by simp)) fun q => rfl).1 hq.1
      exact bijective_mfderiv_of_injective hinj
    · filter_upwards [continuous_snd.continuousAt.eventually
        (hK.isClosed.isOpen_compl.mem_nhds hx : ∀ᶠ y in 𝓝 ((0 : ℝ), x).2, y ∉ K)] with q hq
      exact isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl I M ∞).isLocalDiffeomorph q.2) (hout q.2 hq q.1).symm
  have hinj : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ (univ : Set (M × M)),
      Φ t z.1 = Φ t z.2 → z.1 = z.2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
    obtain ⟨x, y⟩ := z
    rcases eq_or_ne x y with rfl | hne
    · by_cases hx : x ∈ K
      · obtain ⟨φ, hxφ, hφ⟩ := hPl x hx
        have h1 : ∀ (c : ℝ × M × M → M), Continuous c → c (0, x, x) = x →
            ∀ᶠ q in 𝓝 ((0 : ℝ), x, x), (q.1, c q) ∈ φ.source := fun c hc hc0 =>
          (continuous_fst.prodMk hc).continuousAt.preimage_mem_nhds
            (by rw [hc0]; exact φ.open_source.mem_nhds hxφ)
        filter_upwards [h1 _ (continuous_fst.comp continuous_snd) rfl,
          h1 _ (continuous_snd.comp continuous_snd) rfl] with q hq1 hq2 he
        refine congrArg Prod.snd (φ.toPartialEquiv.injOn hq1 hq2 ?_)
        show φ _ = φ _
        rw [← hφ hq1, ← hφ hq2]
        exact congrArg (Prod.mk q.1) he
      · have hn : ∀ (c : ℝ × M × M → M), Continuous c → c (0, x, x) = x →
            ∀ᶠ q in 𝓝 ((0 : ℝ), x, x), c q ∉ K := fun c hc hc0 =>
          hc.continuousAt.eventually
            (by rw [hc0]; exact hK.isClosed.isOpen_compl.mem_nhds hx)
        filter_upwards [hn _ (continuous_fst.comp continuous_snd) rfl,
          hn _ (continuous_snd.comp continuous_snd) rfl] with q hq1 hq2 he
        have he' : Φ q.1 q.2.1 = Φ q.1 q.2.2 := he
        rwa [hid _ q.2.1 hq1, hid _ q.2.2 hq2] at he'
    · have hc : Continuous fun q : ℝ × M × M => (Φ q.1 q.2.1, Φ q.1 q.2.2) :=
        (hΦ.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (hΦ.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      filter_upwards [hc.continuousAt.preimage_mem_nhds (x := ((0 : ℝ), x, y))
        (isClosed_diagonal.isOpen_compl.mem_nhds (by simpa [h0] using hne))] with q hq he
      exact absurd he hq
  have hsurj : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set M), y ∈ range (Φ t) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    by_cases hy : y ∈ K
    · obtain ⟨φ, hyφ, hφ⟩ := hPl y hy
      have hmem : ((0 : ℝ), y) ∈ φ.target := by
        have : φ (0, y) = (0, y) := (hφ hyφ).symm.trans (by simp [P, h0])
        exact this ▸ φ.map_source hyφ
      filter_upwards [φ.open_target.mem_nhds hmem] with q hq
      have h1 : φ.symm q ∈ φ.source := φ.map_target hq
      have h2 : P (φ.symm q) = q := (hφ h1).trans (φ.right_inv hq)
      refine ⟨(φ.symm q).2, Eq.trans ?_ (congrArg Prod.snd h2)⟩
      show Φ q.1 (φ.symm q).2 = Φ (φ.symm q).1 (φ.symm q).2
      rw [show (φ.symm q).1 = q.1 from (congrArg Prod.fst h2 :)]
    · filter_upwards [continuous_snd.continuousAt.eventually
        (hK.isClosed.isOpen_compl.mem_nhds hy : ∀ᶠ z in 𝓝 ((0 : ℝ), y).2, z ∉ K)] with q hq
      exact ⟨q.2, hid _ _ hq⟩
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1 ((hlocal.and hinj).and hsurj)
  refine ⟨ε, hε, fun t ht => ?_⟩
  obtain ⟨⟨hl, hi⟩, hs⟩ := hall (y := t) (by simpa using ht)
  exact ⟨IsLocalDiffeomorph.diffeomorphOfBijective (fun x => hl x (mem_univ x))
    ⟨fun x y e => hi (x, y) (mem_univ _) e, fun y => hs y (mem_univ y)⟩, rfl⟩

end Manifold
