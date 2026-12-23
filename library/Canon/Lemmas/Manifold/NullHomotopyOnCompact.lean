/-
Maps without zeros on compact parts of manifolds are homotopic to constants.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.RegularValue
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Topology.ConnectedNeighbourhood
import Mathlib.Analysis.Complex.Tietze

/-!
# Null-homotopies on compact parts of a manifold

Let `K` be a compact part of a manifold of dimension `n > 1` which contains no component.  A smooth
map without zeros to a space of dimension `n + 1` takes its values in a generic line at isolated
points only.  An isotopy moves them off `K`, so on `K` the map is homotopic to a constant, through
maps without zeros.  Hence it extends from `K` without zeros to each larger space.

## Main results

* `Manifold.exists_homotopy_const`: the homotopy.
* `Manifold.exists_extension_of_homotopy_const`: the extension.
-/

open Set Filter Topology Module Function MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- A smooth map without zeros takes its values in some line at isolated points only. -/
private theorem exists_isolated [SigmaCompactSpace M] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hV : finrank ℝ V = finrank ℝ E) {f : M → ℝ × V}
    (hf : ContMDiff I 𝓘(ℝ, ℝ × V) ∞ f) (h0 : ∀ x, f x ≠ 0) :
    ∃ v : V, ∀ x, (f x).2 = (f x).1 • v → ∀ᶠ y in 𝓝 x, (f y).2 = (f y).1 • v → y = x := by
  borelize V
  let U : Set M := {x | (f x).1 ≠ 0}
  have h1 : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => (f x).1 := contDiff_fst.contMDiff.comp hf
  have h2 : ContMDiff I 𝓘(ℝ, V) ∞ fun x => (f x).2 := contDiff_snd.contMDiff.comp hf
  have hU : IsOpen U := isOpen_ne.preimage h1.continuous
  let u : M → V := fun x => (f x).1⁻¹ • (f x).2
  have hu : ContMDiffOn I 𝓘(ℝ, V) ∞ u U :=
    (h1.contMDiffOn.inv₀ fun x hx => hx).smul h2.contMDiffOn
  obtain ⟨v, hv⟩ := (interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null
    (addHaar_image_not_surjective_mfderiv_eq_zero (I := I) Measure.addHaar hU hu))).nonempty
  have hfu {x : M} (hx : (f x).2 = (f x).1 • v) : x ∈ U ∧ u x = v := by
    have h3 : (f x).1 ≠ 0 := fun h3 => h0 x (Prod.ext h3 (by rw [hx, h3, zero_smul]; rfl))
    exact ⟨h3, by simp only [u, hx, smul_smul, inv_mul_cancel₀ h3, one_smul]⟩
  refine ⟨v, fun x hx => ?_⟩
  obtain ⟨hxU, hxv⟩ := hfu hx
  have hi : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint' x
  have hs : Surjective (mfderiv I 𝓘(ℝ, V) u x) := by
    by_contra h
    exact hv ⟨x, ⟨hxU, hi, h⟩, hxv⟩
  have hb : Bijective (mfderiv I 𝓘(ℝ, V) u x) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv I 𝓘(ℝ, V) u x : E →L[ℝ] V).toLinearMap) hV.symm).2 hs, hs⟩
  obtain ⟨O, hO, hinj⟩ := (isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hi
    (eventually_of_mem (hU.mem_nhds hxU) fun z hz => hu.contMDiffAt (hU.mem_nhds hz))
      hb).exists_injOn
  filter_upwards [hO] with y hy hyv
  exact hinj hy (mem_of_mem_nhds hO) ((hfu hyv).2.trans hxv.symm)

variable [T2Space M] [LocallyCompactSpace M] [LocallyConnectedSpace M]

include I in
/-- An isotopy moves a closed set of isolated points off the part of a compact set in a component
that is not contained in it. -/
private theorem exists_family_notMem (hE : 1 < finrank ℝ E) {A K : Set M} (hA : IsClosed A)
    (hi : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, y ∈ A → y = x) (hK : IsCompact K) {x₀ : M}
    (hx₀ : ¬ connectedComponent x₀ ⊆ K) :
    ∃ Ψ : ℝ × M → M, Continuous Ψ ∧ (∀ x, Ψ (0, x) = x) ∧
      ∀ x ∈ K, x ∈ connectedComponent x₀ → Ψ (1, x) ∉ A := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  by_cases hne : (K ∩ connectedComponent x₀).Nonempty
  swap
  · exact ⟨Prod.snd, continuous_snd, fun _ => rfl, fun x hx hx' => (hne ⟨x, hx, hx'⟩).elim⟩
  obtain ⟨W, hW, hWc, hKW, hWk, hWC⟩ := exists_isCompact_isPreconnected_superset_of_isOpen
    isOpen_connectedComponent isPreconnected_connectedComponent
    (hK.inter_right isClosed_connectedComponent) inter_subset_right
    (mem_connectedComponent (x := x₀))
  -- there is room off the compact set
  have hroom : (W \ K).Infinite := by
    obtain ⟨x₁, hx₁⟩ : (W \ K).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
      have hWK : W = K ∩ connectedComponent x₀ :=
        Subset.antisymm (subset_inter h (subset_closure.trans hWC)) hKW
      obtain ⟨x, hx⟩ := hne
      refine hx₀ ?_
      rw [connectedComponent_eq hx.2]
      exact (IsClopen.connectedComponent_subset
        ⟨hWK ▸ hK.isClosed.inter isClosed_connectedComponent, hW⟩ (hKW hx)).trans h
    obtain ⟨O, hO, ⟨y, hy⟩, hOt, hOW⟩ := I.exists_isOpen_symm_mem_interior x₁
      ((hW.sdiff hK.isClosed).mem_nhds hx₁)
    have : (𝓝[≠] y).NeBot := Module.punctured_nhds_neBot ℝ E y
    refine ((infinite_of_mem_nhds y (hO.mem_nhds hy)).image
      ((extChartAt I x₁).symm.injOn.mono hOt)).mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (hOW z hz).1
  -- only finitely many points have to be moved
  have hfin : (W ∩ A).Finite := by
    obtain ⟨t, -, ht⟩ := hWk.elim_nhds_subcover (fun x => {y | y ∈ A → y = x}) fun x _ => by
      by_cases hx : x ∈ A
      · exact hi x hx
      · filter_upwards [hA.isOpen_compl.mem_nhds hx] with y hy hyA using (hy hyA).elim
    refine t.finite_toSet.subset fun y hy => ?_
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht (subset_closure hy.1))
    exact (hyx hy.2 : y = x) ▸ hx
  have : Finite (W ∩ A : Set M) := hfin.to_subtype
  obtain ⟨t, ht, htA⟩ := hroom.exists_subset_card_eq hfin.toFinset.card
  let y : (W ∩ A : Set M) → M := fun a =>
    (Finset.equivOfCardEq htA.symm ⟨a, hfin.mem_toFinset.2 a.2⟩ : M)
  have hy : ∀ a, y a ∈ W \ K := fun a => ht (Finset.coe_mem _)
  have hyinj : Injective y := fun a b h => Subtype.ext <| congrArg
    (Subtype.val : hfin.toFinset → M) ((Finset.equivOfCardEq htA.symm).injective (Subtype.ext h))
  obtain ⟨φ, hφ, hφW, -, hφi⟩ := exists_diffeomorph_forall_apply_eq_of_isPreconnected (I := I) hE
    hW hWc (fun z _ => BoundarylessManifold.isInteriorPoint' z) hyinj Subtype.val_injective
    (fun a => (hy a).1) fun a => a.2.1
  obtain ⟨Ψ, hΨ, h0, h1⟩ := hφi.exists_family
  refine ⟨_, hΨ.continuous, h0, fun x hxK hxC hxA => ?_⟩
  simp only [h1] at hxA
  have hxW : x ∈ W := hKW ⟨hxK, hxC⟩
  have hφx : φ x ∈ W := by
    by_contra h
    exact h (by rwa [φ.injective (hφW (φ x) h)])
  have hyx : y ⟨φ x, hφx, hxA⟩ = x := φ.injective (hφ _)
  exact (hy ⟨φ x, hφx, hxA⟩).2 (by rwa [hyx])

/-- **Maps to punctured spaces on compact parts of a manifold.**  Let `K` be a compact part of a
manifold of dimension `n > 1` which contains no component.  On `K` a smooth map without zeros to a
space of dimension `n + 1` is homotopic to a constant through maps without zeros. -/
theorem exists_homotopy_const [SigmaCompactSpace M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hE : 1 < finrank ℝ E)
    (hF : finrank ℝ F = finrank ℝ E + 1) {K : Set M} (hK : IsCompact K)
    (hKc : ∀ x, ¬ connectedComponent x ⊆ K) {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (h0 : ∀ x, f x ≠ 0) :
    ∃ (h : ℝ × M → F) (c : F), Continuous h ∧ c ≠ 0 ∧ (∀ x, h (0, x) = f x) ∧
      (∀ x ∈ K, h (1, x) = c) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, h (t, x) ≠ 0 := by
  let L : F ≃L[ℝ] ℝ × E := ContinuousLinearEquiv.ofFinrankEq (by simp [hF, add_comm])
  have hL : ContMDiff I 𝓘(ℝ, ℝ × E) ∞ fun x => L (f x) := L.contDiff.contMDiff.comp hf
  obtain ⟨v, hv⟩ := exists_isolated rfl hL fun x => by simpa using h0 x
  let A : Set M := {x | (L (f x)).2 = (L (f x)).1 • v}
  have hA : IsClosed A := isClosed_eq hL.continuous.snd (hL.continuous.fst.smul continuous_const)
  choose Ψ hΨ hΨ0 hΨ1 using fun x₀ => exists_family_notMem (I := I) hE hA hv hK (hKc x₀)
  -- one family on all components
  let r : M → M := fun x => surjInv ConnectedComponents.surjective_coe (x : ConnectedComponents M)
  have hr (x : M) : x ∈ connectedComponent (r x) := connectedComponent_eq_iff_mem.1
    (ConnectedComponents.coe_eq_coe.1 (surjInv_eq ConnectedComponents.surjective_coe _).symm)
  have hΦ : Continuous fun q : ℝ × M => Ψ (r q.2) q := by
    refine continuous_iff_continuousAt.2 fun q => (hΨ (r q.2)).continuousAt.congr ?_
    filter_upwards [(isOpen_connectedComponent.preimage continuous_snd).mem_nhds
      (mem_connectedComponent (x := q.2))] with q' hq'
    simp only [r, ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hq')]
  let c : F := L.symm (1, v)
  have hc : c ≠ 0 := fun h => by
    simpa [c] using congrArg (fun w => (L w).1) h
  have hτ : Continuous fun q : ℝ × M => (min 1 (2 * q.1), q.2) := by fun_prop
  refine ⟨fun q => (1 - max 0 (2 * q.1 - 1)) • f (Ψ (r q.2) (min 1 (2 * q.1), q.2)) +
    max 0 (2 * q.1 - 1) • c, c, ?_, hc, fun x => ?_, fun x _ => ?_, fun t ht x hx h => ?_⟩
  · have h1 := hf.continuous.comp (hΦ.comp hτ)
    exact ((by fun_prop : Continuous fun q : ℝ × M => 1 - max 0 (2 * q.1 - 1)).smul h1).add
      (by fun_prop)
  · simp [hΨ0]
  · norm_num
  · rcases le_total (2 * t) 1 with h1 | h1
    · simp only [max_eq_left (by linarith : 2 * t - 1 ≤ 0), sub_zero, one_smul, zero_smul,
        add_zero] at h
      exact h0 _ h
    · simp only [max_eq_right (by linarith : 0 ≤ 2 * t - 1), min_eq_left h1] at h
      have h2 := hΨ1 (r x) x hx (hr x)
      set w := Ψ (r x) (1, x)
      rcases eq_or_lt_of_le (by linarith [ht.2] : 2 * t - 1 ≤ 1) with h3 | h3
      · rw [h3, sub_self, zero_smul, one_smul, zero_add] at h
        exact hc h
      · refine h2 ?_
        have h4 := congrArg L h
        simp only [map_add, map_smul, map_zero, c, L.apply_symm_apply] at h4
        have h5 := congrArg Prod.fst h4
        have h6 := congrArg Prod.snd h4
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, Prod.fst_zero, Prod.snd_add,
          Prod.smul_snd, Prod.snd_zero] at h5 h6
        refine smul_right_injective E (by linarith : 1 - (2 * t - 1) ≠ 0) ?_
        simp only [smul_smul]
        rw [eq_neg_of_add_eq_zero_left h6, eq_neg_of_add_eq_zero_left h5, neg_smul]

omit [FiniteDimensional ℝ E] in
/-- **Extension from a closed set.**  A map without zeros on a closed set which is homotopic there
to a constant, through maps without zeros, extends to the whole space without zeros. -/
theorem exists_extension_of_homotopy_const {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Set X} (hK : IsClosed K) {h : ℝ → K → F}
    (hh : Continuous fun q : ℝ × K => h q.1 q.2) {c : F} (hc : c ≠ 0) (h1 : ∀ x, h 1 x = c)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, h t x ≠ 0) :
    ∃ G : X → F, Continuous G ∧ (∀ x, G x ≠ 0) ∧ ∀ x : K, G x = h 0 x := by
  have := TietzeExtension.of_tvs ℝ (E := F)
  let K' : Set (unitInterval × X) := Prod.snd ⁻¹' K
  have hK' : IsClosed K' := hK.preimage continuous_snd
  have hj : Continuous fun q : K' => ((q.1.1 : ℝ), (⟨q.1.2, q.2⟩ : K)) := by fun_prop
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK' ⟨_, hh.comp hj⟩
  have hgK (t : unitInterval) (x : K) : g (t, x) = h t x :=
    DFunLike.congr_fun hg ⟨(t, (x : X)), x.2⟩
  let P : unitInterval × X → F := fun q => g q - g (1, q.2) + c
  have hP : Continuous P := by fun_prop
  have hPK (t : unitInterval) (x : K) : P (t, x) = h t x := by
    simp only [P, hgK, Icc.coe_one, h1, sub_add_cancel]
  have hZ : IsClosed (Prod.snd '' {q | P q = 0}) :=
    isClosedMap_snd_of_compactSpace _ (isClosed_eq hP continuous_const)
  obtain ⟨φ, hφK, hφZ, hφ⟩ := exists_continuous_zero_one_of_isClosed hK hZ (by
    refine disjoint_left.2 fun x hx => ?_
    rintro ⟨q, hq, rfl⟩
    exact h0 q.1 q.1.2 ⟨q.2, hx⟩ ((hPK q.1 ⟨q.2, hx⟩).symm.trans hq))
  refine ⟨fun x => P (⟨φ x, hφ x⟩, x), by fun_prop, fun x hx => ?_, fun x => ?_⟩
  · have h2 : (⟨φ x, hφ x⟩ : unitInterval) = 1 := Subtype.ext (hφZ ⟨_, hx, rfl⟩)
    simp only [h2, P, sub_self, zero_add] at hx
    exact hc hx
  · have h2 : (⟨φ x, hφ x⟩ : unitInterval) = 0 := Subtype.ext (hφK x.2)
    exact (congrArg (fun s => P (s, (x : X))) h2).trans (hPK 0 x)

end Manifold
