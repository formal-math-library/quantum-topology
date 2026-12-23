import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Smooth structure on quotients by group actions

Mathlib equips the quotient of a charted space by a free, properly discontinuous group action with
a charted space structure (`MulAction.instChartedSpaceQuotient`), pushed forward along the orbit
projection. This file proves that the structure is `C^n` when the group acts by `C^n` maps, and that
the orbit projection is then a local diffeomorphism.

## Main results

* `IsLocalHomeomorph.isManifold_chartedSpaceOfRightInverse`: the charted space structure pushed
  forward along a local homeomorphism with `C^n` local symmetries is `C^n`.
* `MulAction.isManifold_orbitRelQuotient`: the orbit space of a free, properly discontinuous action
  by `C^n` maps is a `C^n` manifold.
* `MulAction.isLocalDiffeomorph_quotientMk`: its orbit projection is a local diffeomorphism.
-/

open Set Filter Topology
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {n : WithTop ℕ∞} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  {M' : Type*} [TopologicalSpace M']

/-- A local section of a local homeomorphism `f`, composed with `f`, agrees near `x` with any
map `φ` that is continuous at `x`, commutes with `f` near `x` and sends `x` to the base point of
the section. -/
theorem IsLocalHomeomorph.localInverseAt_comp_eventuallyEq {f : M → M'}
    (hf : IsLocalHomeomorph f) {x y : M} {φ : M → M} (hφ : ContinuousAt φ x) (hxy : φ x = y)
    (hcomm : ∀ᶠ z in 𝓝 x, f (φ z) = f z) {y₀ : M} (hy : y ∈ (hf.localInverseAt y₀).target) :
    ∀ᶠ z in 𝓝 x, hf.localInverseAt y₀ (f z) = φ z := by
  have h1 : ∀ᶠ z in 𝓝 x, φ z ∈ (hf.localInverseAt y₀).target :=
    hφ.eventually_mem ((hf.localInverseAt y₀).open_target.mem_nhds (hxy ▸ hy))
  have hfx : f x ∈ (hf.localInverseAt y₀).source := by
    have := (hf.localInverseAt y₀).symm.map_source hy
    rw [hf.localInverseAt_symm] at this
    rw [← hxy] at this
    rwa [hcomm.self_of_nhds] at this
  have h2 : ∀ᶠ z in 𝓝 x, f z ∈ (hf.localInverseAt y₀).source :=
    hf.continuous.continuousAt.eventually_mem ((hf.localInverseAt y₀).open_source.mem_nhds hfx)
  filter_upwards [h1, h2, hcomm] with z hz1 hz2 hz3
  apply hf.injOn_localInverseAt_target ((hf.localInverseAt y₀).map_source hz2) hz1
  rw [hf.apply_localInverseAt_of_mem hz2, hz3]

/-- If the fibres of a local homeomorphism `f : M → M'` from a `C^n` manifold are related by
`C^n` local symmetries (every two points with the same image are exchanged by a map which is
`C^n` at the first point and commutes with `f` near it), then the charted space structure pushed
forward to `M'` along `f` is a `C^n` manifold structure. -/
theorem IsLocalHomeomorph.isManifold_chartedSpaceOfRightInverse
    {f : M → M'} (hf : IsLocalHomeomorph f) {g : M' → M} (hg : Function.RightInverse g f)
    (hdeck : ∀ x y : M, f x = f y →
      ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ ∀ᶠ z in 𝓝 x, f (φ z) = f z) :
    @IsManifold 𝕜 _ E _ _ H _ I n M' _ (hf.chartedSpaceOfRightInverse (H := H) hg) := by
  let _ : ChartedSpace H M' := hf.chartedSpaceOfRightInverse hg
  apply isManifold_of_contDiffOn
  rintro e e' ⟨q, rfl⟩ ⟨q', rfl⟩
  rintro u ⟨hu, ⟨v, rfl⟩⟩
  set s := hf.localInverseAt (g q) with hs
  set s' := hf.localInverseAt (g q') with hs'
  set c := chartAt H (g q) with hc
  set c' := chartAt H (g q') with hc'
  simp only [mfld_simps] at hu
  obtain ⟨⟨hv1, hv2⟩, hv3, hv4⟩ := hu
  set x := c.symm v with hx
  have hsf : ⇑s.symm = f := by rw [hs, hf.localInverseAt_symm]
  have hfx : s.symm x = f x := by rw [hsf]
  rw [hfx] at hv3 hv4
  set y := s' (f x) with hy
  have hfy : f y = f x := hf.apply_localInverseAt_of_mem hv3
  obtain ⟨φ, hφ, hφx, hφf⟩ := hdeck x y hfy.symm
  have hxc : x ∈ c.source := c.map_target hv1
  have hyc : φ x ∈ c'.source := by rw [hφx]; exact hv4
  have key := (contMDiffAt_iff_of_mem_source (x := g q) (y := g q') hxc hyc).1 hφ
  have hev : ∀ᶠ z in 𝓝 x, s' (f z) = φ z :=
    hf.localInverseAt_comp_eventuallyEq hφ.continuousAt hφx hφf (s'.map_source hv3)
  have hcx : extChartAt I (g q) x = I v := by
    simp only [hx, mfld_simps]
    rw [c.right_inv hv1]
  rw [hcx] at key
  refine (key.2.mono inter_subset_right).congr_of_eventuallyEq ?_ ?_
  · have hcont : ContinuousWithinAt (c.symm ∘ I.symm) (range I) (I v) := by
      have : ContinuousAt (c.symm ∘ I.symm) (I v) := by
        apply ContinuousAt.comp _ I.continuous_symm.continuousAt
        rw [I.left_inv]
        exact c.symm.continuousAt hv1
      exact this.continuousWithinAt
    have hxx : (c.symm ∘ I.symm) (I v) = x := by simp [hx]
    have hev' : ∀ᶠ w in 𝓝[range I] (I v), s' (f ((c.symm ∘ I.symm) w)) = φ ((c.symm ∘ I.symm) w) :=
      hcont.eventually (by rw [hxx]; exact hev)
    have hev'' : ∀ᶠ w in 𝓝[I.symm ⁻¹' (((s.trans c).symm ≫ₕ (s'.trans c')).source) ∩ range I] (I v),
        s' (f ((c.symm ∘ I.symm) w)) = φ ((c.symm ∘ I.symm) w) :=
      hev'.filter_mono (nhdsWithin_mono _ inter_subset_right)
    filter_upwards [hev''] with w hw
    simp only [mfld_simps, Function.comp_apply] at hw ⊢
    rw [hsf, hw]
  · simp only [mfld_simps, Function.comp_apply]
    rw [hsf]
    change I (c' (s' (f x))) = I (c' (φ x))
    rw [hφx]

section pushforward

variable [cs : ChartedSpace H M'] {f : M → M'} (hf : IsLocalHomeomorph f) {g : M' → M}
  (hg : Function.RightInverse g f) (hcs : cs = hf.chartedSpaceOfRightInverse hg)

include hcs in
theorem IsLocalHomeomorph.chartAt_chartedSpaceOfRightInverse (q : M') :
    chartAt H q = (hf.localInverseAt (g q)).trans (chartAt H (g q)) := by
  subst hcs; rfl

variable (hdeck : ∀ x y : M, f x = f y →
      ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ ∀ᶠ z in 𝓝 x, f (φ z) = f z)

include hcs hdeck in
theorem IsLocalHomeomorph.isManifold_of_chartedSpaceOfRightInverse : IsManifold I n M' := by
  subst hcs; exact hf.isManifold_chartedSpaceOfRightInverse hg hdeck

include hcs hdeck in
/-- The chosen local section through `g q` is `C^n` at `q`. -/
theorem IsLocalHomeomorph.contMDiffAt_localInverseAt_rightInverse (q : M') :
    ContMDiffAt I I n (hf.localInverseAt (g q)) q := by
  have hM' : IsManifold I n M' := hf.isManifold_of_chartedSpaceOfRightInverse hg hcs hdeck
  have hq : q ∈ (hf.localInverseAt (g q)).source := by
    have := hf.apply_self_mem_localInverseAt_source (x := g q); rwa [hg q] at this
  have hq2 : hf.localInverseAt (g q) q = g q := by
    have := hf.localInverseAt_apply_self (x := g q); rwa [hg q] at this
  have hsrc : q ∈ (chartAt H q).source := mem_chart_source H q
  have h1 : ContMDiffAt I I n (chartAt H q) q :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) hsrc
  have h2 : ContMDiffAt I I n (chartAt H (g q)).symm (chartAt H q q) := by
    apply contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (g q))
    rw [hf.chartAt_chartedSpaceOfRightInverse hg hcs q]
    simp only [mfld_simps]
    rw [hq2]
    exact (chartAt H (g q)).map_source (mem_chart_source H (g q))
  refine (h2.comp q h1).congr_of_eventuallyEq ?_
  have hopen : (chartAt H q).source ∈ 𝓝 q := (chartAt H q).open_source.mem_nhds hsrc
  filter_upwards [hopen] with p hp
  rw [hf.chartAt_chartedSpaceOfRightInverse hg hcs q] at hp ⊢
  simp only [mfld_simps] at hp ⊢
  rw [(chartAt H (g q)).left_inv hp.2]

include hcs hdeck in
/-- `f` is `C^n` at the points of the chosen section. -/
theorem IsLocalHomeomorph.contMDiffAt_apply_rightInverse (q : M') :
    ContMDiffAt I I n f (g q) := by
  have hM' : IsManifold I n M' := hf.isManifold_of_chartedSpaceOfRightInverse hg hcs hdeck
  have hq2 : hf.localInverseAt (g q) q = g q := by
    have := hf.localInverseAt_apply_self (x := g q); rwa [hg q] at this
  have hsrc : g q ∈ (chartAt H (g q)).source := mem_chart_source H (g q)
  have h1 : ContMDiffAt I I n (chartAt H (g q)) (g q) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (g q)) hsrc
  have h2 : ContMDiffAt I I n (chartAt H q).symm (chartAt H (g q) (g q)) := by
    apply contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q)
    rw [hf.chartAt_chartedSpaceOfRightInverse hg hcs q]
    simp only [mfld_simps]
    exact hf.self_mem_localInverseAt_target
  refine (h2.comp (g q) h1).congr_of_eventuallyEq ?_
  have hopen : (chartAt H (g q)).source ∈ 𝓝 (g q) := (chartAt H (g q)).open_source.mem_nhds hsrc
  filter_upwards [hopen] with z hz
  rw [hf.chartAt_chartedSpaceOfRightInverse hg hcs q]
  simp only [mfld_simps]
  rw [(chartAt H (g q)).left_inv hz, hf.localInverseAt_symm]

include hcs hdeck in
/-- A local homeomorphism whose fibres are related by `C^n` local symmetries is `C^n` for the
pushed-forward manifold structure. -/
theorem IsLocalHomeomorph.contMDiff_of_chartedSpaceOfRightInverse : ContMDiff I I n f := by
  intro x
  obtain ⟨φ, hφ, hφx, hφf⟩ := hdeck x (g (f x)) (hg (f x)).symm
  have h1 : ContMDiffAt I I n f (φ x) := by
    rw [hφx]; exact hf.contMDiffAt_apply_rightInverse hg hcs hdeck (f x)
  refine (h1.comp x hφ).congr_of_eventuallyEq ?_
  filter_upwards [hφf] with z hz
  simp [hz]

include hcs hdeck in
/-- Every local section of `f` is `C^n` on its domain. -/
theorem IsLocalHomeomorph.contMDiffOn_localInverseAt (x : M) :
    ContMDiffOn I I n (hf.localInverseAt x) (hf.localInverseAt x).source := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  set s := hf.localInverseAt x with hs
  have hfs : f (s p) = p := hf.apply_localInverseAt_of_mem hp
  obtain ⟨ψ, hψ, hψx, hψf⟩ := hdeck (g p) (s p) ((hg p).trans hfs.symm)
  have hq : p ∈ (hf.localInverseAt (g p)).source := by
    have := hf.apply_self_mem_localInverseAt_source (x := g p); rwa [hg p] at this
  have hq2 : hf.localInverseAt (g p) p = g p := by
    have := hf.localInverseAt_apply_self (x := g p); rwa [hg p] at this
  have hev : ∀ᶠ z in 𝓝 (g p), s (f z) = ψ z :=
    hf.localInverseAt_comp_eventuallyEq hψ.continuousAt hψx hψf (s.map_source hp)
  have hcont : ContinuousAt (hf.localInverseAt (g p)) p :=
    (hf.localInverseAt (g p)).continuousAt hq
  have hev2 : ∀ᶠ p' in 𝓝 p, s (f (hf.localInverseAt (g p) p')) = ψ (hf.localInverseAt (g p) p') :=
    hcont.eventually (by rw [hq2]; exact hev)
  have hev3 : ∀ᶠ p' in 𝓝 p, p' ∈ (hf.localInverseAt (g p)).source :=
    (hf.localInverseAt (g p)).open_source.mem_nhds hq
  have h1 : ContMDiffAt I I n (hf.localInverseAt (g p)) p :=
    hf.contMDiffAt_localInverseAt_rightInverse hg hcs hdeck p
  have h2 : ContMDiffAt I I n ψ (hf.localInverseAt (g p) p) := by rw [hq2]; exact hψ
  refine (h2.comp p h1).congr_of_eventuallyEq ?_
  filter_upwards [hev2, hev3] with p' h2' h3'
  rw [Function.comp_apply, ← h2', hf.apply_localInverseAt_of_mem h3']

include hcs hdeck in
/-- A local homeomorphism whose fibres are related by `C^n` local symmetries is a local
diffeomorphism for the pushed-forward manifold structure. -/
theorem IsLocalHomeomorph.isLocalDiffeomorph_of_chartedSpaceOfRightInverse :
    IsLocalDiffeomorph I I n f := by
  intro x
  have hsymm : ⇑(hf.localInverseAt x).symm = f := hf.localInverseAt_symm x
  refine ⟨{ toPartialEquiv := (hf.localInverseAt x).symm.toPartialEquiv
            open_source := (hf.localInverseAt x).open_target
            open_target := (hf.localInverseAt x).open_source
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, ?_, ?_⟩
  · have := (hf.contMDiff_of_chartedSpaceOfRightInverse hg hcs hdeck).contMDiffOn
      (s := (hf.localInverseAt x).target)
    simpa [hsymm] using this
  · simpa using hf.contMDiffOn_localInverseAt hg hcs hdeck x
  · exact hf.self_mem_localInverseAt_target
  · intro z _
    simp [hsymm]

end pushforward

namespace MulAction

variable {G : Type*} [Group G] [MulAction G M] [ProperlyDiscontinuousSMul G M]
  [ContinuousConstSMul G M] [IsCancelSMul G M] [T2Space M] [LocallyCompactSpace M]

omit [IsManifold I n M] [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M]
  [IsCancelSMul G M] [T2Space M] [LocallyCompactSpace M] in
/-- The local symmetries of the orbit projection of a group action by `C^n` maps. -/
theorem exists_contMDiffAt_deck (hsmul : ∀ g : G, ContMDiff I I n (g • · : M → M)) (x y : M)
    (h : (Quotient.mk (orbitRel G M) x) = Quotient.mk (orbitRel G M) y) :
    ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧
      ∀ᶠ z in 𝓝 x, Quotient.mk (orbitRel G M) (φ z) = Quotient.mk (orbitRel G M) z := by
  obtain ⟨k, hk⟩ : ∃ k : G, k • y = x := Quotient.eq''.1 h
  refine ⟨(k⁻¹ • ·), (hsmul k⁻¹) x, by simp [← hk], Filter.Eventually.of_forall fun z => ?_⟩
  exact Quotient.eq''.2 ⟨k⁻¹, rfl⟩

/-- The quotient of a `C^n` manifold by a free, properly discontinuous action of a group by
`C^n` maps is a `C^n` manifold (for Mathlib's charted space structure on the quotient). -/
theorem isManifold_orbitRelQuotient (hsmul : ∀ g : G, ContMDiff I I n (g • · : M → M)) :
    IsManifold I n (orbitRel.Quotient G M) :=
  IsLocalHomeomorph.isManifold_of_chartedSpaceOfRightInverse
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := M)).isCoveringMap.isLocalHomeomorph
    (Quotient.mk_surjective (s := orbitRel G M)).hasRightInverse.choose_spec rfl
    (exists_contMDiffAt_deck hsmul)

/-- The orbit projection of a free, properly discontinuous action by `C^n` maps is a local
diffeomorphism onto the quotient manifold. -/
theorem isLocalDiffeomorph_quotientMk (hsmul : ∀ g : G, ContMDiff I I n (g • · : M → M)) :
    IsLocalDiffeomorph I I n (Quotient.mk (orbitRel G M) : M → orbitRel.Quotient G M) :=
  IsLocalHomeomorph.isLocalDiffeomorph_of_chartedSpaceOfRightInverse
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := M)).isCoveringMap.isLocalHomeomorph
    (Quotient.mk_surjective (s := orbitRel G M)).hasRightInverse.choose_spec rfl
    (exists_contMDiffAt_deck hsmul)

end MulAction
