import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EuclideanDegree

/-!
# Degrees of chains at the points of a space with oriented charts

A set of charts whose changes preserve orientation gives each cycle of the dimension modulo the
chains missing a point of a chart a degree there. Small closed balls of charts at interior and at
boundary points are exact in the degrees other than the dimension, and a small half-ball at a
boundary point is exact in the dimension as well.
-/

noncomputable section

open Metric Set Module Filter
open scoped Topology

namespace Canon

variable {M : Type} [TopologicalSpace M] {m : ℕ}

/-- A chart as a continuous map on its domain. -/
def chartMapOn {H : Type} [TopologicalSpace H] (φ : OpenPartialHomeomorph M H) : C(φ.source, H) :=
  ⟨fun p ↦ φ p, φ.continuousOn.comp_continuous continuous_subtype_val fun p ↦ p.2⟩

/-- A null chain modulo the chains missing a set is a cycle modulo them. -/
theorem IsNullAway.isCycleAway {n : ℕ} {A : Set M} {z : singularChains M n}
    (h : IsNullAway A z) : IsCycleAway A z := by
  cases n with
  | zero => exact isCycleAway_zero _
  | succ n =>
    obtain ⟨a, ha⟩ := h
    refine isCycleAway_succ.2 ?_
    have := singularBoundary_mem_chainsWithin ha
    rwa [map_sub, singularBoundary_boundary, sub_zero] at this

/-- A compact set inside a chart is exact in a degree as soon as its image is. -/
theorem isNullAway_of_chartMapOn [T2Space M] {H : Type} [TopologicalSpace H] [T2Space H]
    (φ : OpenPartialHomeomorph M H) {A : Set M} (hA : IsCompact A) (hAs : A ⊆ φ.source) {i : ℕ}
    {z : singularChains M i} (hz : IsCycleAway A z)
    (key : ∀ c : singularChains H i, IsCycleAway (φ '' A) c → IsNullAway (φ '' A) c) :
    IsNullAway A z := by
  let e : C(φ.source, φ.target) := φ.toHomeomorphSourceTarget
  let g : C(φ.target, φ.source) := φ.toHomeomorphSourceTarget.symm
  obtain ⟨c, hc, hzc⟩ := exists_pushChain_isNullAway_sub (U := φ.source) hA.isClosed
    (by rwa [φ.open_source.interior_eq]) hz
  have hA' : IsCompact (φ '' A) := hA.image_of_continuousOn (φ.continuousOn.mono hAs)
  have hA't : φ '' A ⊆ φ.target := image_subset_iff.2 fun y hy ↦ φ.map_source (hAs hy)
  have hmaps : MapsTo (chartMapOn φ) ((Subtype.val : φ.source → M) ⁻¹' A)ᶜ (φ '' A)ᶜ := by
    rintro p hp ⟨q, hq, hqp⟩
    exact hp (show (p : M) ∈ A from φ.injOn (hAs hq) p.2 hqp ▸ hq)
  have hnull := key _ (IsCycleAway.pushChain (B := φ '' A) (chartMapOn φ) hmaps hc)
  rw [show chartMapOn φ = (subtypeInclusion φ.target).comp e from rfl, pushChain_comp] at hnull
  have hback : IsNullAway ((Subtype.val : φ.target → H) ⁻¹' (φ '' A)) (pushChain e i c) :=
    IsNullAway.of_pushChain hA'.isClosed (by rwa [φ.open_target.interior_eq])
      (IsCycleAway.pushChain (B := (Subtype.val : φ.target → H) ⁻¹' (φ '' A)) e
        (fun p hp ↦ hmaps hp) hc) hnull
  have hpull := IsNullAway.pushChain (B := (Subtype.val : φ.source → M) ⁻¹' A) g
    (fun p hp hgp ↦ hp (show (p : H) ∈ φ '' A from ⟨_, hgp, φ.right_inv p.2⟩)) hback
  rw [← pushChain_comp, show g.comp e = ContinuousMap.id _ from
    ContinuousMap.ext φ.toHomeomorphSourceTarget.symm_apply_apply, pushChain_id] at hpull
  have := hzc.add (IsNullAway.pushChain (B := A) (subtypeInclusion φ.source) (fun p hp ↦ hp) hpull)
  rwa [sub_add_cancel] at this

/-- `z` has degree `k` at `y` in the chart: modulo the chains missing `y` it comes from a chain of
the chart of that degree. -/
def HasChartDegree (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1)))) (y : M)
    (z : singularChains M (m + 1)) (k : ℤ) : Prop :=
  ∃ c : singularChains φ.source (m + 1), IsCycleAway ((Subtype.val : φ.source → M) ⁻¹' {y}) c ∧
    IsNullAway {y} (z - pushChain (subtypeInclusion φ.source) (m + 1) c) ∧
    degreeAt (φ y) (pushChain (chartMapOn φ) (m + 1) c) = k

/-- A set of charts whose changes of coordinates preserve orientation. -/
def ChangesPreserveOrientation
    (𝒜 : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1))))) : Prop :=
  ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, ∀ x ∈ e.source ∩ e'.source, IsOrientationPreservingAt (e' ∘ e.symm) (e x)

open Classical in
/-- The degree at a point of a cycle modulo the chains missing it, read in any of the charts, and
zero where there is none. -/
def atlasDegree (𝒜 : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1))))) (y : M)
    (z : singularChains M (m + 1)) : ℤ :=
  if h : ∃ k, ∃ e ∈ 𝒜, y ∈ e.source ∧ HasChartDegree e y z k then h.choose else 0

variable {𝒜 : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1))))}
  {φ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1)))} {y : M}
  {z z' : singularChains M (m + 1)} {k k' : ℤ}

/-- The coordinates of a chart take other points of its domain to other values. -/
theorem mapsTo_chartMapOn (hy : y ∈ φ.source) :
    MapsTo (chartMapOn φ) ((Subtype.val : φ.source → M) ⁻¹' {y})ᶜ {φ y}ᶜ :=
  fun p hp h ↦ hp (φ.injOn p.2 hy h)

/-- The chart of a chain of the chart may be shrunk without changing its degree. -/
theorem degreeAt_chartMapOn_eq [T2Space M] (hy : y ∈ φ.source) {W : Set M} (hW : W ⊆ φ.source)
    {c : singularChains φ.source (m + 1)}
    (hc : IsCycleAway ((Subtype.val : φ.source → M) ⁻¹' {y}) c) {w : singularChains W (m + 1)}
    (hw : IsCycleAway ((Subtype.val : W → M) ⁻¹' {y}) w)
    (hcw : IsNullAway {y} (pushChain (subtypeInclusion φ.source) (m + 1) c -
      pushChain (subtypeInclusion W) (m + 1) w)) :
    degreeAt (φ y) (pushChain (chartMapOn φ) (m + 1) c) =
      degreeAt (φ y) (pushChain ((chartMapOn φ).comp
        (⟨inclusion hW, continuous_inclusion hW⟩ : C(W, φ.source))) (m + 1) w) := by
  let ι : C(W, φ.source) := ⟨inclusion hW, continuous_inclusion hW⟩
  have hιw : IsCycleAway ((Subtype.val : φ.source → M) ⁻¹' {y}) (pushChain ι (m + 1) w) :=
    IsCycleAway.pushChain (B := (Subtype.val : φ.source → M) ⁻¹' {y}) ι (fun p hp ↦ hp) hw
  obtain ⟨d, hd⟩ : ∃ d, d = c - pushChain ι (m + 1) w := ⟨_, rfl⟩
  have hdc : IsCycleAway ((Subtype.val : φ.source → M) ⁻¹' {y}) d := hd ▸ hc.sub hιw
  have hdn : IsNullAway {y} (pushChain (subtypeInclusion φ.source) (m + 1) d) := by
    rw [hd, map_sub, ← pushChain_comp]
    exact hcw
  have hnull := IsNullAway.pushChain (B := {φ y}) (chartMapOn φ) (mapsTo_chartMapOn hy)
    (IsNullAway.of_pushChain isClosed_singleton
      (singleton_subset_iff.2 (by rwa [φ.open_source.interior_eq])) hdc hdn)
  have h0 := degreeAt_eq_zero_of_isNullAway hnull
  have hfd := IsCycleAway.pushChain (B := {φ y}) (chartMapOn φ) (mapsTo_chartMapOn hy) hdc
  have hfw := IsCycleAway.pushChain (B := {φ y}) (chartMapOn φ) (mapsTo_chartMapOn hy) hιw
  rw [show c = d + pushChain ι (m + 1) w by rw [hd, sub_add_cancel], map_add,
    degreeAt_add hfd hfw, h0, zero_add, ← pushChain_comp]

/-- In two charts with orientation preserving change of coordinates the degrees agree. -/
theorem HasChartDegree.eq [T2Space M] (hyφ : y ∈ φ.source) (hyψ : y ∈ ψ.source)
    (hor : IsOrientationPreservingAt (ψ ∘ φ.symm) (φ y)) (h : HasChartDegree φ y z k)
    (h' : HasChartDegree ψ y z k') : k = k' := by
  obtain ⟨c, hc, hzc, rfl⟩ := h
  obtain ⟨c', hc', hzc', rfl⟩ := h'
  let W : Set M := φ.source ∩ ψ.source
  have hW : IsOpen W := φ.open_source.inter ψ.open_source
  have hzy : IsCycleAway {y} z := by
    have h1 := hzc.isCycleAway
    have h2 : IsCycleAway {y} (pushChain (subtypeInclusion φ.source) (m + 1) c) :=
      IsCycleAway.pushChain (B := {y}) (subtypeInclusion φ.source) (fun p hp ↦ hp) hc
    rw [IsCycleAway] at h1 h2 ⊢
    rw [map_sub] at h1
    simpa using add_mem h1 h2
  obtain ⟨w, hw, hzw⟩ := exists_pushChain_isNullAway_sub (U := W) isClosed_singleton
    (singleton_subset_iff.2 (by rw [hW.interior_eq]; exact ⟨hyφ, hyψ⟩)) hzy
  rw [degreeAt_chartMapOn_eq hyφ inter_subset_left hc hw (by simpa using hzw.sub hzc),
    degreeAt_chartMapOn_eq hyψ inter_subset_right hc' hw (by simpa using hzw.sub hzc')]
  let t := φ.symm.trans ψ
  let U : Set (EuclideanSpace ℝ (Fin (m + 1))) := t.source
  let j : C(W, U) := ⟨fun p ↦ ⟨φ p.1, φ.map_source p.2.1, show φ.symm (φ p.1) ∈ ψ.source by
      rw [φ.left_inv p.2.1]; exact p.2.2⟩,
    (φ.continuousOn.comp_continuous continuous_subtype_val fun p ↦ p.2.1).subtype_mk _⟩
  have ha : φ y ∈ U := (j ⟨y, hyφ, hyψ⟩).2
  have hjw : IsCycleAway ((Subtype.val : U → _) ⁻¹' {φ y}) (pushChain j (m + 1) w) :=
    IsCycleAway.pushChain (B := (Subtype.val : U → _) ⁻¹' {φ y}) j
      (fun p hp hjp ↦ hp (φ.injOn p.2.1 hyφ hjp)) hw
  have key := degreeAt_map_eq t.open_source ha (chartMapOn t)
    (fun p q hpq ↦ Subtype.ext (t.injOn p.2 q.2 hpq)) (f := ψ ∘ φ.symm) (fun p ↦ rfl) hor hjw
  rw [← pushChain_comp, ← pushChain_comp, Function.comp_apply, φ.left_inv hyφ] at key
  refine key.symm.trans ?_
  refine congrArg (fun F ↦ degreeAt (ψ y) (pushChain F (m + 1) w)) (ContinuousMap.ext fun p ↦ ?_)
  exact congrArg ψ (φ.left_inv p.2.1)

/-- The degree is the one of any chart. -/
theorem atlasDegree_eq [T2Space M] (h : ChangesPreserveOrientation 𝒜) (he : φ ∈ 𝒜)
    (hy : y ∈ φ.source) (hk : HasChartDegree φ y z k) : atlasDegree 𝒜 y z = k := by
  have hex : ∃ k, ∃ e ∈ 𝒜, y ∈ e.source ∧ HasChartDegree e y z k := ⟨k, φ, he, hy, hk⟩
  rw [atlasDegree, dif_pos hex]
  obtain ⟨e, he', hy', hk'⟩ := hex.choose_spec
  exact (hk.eq hy hy' (h φ he e he' y ⟨hy, hy'⟩) hk').symm

/-- Every cycle modulo the chains missing a point of a chart has a degree there. -/
theorem exists_hasChartDegree [T2Space M] (hy : y ∈ φ.source) (hz : IsCycleAway {y} z) :
    ∃ k, HasChartDegree φ y z k := by
  obtain ⟨c, hc, hzc⟩ := exists_pushChain_isNullAway_sub (U := φ.source) isClosed_singleton
    (singleton_subset_iff.2 (by rwa [φ.open_source.interior_eq])) hz
  exact ⟨_, c, hc, hzc, rfl⟩

/-- A chain null away from a point has degree zero there. -/
theorem atlasDegree_eq_zero_of_isNullAway [T2Space M] (h : ChangesPreserveOrientation 𝒜)
    (he : φ ∈ 𝒜) (hy : y ∈ φ.source) (hz : IsNullAway {y} z) : atlasDegree 𝒜 y z = 0 := by
  refine atlasDegree_eq h he hy ⟨0, ?_, by rwa [map_zero, sub_zero], ?_⟩
  · rw [IsCycleAway, map_zero]
    exact zero_mem _
  · rw [map_zero]
    exact degreeAt_eq_zero_of_isNullAway (isNullAway_of_mem (zero_mem _))

/-- The degree is additive. -/
theorem atlasDegree_add [T2Space M] (h : ChangesPreserveOrientation 𝒜) (he : φ ∈ 𝒜)
    (hy : y ∈ φ.source) (hz : IsCycleAway {y} z) (hz' : IsCycleAway {y} z') :
    atlasDegree 𝒜 y (z + z') = atlasDegree 𝒜 y z + atlasDegree 𝒜 y z' := by
  obtain ⟨k, hk⟩ := exists_hasChartDegree hy hz
  obtain ⟨k', hk'⟩ := exists_hasChartDegree hy hz'
  rw [atlasDegree_eq h he hy hk, atlasDegree_eq h he hy hk']
  obtain ⟨c, hc, hzc, rfl⟩ := hk
  obtain ⟨c', hc', hzc', rfl⟩ := hk'
  refine atlasDegree_eq h he hy ⟨c + c', ?_, ?_, ?_⟩
  · rw [IsCycleAway, map_add]
    exact add_mem hc hc'
  · rw [map_add, add_sub_add_comm]
    exact hzc.add hzc'
  · rw [map_add]
    exact degreeAt_add (IsCycleAway.pushChain (B := {φ y}) (chartMapOn φ) (mapsTo_chartMapOn hy) hc)
      (IsCycleAway.pushChain (B := {φ y}) (chartMapOn φ) (mapsTo_chartMapOn hy) hc')

/-- The degree is compatible with multiples. -/
theorem atlasDegree_zsmul [T2Space M] (h : ChangesPreserveOrientation 𝒜) (he : φ ∈ 𝒜)
    (hy : y ∈ φ.source) (hz : IsCycleAway {y} z) (l : ℤ) :
    atlasDegree 𝒜 y (l • z) = l * atlasDegree 𝒜 y z := by
  obtain ⟨k, hk⟩ := exists_hasChartDegree hy hz
  rw [atlasDegree_eq h he hy hk]
  obtain ⟨c, hc, hzc, rfl⟩ := hk
  refine atlasDegree_eq h he hy ⟨l • c, hc.zsmul l, ?_, ?_⟩
  · rw [map_zsmul, ← zsmul_sub]
    exact hzc.zsmul l
  · rw [map_zsmul]
    exact degreeAt_zsmul
      (IsCycleAway.pushChain (B := {φ y}) (chartMapOn φ) (mapsTo_chartMapOn hy) hc) l

/-- A cycle whose multiples are all cycles modulo the chains missing a point has degree `±1`
there. -/
theorem natAbs_atlasDegree_eq_one [T2Space M] (h : ChangesPreserveOrientation 𝒜) (he : φ ∈ 𝒜)
    (hy : y ∈ φ.source) {σ : singularChains M (m + 1)} (hσ : IsCycleAway {y} σ)
    (hgen : ∀ z, IsCycleAway {y} z → ∃ k : ℤ, IsNullAway {y} (z - k • σ)) :
    (atlasDegree 𝒜 y σ).natAbs = 1 := by
  obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source hy))
  obtain ⟨g, hgs, hgc, hg1, -⟩ := exists_degreeAt_eq_one (φ y) hr
  obtain ⟨g', hg'⟩ := exists_pushChain_eq (chainsWithin_mono hrt hgs)
  let e : C(φ.target, φ.source) := φ.toHomeomorphSourceTarget.symm
  have hg'c : IsCycleAway ((Subtype.val : φ.target → _) ⁻¹' {φ y}) g' := by
    rw [isCycleAway_succ] at hgc ⊢
    rw [← hg', ← pushChain_singularBoundary] at hgc
    have := chainRestriction_mem_preimage (U := φ.target) hgc
    rwa [chainRestriction_pushChain, preimage_compl] at this
  have hc : IsCycleAway ((Subtype.val : φ.source → M) ⁻¹' {y}) (pushChain e (m + 1) g') :=
    IsCycleAway.pushChain (B := (Subtype.val : φ.source → M) ⁻¹' {y}) e (fun p hp hpy ↦ hp (by
      show (p : EuclideanSpace ℝ (Fin (m + 1))) = φ y
      rw [← φ.right_inv p.2]
      exact congrArg φ hpy)) hg'c
  obtain ⟨z, hzdef⟩ : ∃ z, z = pushChain (subtypeInclusion φ.source) (m + 1)
    (pushChain e (m + 1) g') := ⟨_, rfl⟩
  have h1 : atlasDegree 𝒜 y z = 1 := by
    refine atlasDegree_eq h he hy ⟨_, hc, ?_, ?_⟩
    · rw [hzdef, sub_self]
      exact isNullAway_of_mem (zero_mem _)
    · rw [← pushChain_comp, show (chartMapOn φ).comp e = subtypeInclusion φ.target from
        ContinuousMap.ext fun p ↦ φ.right_inv p.2, hg']
      exact hg1
  have hzc : IsCycleAway {y} z :=
    hzdef ▸ IsCycleAway.pushChain (B := {y}) (subtypeInclusion φ.source) (fun p hp ↦ hp) hc
  obtain ⟨l, hl⟩ := hgen z hzc
  have h0 := atlasDegree_eq_zero_of_isNullAway h he hy hl
  rw [sub_eq_add_neg, ← neg_zsmul, atlasDegree_add h he hy hzc (hσ.zsmul _),
    atlasDegree_zsmul h he hy hσ, h1] at h0
  exact Int.isUnit_iff_natAbs_eq.1 (IsUnit.of_mul_eq_one l (by linarith))

/-- A homeomorphism that carries the charts to charts keeps the degree. -/
theorem atlasDegree_pushChain [T2Space M] (h : ChangesPreserveOrientation 𝒜) (he : φ ∈ 𝒜)
    (hy : y ∈ φ.source) (g : M ≃ₜ M)
    (hg : ∀ e ∈ 𝒜, g.symm.toOpenPartialHomeomorph.trans e ∈ 𝒜) (hz : IsCycleAway {y} z) :
    atlasDegree 𝒜 (g y) (pushChain (g : C(M, M)) (m + 1) z) = atlasDegree 𝒜 y z := by
  obtain ⟨k, hk⟩ := exists_hasChartDegree hy hz
  rw [atlasDegree_eq h he hy hk]
  obtain ⟨c, hc, hzc, rfl⟩ := hk
  let ψ := g.symm.toOpenPartialHomeomorph.trans φ
  have hsrc : ∀ p : M, p ∈ φ.source → g p ∈ ψ.source := fun p hp ↦
    ⟨trivial, show g.symm (g p) ∈ φ.source by rwa [g.symm_apply_apply]⟩
  let γ : C(φ.source, ψ.source) :=
    ⟨fun p ↦ ⟨g p, hsrc p p.2⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine atlasDegree_eq h (hg φ he) (hsrc y hy) ⟨pushChain γ (m + 1) c, ?_, ?_, ?_⟩
  · exact IsCycleAway.pushChain (B := (Subtype.val : ψ.source → M) ⁻¹' {g y}) γ
      (fun p hp hpy ↦ hp (g.injective hpy)) hc
  · rw [← pushChain_comp, show (subtypeInclusion ψ.source).comp γ =
      (g : C(M, M)).comp (subtypeInclusion φ.source) from rfl, pushChain_comp, ← map_sub]
    exact IsNullAway.pushChain (B := {g y}) (g : C(M, M))
      (fun p hp hpy ↦ hp (g.injective hpy)) hzc
  · rw [← pushChain_comp, show (chartMapOn ψ).comp γ = chartMapOn φ from
      ContinuousMap.ext fun p ↦ congrArg φ (g.symm_apply_apply p.1),
      show ψ (g y) = φ y from congrArg φ (g.symm_apply_apply y)]

/-- Around a point of a chart there is an arbitrarily small compact neighbourhood that is exact
outside the dimension and on which the degree of the cycles modulo the chains missing it is
constant. -/
theorem exists_nhds_atlasDegree_eq [T2Space M] (h : ChangesPreserveOrientation 𝒜) (he : φ ∈ 𝒜)
    {x : M} (hx : x ∈ φ.source) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ A, IsCompact A ∧ A ∈ 𝓝 x ∧ A ⊆ φ.source ∧ A ⊆ U ∧
      (∀ i, i ≠ m → ∀ z : singularChains M (i + 1), IsCycleAway A z → IsNullAway A z) ∧
      ∀ z, IsCycleAway A z → ∀ y ∈ A, ∀ y' ∈ A, atlasDegree 𝒜 y z = atlasDegree 𝒜 y' z := by
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
    (φ.open_target.mem_nhds (φ.map_source hx)) (show φ.symm ⁻¹' U ∈ 𝓝 (φ x) from
      (φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds (by rwa [φ.left_inv hx])))
  obtain ⟨hrt, hrU⟩ := subset_inter_iff.1 hrU
  set K := closedBall (φ x) r
  let A : Set M := φ.symm '' K
  have hA : IsCompact A :=
    (isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hrt)
  have hAs : A ⊆ φ.source := image_subset_iff.2 fun p hp ↦ φ.map_target (hrt hp)
  have himage : φ '' A = K := φ.image_symm_image_of_subset_target hrt
  have hmem : ∀ p ∈ A, φ p ∈ K := fun p hp ↦ himage ▸ mem_image_of_mem φ hp
  refine ⟨A, hA, ?_, hAs, image_subset_iff.2 hrU,
    fun i hi z hz ↦ isNullAway_of_chartMapOn φ hA hAs hz fun c hc ↦ ?_,
    fun z hz y hy y' hy' ↦ ?_⟩
  · filter_upwards [φ.open_source.mem_nhds hx,
      (φ.continuousAt hx).preimage_mem_nhds (closedBall_mem_nhds _ hr)] with p hp hp'
    exact ⟨φ p, hp', φ.left_inv hp⟩
  · rw [himage] at hc ⊢
    exact isNullAway_of_convex_of_ne (by simp) (by simp [hi]) (convex_closedBall _ _)
      (isCompact_closedBall _ _) hc
  · obtain ⟨c, hc, hzc⟩ := exists_pushChain_isNullAway_sub (U := φ.source) hA.isClosed
      (by rwa [φ.open_source.interior_eq]) hz
    have key : ∀ p ∈ A, atlasDegree 𝒜 p z = degreeAt (φ p) (pushChain (chartMapOn φ) _ c) :=
      fun p hp ↦ atlasDegree_eq h he (hAs hp)
        ⟨c, hc.mono (preimage_mono (singleton_subset_iff.2 hp)),
          hzc.mono (singleton_subset_iff.2 hp), rfl⟩
    rw [key y hy, key y' hy']
    exact degreeAt_eq_of_convex (convex_closedBall _ _)
      (IsCycleAway.pushChain (B := K) (chartMapOn φ) (fun p hp hpK ↦ hp
        (show (p : M) ∈ A from ⟨φ p, hpK, φ.left_inv p.2⟩)) hc) (hmem y hy) (hmem y' hy')

/-- The reflection of Euclidean space onto the half-space. -/
def foldHalfSpace (n : ℕ) [NeZero n] : C(EuclideanSpace ℝ (Fin n), EuclideanHalfSpace n) :=
  ⟨fun v ↦ ⟨v + (|v 0| - v 0) • EuclideanSpace.single (0 : Fin n) (1 : ℝ), by simp⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

/-- The reflection keeps the distance to the points of the boundary hyperplane. -/
theorem dist_foldHalfSpace {n : ℕ} [NeZero n] {p : EuclideanSpace ℝ (Fin n)} (hp : p 0 = 0)
    (v : EuclideanSpace ℝ (Fin n)) : dist (foldHalfSpace n v).val p = dist v p := by
  simp only [EuclideanSpace.dist_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  rcases eq_or_ne i 0 with rfl | hi
  · simp [foldHalfSpace, hp]
  · simp [foldHalfSpace, hi]

/-- The reflection fixes the half-space. -/
theorem foldHalfSpace_comp_val (n : ℕ) [NeZero n] :
    (foldHalfSpace n).comp ⟨Subtype.val, continuous_subtype_val⟩ = ContinuousMap.id _ :=
  ContinuousMap.ext fun v ↦ Subtype.ext (by simp [foldHalfSpace, abs_of_nonneg v.2])

/-- Around a boundary point there is a compact neighbourhood that is exact in every positive
degree. -/
theorem exists_nhds_isNullAway_of_mem_manifoldBoundary [T2Space M]
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace (m + 1))) {x : M} (hxe : x ∈ e.source)
    (hx : x ∈ manifoldBoundary (m + 1) M) :
    ∃ A, IsCompact A ∧ A ∈ 𝓝 x ∧
      ∀ i, ∀ z : singularChains M (i + 1), IsCycleAway A z → IsNullAway A z := by
  have : T2Space (EuclideanHalfSpace (m + 1)) :=
    inferInstanceAs (T2Space {v : EuclideanSpace ℝ (Fin (m + 1)) // 0 ≤ v 0})
  set p : EuclideanSpace ℝ (Fin (m + 1)) := (e x).val
  have hp : p 0 = 0 := le_antisymm (not_lt.1 fun hpos ↦
    hx ((OpenPartialHomeomorph.mem_manifoldInterior_iff e hxe).2
      (mem_manifoldInterior_of_pos hpos))) (e x).2
  obtain ⟨V, hV, hVt⟩ := isOpen_induced_iff.1 e.open_target
  have hpV : p ∈ V := show e x ∈ Subtype.val ⁻¹' V from hVt ▸ e.map_source hxe
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hpV)
  let K : Set (EuclideanHalfSpace (m + 1)) := Subtype.val ⁻¹' closedBall p r
  have hKt : K ⊆ e.target := hVt ▸ preimage_mono hball
  have hK : IsCompact K := (isClosed_Ici.preimage
    (PiLp.continuous_apply 2 _ (0 : Fin (m + 1)))).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_closedBall _ _)
  let A : Set M := e.symm '' K
  have hA : IsCompact A := hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)
  have hAs : A ⊆ e.source := image_subset_iff.2 fun q hq ↦ e.map_target (hKt hq)
  refine ⟨A, hA, ?_, fun i z hz ↦ isNullAway_of_chartMapOn e hA hAs hz ?_⟩
  · filter_upwards [e.open_source.mem_nhds hxe, (e.continuousAt hxe).preimage_mem_nhds
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (closedBall_mem_nhds p hr))]
      with q hq hq'
    exact ⟨e q, hq', e.left_inv hq⟩
  rw [show e '' A = K from e.image_symm_image_of_subset_target hKt]
  intro c hc
  let ι : C(EuclideanHalfSpace (m + 1), EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hιc : IsCycleAway (closedBall p r) (pushChain ι (i + 1) c) :=
    IsCycleAway.pushChain (B := closedBall p r) ι (fun q hq ↦ hq) hc
  have hnull : IsNullAway (closedBall p r) (pushChain ι (i + 1) c) := by
    rcases eq_or_ne i m with rfl | hi
    · have hb : p - EuclideanSpace.single (0 : Fin (i + 1)) r ∈ closedBall p r := by
        simp [abs_of_pos hr]
      have h0 : degreeAt p (pushChain ι (i + 1) c) = 0 := by
        rw [degreeAt_eq_of_convex (convex_closedBall p r) hιc (mem_closedBall_self hr.le) hb]
        refine degreeAt_eq_zero_of_isNullAway (isNullAway_of_mem
          (pushChain_mem (B := {p - EuclideanSpace.single (0 : Fin (i + 1)) r}ᶜ) ι
            (fun q hq ↦ ?_) _))
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (i + 1)) ↦ v 0) hq
        simp [ι, hp] at h0
        linarith [q.2]
      exact (isNullAway_of_degreeAt_eq_zero
        (hιc.mono (singleton_subset_iff.2 (mem_closedBall_self hr.le))) h0).of_singleton
          (convex_closedBall _ _) (isCompact_closedBall _ _) (mem_closedBall_self hr.le) hιc
    · exact isNullAway_of_convex_of_ne (by simp) (by simp [hi]) (convex_closedBall _ _)
        (isCompact_closedBall _ _) hιc
  have hfold := IsNullAway.pushChain (B := K) (foldHalfSpace (m + 1)) (fun v hv hvK ↦ hv (by
    rw [mem_closedBall, ← dist_foldHalfSpace hp]
    exact hvK)) hnull
  rwa [← pushChain_comp, show (foldHalfSpace (m + 1)).comp ι = ContinuousMap.id _ from
    foldHalfSpace_comp_val _, pushChain_id] at hfold

end Canon

end
