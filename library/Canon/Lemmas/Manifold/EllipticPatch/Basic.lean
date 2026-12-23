/-
Coordinate patches inside the unit cube and the reading of sections in them.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Canon.Lemmas.Analysis.EllipticTorus.Periodic

/-!
# Patches

A patch of an `n`-dimensional manifold is a smooth chart whose image lies in the open unit cube
of `Fin n → ℝ`, where the Fourier series of the torus take over.  Sections of a bundle are read
in a patch through a trivialisation, and functions on the cube supported in the image of the
patch are written back as sections.

## Main definitions

* `EllipticPatch.Patch`: the patch.
* `EllipticPatch.Patch.read`: a section in the patch, zero outside the image.
* `EllipticPatch.Patch.unread`: a function on the image as a section, zero outside the patch.

## Main results

* `EllipticPatch.exists_patch`: small patches around every point.
* `EllipticPatch.Patch.contDiff_read`, `EllipticPatch.Patch.contMDiff_unread`: smoothness.
* `EllipticPatch.Patch.read_unread`, `EllipticPatch.Patch.unread_read`: inverse to each other.
-/

open Bundle Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace EllipticPatch

/-- A smooth chart with image inside the open unit cube. -/
structure Patch (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] where
  /-- The chart. -/
  chart : OpenPartialHomeomorph M (Fin n → ℝ)
  /-- The chart is smooth. -/
  contMDiffOn_chart : ContMDiffOn (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ chart chart.source
  /-- The inverse of the chart is smooth. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) (𝓡 n) ∞ chart.symm chart.target
  /-- The image lies in the open unit cube. -/
  target_subset : chart.target ⊆ univ.pi fun _ => Ioo (0 : ℝ) 1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- There are patches around every point inside every neighbourhood of it. -/
theorem exists_patch [IsManifold (𝓡 n) ∞ M] (p : M) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ P : Patch n M, p ∈ P.chart.source ∧ P.chart.source ⊆ O := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) p
  set L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  set c : Fin n → ℝ := L (e p)
  set T : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    L.toHomeomorph.trans (Homeomorph.addRight (fun i => (1 / 2 : ℝ) - c i))
  obtain ⟨U, hUO, hU, hpU⟩ := mem_nhds_iff.1 hO
  set C : Set (Fin n → ℝ) := univ.pi fun _ => Ioo (0 : ℝ) 1
  have hC : IsOpen C := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  set f : OpenPartialHomeomorph M (Fin n → ℝ) := e.trans T.toOpenPartialHomeomorph
  set W : Set M := f.source ∩ f ⁻¹' C ∩ U
  have hW : IsOpen W := (f.isOpen_inter_preimage hC).inter hU
  have hf : ∀ x, f x = fun i => L (e x) i + (1 / 2 - c i) := fun x => rfl
  have hT : ContDiff ℝ ∞ (T : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
    L.contDiff.add contDiff_const
  have hT' : ContDiff ℝ ∞ (T.symm : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    L.symm.contDiff.comp (contDiff_id.add contDiff_const)
  refine ⟨⟨f.restrOpen W hW, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ((hT.contMDiff.comp_contMDiffOn (contMDiffOn_chart (x := p))).mono fun x hx =>
      hx.1.1)
  · refine ((contMDiffOn_chart_symm (x := p)).comp hT'.contMDiff.contMDiffOn
      (fun y hy => ?_)).mono fun y hy => hy.1
    exact hy.2
  · intro y hy
    have hy' := (f.restrOpen W hW).map_target hy
    have := hy'.2.1.2
    rwa [mem_preimage, show f ((f.restrOpen W hW).symm y) = y from
      (f.restrOpen W hW).right_inv hy] at this
  · refine ⟨⟨mem_chart_source _ p, mem_univ _⟩, ⟨⟨mem_chart_source _ p, mem_univ _⟩, ?_⟩, hpU⟩
    simp only [C, mem_preimage, mem_univ_pi, mem_Ioo, hf, c]
    intro i
    norm_num
  · exact fun x hx => hUO hx.2.2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
  (P : Patch n M)

/-- A section read in the patch, zero outside its image. -/
def Patch.read (s : ∀ x, V x) : (Fin n → ℝ) → F :=
  P.chart.target.indicator fun y => (e (TotalSpace.mk' F (P.chart.symm y) (s (P.chart.symm y)))).2

/-- A function on the image of the patch as a section, zero outside the patch. -/
def Patch.unread (v : (Fin n → ℝ) → F) (x : M) : V x :=
  haveI := Classical.dec (x ∈ P.chart.source)
  if x ∈ P.chart.source then e.symm x (v (P.chart x)) else 0

variable {e P}

omit [NormedSpace ℝ F] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] [MemTrivializationAtlas e] in
/-- The reading at a point of the image. -/
theorem Patch.read_of_mem (s : ∀ x, V x) {y : Fin n → ℝ} (hy : y ∈ P.chart.target) :
    P.read e s y = (e (TotalSpace.mk' F (P.chart.symm y) (s (P.chart.symm y)))).2 :=
  indicator_of_mem hy _

omit [NormedSpace ℝ F] [∀ x, TopologicalSpace (V x)]
  [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] [MemTrivializationAtlas e] in
/-- The written section at a point of the patch. -/
theorem Patch.unread_of_mem (v : (Fin n → ℝ) → F) {x : M} (hx : x ∈ P.chart.source) :
    P.unread e v x = e.symm x (v (P.chart x)) := by
  simp [Patch.unread, hx]

omit [NormedSpace ℝ F] [∀ x, TopologicalSpace (V x)]
  [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] [MemTrivializationAtlas e] in
/-- The written section vanishes outside the patch. -/
theorem Patch.unread_of_notMem (v : (Fin n → ℝ) → F) {x : M} (hx : x ∉ P.chart.source) :
    P.unread e v x = 0 := by
  simp [Patch.unread, hx]

omit [NormedSpace ℝ F] [∀ x, TopologicalSpace (V x)]
  [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] [MemTrivializationAtlas e] in
/-- Reading what was written gives the function on the image. -/
theorem Patch.read_unread (he : P.chart.source ⊆ e.baseSet) (v : (Fin n → ℝ) → F)
    {y : Fin n → ℝ} (hy : y ∈ P.chart.target) : P.read e (P.unread e v) y = v y := by
  have hx := P.chart.map_target hy
  rw [P.read_of_mem _ hy, P.unread_of_mem v hx, e.apply_mk_symm (he hx), P.chart.right_inv hy]

omit [NormedSpace ℝ F] [∀ x, TopologicalSpace (V x)]
  [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] [MemTrivializationAtlas e] in
/-- Writing what was read gives the section on the patch. -/
theorem Patch.unread_read (he : P.chart.source ⊆ e.baseSet) (s : ∀ x, V x) {x : M}
    (hx : x ∈ P.chart.source) : P.unread e (P.read e s) x = s x := by
  rw [P.unread_of_mem _ hx, P.read_of_mem s (P.chart.map_source hx), P.chart.left_inv hx,
    e.symm_apply_apply_mk (he hx)]

/-- The reading of a smooth section is smooth on the image. -/
theorem Patch.contDiffOn_read (he : P.chart.source ⊆ e.baseSet) {s : ∀ x, V x}
    (hs : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F x (s x)) :
    ContDiffOn ℝ ∞ (P.read e s) P.chart.target := by
  have h1 : ContMDiffOn (𝓡 n) 𝓘(ℝ, F) ∞ (fun x => (e (TotalSpace.mk' F x (s x))).2)
      e.baseSet := (e.contMDiffOn_section_iff (IB := 𝓡 n) e.open_baseSet subset_rfl).1
        hs.contMDiffOn
  refine (contMDiffOn_iff_contDiffOn.1 ((h1.comp P.contMDiffOn_symm
    fun y hy => he (P.chart.map_target hy)))).congr fun y hy => ?_
  exact P.read_of_mem s hy

omit [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [MemTrivializationAtlas e]
  [NormedSpace ℝ F] in
/-- A function on `Fin n → ℝ` with compact support in the image is zero near each point outside
the image. -/
theorem Patch.eventually_eq_zero_of_notMem {v : (Fin n → ℝ) → F}
    (hc : HasCompactSupport v) (hv : tsupport v ⊆ P.chart.target) {x : M} [T2Space M]
    (hx : x ∉ P.chart.symm '' tsupport v) :
    ∀ᶠ x' in 𝓝 x, x' ∈ P.chart.source → v (P.chart x') = 0 := by
  have hcl : IsClosed (P.chart.symm '' tsupport v) :=
    ((hc.image_of_continuousOn (P.chart.continuousOn_symm.mono hv))).isClosed
  filter_upwards [hcl.isOpen_compl.mem_nhds hx] with x' hx' hs
  by_contra h
  exact hx' ⟨P.chart x', subset_tsupport v h, P.chart.left_inv hs⟩

/-- A smooth function with compact support in the image is a smooth section. -/
theorem Patch.contMDiff_unread [T2Space M] (he : P.chart.source ⊆ e.baseSet)
    {v : (Fin n → ℝ) → F} (hd : ContDiffOn ℝ ∞ v P.chart.target) (hc : HasCompactSupport v)
    (hv : tsupport v ⊆ P.chart.target) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F x (P.unread e v x) := by
  intro x
  by_cases hx : x ∈ P.chart.source
  · rw [e.contMDiffAt_section_iff (he hx)]
    refine ((hd.contMDiffOn.comp P.contMDiffOn_chart fun x' hx' => P.chart.map_source hx').contMDiffAt
      (P.chart.open_source.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [P.chart.open_source.mem_nhds hx] with x' hx'
    rw [P.unread_of_mem v hx', e.apply_mk_symm (he hx'), Function.comp_apply]
  · have hx' : x ∉ P.chart.symm '' tsupport v := by
      rintro ⟨y, hy, rfl⟩
      exact hx (P.chart.map_target (hv hy))
    set b := trivializationAt F V x
    rw [b.contMDiffAt_section_iff (mem_baseSet_trivializationAt F V x)]
    refine (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [Patch.eventually_eq_zero_of_notMem hc hv hx',
      b.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x)] with x' h hb
    have h0 : P.unread e v x' = 0 := by
      by_cases hs : x' ∈ P.chart.source
      · rw [P.unread_of_mem v hs, h hs, ← e.symmL_apply (R := ℝ) (he hs), map_zero]
      · exact P.unread_of_notMem v hs
    rw [h0]
    exact (b.linear ℝ hb).map_zero

/-- The reading of a smooth section vanishing near the complement of a compact part of the patch
is smooth on the whole space. -/
theorem Patch.contDiff_read [T2Space M] (he : P.chart.source ⊆ e.baseSet) {s : ∀ x, V x}
    (hs : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F x (s x))
    {K : Set M} (hK : IsCompact K) (hKP : K ⊆ P.chart.source) (h0 : ∀ x, x ∉ K → s x = 0) :
    ContDiff ℝ ∞ (P.read e s) ∧ HasCompactSupport (P.read e s) ∧
      tsupport (P.read e s) ⊆ P.chart '' K := by
  have hKi : IsCompact (P.chart '' K) := hK.image_of_continuousOn (P.chart.continuousOn.mono hKP)
  have hsub : support (P.read e s) ⊆ P.chart '' K := by
    intro y hy
    by_cases hyt : y ∈ P.chart.target
    · by_contra hn
      refine hy ?_
      have hnK : P.chart.symm y ∉ K := fun h => hn ⟨_, h, P.chart.right_inv hyt⟩
      rw [P.read_of_mem s hyt, h0 _ hnK]
      exact (e.linear ℝ (he (P.chart.map_target hyt))).map_zero
    · exact absurd (indicator_of_notMem hyt _) hy
  have hts : tsupport (P.read e s) ⊆ P.chart '' K := closure_minimal hsub hKi.isClosed
  refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, hKi.of_isClosed_subset isClosed_closure hts,
    hts⟩
  by_cases hy : y ∈ P.chart '' K
  · obtain ⟨x, hx, rfl⟩ := hy
    exact (P.contDiffOn_read he hs).contDiffAt
      (P.chart.open_target.mem_nhds (P.chart.map_source (hKP hx)))
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [hKi.isClosed.isOpen_compl.mem_nhds hy] with y' hy'
    exact notMem_support.1 fun h => hy' (hsub h)

end EllipticPatch
