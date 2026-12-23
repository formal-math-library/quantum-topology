import Canon.Lemmas.Port.Skein.FramedLinkIsotopy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.Port.Notions.Skein.SkeinModule.Map
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Algebra.Ring.Periodic

/-!
# Isotopies supported in an embedded copy of a vector space

A family of self-maps of a vector space that fixes the complement of a compact set extends by the
identity along an open embedding into a manifold. The extension moves framed links by
isotopy, in steps that rest outside the copy.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Port

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {φ : V → M}

omit [IsManifold I ∞ M] in
/-- A smooth open embedding with bijective differentials has a smooth inverse on its range. -/
lemma contMDiffAt_invFun (hφ : ContMDiff 𝓘(ℝ, V) I ∞ φ) (hemb : Topology.IsOpenEmbedding φ)
    {q : V} (hbij : Bijective (mfderiv 𝓘(ℝ, V) I φ q)) :
    ContMDiffAt I 𝓘(ℝ, V) ∞ (invFun φ) (φ q) := by
  set e := extChartAt I (φ q) with he
  have hh : ContDiffAt ℝ ∞ (e ∘ φ) q :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt (x := φ q)).comp q (hφ q))
  have hd : mfderiv 𝓘(ℝ, V) I φ q = fderiv ℝ (e ∘ φ) q := by
    rw [((hφ q).mdifferentiableAt (by simp)).mfderiv]
    simp [writtenInExtChartAt, he]
    rfl
  let L : V ≃L[ℝ] E := (LinearEquiv.ofBijective (fderiv ℝ (e ∘ φ) q).toLinearMap
    (by rw [hd] at hbij; exact hbij)).toContinuousLinearEquiv
  have hL : HasFDerivAt (e ∘ φ) (L : V →L[ℝ] E) q := (hh.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ((hh.to_localInverse hL hn).contMDiffAt.comp (φ q)
      contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  rw [← hemb.map_nhds_eq, EventuallyEq, eventually_map]
  filter_upwards [(hh.hasStrictFDerivAt' hL hn).eventually_left_inverse] with y hy
  rw [Function.leftInverse_invFun hemb.injective y]
  exact hy.symm

variable [T2Space M]

/-- The extension by the identity of a self-map along a map, `φ ∘ f ∘ φ⁻¹` on the range. -/
def extendById (φ : V → M) (f : V → V) : M → M := extend φ (φ ∘ f) id

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup V] in
lemma extendById_apply (hφ : Injective φ) (f : V → V) (q : V) :
    extendById φ f (φ q) = φ (f q) := hφ.extend_apply _ _ q

section Family

variable (hφ : ContMDiff 𝓘(ℝ, V) I ∞ φ) (hemb : Topology.IsOpenEmbedding φ)
  (hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, V) I φ q)) {g : ℝ → V → V}
  (hg : ContDiff ℝ ∞ fun p : ℝ × V => g p.1 p.2) {C : Set V} (hC : IsCompact C)
  (hgC : ∀ s q, q ∉ C → g s q = q)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [T2Space M] in
include hemb hgC in
lemma extendById_of_notMem {s : ℝ} {x : M} (hx : x ∉ φ '' C) : extendById φ (g s) x = x := by
  by_cases h : x ∈ range φ
  · obtain ⟨q, rfl⟩ := h
    rw [extendById_apply hemb.injective, hgC s q fun h => hx ⟨q, h, rfl⟩]
  · exact extend_apply' _ _ _ h

omit [IsManifold I ∞ M] in
include hφ hemb hbij hg hC hgC in
lemma contMDiff_extendById :
    ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => extendById φ (g p.1) p.2 := by
  rintro ⟨s, x⟩
  by_cases h : x ∈ range φ
  · obtain ⟨q, rfl⟩ := h
    have hi : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × V) ∞ (fun p : ℝ × M => (p.1, invFun φ p.2))
        (s, φ q) := contMDiffAt_fst.prodMk_space
      ((contMDiffAt_invFun hφ hemb (hbij q)).comp (f := fun p : ℝ × M => p.2) (s, φ q)
        contMDiffAt_snd)
    refine ((hφ _).comp _ (hg.contMDiff.contMDiffAt.comp _ hi)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually_mem
      (hemb.isOpen_range.mem_nhds ⟨q, rfl⟩)] with p hp
    obtain ⟨y, hy⟩ := hp
    show extendById φ (g p.1) p.2 = φ (g p.1 (invFun φ p.2))
    rw [← hy, extendById_apply hemb.injective, leftInverse_invFun hemb.injective y]
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually_mem
      ((hC.image hemb.continuous).isClosed.isOpen_compl.mem_nhds
        (fun h' => h (image_subset_range φ C h') : x ∈ (φ '' C)ᶜ))] with p hp
    exact extendById_of_notMem hemb hgC hp

end Family

end Port
