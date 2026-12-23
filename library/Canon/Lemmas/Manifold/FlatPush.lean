/-
Changing flat charts: restriction, composition with diffeomorphisms, and pushes inside a chart.
-/
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Changing flat charts

A flat chart of a manifold, a partial diffeomorphism into `ℝⁿ`, is restricted to an open set or
composed with a diffeomorphism of the manifold, and a Lipschitz-small push of `ℝⁿ`, supported in a
compact subset of the target of a flat chart, gives a diffeomorphism of the manifold.

## Main definitions and results

* `Manifold.flatRestrict`, `Manifold.flatComp`: restriction and composition.
* `Manifold.exists_diffeomorph_flatPush`: the diffeomorphism given by a push.
-/

open scoped Manifold ContDiff Topology NNReal
open Set

noncomputable section

namespace Manifold

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] (Φ : PartialDiffeomorph I (𝓡 n) M (EuclideanSpace ℝ (Fin n)) ∞)

/-- The flat chart `Φ` on the open set `U`. -/
def flatRestrict {U : Set M} (hU : IsOpen U) :
    PartialDiffeomorph I (𝓡 n) M (EuclideanSpace ℝ (Fin n)) ∞ where
  toFun := Φ
  invFun := Φ.symm
  source := Φ.source ∩ U
  target := Φ.target ∩ Φ.symm ⁻¹' U
  map_source' q hq := ⟨Φ.map_source' hq.1, by
    show Φ.symm (Φ q) ∈ U
    rw [show Φ.symm (Φ q) = q from Φ.left_inv' hq.1]; exact hq.2⟩
  map_target' z hz := ⟨Φ.map_target' hz.1, hz.2⟩
  left_inv' q hq := Φ.left_inv' hq.1
  right_inv' z hz := Φ.right_inv' hz.1
  open_source := Φ.open_source.inter hU
  open_target := Φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_target hU
  contMDiffOn_toFun := Φ.contMDiffOn.mono inter_subset_left
  contMDiffOn_invFun := Φ.symm.contMDiffOn.mono inter_subset_left

/-- The flat chart `Φ` after the diffeomorphism `φ`. -/
def flatComp (φ : M ≃ₘ⟮I, I⟯ M) :
    PartialDiffeomorph I (𝓡 n) M (EuclideanSpace ℝ (Fin n)) ∞ where
  toFun q := Φ (φ q)
  invFun z := φ.symm (Φ.symm z)
  source := φ ⁻¹' Φ.source
  target := Φ.target
  map_source' q hq := Φ.map_source' hq
  map_target' z hz := by
    show φ (φ.symm (Φ.symm z)) ∈ Φ.source
    rw [φ.apply_symm_apply]
    exact Φ.map_target' hz
  left_inv' q hq := by
    show φ.symm (Φ.symm (Φ (φ q))) = q
    rw [show Φ.symm (Φ (φ q)) = φ q from Φ.left_inv' hq, φ.symm_apply_apply]
  right_inv' z hz := by
    show Φ (φ (φ.symm (Φ.symm z))) = z
    rw [φ.apply_symm_apply]
    exact Φ.right_inv' hz
  open_source := Φ.open_source.preimage φ.contMDiff.continuous
  open_target := Φ.open_target
  contMDiffOn_toFun := Φ.contMDiffOn.comp φ.contMDiff.contMDiffOn fun _ hq => hq
  contMDiffOn_invFun := φ.symm.contMDiff.comp_contMDiffOn Φ.symm.contMDiffOn

variable [T2Space M]

/-- A self-map of `ℝⁿ` that fixes the complement of the compact set `C` in the target of the flat
chart is read on the manifold as a smooth map that fixes the points outside the image of `C`. -/
private theorem exists_contMDiff_lift {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C)
    (hCt : C ⊆ Φ.target) {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ ∞ h) (hid : ∀ z ∉ C, h z = z) (hmem : ∀ z ∈ C, h z ∈ C) :
    ∃ f : M → M, ContMDiff I I ∞ f ∧
      (∀ q ∈ Φ.source, f q = Φ.symm (h (Φ q))) ∧ (∀ q ∉ Φ.symm '' C, f q = q) ∧
      ∀ q ∈ Φ.source, f q ∈ Φ.source ∧ Φ (f q) = h (Φ q) := by
  classical
  let f : M → M := fun q => if q ∈ Φ.source then Φ.symm (h (Φ q)) else q
  have hmt : ∀ z ∈ Φ.target, h z ∈ Φ.target := fun z hz => by
    by_cases hzC : z ∈ C
    · exact hCt (hmem z hzC)
    · rwa [hid z hzC]
  have hout : ∀ q ∉ Φ.symm '' C, f q = q := fun q hq => by
    simp only [f]
    split_ifs with hs
    · rw [hid _ fun hzC => hq ⟨Φ q, hzC, Φ.left_inv' hs⟩]
      exact Φ.left_inv' hs
    · rfl
  have hK : IsClosed (Φ.symm '' C) :=
    (hC.image_of_continuousOn (Φ.symm.contMDiffOn.continuousOn.mono hCt)).isClosed
  refine ⟨f, fun q => ?_, fun q hq => if_pos hq, hout, fun q hq => ?_⟩
  · by_cases hq : q ∈ Φ.source
    · have h1 : ContMDiffOn I I ∞ (fun q => Φ.symm (h (Φ q))) Φ.source :=
        Φ.symm.contMDiffOn.comp (hh.contMDiff.comp_contMDiffOn Φ.contMDiffOn)
          fun q hq => hmt _ (Φ.map_source' hq)
      exact ((h1 q hq).contMDiffAt (Φ.open_source.mem_nhds hq)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Φ.open_source.mem_nhds hq) fun y hy => if_pos hy)
    · exact contMDiffAt_id.congr_of_eventuallyEq (Filter.eventually_of_mem
        (hK.isOpen_compl.mem_nhds fun ⟨z, hz, hzq⟩ => hq (hzq ▸ Φ.map_target' (hCt hz))) hout)
  · simp only [f, if_pos hq]
    exact ⟨Φ.map_target' (hmt _ (Φ.map_source' hq)), Φ.right_inv' (hmt _ (Φ.map_source' hq))⟩

/-- **Pushes inside a chart.**  A push `z ↦ z + g z` with `g` smooth, of Lipschitz constant less
than one and zero outside a compact subset `C` of the target of a flat chart is read on the
manifold as a diffeomorphism that fixes the points outside the image of `C`. -/
theorem exists_diffeomorph_flatPush {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C)
    (hCt : C ⊆ Φ.target) {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c : ℝ≥0}
    (hg : ContDiff ℝ ∞ g) (hL : LipschitzWith c g) (hc : c < 1) (hg0 : ∀ z ∉ C, g z = 0) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, (∀ q ∈ Φ.source, φ q ∈ Φ.source ∧ Φ (φ q) = Φ q + g (Φ q)) ∧
      ∀ q ∉ Φ.symm '' C, φ q = q := by
  set h := LipschitzPerturbation.homeomorph g hL hc
  have hid : ∀ z ∉ C, h z = z := fun z hz => by simp [h, hg0 z hz]
  have hmem : ∀ z ∈ C, h z ∈ C := fun z hz => by
    by_contra hne
    exact hne ((h.injective (hid _ hne)).symm ▸ hz)
  have hid' : ∀ z ∉ C, h.symm z = z := fun z hz => by
    rw [h.symm_apply_eq, hid z hz]
  have hmem' : ∀ z ∈ C, h.symm z ∈ C := fun z hz => by
    by_contra hne
    exact hne ((h.symm.injective (hid' _ hne)).symm ▸ hz)
  obtain ⟨f, hf, hfs, hfo, hfm⟩ := exists_contMDiff_lift Φ hC hCt
    (LipschitzPerturbation.contDiff_homeomorph hL hc hg) hid hmem
  obtain ⟨f', hf', hfs', hfo', hfm'⟩ := exists_contMDiff_lift Φ hC hCt
    (LipschitzPerturbation.contDiff_homeomorph_symm hL hc (by simp) hg) hid' hmem'
  have key : ∀ (a b : M → M) (k l : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      (∀ q ∈ Φ.source, a q = Φ.symm (k (Φ q))) → (∀ q ∉ Φ.symm '' C, a q = q) →
      (∀ q ∈ Φ.source, b q ∈ Φ.source ∧ Φ (b q) = l (Φ q)) → (∀ q ∉ Φ.symm '' C, b q = q) →
      (∀ z, k (l z) = z) → ∀ q, a (b q) = q := by
    intro a b k l ha ha' hb hb' hkl q
    by_cases hq : q ∈ Φ.source
    · obtain ⟨hbs, hbq⟩ := hb q hq
      rw [ha _ hbs, hbq, hkl]
      exact Φ.left_inv' hq
    · have hn : q ∉ Φ.symm '' C := fun ⟨z, hz, hzq⟩ => hq (hzq ▸ Φ.map_target' (hCt hz))
      rw [hb' q hn, ha' q hn]
  exact ⟨⟨⟨f, f', key f' f _ _ hfs' hfo' hfm hfo h.symm_apply_apply,
    key f f' _ _ hfs hfo hfm' hfo' h.apply_symm_apply⟩, hf, hf'⟩, hfm, hfo⟩

end Manifold
