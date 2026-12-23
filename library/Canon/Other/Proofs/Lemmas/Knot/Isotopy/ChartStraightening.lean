import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Link.DiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeotopy
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.NormalForm

/-!
# Disjoint balls in space straightened at once

Given finitely many positive embeddings of space into space with disjoint images and, for each, a
linear map of positive determinant, one ambient isotopy carries a given compact part of every
image to a small affine copy of it, the copy being taken by the given map. Each embedding is
changed inside its own image, where it is nearly linear once the part has been made small.

## Main results

* `Canon.AmbientIsotopy.exists_straighten_charts`: the isotopy.
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.AmbientIsotopy

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- A supported diffeotopy of space, carried along an open embedding, is an ambient isotopy that
fixes everything outside the image. -/
theorem exists_of_isSupportedDiffeotopic {φ : V → V}
    (hφ : Skein.IsPositiveEmbedding (standardOrientation 3) φ) {G : V → V}
    (hG : IsSupportedDiffeotopic G) :
    ∃ T : AmbientIsotopy, (∀ q, T.toFun 1 (φ q) = φ (G q)) ∧
      ∀ t x, x ∉ range φ → T.toFun t x = x := by
  obtain ⟨T, hT, K, hK, -, hfix⟩ :=
    exists_motion_of_isSupportedDiffeotopic hφ.2.1 hφ.1 hφ.bijective_mfderiv hG
  have smooth : ∀ {f : ℝ → V → V},
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × V => f p.1 p.2) →
        ContDiff ℝ ∞ (uncurry f) := fun hf => contMDiff_iff_contDiff.1 (by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]; exact hf)
  exact ⟨⟨T.toFun, T.invFun, smooth T.contMDiff_toFun, smooth T.contMDiff_invFun, T.left_inv,
    T.right_inv, T.zero⟩, hT, fun t x hx => hfix t x fun h => hx (hK h)⟩

/-- Finitely many disjointly embedded copies of space are straightened at once on a compact set,
each by a given linear map of positive determinant, as small as one likes. -/
theorem exists_straighten_charts {ι : Type*} [Finite ι] {φ : ι → V → V}
    (hφ : ∀ i, Skein.IsPositiveEmbedding (standardOrientation 3) (φ i))
    (hd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))) {K : Set V} (hK : IsCompact K)
    (R : ι → V →L[ℝ] V) (hR : ∀ i, 0 < (R i).det) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ ψ : AmbientIsotopy,
      ∀ i, ∀ x ∈ K, ψ.toFun 1 (φ i x) = φ i 0 + ε • R i x := by
  classical
  obtain ⟨ρ, hρ, hKρ⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : V)
  -- in the coordinates of one chart, the small affine copy is a germ of positive Jacobian
  have germ : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ G, IsSupportedDiffeotopic G ∧
      ∀ x ∈ K, φ i (G x) = φ i 0 + ε • R i x := by
    intro i
    set g : V → V := fun y => Function.invFun (φ i) (φ i 0 + R i y) with hg
    set U : Set V := (fun y => φ i 0 + R i y) ⁻¹' range (φ i) with hU
    have hc : ContDiff ℝ ∞ fun y => φ i 0 + R i y := contDiff_const.add (R i).contDiff
    have hinv : ∀ q, ContDiffAt ℝ ∞ (Function.invFun (φ i)) (φ i q) := fun q =>
      contMDiffAt_iff_contDiffAt.1
        (contMDiffAt_invFun (hφ i).2.1 (hφ i).1 ((hφ i).bijective_mfderiv q))
    have hgU : ∀ y ∈ U, φ i (g y) = φ i 0 + R i y := fun y hy => Function.invFun_eq hy
    have hUo : IsOpen U := (hφ i).1.isOpen_range.preimage hc.continuous
    have h0U : (0 : V) ∈ U := ⟨0, by simp⟩
    have hgs : ContDiffOn ℝ ∞ g U := fun y hy => by
      obtain ⟨q, hq⟩ := hy
      have h := hinv q
      rw [show φ i q = φ i 0 + R i y from hq] at h
      exact (h.comp y hc.contDiffAt).contDiffWithinAt
    have hg0 : g 0 = 0 := by simp [hg, Function.leftInverse_invFun (hφ i).1.injective (0 : V)]
    have hdet : 0 < LinearMap.det (fderiv ℝ g 0).toLinearMap := by
      have h1 := ((hgs.contDiffAt (hUo.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
      have h2 := ((hφ i).2.1.contDiff.differentiable (by simp) (g 0)).hasFDerivAt.comp 0 h1
      have h3 : HasFDerivAt (φ i ∘ g) (R i) 0 :=
        ((R i).hasFDerivAt.const_add (φ i 0)).congr_of_eventuallyEq
          (eventually_of_mem (hUo.mem_nhds h0U) hgU)
      have hp := Skein.SpaceBracket.det_pos_of_isPositiveEmbedding (hφ i) 0
      have hr := hR i
      rw [← h2.unique h3, hg0, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp] at hr
      exact (pos_iff_pos_of_mul_pos hr).1 hp
    have hev := LocalDiffeotopy.exists_isSupportedDiffeotopic_germ hUo h0U hgs hg0 hdet hρ
    have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ε • x ∈ U := by
      refine mem_nhdsWithin_of_mem_nhds (hK.eventually_forall_of_forall_eventually fun x _ => ?_)
      have hco : Continuous fun p : ℝ × V => p.1 • p.2 := continuous_fst.smul continuous_snd
      exact hco.continuousAt.eventually_mem (hUo.mem_nhds (by simpa using h0U))
    filter_upwards [hev, hsmall] with ε ⟨G, hG, hGe⟩ hε
    refine ⟨G, hG, fun x hx => ?_⟩
    rw [hGe x (hKρ hx), hgU _ (hε x hx), map_smul]
  filter_upwards [eventually_all.2 germ] with ε hε
  choose G hG hGe using hε
  choose T hT hTfix using fun i => exists_of_isSupportedDiffeotopic (hφ i) (hG i)
  suffices h : ∀ s : Finset ι, ∃ ψ : AmbientIsotopy,
      (∀ i ∈ s, ∀ q, ψ.toFun 1 (φ i q) = φ i (G i q)) ∧
        ∀ i ∉ s, ∀ q, ψ.toFun 1 (φ i q) = φ i q by
    have := Fintype.ofFinite ι
    obtain ⟨ψ, hψ, -⟩ := h Finset.univ
    exact ⟨ψ, fun i x hx => (hψ i (Finset.mem_univ i) x).trans (hGe i x hx)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨.refl, fun i h => absurd h (Finset.notMem_empty i), fun i _ q => rfl⟩
  | @insert a s ha ih =>
    obtain ⟨ψ, hin, hout⟩ := ih
    have hfix : ∀ i, i ≠ a → ∀ q, (T a).toFun 1 (φ i q) = φ i q := fun i hi q =>
      hTfix a 1 _ fun h => (hd hi).le_bot ⟨mem_range_self q, h⟩
    refine ⟨ψ.trans (T a), fun i hi q => ?_, fun i hi q => ?_⟩ <;>
      show (T a).toFun 1 (ψ.toFun 1 (φ i q)) = _
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hout i ha, hT]
      · rw [hin i hi, hfix i fun h => ha (h ▸ hi)]
    · rw [Finset.mem_insert, not_or] at hi
      rw [hout i hi.2, hfix i hi.1]

end Canon.AmbientIsotopy

end
