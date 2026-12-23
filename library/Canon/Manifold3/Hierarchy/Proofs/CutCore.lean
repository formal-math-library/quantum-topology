/-
The sides and the core left when a 3-manifold is cut along a surface.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.NormalSurfaces.CutAlongCollar
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.OpenIrreducible
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel

/-!
# Sides and cut cores

## Main results

* `NormalSurfaces.Haken.Hierarchy.isIrreducible_side`.
* `NormalSurfaces.Haken.Hierarchy.isCutAlong_cutCore`.
-/

open Set Function Metric Topology Manifold3
open NormalSurfaces
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken.Hierarchy

variable {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- A compact side is irreducible when spheres bound balls in its open side. -/
theorem isIrreducible_side (o : Canon.ManifoldOrientation (𝓡 3) N) {k : N → ℝ}
    (hk : Canon.Chartwise.IsCompactSide k)
    (hb : Canon.Chartwise.SpheresBoundBalls {x | 0 < k x}) :
    Manifold3.IsIrreducible {x // 0 ≤ k x} := by
  have hopen : IsOpen {x | 0 < k x} := hk.interior_eq ▸ isOpen_interior
  obtain ⟨cs, -, -, hbd, -⟩ := hk.exists_sideManifold
  have hB : TopManifold.boundary 3 {x // 0 ≤ k x} = Canon.manifoldBoundary 3 {x // 0 ≤ k x} :=
    TopManifold.boundary_eq_other_of_chartedSpace
  intro c hc
  have hpos : ∀ p, 0 < k (c p).1 := fun p => (c p).2.lt_of_ne fun h0 => by
    have h1 : c p ∈ TopManifold.boundary 3 {x // 0 ≤ k x} := by
      rw [hB, hbd]
      exact h0.symm
    rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding hc,
      TopManifold.boundary_eq_empty_of_forall_exists_chart fun q =>
        TopManifold.exists_chart_prod (k := 2) (m := 1)
          ⟨chartAt _ q.1, mem_chart_source _ q.1⟩
          ⟨(PiLp.homeomorph 2 fun _ : Fin 1 => ℝ).trans
            (Homeomorph.funUnique (Fin 1) ℝ) |>.symm.toOpenPartialHomeomorph, mem_univ _⟩] at h1
    exact h1
  let j : {x // 0 < k x} → {x // 0 ≤ k x} := fun x => ⟨x.1, x.2.le⟩
  have hje : IsEmbedding j := .of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
    IsEmbedding.subtypeVal
  have hjo : IsOpenEmbedding j := by
    refine ⟨hje, ?_⟩
    rw [show range j = Subtype.val ⁻¹' {x | 0 < k x} from
      ext fun x => ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩]
    exact hopen.preimage continuous_subtype_val
  obtain ⟨f, hf, hfo, hfs⟩ := (hb.isIrreducible o hopen).toManifold3
    (fun p => ⟨(c p).1, hpos p⟩) (.of_comp _ hjo hc)
  exact ⟨j ∘ f, hje.comp hf, image_comp j f _ ▸ hjo.isOpenMap _ hfo,
    (image_comp j f _).trans (hfs ▸ (range_comp _ _).symm)⟩

section CutCore

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : Set M}

/-- The core of a cut frame is a space cut along its surface. -/
theorem isCutAlong_cutCore (hS : IsCompact S) (D : Canon.CutFrame S) :
    IsCutAlong S D.cutCore := by
  let o : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let m : Ioo (-1 : ℝ) 1 → Ioo (-3 : ℝ) 3 := fun t =>
    ⟨2 * t.1, by linarith [t.2.1], by linarith [t.2.2]⟩
  have hm : IsOpenEmbedding m := by
    refine .of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal ?_
    exact (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isOpenEmbedding.comp
      isOpen_Ioo.isOpenEmbedding_subtypeVal
  let s : ℝ → Ioo (-3 : ℝ) 3 := m ∘ o
  have hs : ∀ t, (s t : ℝ) = 2 * (t / (1 + |t|)) := fun t => by
    simp [s, m, o, orderIsoIooNegOneOne, OrderIso.toHomeomorph, codRestrict]
  have hIcc : ∀ t, |t| ≤ 1 ↔ |(s t : ℝ)| ≤ 1 := fun t => by
    rw [hs, abs_mul, abs_two, abs_div, abs_of_pos (a := 1 + |t|) (by positivity)]
    rw [← mul_div_assoc, div_le_one (by positivity)]
    constructor <;> intro h <;> linarith
  have hIoo : ∀ t, |t| < 1 ↔ |(s t : ℝ)| < 1 := fun t => by
    rw [hs, abs_mul, abs_two, abs_div, abs_of_pos (a := 1 + |t|) (by positivity)]
    rw [← mul_div_assoc, div_lt_one (by positivity)]
    constructor <;> intro h <;> linarith
  have hsurj : ∀ r : Ioo (-3 : ℝ) 3, |(r : ℝ)| ≤ 1 → ∃ t, s t = r := fun r hr => by
    obtain ⟨t, ht⟩ := o.surjective ⟨r.1 / 2, by
      constructor <;> linarith [abs_le.1 hr]⟩
    exact ⟨t, Subtype.ext (show 2 * (o t : ℝ) = r from by rw [ht]; ring)⟩
  suffices hcore : D.cutCore =
      ((fun p : S × ℝ => D.slab (p.1, s p.2)) '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ by
    rw [hcore]
    refine isCutAlong_of_collar (D.isOpenEmbedding.comp
      (IsOpenEmbedding.id.prodMap (hm.comp o.isOpenEmbedding))) (fun x => ?_) ?_
    · exact (congrArg (fun r => D.slab (x, r)) (Subtype.ext (by simp [hs]))).trans (D.slab_zero x)
    · have : CompactSpace S := isCompact_iff_compactSpace.1 hS
      rw [show {p : S × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 from univ_prod.symm]
      exact ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
        (s := univ ×ˢ Icc (-1 : ℝ) 1) ((D.isOpenEmbedding.continuous.comp
          (continuous_fst.prodMk ((hm.comp o.isOpenEmbedding).continuous.comp
            continuous_snd))).continuousOn)).isClosed
  refine congrArg compl (Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨x, r⟩, hr, rfl⟩
    obtain ⟨t, rfl⟩ := hsurj r (le_of_lt hr)
    exact ⟨(x, t), abs_lt.1 ((hIoo t).2 hr), rfl⟩
  · rintro _ ⟨⟨x, t⟩, ht, rfl⟩
    exact ⟨(x, s t), (hIoo t).1 (abs_lt.2 ht), rfl⟩

end CutCore

end NormalSurfaces.Haken.Hierarchy
