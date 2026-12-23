import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.EdgeSurface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# Charts of a straight band

A straight band is the product of the sutures and an interval, with the suture function as second
coordinate and the sutures in the middle, and the map is constant on each fibre. Transversality
on the edge sees only the restriction to the edge.

## Main definitions

* `Canon.Sutured.Piece.IsBandChart`

## Main results

* `Canon.Sutured.Piece.IsStraight.exists_isBandChart`
* `Canon.Sutured.Piece.surjective_mfderiv_congr_edge`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A chart of the band of width `δ`: the suture function is the second coordinate and the
middle is the identity. -/
structure IsBandChart (P : Piece N) (δ : ℝ) (e : N × ℝ → N) : Prop where
  continuousOn : ContinuousOn e (P.sutures ×ˢ Icc (-δ) δ)
  bijOn : BijOn e (P.sutures ×ˢ Icc (-δ) δ) {x | x ∈ P.edge ∧ |P.sign x| ≤ δ}
  sign : ∀ x ∈ P.sutures, ∀ t ∈ Icc (-δ) δ, P.sign (e (x, t)) = t
  zero : ∀ x ∈ P.sutures, e (x, 0) = x

variable {P : Piece N} {φ : N → ℂ} {δ : ℝ}

/-- A straight band has a chart along whose fibres the map is constant. -/
theorem IsStraight.exists_isBandChart [T2Space N] (hs : P.IsStraight φ δ) :
    ∃ e, P.IsBandChart δ e ∧ ∀ x ∈ P.sutures, ∀ t ∈ Icc (-δ) δ, φ (e (x, t)) = φ x := by
  obtain ⟨hδ, -, U, e, -, hSU, he, hbij, hfib⟩ := hs
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  rcases P.sutures.eq_empty_or_nonempty with hemp | hne
  · refine ⟨e, ⟨?_, hbij, fun x hx => absurd hx (hemp ▸ notMem_empty x),
      fun x hx => absurd hx (hemp ▸ notMem_empty x)⟩, fun x hx => absurd hx (hemp ▸ notMem_empty x)⟩
    rw [hemp, empty_prod]
    exact continuousOn_empty e
  have : Nonempty N := ⟨hne.some⟩
  have hec : ContinuousOn e (P.sutures ×ˢ Icc (-δ) δ) :=
    he.continuousOn.mono (prod_mono hSU (subset_univ _))
  set f : N → N := fun x => e (x, 0)
  have hfm : MapsTo f P.sutures P.sutures := fun x hx =>
    ⟨(hbij.mapsTo (mk_mem_prod hx h0)).1, (hfib x hx 0 h0).1⟩
  have hfs : SurjOn f P.sutures P.sutures := fun y hy => by
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, hxt⟩ :=
      hbij.surjOn (show y ∈ {x | P.height x = 0 ∧ |P.sign x| ≤ δ} from
        ⟨hy.1, by rw [hy.2, abs_zero]; exact hδ.le⟩)
    have : t = 0 := by
      rw [← (hfib x hx t ht).1, hxt]
      exact hy.2
    exact ⟨x, hx, by rw [← hxt, this]⟩
  have hfi : InjOn f P.sutures := fun x hx y hy h =>
    congrArg Prod.fst (hbij.injOn (mk_mem_prod hx h0) (mk_mem_prod hy h0) h)
  have hfc : ContinuousOn f P.sutures :=
    hec.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, h0⟩
  set g := invFunOn f P.sutures
  have hgm : ∀ x ∈ P.sutures, g x ∈ P.sutures ∧ f (g x) = x := fun x hx =>
    ⟨invFunOn_mem (hfs hx), invFunOn_eq (hfs hx)⟩
  have hgc : ContinuousOn g P.sutures :=
    (continuousOn_invFunOn P.isCompact_sutures hfc hfi).mono hfs
  have hmap : MapsTo (fun p : N × ℝ => (g p.1, p.2)) (P.sutures ×ˢ Icc (-δ) δ)
      (P.sutures ×ˢ Icc (-δ) δ) := fun p hp => ⟨(hgm _ hp.1).1, hp.2⟩
  refine ⟨fun p => e (g p.1, p.2), ⟨hec.comp ((hgc.comp continuous_fst.continuousOn
    fun p hp => hp.1).prodMk continuous_snd.continuousOn) hmap, ?_, fun x hx t ht =>
      (hfib _ (hgm x hx).1 t ht).1, fun x hx => (hgm x hx).2⟩, fun x hx t ht => ?_⟩
  · refine hbij.comp ⟨hmap, fun p hp q hq h => ?_, fun p hp => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact Prod.ext (by rw [← (hgm _ hp.1).2, ← (hgm _ hq.1).2]; exact congrArg f h1) h2
    · refine ⟨(f p.1, p.2), ⟨hfm hp.1, hp.2⟩, Prod.ext ?_ rfl⟩
      exact hfi (hgm _ (hfm hp.1)).1 hp.1 (hgm _ (hfm hp.1)).2
  · calc φ (e (g x, t)) = φ (g x) := (hfib _ (hgm x hx).1 t ht).2
      _ = φ (f (g x)) := (hfib _ (hgm x hx).1 0 h0).2.symm
      _ = φ x := by rw [(hgm x hx).2]

variable [IsManifold (𝓡 3) ∞ N]

/-- Transversality to the edge depends only on the restriction to the edge. -/
theorem surjective_mfderiv_congr_edge {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F G : N → V} {x : N} (hx : x ∈ P.edge) (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) F x)
    (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G x) (he : F =ᶠ[𝓝[P.edge] x] G) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (P.height y, F y)) x) ↔
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (P.height y, G y)) x) := by
  obtain ⟨_, hι⟩ := exists_isSurfaceIn_zeros P.isCompactSide.contMDiff P.isCompactSide.regular
  have key : ∀ q : N → V, MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) q x →
      (Surjective (mfderiv (𝓡 2) 𝓘(ℝ, V) (q ∘ Subtype.val) (⟨x, hx⟩ : {y // P.height y = 0})) ↔
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (P.height y, q y)) x)) := fun q hq =>
    hι.surjective_mfderiv_comp_iff (z := ⟨x, hx⟩)
      ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)) (fun w => w.2)
      (P.isCompactSide.regular x hx) hq
  have heq : F ∘ Subtype.val =ᶠ[𝓝 (⟨x, hx⟩ : {y // P.height y = 0})] G ∘ Subtype.val := by
    have h' : ∀ᶠ y in map Subtype.val (𝓝 (⟨x, hx⟩ : {y // P.height y = 0})), F y = G y := by
      erw [map_nhds_subtype_val (s := {y | P.height y = 0}) ⟨x, hx⟩]
      exact he
    exact h'
  rw [← key F hF, ← key G hG, heq.mfderiv_eq]
  exact Iff.rfl

end Canon.Sutured.Piece

end
