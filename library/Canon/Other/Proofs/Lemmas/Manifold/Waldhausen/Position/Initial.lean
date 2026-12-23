import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.IsotopicGluing
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Transverse

/-!
# The first crossing position

A homeomorphism of a compact side that fixes the edge is isotopic relative to the edge to one that
is a diffeomorphism inside and the identity near the edge, so after such an isotopy a surface and
its image have in an open set around the side a crossing adapted to the edge, whose common part
consists of circles.

## Main results

* `Canon.Chartwise.IsCompactSide.exists_crossing_image`
-/

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.Chartwise

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [ChartedSpace E3 N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ} [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}]
  [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}]

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]
  [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}] in
/-- A homeomorphism of a side given inside by a diffeomorphism of the open side is a local
diffeomorphism there. -/
theorem IsCompactSide.isLocalDiffeomorphAt_of_diffeomorph (hh : IsCompactSide h)
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → N))
    (hinv : ∀ r : N → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x})
    (g : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x})
    (G : (⟨{x | 0 < h x}, hh.isOpen_pos⟩ : Opens N) ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (⟨{x | 0 < h x}, hh.isOpen_pos⟩ : Opens N))
    (hG : ∀ x, (g ⟨x.1, le_of_lt x.2⟩ : N) = G x) {x : {x // 0 ≤ h x}} (hx : 0 < h x.1) :
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ g x := by
  classical
  let U : Opens N := ⟨{x | 0 < h x}, hh.isOpen_pos⟩
  let r : N → {x // 0 ≤ h x} := fun z => if hz : 0 ≤ h z then ⟨z, hz⟩ else x
  have hr : ∀ y : {x // 0 ≤ h x}, r y = y := fun y => dif_pos y.2
  have key : ∀ (k : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}) (K : U → U), ContMDiff (𝓡 3) (𝓡 3) ∞ K →
      (∀ y, (k ⟨y.1, le_of_lt y.2⟩ : N) = K y) →
        MapsTo k {y | 0 < h y.1} {y | 0 < h y.1} ∧
          ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ k {y | 0 < h y.1} := fun k K hK hk => by
    let Ke : N → N := fun z => if hz : 0 < h z then (K ⟨z, hz⟩ : N) else z
    have hKe : ∀ y : U, Ke y = K y := fun y => dif_pos y.2
    have hpos : ∀ z, 0 < h z → 0 < h (Ke z) := fun z hz => by
      rw [show Ke z = K ⟨z, hz⟩ from dif_pos hz]
      exact (K ⟨z, hz⟩).2
    have hKs : ∀ z, 0 < h z → ContMDiffAt (𝓡 3) (𝓡 3) ∞ Ke z := fun z hz => by
      refine (contMDiffAt_subtype_iff (U := U) (x := ⟨z, hz⟩)).1 ?_
      exact ((contMDiff_subtype_val.comp hK).congr hKe) ⟨z, hz⟩
    refine ⟨fun y hy => ?_, ?_⟩
    · show 0 < h (k y).1
      rw [hk ⟨y.1, hy⟩]
      exact (K ⟨y.1, hy⟩).2
    · refine ((hinv r hr).comp (f := fun y : {x // 0 ≤ h x} => Ke y.1)
        (s := {y | 0 < h y.1}) ?_ ?_).congr ?_
      · exact fun y hy => ((hKs y.1 hy).comp y hval.contMDiffAt).contMDiffWithinAt
      · exact fun y hy => (hpos y.1 hy).le
      · intro y hy
        show k y = r (Ke y.1)
        rw [show Ke y.1 = (k y : N) by rw [hk ⟨y.1, hy⟩]; exact dif_pos hy]
        exact (hr (k y)).symm
  have hsymm : ∀ y, (g.symm ⟨y.1, le_of_lt y.2⟩ : N) = G.symm y := fun y => by
    have he : g ⟨(G.symm y).1, le_of_lt (G.symm y).2⟩ = ⟨y.1, le_of_lt y.2⟩ :=
      Subtype.ext ((hG _).trans (congrArg Subtype.val (G.apply_symm_apply y)))
    rw [← he, g.symm_apply_apply]
  obtain ⟨hm, hs⟩ := key g G G.contMDiff hG
  obtain ⟨hm', hs'⟩ := key g.symm G.symm G.symm.contMDiff hsymm
  have ho : IsOpen {y : {x // 0 ≤ h x} | 0 < h y.1} :=
    hh.isOpen_pos.preimage continuous_subtype_val
  exact ⟨{
    toFun := g
    invFun := g.symm
    source := {y | 0 < h y.1}
    target := {y | 0 < h y.1}
    map_source' := hm
    map_target' := hm'
    left_inv' := fun y _ => g.symm_apply_apply y
    right_inv' := fun y _ => g.apply_symm_apply y
    open_source := ho
    open_target := ho
    contMDiffOn_toFun := hs
    contMDiffOn_invFun := hs' }, hx, fun _ _ => rfl⟩

/-- After an isotopy relative to the edge, a surface and its image under a homeomorphism that
fixes the edge have in an open set around the side a crossing adapted to the edge. -/
theorem IsCompactSide.exists_crossing_image (hh : IsCompactSide h)
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → N))
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x | h x.1 = 0})
    (hinv : ∀ r : N → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x})
    {S : Set {x // 0 ≤ h x}} (hS : IsSmoothTwoSidedSurface S)
    {f : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}} (hf : ∀ x, h x.1 = 0 → f x = x) :
    ∃ ψ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}, IsIsotopicToIdRel {x | h x.1 = 0} ψ ∧
      ∃ O S' T' : Set N, IsOpen O ∧ {x | 0 ≤ h x} ⊆ O ∧ Subtype.val ⁻¹' S' = S ∧
        Subtype.val ⁻¹' T' = ψ '' (f '' S) ∧ HasPlaneCharts ↥(S' ∩ O) ∧
        HasPlaneCharts ↥(T' ∩ O) ∧
        (∀ p ∈ S' ∩ T' ∩ O, ∃ γ : C(Circle, N),
          Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S' ∩ T' ∩ O) ∧
        ∃ C : Crossing S' T' O, C.IsEdgeAdapted h := by
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  obtain ⟨φ, hφ, ε, hε, hfix, G, hG⟩ := hh.exists_isIsotopicToIdRel_smooth f hf
  have hopen : IsOpen {x : {x // 0 ≤ h x} | h x.1 < ε} :=
    isOpen_lt (hh.contMDiff.continuous.comp continuous_subtype_val) continuous_const
  have hpos : ∀ x ∈ manifoldInterior 3 {x // 0 ≤ h x}, 0 < h x.1 := fun x hx =>
    x.2.lt_of_ne fun e => absurd hx (hbd.ge e.symm : x ∈ manifoldBoundary 3 _)
  obtain ⟨ψ, hψ, O, S', T', hO, hside, hS', hT', hC⟩ := hh.exists_crossing hbd hS
    (f := φ.trans f) (fun x hx => hh.isLocalDiffeomorphAt_of_diffeomorph hval hinv (φ.trans f) G
      hG (hpos x hx)) hopen (fun x (hx : h x.1 = 0) => hx.trans_lt hε) fun x hx => hfix x hx
  have hsub : {x : {x // 0 ≤ h x} | h x.1 = 0} ⊆ f '' {x | h x.1 = 0} :=
    fun x hx => ⟨x, hx, hf x hx⟩
  refine ⟨(f.symm.trans (φ.trans f)).trans ψ, ((hφ.conj f).mono hsub).trans hψ, O, S', T', hO,
    hside, hS', ?_, hC⟩
  rw [hT', ← image_comp, ← image_comp]
  refine congrArg (· '' S) (funext fun x => ?_)
  simp

end Canon.Chartwise

end
