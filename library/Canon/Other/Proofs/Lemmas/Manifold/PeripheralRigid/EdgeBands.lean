import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.FrameBand
import Canon.Other.Proofs.Lemmas.Topology.BandIsotopy

/-!
# Edge maps that keep the bands round a trace

A slab of a surface with boundary cuts the boundary of the space in bands round the trace of the
surface. A homeomorphism of boundaries that carries trace to trace is isotopic to one which, height
by height up to a change of side, carries band to band.

## Main results

* `Canon.CutFrame.exists_isotopy_band_eq`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.CutFrame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}

/-- The band round the trace which the slab cuts in the boundary. -/
theorem exists_boundaryBand (D : CutFrame S) :
    ∃ w : {a : manifoldBoundary 3 M // (a : M) ∈ S} × Ioo (-3 : ℝ) 3 → manifoldBoundary 3 M,
      IsOpenEmbedding w ∧ (∀ a t, (w (a, t) : M) = D.slab (⟨_, a.2⟩, t)) ∧
        ∀ a, w (a, ⟨0, by norm_num⟩) = a := by
  let ι : {a : manifoldBoundary 3 M // (a : M) ∈ S} → S := fun a => ⟨_, a.2⟩
  have hval : IsEmbedding fun a : {a : manifoldBoundary 3 M // (a : M) ∈ S} => (a.1 : M) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hι : IsEmbedding ι :=
    .of_comp (hval.continuous.subtype_mk _) continuous_subtype_val hval
  have hd : IsEmbedding fun p : {a : manifoldBoundary 3 M // (a : M) ∈ S} × Ioo (-3 : ℝ) 3 =>
      D.slab (ι p.1, p.2) :=
    D.isOpenEmbedding.isEmbedding.comp (hι.prodMap IsEmbedding.id)
  let w : {a : manifoldBoundary 3 M // (a : M) ∈ S} × Ioo (-3 : ℝ) 3 → manifoldBoundary 3 M :=
    fun p => ⟨D.slab (ι p.1, p.2), (D.slab_mem_boundary _).2 p.1.1.2⟩
  have hwe : IsEmbedding w := .of_comp (hd.continuous.subtype_mk _) continuous_subtype_val hd
  have hrange : range w = Subtype.val ⁻¹' range D.slab := by
    ext a
    refine ⟨?_, fun ⟨p, hp⟩ => ⟨(⟨⟨p.1, (D.slab_mem_boundary p).1 (hp ▸ a.2)⟩, p.1.2⟩, p.2),
      Subtype.ext hp⟩⟩
    rintro ⟨q, rfl⟩
    exact ⟨_, rfl⟩
  exact ⟨w, ⟨hwe, hrange ▸ D.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val⟩,
    fun _ _ => rfl, fun a => Subtype.ext (D.slab_zero (ι a))⟩

variable [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [T2Space M'] [CompactSpace M'] {S' : Set M'}

/-- A homeomorphism of boundaries carrying trace to trace is isotopic, fixed on the trace, to one
that carries the bands to each other height by height, up to a change of side. -/
theorem exists_isotopy_band_eq (D : CutFrame S) (D' : CutFrame S') (hS : IsClosed S)
    (hS' : IsClosed S') (b : manifoldBoundary 3 M ≃ₜ manifoldBoundary 3 M')
    (hb : ∀ a : manifoldBoundary 3 M, (b a : M') ∈ S' ↔ (a : M) ∈ S) :
    ∃ (b₂ : manifoldBoundary 3 M ≃ₜ manifoldBoundary 3 M')
      (F : I × manifoldBoundary 3 M ≃ₜ I × manifoldBoundary 3 M'), (∀ p, (F p).1 = p.1) ∧
      (∀ a, F (0, a) = (0, b a)) ∧ (∀ a, F (1, a) = (1, b₂ a)) ∧
      (∀ u (a : manifoldBoundary 3 M), (a : M) ∈ S → (F (u, a)).2 = b a) ∧
      ∃ ε : {a : manifoldBoundary 3 M // (a : M) ∈ S} → Bool, IsLocallyConstant ε ∧
        ∀ q (ha : (D.surfaceBand hS).band q ∈ manifoldBoundary 3 M)
          (hq : (q.1 : M) ∈ manifoldBoundary 3 M),
          (b₂ ⟨_, ha⟩ : M') = (D'.surfaceBand hS').band
            (⟨b ⟨q.1, hq⟩, (hb _).2 q.1.2⟩, SurfaceBand.turn (ε ⟨⟨q.1, hq⟩, q.1.2⟩) q.2) := by
  have hcl : IsClosed (manifoldBoundary 3 M) := by
    rw [manifoldBoundary_eq_boundary]
    exact (𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)
  have : CompactSpace (manifoldBoundary 3 M) := isCompact_iff_compactSpace.1 hcl.isCompact
  have : CompactSpace {a : manifoldBoundary 3 M // (a : M) ∈ S} :=
    isCompact_iff_compactSpace.1 (hS.preimage continuous_subtype_val).isCompact
  obtain ⟨w, hw, hwv, hw0⟩ := D.exists_boundaryBand
  obtain ⟨w', hw', hwv', hw0'⟩ := D'.exists_boundaryBand
  let e : {a : manifoldBoundary 3 M // (a : M) ∈ S} ≃ₜ {a : manifoldBoundary 3 M' // (a : M') ∈ S'} :=
    b.subtype fun a => (hb a).symm
  obtain ⟨ε, hε, G, hG, hG0, -, hGm, hGb⟩ :=
    exists_isotopy_bands (b.isOpenEmbedding.comp hw)
      (hw'.comp (e.prodCongr (Homeomorph.refl _)).isOpenEmbedding)
      (fun a => by
        show b (w (a, _)) = w' (e a, _)
        rw [hw0]
        exact (hw0' (e a)).symm)
  let top : manifoldBoundary 3 M' ≃ₜ manifoldBoundary 3 M' :=
    { toFun := fun y => (G (1, y)).2
      invFun := fun y => (G.symm (1, y)).2
      left_inv := fun y => by
        simp [show (1, (G (1, y)).2) = G (1, y) from Prod.ext (hG (1, y)).symm rfl]
      right_inv := fun y => by
        have h1 : (G.symm (1, y)).1 = 1 := by rw [← hG (G.symm (1, y)), G.apply_symm_apply]
        simp [show (1, (G.symm (1, y)).2) = G.symm (1, y) from Prod.ext h1.symm rfl]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨b.trans top, ((Homeomorph.refl I).prodCongr b).trans G, fun p => hG _,
    fun x => hG0 (b x), fun x => Prod.ext (hG _) rfl, fun u a ha => ?_, fun a => !ε a,
    hε.comp (!·), fun q ha hq => ?_⟩
  · have h1 := hGm u ⟨a, ha⟩
    simp only [comp_apply, hw0] at h1
    exact congrArg Prod.snd h1
  · set a : {a : manifoldBoundary 3 M // (a : M) ∈ S} := ⟨⟨q.1, hq⟩, q.1.2⟩
    let lift : Icc (-2 : ℝ) 2 → Ioo (-3 : ℝ) 3 := fun t =>
      ⟨t, by linarith [t.2.1], by linarith [t.2.2]⟩
    have h1 := congrArg Prod.snd (hGb a (lift q.2) (lift (SurfaceBand.turn (!ε a) q.2))
      (abs_le.2 q.2.2) (by cases hεa : ε a <;> simp [lift, SurfaceBand.turn]))
    rw [show (⟨_, ha⟩ : manifoldBoundary 3 M) = w (a, lift q.2) from Subtype.ext (hwv a _).symm]
    exact (congrArg Subtype.val h1).trans (hwv' (e a) _)

end Canon.CutFrame
