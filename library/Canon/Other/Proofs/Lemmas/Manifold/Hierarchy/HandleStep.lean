import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutGlue
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.HandleWall
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.LiftWalls
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.PieceTransfer
import Canon.Other.Proofs.Lemmas.Topology.CoveringLocallyCompact
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Undoing a disc cut on universal covers

When the universal covers of the components of a side cut along a meridian disc are exhausted by
balls, so are those of the components of the side: the disc is a collared wall, its copies in a
universal cover are discs, and the pieces are components of the cut side.

## Main results

* `Canon.Chartwise.IsHandleCut.isBallExhausted_universalCover`
-/

noncomputable section

open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

/-- A component of a component is a component. -/
theorem connectedComponentIn_inter_connectedComponentIn {X : Type*} [TopologicalSpace X]
    {A B : Set X} {x y : X} (hAB : A ⊆ B) (hy : y ∈ A) (hyx : y ∈ connectedComponentIn B x) :
    connectedComponentIn (A ∩ connectedComponentIn B x) y = connectedComponentIn A y := by
  refine (connectedComponentIn_mono y inter_subset_left).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hy)
      (subset_inter (connectedComponentIn_subset _ _) ?_))
  rw [connectedComponentIn_eq hyx]
  exact connectedComponentIn_mono y hAB

/-- A closed disc is its own universal cover, exhausted by discs. -/
theorem isUniversalCover_id_of_homeomorph_closedDisc {S : Type*} [TopologicalSpace S] [T2Space S]
    (d : closedBall (0 : ℂ) 1 ≃ₜ S) :
    LocallyPathConnectedSpace S ∧ IsUniversalCover (id : S → S) ∧
      IsBallExhausted 2 (univ : Set S) := by
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have := d.compactSpace
  have := d.symm.toHomotopyEquiv.simplyConnectedSpace
  refine ⟨locallyPathConnectedSpace_of_isLocalHomeomorph d.symm.isLocalHomeomorph,
    ⟨isLocalHomeomorph_iff_isCoveringMap.1 (Homeomorph.refl S).isLocalHomeomorph, surjective_id,
      this⟩, fun C _ _ => ?_⟩
  let ι := Complex.orthonormalBasisOneI.repr
  let k : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    (ι.symm.toHomeomorph).subtype fun v => by simp
  exact ⟨fun v => d (k v), d.isEmbedding.comp k.isEmbedding, subset_univ _,
    fun s _ => (d.surjective.comp k.surjective) s⟩

namespace Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h h₁ : N → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

/-- If the universal covers of the components of a side cut along a meridian disc are exhausted
by balls, so are those of the components of the side. -/
theorem IsHandleCut.isBallExhausted_universalCover (hc : IsHandleCut h e τ h₁)
    (he : IsMeridianChart h e) (hh : IsCompactSide h)
    (hlp : LocallyPathConnectedSpace ↥{x | 0 ≤ h x})
    (hlp₁ : LocallyPathConnectedSpace ↥{x | 0 ≤ h₁ x})
    (hball : ∀ y, 0 ≤ h₁ y → ∀ (V : Type) [TopologicalSpace V]
      (g : V → connectedComponentIn {x | 0 ≤ h₁ x} y),
        IsUniversalCover g → IsBallExhausted 3 (univ : Set V))
    {x : N} (hx : 0 ≤ h x) (V : Type) [TopologicalSpace V]
    (g : V → connectedComponentIn {x | 0 ≤ h x} x) (hg : IsUniversalCover g) :
    IsBallExhausted 3 (univ : Set V) := by
  classical
  let X := {x | 0 ≤ h x}
  let P := connectedComponentIn X x
  let Q := {x | 0 ≤ h₁ x}
  have hPX : P ⊆ X := connectedComponentIn_subset _ _
  have hP : IsClosed P := closure_subset_iff_isClosed.1
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal hPX (isClosed_le continuous_const hh.contMDiff.continuous)))
  have hPo : ∃ O, IsOpen O ∧ O ∩ X = P := by
    obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1
      (isOpen_connectedComponent (x := (⟨x, hx⟩ : X)))
    refine ⟨O, hO, ?_⟩
    show O ∩ X = connectedComponentIn X x
    rw [connectedComponentIn_eq_image (show x ∈ X from hx), ← hOc, Subtype.image_preimage_coe,
      inter_comm]
  have hQX : Q ⊆ X := fun y hy => hc.nonneg_of_nonneg he hy
  -- the part is metrisable and locally path connected, with charts
  have hPc : CompactSpace P := isCompact_iff_compactSpace.1 (hh.isCompact.of_isClosed_subset hP hPX)
  have hlP : LocallyPathConnectedSpace P := by
    obtain ⟨O, hO, hOP⟩ := hPo
    let k : (Subtype.val ⁻¹' O : Set X) ≃ₜ P :=
      { toFun := fun z => ⟨z.1.1, hOP.le ⟨z.2, z.1.2⟩⟩
        invFun := fun z => ⟨⟨z.1, hPX z.2⟩, (hOP.ge z.2).1⟩
        left_inv := fun z => rfl
        right_inv := fun z => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have := (hO.preimage (continuous_subtype_val (p := (· ∈ X)))).locallyPathConnectedSpace
    exact locallyPathConnectedSpace_of_isLocalHomeomorph k.symm.isLocalHomeomorph
  have hchart : ∀ z : P, ∃ (O : Set P) (ψ : P → EuclideanSpace ℝ (Fin 3)),
      IsOpen O ∧ z ∈ O ∧ ContinuousOn ψ O ∧ InjOn ψ O := fun z => by
    let φ := chartAt (EuclideanSpace ℝ (Fin 3)) (z : N)
    exact ⟨Subtype.val ⁻¹' φ.source, φ ∘ Subtype.val,
      φ.open_source.preimage continuous_subtype_val, mem_chart_source _ _,
      φ.continuousOn.comp continuous_subtype_val.continuousOn fun _ h' => h',
      fun a ha b hb hab => Subtype.ext (φ.injOn ha hb hab)⟩
  have hgc := hg.isCoveringMap
  have := hg.simplyConnectedSpace
  have : T2Space V := t2Space_of_isCoveringMap hgc
  have : SecondCountableTopology V := secondCountableTopology_of_isCoveringMap hgc
  have : LocallyCompactSpace V := locallyCompactSpace_of_isCoveringMap hgc
  have : MetrizableSpace V := metrizableSpace_of_t3_secondCountable V
  -- a piece below and the pieces of the side
  have hcomp : ∀ y ∈ Q ∩ P, connectedComponentIn (Q ∩ P) y = connectedComponentIn Q y :=
    fun y hy => connectedComponentIn_inter_connectedComponentIn hQX hy.1 hy.2
  by_cases hd : e (0, 0) ∈ P
  · obtain ⟨𝒲, ⟨d⟩, ⟨Φ⟩⟩ := hc.exists_wall he hP hPX hPo hd
    refine 𝒲.isBallExhausted_universalCover hg hchart (fun i => ?_) fun z hz => ?_
    · obtain ⟨h1, h2, h3⟩ := isUniversalCover_id_of_homeomorph_closedDisc d
      exact ⟨h1, fun a γ _ => (h2.simplyConnectedSpace).paths_homotopic _ _, _, _, id, h2, h3⟩
    · -- the piece as a component of the cut side
      have : LocallyPathConnectedSpace ↥(Q ∩ P) := by
        obtain ⟨O, hO, hOP⟩ := hPo
        have heq : ((↑) ⁻¹' (Q ∩ P) : Set Q) = (↑) ⁻¹' O := by
          ext y
          exact ⟨fun h' => (hOP.ge h'.2).1, fun h' => ⟨y.2, hOP.le ⟨h', hQX y.2⟩⟩⟩
        exact locallyPathConnectedSpace_of_isLocalHomeomorph (IsOpenEmbedding.inclusion
          inter_subset_left (heq ▸ hO.preimage continuous_subtype_val)).isLocalHomeomorph
      exact isBallExhausted_components_of_homeomorph Φ (fun y hy U _ q hq => hball y hy.1 U
        (Homeomorph.setCongr (hcomp y hy) ∘ q) ⟨hq.isCoveringMap.homeomorph_comp _,
          (Homeomorph.setCongr (hcomp y hy)).surjective.comp hq.surjective,
          hq.simplyConnectedSpace⟩) hz
  · -- the part is untouched
    have hQP : P ⊆ Q := fun y hy => by
      have hns : y ∉ e '' slab τ := by
        rintro ⟨p, hp, rfl⟩
        refine hd ?_
        have hcon : IsPreconnected (e '' (closedBall 0 1 ×ˢ Icc (-τ) τ)) :=
          ((convex_closedBall (0 : ℂ) 1).isPreconnected.prod isPreconnected_Icc).image e
            (e.continuousOn.mono fun r hr => hc.slab_subset ⟨closedBall_subset_closedBall
              (by linarith [hc.pos]) hr.1, hr.2⟩)
        have hp1 : ‖p.1‖ ≤ 1 := (he.nonneg_iff (hc.slab_subset hp)).1 (hPX hy)
        show e (0, 0) ∈ connectedComponentIn X x
        rw [connectedComponentIn_eq hy]
        refine hcon.subset_connectedComponentIn ⟨p, ⟨mem_closedBall_zero_iff.2 hp1, hp.2⟩, rfl⟩ ?_
          ⟨(0, 0), ⟨by simp, by constructor <;> linarith [hc.pos]⟩, rfl⟩
        rintro _ ⟨r, hr, rfl⟩
        exact (he.nonneg_iff (hc.slab_subset ⟨closedBall_subset_closedBall
          (by linarith [hc.pos]) hr.1, hr.2⟩)).2 (mem_closedBall_zero_iff.1 hr.1)
      show 0 ≤ h₁ y
      have hy' : 0 ≤ h y := hPX hy
      rwa [le_iff_lt_or_eq, hc.pos_iff y hns, eq_comm, hc.eq_zero_iff y hns, eq_comm,
        ← le_iff_lt_or_eq]
    have hxP : x ∈ P := mem_connectedComponentIn hx
    have heq : P = connectedComponentIn Q x :=
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxP hQP).antisymm
        (connectedComponentIn_mono x hQX)
    let k : P ≃ₜ connectedComponentIn Q x := Homeomorph.setCongr heq
    exact hball x (hQP hxP) V (k ∘ g)
      ⟨hgc.homeomorph_comp k, k.surjective.comp hg.surjective, hg.simplyConnectedSpace⟩

end Chartwise

end Canon
