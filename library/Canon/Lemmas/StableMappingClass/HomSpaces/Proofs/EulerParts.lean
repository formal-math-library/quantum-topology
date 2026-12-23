/-
The morphisms with positive boundary sorted by the Euler characteristic.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Component
import Canon.Lemmas.StableMappingClass.Classifying.BordismParts
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.Existence
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.GenusComponent
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.StageHom
import Canon.Lemmas.StableMappingClass.HomSpaces.SurfaceEuler

/-!
# Members of one Euler characteristic

The morphisms with positive boundary between two vertices of the cobordism category of complex
lines are sorted by the Euler characteristic of their surfaces.  All surfaces between two given
vertices have as many boundary circles as the ends have, so the characteristic gives the genus.

## Main definitions

* `StableMappingClass.HomSpaces.eulerPart A B x`: the members of Euler characteristic `x`.

## Main results

* `StableMappingClass.HomSpaces.card_circles_eq`
* `StableMappingClass.HomSpaces.component_le_eulerPart`
* `StableMappingClass.HomSpaces.eulerCharacteristic_slice_union`
-/

open Bundle Set Filter Topology Function HigherBord CobordismProgram CategoryTheory Opposite
open AlgebraicTopology (eulerCharacteristic)
open StableMappingClass.PositiveBoundary (slice mem_slice_iff IsPositiveBordism slice_preimage_map
  Reaches)
open StableMappingClass.Classifying
  (toInfinity toInfinity_injective continuous_toInfinity ReferenceEmbedding Marking
  homSSet IsHomGraph constObj)
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.HomSpaces

variable {A B : CobObj ComplexModel ComplexFibre 2 0} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A parametrised family has slices homeomorphic to the surface. -/
theorem nonempty_homeomorph_slice (K : Marking A B S) {l : ℕ}
    {x : (S → ExtSimplex l → (ℕ → ℝ) × ℝ) × Set (GraphInf ComplexModel ComplexFibre 1 l)}
    (hx : K.IsParametrised l x) (s : ExtSimplex l) : Nonempty (S ≃ₜ ↥(slice x.2 s)) := by
  obtain ⟨n, g, ⟨G, hG, hGg⟩, hφg, -⟩ := hx.1.exists_model
  have hc : Continuous fun p => x.1 p s := by
    have : Continuous fun p => toInfinity (G (p, s.1)) :=
      continuous_toInfinity.comp
        (hG.continuous.comp (continuous_id.prodMk continuous_const))
    exact this.congr fun p => by rw [hφg, hGg]
  exact ⟨(hc.isClosedEmbedding (hx.1.injective s)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (hx.2.2 s).symm)⟩

/-- The Euler characteristic of a bordism. -/
abbrev bordismEuler (W : Bordism A B) : ℤ :=
  eulerCharacteristic ↥(slice W.graph (ExtSimplex.vertex 0))

/-- The Euler characteristic of the surface of a marking is that of its member. -/
theorem eulerCharacteristic_eq_bordismEuler {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [CompactSpace S] (K : Marking A B S) :
    eulerCharacteristic S = bordismEuler K.base :=
  AlgebraicTopology.eulerCharacteristic_congr
    (((continuous_toInfinity.comp K.emb.contMDiff.continuous).isClosedEmbedding
      (toInfinity_injective.comp K.emb.injective)).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (K.slice_base (ExtSimplex.vertex 0)).symm))

/-- The points of the two ends at their times. -/
def endSet (A B : CobObj ComplexModel ComplexFibre 2 0) : Set ((ℕ → ℝ) × ℝ) :=
  slice A.cylinder (ExtSimplex.vertex 0) ∩ {p | p.2 = A.time (ExtSimplex.vertex 0)} ∪
    slice B.cylinder (ExtSimplex.vertex 0) ∩ {p | p.2 = B.time (ExtSimplex.vertex 0)}

/-- At the incoming time the slice of a bordism is that of the incoming vertex. -/
theorem slice_inter_left (W : Bordism A B) :
    slice W.graph (ExtSimplex.vertex 0) ∩ {p | p.2 = A.time (ExtSimplex.vertex 0)} =
      slice A.cylinder (ExtSimplex.vertex 0) ∩ {p | p.2 = A.time (ExtSimplex.vertex 0)} := by
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, mem_slice_iff]
  refine and_congr_left fun hp => exists_congr fun z => ?_
  refine and_congr_left fun ⟨_, h2, h3⟩ => ?_
  exact Classifying.mem_iff_mem_cylinder_left W (by rw [h2, h3, hp])

/-- At the outgoing time the slice of a bordism is that of the outgoing vertex. -/
theorem slice_inter_right (W : Bordism A B) :
    slice W.graph (ExtSimplex.vertex 0) ∩ {p | p.2 = B.time (ExtSimplex.vertex 0)} =
      slice B.cylinder (ExtSimplex.vertex 0) ∩ {p | p.2 = B.time (ExtSimplex.vertex 0)} := by
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, mem_slice_iff]
  refine and_congr_left fun hp => exists_congr fun z => ?_
  refine and_congr_left fun ⟨_, h2, h3⟩ => ?_
  exact Classifying.mem_iff_mem_cylinder_right W (by rw [h2, h3, hp])

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The boundary of the surface of a member is the two ends. -/
theorem nonempty_homeomorph_boundary (K : Marking A B S) :
    Nonempty (↥((𝓡∂ 2).boundary S) ≃ₜ ↥(endSet A B)) := by
  have hc : Continuous fun p : S => toInfinity (K.emb.toFun p) :=
    continuous_toInfinity.comp K.emb.contMDiff.continuous
  have hemb := (hc.isClosedEmbedding (toInfinity_injective.comp K.emb.injective)).isEmbedding
  have himage : (fun p => toInfinity (K.emb.toFun p)) '' (𝓡∂ 2).boundary S = endSet A B := by
    rw [endSet, ← slice_inter_left K.base, ← slice_inter_right K.base, ← inter_union_distrib_left,
      K.slice_base, ← image_preimage_eq_range_inter]
    congr 1
    rw [boundary_eq_of_marking K, K.lower_eq, K.upper_eq]
    rfl
  exact ⟨(hemb.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe, himage]))⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **All surfaces between two vertices have as many boundary circles.** -/
theorem card_circles_eq [T2Space S] (K : Marking A B S) {g n : ℕ}
    (h : Surface.IsOfType S g n 0) :
    Nat.card (_root_.ConnectedComponents ↥(endSet A B)) = n := by
  obtain ⟨e⟩ := nonempty_homeomorph_boundary K
  rw [← card_connectedComponents_boundary h]
  exact (Nat.card_congr (FinitePieces.connectedComponentsEquiv e)).symm

/-- The members with positive boundary of one Euler characteristic. -/
def eulerPart (A B : CobObj ComplexModel ComplexFibre 2 0) (x : ℤ) :
    (homSSet A B).Subcomplex where
  obj D := {G | G ∈ (positiveHom A B).obj D ∧ ∀ s, eulerCharacteristic ↥(slice G.1 s) = x}
  map θ G hG := ⟨(positiveHom A B).map θ hG.1, fun s => by
    change eulerCharacteristic ↥(slice (GraphInf.map _ ⁻¹' G.1) s) = x
    rw [slice_preimage_map]
    exact hG.2 _⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The slices of a parametrised member with connected surface reach the outgoing time. -/
theorem reaches_of_isParametrised [PreconnectedSpace S] (K : Marking A B S)
    (hB : (slice B.cylinder (ExtSimplex.vertex 0) ∩
      {p | p.2 = B.time (ExtSimplex.vertex 0)}).Nonempty) {l : ℕ}
    {x : (S → ExtSimplex l → (ℕ → ℝ) × ℝ) × Set (GraphInf ComplexModel ComplexFibre 1 l)}
    (hx : K.IsParametrised l x) (s : ExtSimplex l) :
    Reaches (slice x.2 s) Prod.snd (A.time (ExtSimplex.vertex 0))
      (B.time (ExtSimplex.vertex 0)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_slice K hx s
  have hpre : _root_.IsPreconnected (slice x.2 s) := by
    rw [← Subtype.range_coe (s := slice x.2 s), ← (e.surjective).range_comp]
    exact isPreconnected_range (continuous_subtype_val.comp e.continuous)
  obtain ⟨q, hq⟩ := hB
  rw [← slice_inter_right K.base, K.slice_base] at hq
  obtain ⟨⟨p, rfl⟩, hp⟩ := hq
  have hpb : p ∈ (𝓡∂ 2).boundary S := by
    rw [boundary_eq_of_marking K]
    exact Or.inr (by rw [K.upper_eq]; exact hp)
  have hval : x.1 p s = toInfinity (K.emb.toFun p) := (hx.1.near p hpb s).self_of_nhds
  intro y hy hay
  refine ⟨x.1 p s, ?_, le_of_eq (by rw [hval]; exact hp.symm)⟩
  have hall : slice x.2 s ∩ {q | A.time (ExtSimplex.vertex 0) ≤ q.2} = slice x.2 s := by
    refine inter_eq_left.2 fun q hq => ?_
    rw [hx.2.2 s] at hq
    obtain ⟨w, rfl⟩ := hq
    by_cases hw : w ∈ (𝓡∂ 2).boundary S
    · show A.time (ExtSimplex.vertex 0) ≤ (x.1 w s).2
      rw [show x.1 w s = toInfinity (K.emb.toFun w) from
        (hx.1.near w hw s).self_of_nhds]
      have hlt := (K.base.time_lt (ExtSimplex.vertex 0)).le
      rcases K.boundary_time w hw with h | h
      · exact (K.lower_eq.symm.trans h.symm).le
      · exact hlt.trans (K.upper_eq.symm.trans h.symm).le
    · exact K.lower_eq ▸ (hx.1.mem_Ioo w hw s).1.le
  rw [hall]
  exact hpre.subset_connectedComponentIn hy subset_rfl (hx.2.2 s ▸ mem_range_self p)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The component of a connected member is in the part of its Euler characteristic.** -/
theorem component_le_eulerPart [PreconnectedSpace S] (K : Marking A B S)
    (hB : (slice B.cylinder (ExtSimplex.vertex 0) ∩
      {p | p.2 = B.time (ExtSimplex.vertex 0)}).Nonempty) :
    K.component ≤ eulerPart A B (eulerCharacteristic S) := by
  intro D G hG
  refine ⟨fun s => ?_, fun s => ?_⟩ <;>
    obtain ⟨x, hx, hxs⟩ := Marking.exists_isParametrised_point hG s
  · exact hxs (ExtSimplex.vertex 0) ▸ reaches_of_isParametrised K hB hx (ExtSimplex.vertex 0)
  · obtain ⟨e⟩ := nonempty_homeomorph_slice K hx (ExtSimplex.vertex 0)
    rw [← hxs (ExtSimplex.vertex 0)]
    exact (AlgebraicTopology.eulerCharacteristic_congr e).symm

variable {C : CobObj ComplexModel ComplexFibre 2 0} {S' : Type} [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S'] [CompactSpace S']

/-- **The Euler characteristic adds up** over two successive members. -/
theorem eulerCharacteristic_slice_union [T2Space S] [T2Space S'] (K : Marking A B S)
    (K' : Marking B C S') (o : Manifold.Orientation (𝓡∂ 2) S)
    (o' : Manifold.Orientation (𝓡∂ 2) S') {g n : ℕ} (h : Surface.IsOfType S' g n 0) :
    eulerCharacteristic ↥(slice K.base.graph (ExtSimplex.vertex 0) ∪
        slice K'.base.graph (ExtSimplex.vertex 0)) =
      eulerCharacteristic S + eulerCharacteristic S' := by
  have hbd := boundary_eq_of_marking K
  have hbd' := boundary_eq_of_marking K'
  rw [K.lower_eq, K.upper_eq] at hbd
  rw [K'.lower_eq, K'.upper_eq] at hbd'
  have hb : ∀ x, (toInfinity (K.emb.toFun x)).2 = B.time (ExtSimplex.vertex 0) →
      x ∈ (𝓡∂ 2).boundary S := fun x hx => hbd ▸ Or.inr hx
  have hb' : ∀ x, (toInfinity (K'.emb.toFun x)).2 = B.time (ExtSimplex.vertex 0) →
      x ∈ (𝓡∂ 2).boundary S' := fun x hx => hbd' ▸ Or.inl hx
  have hle : ∀ x, (toInfinity (K.emb.toFun x)).2 ≤ B.time (ExtSimplex.vertex 0) := by
    intro x
    by_cases hx : x ∈ (𝓡∂ 2).boundary S
    · rw [hbd] at hx
      rcases hx with hx | hx
      · exact hx.le.trans (K.base.time_lt _).le
      · exact hx.le
    · exact ((K.emb.mem_Ioo x hx).2.trans_eq K.upper_eq).le
  have hge : ∀ x, B.time (ExtSimplex.vertex 0) ≤ (toInfinity (K'.emb.toFun x)).2 := by
    intro x
    by_cases hx : x ∈ (𝓡∂ 2).boundary S'
    · rw [hbd'] at hx
      rcases hx with hx | hx
      · exact hx.ge
      · exact (K'.base.time_lt _).le.trans hx.ge
    · exact (K'.lower_eq.symm.trans_lt (K'.emb.mem_Ioo x hx).1).le
  rw [K.slice_base, K'.slice_base]
  refine eulerCharacteristic_union_of_levels o o' h
    (continuous_toInfinity.comp K.emb.contMDiff.continuous)
    (continuous_toInfinity.comp K'.emb.contMDiff.continuous)
    (toInfinity_injective.comp K.emb.injective) (toInfinity_injective.comp K'.emb.injective)
    continuous_snd (K.base.time_lt (ExtSimplex.vertex 0)).ne
    (K'.base.time_lt (ExtSimplex.vertex 0)).ne' hle hge (fun x hx => ?_) (fun x hx => ?_)
    hb hb' fun y hy => ?_
  · exact hbd.subset hx
  · exact (hbd'.subset hx).symm
  · rw [← K.slice_base (ExtSimplex.vertex 0), ← K'.slice_base (ExtSimplex.vertex 0)]
    have h₁ := Set.ext_iff.1 (slice_inter_right K.base) y
    have h₂ := Set.ext_iff.1 (slice_inter_left K'.base) y
    simp only [mem_inter_iff, mem_ofPred_eq, hy, and_true] at h₁ h₂
    exact h₁.trans h₂.symm

end StableMappingClass.HomSpaces
