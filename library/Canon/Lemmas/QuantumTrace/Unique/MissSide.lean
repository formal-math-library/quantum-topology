/-
Two quantum traces agree, on a disjoint union of triangles, on the stated tangles that lie in
one triangle and miss one of its sides.
-/
import Canon.Lemmas.QuantumTrace.TraceUnique
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Skein.TangleLocalImage
import Canon.Lemmas.Skein.VerticalArcEnds
import Canon.Lemmas.Surface.IdealTriangulation.GlueSide
import Mathlib.Data.Countable.Small

/-!
# Quantum traces on a disjoint union of triangles: tangles that miss a side

A disjoint union of several triangles is not the result of a gluing, so the State Sum Property
says nothing about it directly.  It does so through the surface obtained by gluing a side of one
triangle to a side of another one: a stated tangle that lies in one triangle and does not touch
the glued side of that triangle goes to a stated tangle of the glued surface which is cut open
in one way only, both into the disjoint union and into the triangle and the rest.  Hence two
families with the State Sum Property which agree on single triangles agree on such a tangle.

## Main results

* `Skein.IsQuantumTrace.apply_mk_eq_of_misses_side`: agreement on a stated tangle of a disjoint
  union of triangles that lies in one face and misses one of its sides.
* `Skein.IsQuantumTrace.apply_mk_eq_of_isElementaryValue`: agreement on the stated tangles of
  the Elementary Cases over the faces of a disjoint union of triangles.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Set Topology

universe u v t

noncomputable section

namespace Surface

namespace IdealTriangulation

section Boundary

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S'] {F E F' E' : Type*}
  {T : IdealTriangulation S F E} {T' : IdealTriangulation S' F' E'}

/-- Two boundary points of a triangulated surface lie on the same component of the boundary as
soon as two points of boundary edges of another triangulated surface do, when the edges of the
two points are the same as soon as the edges of the other two points are. -/
theorem connectedComponentIn_boundary_eq_of_edgeSet {x y : S} {x' y' : S'} {a b : E}
    {a' b' : E'} (ha : T.IsBoundaryEdge a) (hb : T.IsBoundaryEdge b) (hx : x ∈ T.edgeSet a)
    (hy : y ∈ T.edgeSet b) (ha' : T'.IsBoundaryEdge a') (hb' : T'.IsBoundaryEdge b')
    (hx' : x' ∈ T'.edgeSet a') (hy' : y' ∈ T'.edgeSet b') (hab : a' = b' → a = b)
    (h : connectedComponentIn ((𝓡∂ 2).boundary S') x' =
      connectedComponentIn ((𝓡∂ 2).boundary S') y') :
    connectedComponentIn ((𝓡∂ 2).boundary S) x = connectedComponentIn ((𝓡∂ 2).boundary S) y := by
  rw [connectedComponentIn_boundary_eq ha' hx', connectedComponentIn_boundary_eq hb' hy'] at h
  have hab' : a' = b' := by
    by_contra hne
    exact Set.disjoint_left.1 (T'.edgeSet_disjoint hne) hx' (h ▸ hx')
  rw [connectedComponentIn_boundary_eq ha hx, connectedComponentIn_boundary_eq hb hy, hab hab']

/-- A point of a face which is a boundary point of the surface lies on a side of the
triangle. -/
theorem exists_side_of_faceMap_mem_boundary {f : F} {a : idealTriangle}
    (hb : T.faceMap f a ∈ (𝓡∂ 2).boundary S) : ∃ k : Fin 3, (a : Fin 3 → ℝ) (k + 2) = 0 := by
  obtain ⟨e, he, hxe⟩ := mem_boundary_iff.1 hb
  obtain ⟨g, l, rfl⟩ := T.side_surjective e
  exact ⟨l, ((faceMap_mem_edgeSet_iff_of_isBoundaryEdge he).1 hxe).2⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- When no two sides carry the same label, a face does not meet the sides of the other
faces. -/
theorem notMem_edgeSet_of_mem_faceSet
    (hside : Function.Injective fun p : F × Fin 3 => T.side p.1 p.2) {f g : F} (hgf : g ≠ f)
    (l : Fin 3) {s : S} (hs : s ∈ T.faceSet f) : s ∉ T.edgeSet (T.side g l) := by
  obtain ⟨a, rfl⟩ := hs
  intro h
  exact hgf ((faceMap_mem_edgeSet_iff_of_isBoundaryEdge
    (isBoundaryEdge_of_injective hside _)).1 h).1.symm

end Boundary

end IdealTriangulation

end Surface

namespace Skein

namespace IsQuantumTrace

open Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr Tr' : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  [Fintype F] {lam : Surface.IdealTriangulation S F E}

/-- **Agreement on the tangles of a disjoint union of triangles that miss a side.**  Let two
families have the State Sum Property and agree on every smooth triangle.  On a smooth
triangulated surface no two sides of which carry the same label, they agree on every stated
tangle that lies over one face and does not meet one of the sides of that face. -/
theorem apply_mk_eq_of_misses_side (hTr : IsQuantumTrace w Tr) (hTr' : IsQuantumTrace w Tr')
    (htri : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t)
      [Fintype F] [Subsingleton F] (lam : Surface.IdealTriangulation S F E)
      (h : lam.IsSmooth (𝓡∂ 2) o), (∀ f : F, Function.Injective (lam.side f)) →
      Tr S o F E lam h = Tr' S o F E lam h)
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (K : StatedSurfaceTangle (𝓡∂ 2) S) (f : F) (k : Fin 3)
    (hKf : ∀ p ∈ K.1.1, p.1 ∈ lam.faceSet f)
    (hKk : ∀ p ∈ K.1.1, p.1 ∉ lam.edgeSet (lam.side f k)) :
    Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) =
      Tr' S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) := by
  classical
  by_cases hF : ∀ g, g = f
  · have : Subsingleton F := ⟨fun a b => (hF a).trans (hF b).symm⟩
    rw [htri S o F E lam h fun f' a b hab =>
      (Prod.mk.inj (hside (a₁ := (f', a)) (a₂ := (f', b)) hab)).2]
  simp only [not_forall] at hF
  obtain ⟨g, hgf⟩ := hF
  have : Small.{u} F := Countable.toSmall F
  have hne : lam.side f k ≠ lam.side g 0 := fun he =>
    hgf (Prod.mk.inj (hside (a₁ := (f, k)) (a₂ := (g, 0)) he)).1.symm
  have h₁ := isBoundaryEdge_of_injective hside (lam.side f k)
  have h₂ := isBoundaryEdge_of_injective hside (lam.side g 0)
  have : Fact (SideLeTwo (lam.shrinkGluedSide hne)) :=
    ⟨lam.sideLeTwo_shrinkGluedSide hne h₁ h₂⟩
  -- the glued surface and the self-gluing onto it
  set G' := lam.shrinkGluedSelfGluing hne h₁ h₂ with hG'def
  have hlam' := isSmooth_shrinkGlued hne h₁ h₂
  have hG' : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G'.map := h.contMDiff_shrinkGluedMap hne hside
  have hG'o : o.Preserves IdealRealization.orientation G'.map :=
    h.preserves_shrinkGluedMap hne hside
  -- the tangle lies over the face `f` minus its side `k`, where the gluing does nothing
  have hKV : ∀ p ∈ K.1.1, p.1 ∈ lam.faceSet f \ lam.edgeSet (lam.side f k) :=
    fun p hp => ⟨hKf p hp, hKk p hp⟩
  have hVuniq : ∀ x ∈ lam.faceSet f \ lam.edgeSet (lam.side f k), ∀ y,
      G'.map y = G'.map x → y = x := by
    intro x hx y hyx
    rcases G'.eq_or_mem_of_map_eq hyx with e | ⟨-, hx₂⟩ | ⟨-, hx₁⟩
    · exact e
    · exact absurd hx₂ (notMem_edgeSet_of_mem_faceSet hside hgf 0 hx.1)
    · exact absurd hx₁ hx.2
  have hVne : ∀ x ∈ lam.faceSet f \ lam.edgeSet (lam.side f k), ∀ e : E, x ∈ lam.edgeSet e →
      e ≠ lam.side f k ∧ e ≠ lam.side g 0 := by
    intro x hx e hxe
    refine ⟨fun he => hx.2 (he ▸ hxe), fun he => ?_⟩
    exact notMem_edgeSet_of_mem_faceSet hside hgf 0 hx.1 (he ▸ hxe)
  have hVbd : ∀ x ∈ lam.faceSet f \ lam.edgeSet (lam.side f k), x ∈ (𝓡∂ 2).boundary S →
      G'.map x ∈ (𝓡∂ 2).boundary (IdealRealization (lam.shrinkGluedSide hne)) := by
    intro x hx hxb
    obtain ⟨e, he, hxe⟩ := mem_boundary_iff.1 hxb
    exact G'.map_mem_boundary he (hVne x hx e hxe).1 (hVne x hx e hxe).2 hxe
  have hVcomp : ∀ x ∈ lam.faceSet f \ lam.edgeSet (lam.side f k),
      ∀ y ∈ lam.faceSet f \ lam.edgeSet (lam.side f k), x ∈ (𝓡∂ 2).boundary S →
      y ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization (lam.shrinkGluedSide hne)))
          (G'.map x) =
        connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization (lam.shrinkGluedSide hne)))
          (G'.map y) →
      connectedComponentIn ((𝓡∂ 2).boundary S) x =
        connectedComponentIn ((𝓡∂ 2).boundary S) y := by
    intro x hx y hy hxb hyb hc
    obtain ⟨a, ha, hxa⟩ := mem_boundary_iff.1 hxb
    obtain ⟨b, hb, hyb'⟩ := mem_boundary_iff.1 hyb
    refine connectedComponentIn_boundary_eq_of_edgeSet ha hb hxa hyb'
      ((G'.isBoundaryEdge_edgeMap_iff a).2 ⟨ha, hVne x hx a hxa⟩)
      ((G'.isBoundaryEdge_edgeMap_iff b).2 ⟨hb, hVne y hy b hyb'⟩)
      (G'.image_edgeSet a ▸ mem_image_of_mem _ hxa)
      (G'.image_edgeSet b ▸ mem_image_of_mem _ hyb') (fun hab => ?_) hc
    rcases (G'.edgeMap_eq_iff a b).1 hab with e | ⟨e, -⟩ | ⟨e, -⟩
    · exact e
    · exact absurd e (hVne x hx a hxa).1
    · exact absurd e (hVne x hx a hxa).2
  obtain ⟨K', hK'1, hK'2⟩ := StatedTangle.exists_image_of_injOn hG' hG'o
    (fun x hx y hy hxy => (hVuniq y hy x hxy)) hVbd hVcomp K hKV
  have hSG : StatedTangle.IsSelfGluing G'.map K' K :=
    StatedTangle.isSelfGluing_of_image G'.boundarySelfGluing hVuniq hKV hK'1 hK'2
  refine apply_mk_eq_of_forall_isSelfGluing_eq hTr hTr' h hlam' G' hG' hG'o hSG
    (fun L hL => StatedTangle.eq_of_isSelfGluing_image hVuniq hVbd hKV hK'1 hK'2 hL) ?_
  -- the glued surface is also the gluing of the face `f` and of the other faces
  set G := partGluing hne (· = f) hside ⟨f, rfl, k, rfl⟩ ⟨g, hgf, 0, rfl⟩ with hGdef
  have hS₁ : Subsingleton {g' : F // g' = f} := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  have hpinj := part_side_injective (· = f) hside
  have hpb : ∀ e, (lam.part (· = f)).IsBoundaryEdge e := isBoundaryEdge_of_injective hpinj
  -- the piece of the tangle in the face `f`: its image under the folding map
  have hc₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (foldMap hside f) := h.contMDiff_foldMap hside f
  have hc₁o : o.Preserves IdealRealization.orientation (foldMap hside f) :=
    h.preserves_foldMap hside f
  have hWinj : InjOn (foldMap hside f) (lam.faceSet f) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    rw [foldMap_faceMap, foldMap_faceMap] at hab
    rw [((faceMap_eq_faceMap_iff_of_injective hpinj).1 hab).2]
  have hWbd : ∀ x ∈ lam.faceSet f, x ∈ (𝓡∂ 2).boundary S →
      foldMap hside f x ∈ (𝓡∂ 2).boundary (IdealRealization (lam.partSide (· = f))) := by
    rintro _ ⟨a, rfl⟩ hb
    obtain ⟨l, hl⟩ := exists_side_of_faceMap_mem_boundary hb
    rw [foldMap_faceMap]
    exact edgeSet_subset_boundary (hpb _) ((lam.part (· = f)).faceMap_mem_edgeSet hl)
  have hWcomp : ∀ x ∈ lam.faceSet f, ∀ y ∈ lam.faceSet f, x ∈ (𝓡∂ 2).boundary S →
      y ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization (lam.partSide (· = f))))
          (foldMap hside f x) =
        connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization (lam.partSide (· = f))))
          (foldMap hside f y) →
      connectedComponentIn ((𝓡∂ 2).boundary S) x =
        connectedComponentIn ((𝓡∂ 2).boundary S) y := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hxb hyb hc
    obtain ⟨l, hl⟩ := exists_side_of_faceMap_mem_boundary hxb
    obtain ⟨l', hl'⟩ := exists_side_of_faceMap_mem_boundary hyb
    rw [foldMap_faceMap, foldMap_faceMap] at hc
    refine connectedComponentIn_boundary_eq_of_edgeSet
      (isBoundaryEdge_of_injective hside _) (isBoundaryEdge_of_injective hside _)
      (lam.faceMap_mem_edgeSet hl) (lam.faceMap_mem_edgeSet hl') (hpb _) (hpb _)
      ((lam.part (· = f)).faceMap_mem_edgeSet hl) ((lam.part (· = f)).faceMap_mem_edgeSet hl')
      (fun hab => ?_) hc
    rw [← lam.part_side (· = f) ⟨f, rfl⟩ l, ← lam.part_side (· = f) ⟨f, rfl⟩ l', hab]
  obtain ⟨K₁, hK₁1, hK₁2⟩ :=
    StatedTangle.exists_image_of_injOn hc₁ hc₁o hWinj hWbd hWcomp K hKf
  have hrel : ∀ x ∈ lam.faceSet f, G.map₁ (foldMap hside f x) = G'.map x := by
    rintro _ ⟨a, rfl⟩
    rw [foldMap_faceMap, G.map₁_faceMap, G'.map_faceMap]
    rfl
  have hno : ∀ x ∈ lam.faceSet f \ lam.edgeSet (lam.side f k), ∀ z, G.map₂ z ≠ G'.map x := by
    intro x hx z hz
    obtain ⟨g', a, rfl⟩ := (lam.part fun f' => ¬ f' = f).exists_faceMap_eq z
    have hz' : G'.map (lam.faceMap g'.1 a) = G'.map x :=
      (G'.map_faceMap g'.1 a).trans ((G.map₂_faceMap g' a).symm.trans hz)
    have e := hVuniq x hx _ hz'
    obtain ⟨b, hb⟩ := hx.1
    rw [← hb] at e
    exact g'.2 ((faceMap_eq_faceMap_iff_of_injective hside).1 e).1
  have hends : ∀ l, ∀ q ∈ K.1.2 l, q ∈ K.1.1 := fun l q hq =>
    (K.ends_subset_inter_boundary l hq).1
  have hGl : StatedTangle.IsGluing G.map₁ G.map₂ K' K₁
      (StatedTangle.empty (𝓡∂ 2) _ ℤˣ) := by
    refine ⟨G.boundaryGluing, ?_, ?_, fun l p _ => ?_, fun l p _ => ?_, fun l p₁ p₂ hp _ => ?_⟩
    · ext p
      rw [hK₁1, hK'1]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, Prod.ext (hrel q.1 (hKf q hq)).symm rfl⟩
      · rintro ⟨q, hq, hqp⟩
        have e1 : G'.map q.1 = G.map₁ p.1 := congrArg Prod.fst hqp
        have e2 : q.2 = p.2 := congrArg Prod.snd hqp
        have e3 : foldMap hside f q.1 = p.1 :=
          G.isClosedEmbedding_map₁.injective ((hrel q.1 (hKf q hq)).trans e1)
        exact ⟨q, hq, Prod.ext e3 e2⟩
    · refine (eq_empty_iff_forall_notMem.2 fun p hp => ?_).symm
      rw [mem_preimage, hK'1] at hp
      obtain ⟨q, hq, hqp⟩ := hp
      exact hno q.1 (hKV q hq) p.1 (congrArg Prod.fst hqp).symm
    · rw [hK₁2 l, hK'2 l]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, Prod.ext (hrel q.1 (hKf q (hends l q hq))).symm rfl⟩
      · rintro ⟨q, hq, hqp⟩
        have e1 : G'.map q.1 = G.map₁ p.1 := congrArg Prod.fst hqp
        have e2 : q.2 = p.2 := congrArg Prod.snd hqp
        have e3 : foldMap hside f q.1 = p.1 :=
          G.isClosedEmbedding_map₁.injective ((hrel q.1 (hKf q (hends l q hq))).trans e1)
        exact ⟨q, hq, Prod.ext e3 e2⟩
    · rw [hK'2 l]
      constructor
      · intro hp
        exact absurd hp (by simp [StatedTangle.empty])
      · rintro ⟨q, hq, hqp⟩
        exact absurd (congrArg Prod.fst hqp).symm (hno q.1 (hKV q (hends l q hq)) p.1)
    · rw [hK₁2 l]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact absurd (hp.symm.trans (hrel q.1 (hKf q (hends l q hq))))
          (hno q.1 (hKV q (hends l q hq)) p₂.1)
      · intro hp₂
        exact absurd hp₂ (by simp [StatedTangle.empty])
  refine apply_mk_eq_of_isGluing hTr hTr' (lam.isSmooth_part _) (lam.isSmooth_part _) hlam' G
    (contMDiff_partMap hne _) (preserves_partMap hne _) (contMDiff_partMap hne _)
    (preserves_partMap hne _) hGl (fun L₁ L₂ _ => ?_) (fun L₁ L₂ hL => ?_)
  · rw [htri _ _ _ _ (lam.part (· = f)) (lam.isSmooth_part _) fun f₁ a b hab =>
      (Prod.mk.inj (hpinj (a₁ := (f₁, a)) (a₂ := (f₁, b)) hab)).2]
  · have hL₂ : L₂ = StatedTangle.empty (𝓡∂ 2) _ ℤˣ := by
      refine StatedTangle.eq_empty_of_fst_eq_empty ?_
      rw [hL.2.2.1, ← hGl.2.2.1]
      rfl
    rw [hL₂]
    change Tr _ _ _ _ _ _ (op 1) = Tr' _ _ _ _ _ _ (op 1)
    rw [op_one, map_one, map_one]

omit [IsManifold (𝓡∂ 2) ∞ S] [Fintype F] in
/-- On a triangulated surface no two sides of which carry the same label, a stated tangle to
which the Elementary Cases give a value over the face `f` lies over this face and does not meet
one of its sides. -/
theorem IsElementaryValue.exists_misses_side [IsManifold (𝓡∂ 2) ∞ S] [Fintype F]
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) {f : F}
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {y : ChekhovFock R w lam.side}
    (hK : IsElementaryValue w lam f K y) :
    (∀ p ∈ K.1.1, p.1 ∈ lam.faceSet f) ∧
      ∃ k : Fin 3, ∀ p ∈ K.1.1, p.1 ∉ lam.edgeSet (lam.side f k) := by
  obtain ⟨p₁, p₂, ε₁, ε₂, k, hV, hcase⟩ := hK
  have hp : ∃ k₁ k₂ : Fin 3, p₁.1 ∈ lam.edgeSet (lam.side f k₁) ∧
      p₂.1 ∈ lam.edgeSet (lam.side f k₂) ∧ ∃ k₃ : Fin 3, k₃ ≠ k₁ ∧ k₃ ≠ k₂ := by
    rcases hcase with ⟨e1, e2, -⟩ | ⟨-, ⟨t₁, t₂, ⟨x₁, hx₁, -, e1⟩, ⟨x₂, hx₂, -, e2⟩, -⟩, -⟩
    · refine ⟨k + 1, k, e1, e2, k + 2, ?_, ?_⟩ <;> fin_cases k <;> decide
    · refine ⟨k, k, e1 ▸ lam.faceMap_mem_edgeSet hx₁, e2 ▸ lam.faceMap_mem_edgeSet hx₂, k + 1,
        ?_, ?_⟩ <;> fin_cases k <;> decide
  obtain ⟨k₁, k₂, e1, e2, k₃, hk1, hk2⟩ := hp
  have hKf : ∀ p ∈ K.1.1, p.1 ∈ lam.faceSet f := by
    have hV' := hV
    obtain ⟨a, ha, hT, -, -, -, rfl, -⟩ := hV'
    have hB : K.1.1 = a '' bandRect := by
      rw [hT, bandSystemSet_fin_zero_one]
    have hcont : ContinuousOn (fun q => (a q).1) bandRect :=
      continuous_fst.comp_continuousOn (ha.1.2.1 0).continuousOn
    have hpre : IsPreconnected ((fun q => (a q).1) '' bandRect) :=
      (isPreconnected_Icc.prod isPreconnected_Icc).image _ hcont
    have hclopen : IsClopen (lam.faceSet f) :=
      ⟨isClosed_faceSet_of_injective hside f, isOpen_faceSet_of_injective hside f⟩
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
    have hsub := hpre.subset_isClopen hclopen
      ⟨(a (0, 0)).1, ⟨(0, 0), h0, rfl⟩, by
        obtain ⟨f', k', x, he, -, hx⟩ := e1
        obtain ⟨rfl, -⟩ := Prod.mk.inj (hside (a₁ := (f', k')) (a₂ := (f, k₁)) he)
        exact ⟨x, hx⟩⟩
    intro p hp
    rw [hB] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hsub ⟨q, hq, rfl⟩
  refine ⟨hKf, k₃, fun p hp hpe => ?_⟩
  have hb : p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
    TangleStack.mem_boundary_prod_real_iff.2
      (edgeSet_subset_boundary (isBoundaryEdge_of_injective hside _) hpe)
  have hmem : p ∈ {p | ∃ l, p ∈ K.1.2 l} := by
    rw [K.iUnion_ends_eq_inter_boundary]
    exact ⟨hp, hb⟩
  obtain ⟨l, hl⟩ := hmem
  rcases ((StatedTangle.IsVerticalArc.mem_ends_iff hV l p).1 hl).2 with ⟨e, -⟩ | ⟨e, -⟩
  · exact Set.disjoint_left.1 (lam.edgeSet_disjoint fun he =>
      hk1 (Prod.mk.inj (hside (a₁ := (f, k₃)) (a₂ := (f, k₁)) he)).2) hpe (e ▸ e1)
  · exact Set.disjoint_left.1 (lam.edgeSet_disjoint fun he =>
      hk2 (Prod.mk.inj (hside (a₁ := (f, k₃)) (a₂ := (f, k₂)) he)).2) hpe (e ▸ e2)

/-- **Agreement on the Elementary Cases over the faces of a disjoint union of triangles.**  Let
two families have the State Sum Property and agree on every smooth triangle.  On a smooth
triangulated surface no two sides of which carry the same label, they agree on every stated
tangle to which the Elementary Cases give a value over one of the faces: a vertical arc which
turns around a corner of the face, or returns to the side from which it started. -/
theorem apply_mk_eq_of_isElementaryValue (hTr : IsQuantumTrace w Tr)
    (hTr' : IsQuantumTrace w Tr')
    (htri : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t)
      [Fintype F] [Subsingleton F] (lam : Surface.IdealTriangulation S F E)
      (h : lam.IsSmooth (𝓡∂ 2) o), (∀ f : F, Function.Injective (lam.side f)) →
      Tr S o F E lam h = Tr' S o F E lam h)
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (f : F)
    (K : StatedSurfaceTangle (𝓡∂ 2) S) (y : ChekhovFock R w lam.side)
    (hK : IsElementaryValue w lam f K y) :
    Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) =
      Tr' S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) := by
  obtain ⟨hKf, k, hKk⟩ := hK.exists_misses_side hside
  exact apply_mk_eq_of_misses_side hTr hTr' htri h hside K f k hKf hKk

end IsQuantumTrace

end Skein
