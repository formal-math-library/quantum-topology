import Canon.Other.Proofs.Lemmas.FiniteGauge.DisjointUnion
import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.HomeomorphPush
import Canon.Other.Proofs.Lemmas.Manifold.SplitComplex
import Canon.Other.Proofs.Lemmas.Manifold.Stellar.Linearize
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.Triangulation.Oriented

/-!
# Oriented triangulations of disjoint unions

An oriented triangulation is carried along orientation-preserving homeomorphisms, and an oriented
triangulation of a disjoint union falls apart into oriented triangulations of the summands.

## Main results

* `OrientedSingularManifold.IsOrientedTriangulation.transport`.
* `OrientedSingularManifold.IsOrientedTriangulation.exists_parts`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {V : Type} [DecidableEq V] [Fintype V]

omit [DecidableEq V] in
/-- Closed simplices are preconnected. -/
theorem isPreconnected_closedSimplex (s : Finset V) : IsPreconnected (closedSimplex s) := by
  refine Convex.isPreconnected (fun x hx y hy a b ha hb hab => ⟨?_, fun v hv => ?_⟩)
  · exact convex_stdSimplex ℝ V hx.1 hy.1 ha hb hab
  · simp [hx.2 v hv, hy.2 v hv]

namespace OrderedSimplicialComplex

variable (K : OrderedSimplicialComplex V)

/-- A vertex as a point of the realisation. -/
def vertexPoint (v : V) : geometricRealization K.toAbstractSimplicialComplex :=
  ⟨Pi.single v 1, mem_iUnion₂.2 ⟨{v}, K.singleton_mem v, single_mem_stdSimplex ℝ v,
    fun w hw => Pi.single_eq_of_ne (by simpa using hw) 1⟩⟩

theorem vertexPoint_mem_closedSimplex {v : V} {s : Finset V} (hv : v ∈ s) :
    (K.vertexPoint v).1 ∈ closedSimplex s :=
  ⟨single_mem_stdSimplex ℝ v, fun _ hw => Pi.single_eq_of_ne (fun h => hw (by rwa [h])) 1⟩

variable {K}

/-- Over a face a map to a space lies on one side of a clopen set. -/
theorem mem_iff_of_mem_closedSimplex {X : Type*} [TopologicalSpace X]
    (h : C(geometricRealization K.toAbstractSimplicialComplex, X)) {U : Set X} (hU : IsClopen U)
    {s : Finset V} (hs : s ∈ K.faces) {x y : geometricRealization K.toAbstractSimplicialComplex}
    (hx : x.1 ∈ closedSimplex s) (hy : y.1 ∈ closedSimplex s) : h x ∈ U ↔ h y ∈ U := by
  have hsub : closedSimplex s ⊆ geometricRealization K.toAbstractSimplicialComplex :=
    fun z hz => mem_iUnion₂.2 ⟨s, hs, hz⟩
  have hpre : IsPreconnected (Subtype.val ⁻¹' closedSimplex s :
      Set (geometricRealization K.toAbstractSimplicialComplex)) := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
    exact isPreconnected_closedSimplex s
  have hV : IsClopen (h ⁻¹' U) := hU.preimage h.continuous
  exact ⟨fun hx' => hpre.subset_isClopen hV ⟨x, hx, hx'⟩ hy,
    fun hy' => hpre.subset_isClopen hV ⟨y, hy, hy'⟩ hx⟩

/-- The vertices over a clopen set split the complex. -/
theorem isSplitBy_preimage {X : Type*} [TopologicalSpace X]
    (h : C(geometricRealization K.toAbstractSimplicialComplex, X)) {U : Set X} (hU : IsClopen U) :
    K.IsSplitBy {v | h (K.vertexPoint v) ∈ U} := fun _ hs _ ha _ hb haU =>
  (mem_iff_of_mem_closedSimplex h hU hs (K.vertexPoint_mem_closedSimplex ha)
    (K.vertexPoint_mem_closedSimplex hb)).1 haU

variable {W : Type} [DecidableEq W] [Fintype W] (e : W ↪ V)

omit [DecidableEq W] in
/-- The weights of a point of the realisation of a part lie on a face of the whole. -/
theorem map_mem_closedSimplex {x : stdSimplex ℝ W} {s : Finset W}
    (hx : (x : W → ℝ) ∈ closedSimplex s) :
    (stdSimplex.map e x : V → ℝ) ∈ closedSimplex (s.map e) := by
  refine ⟨(stdSimplex.map e x).2, fun v hv => ?_⟩
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_zero fun w hw => hx.2 w fun hws => hv ?_
  exact (Finset.mem_filter.1 hw).2 ▸ Finset.mem_map_of_mem e hws

omit [Fintype V] in
theorem mem_stdSimplex_of_mem_realization
    (x : geometricRealization (K.pullback e).toAbstractSimplicialComplex) :
    x.1 ∈ stdSimplex ℝ W :=
  let ⟨_, _, hx⟩ := mem_iUnion₂.1 x.2
  hx.1

/-- A point of the realisation of a part, as a point of that of the whole. -/
def realizationMap : C(geometricRealization (K.pullback e).toAbstractSimplicialComplex,
    geometricRealization K.toAbstractSimplicialComplex) where
  toFun x := ⟨(stdSimplex.map e ⟨x.1, mem_stdSimplex_of_mem_realization e x⟩ : V → ℝ),
    let ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
    mem_iUnion₂.2 ⟨s.map e, hs, map_mem_closedSimplex e hx⟩⟩
  continuous_toFun := (continuous_subtype_val.comp ((stdSimplex.continuous_map e).comp
    (continuous_subtype_val.subtype_mk _))).subtype_mk _

theorem realizationMap_apply (x : geometricRealization (K.pullback e).toAbstractSimplicialComplex)
    (v : V) : (realizationMap e x).1 v = ∑ w ∈ {w | e w = v}, x.1 w :=
  FunOnFinite.linearMap_apply_apply ℝ ℝ e x.1 v

theorem realizationMap_apply_embedding
    (x : geometricRealization (K.pullback e).toAbstractSimplicialComplex) (w : W) :
    (realizationMap e x).1 (e w) = x.1 w := by
  rw [realizationMap_apply, Finset.sum_eq_single w
    (fun b hb hbw => absurd (e.injective (Finset.mem_filter.1 hb).2) hbw) (by simp)]

theorem realizationMap_injective : Injective (realizationMap (K := K) e) := fun x y h =>
  Subtype.ext (funext fun w => by
    rw [← realizationMap_apply_embedding e x, ← realizationMap_apply_embedding e y, h])

theorem realizationMap_toRealization {n : ℕ} (t : (K.pullback e).Simplex n)
    (s : stdSimplex ℝ (Fin (n + 1))) :
    realizationMap e (t.toRealization s) = (mapSimplex e t).toRealization s :=
  Subtype.ext (congrArg (fun z : stdSimplex ℝ V => (z : V → ℝ)) (stdSimplex.map_comp_apply t.1 e s))

variable {e}

/-- A point is in the part as soon as a vertex of a simplex through it is. -/
theorem exists_realizationMap_eq (he : K.IsSplitBy (range e))
    {x : geometricRealization K.toAbstractSimplicialComplex} {s : Finset V} (hs : s ∈ K.faces)
    (hx : x.1 ∈ closedSimplex s) {a : V} (ha : a ∈ s) (hae : a ∈ range e) :
    ∃ y, realizationMap e y = x := by
  have hse : ∀ b ∈ s, b ∈ range e := fun b hb => he s hs a ha b hb hae
  have hpre : (s.preimage e e.injective.injOn).map e = s := by
    ext b
    simp only [Finset.mem_map, Finset.mem_preimage]
    refine ⟨fun ⟨_, hw, hwb⟩ => hwb ▸ hw, fun hb => ?_⟩
    obtain ⟨w, rfl⟩ := hse b hb
    exact ⟨w, hb, rfl⟩
  have hsum : ∑ w, x.1 (e w) = 1 := by
    have h := Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
      fun b _ hb => hx.2 b fun hbs => hb (by
        obtain ⟨w, rfl⟩ := hse b hbs
        exact Finset.mem_map_of_mem e (Finset.mem_univ w))
    rw [Finset.sum_map] at h
    exact h.trans hx.1.2
  let y : geometricRealization (K.pullback e).toAbstractSimplicialComplex :=
    ⟨fun w => x.1 (e w), mem_iUnion₂.2 ⟨s.preimage e e.injective.injOn,
      show (s.preimage e e.injective.injOn).map e ∈ K.faces by rwa [hpre],
      ⟨fun w => hx.1.1 _, hsum⟩, fun w hw => hx.2 _ fun h => hw (by simpa using h)⟩⟩
  refine ⟨y, Subtype.ext (funext fun v => ?_)⟩
  by_cases hv : v ∈ range e
  · obtain ⟨w, rfl⟩ := hv
    exact realizationMap_apply_embedding e y w
  · rw [realizationMap_apply, hx.2 v fun h => hv (hse v h)]
    exact Finset.sum_eq_zero fun w hw => absurd ⟨w, (Finset.mem_filter.1 hw).2⟩ hv

/-- Where a homeomorphism to a space containing `Y` as a clopen set takes the vertices of a part
into `Y`, the realisation of the part is homeomorphic to `Y`. -/
theorem exists_homeomorph_part {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (h : geometricRealization K.toAbstractSimplicialComplex ≃ₜ X) {j : Y → X}
    (hj : IsEmbedding j) (hU : IsClopen (range j))
    (hA : ∀ v, v ∈ range e ↔ h (K.vertexPoint v) ∈ range j) :
    ∃ φ : geometricRealization (K.pullback e).toAbstractSimplicialComplex ≃ₜ Y,
      ∀ y, j (φ y) = h (realizationMap e y) := by
  have hside : ∀ {x : geometricRealization K.toAbstractSimplicialComplex} {s} (_ : s ∈ K.faces),
      x.1 ∈ closedSimplex s → ∀ {a}, a ∈ s → (h x ∈ range j ↔ a ∈ range e) :=
    fun hs hx _ ha => ((mem_iff_of_mem_closedSimplex (⟨h, h.continuous⟩ : C(_, X)) hU hs hx
      (K.vertexPoint_mem_closedSimplex ha)).trans (hA _).symm)
  have hin : ∀ y, h (realizationMap (K := K) e y) ∈ range j := fun y => by
    obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
    obtain ⟨w, hw⟩ := ((K.pullback e).isRelLowerSet_faces hs).1
    refine (hside (s := s.map e) hs ?_ (Finset.mem_map_of_mem e hw)).2 ⟨w, rfl⟩
    exact map_mem_closedSimplex e (x := ⟨y.1, mem_stdSimplex_of_mem_realization e y⟩) hy
  choose f hf using hin
  have hsplit : K.IsSplitBy (range e) := by
    rw [show range e = {v | h (K.vertexPoint v) ∈ range j} from Set.ext hA]
    exact isSplitBy_preimage (⟨h, h.continuous⟩ : C(_, X)) hU
  have hbij : Bijective f := by
    refine ⟨fun a b hab => realizationMap_injective e (h.injective ?_), fun y => ?_⟩
    · rw [← hf a, ← hf b, hab]
    · obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 (h.symm (j y)).2
      obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces hs).1
      obtain ⟨z, hz⟩ := exists_realizationMap_eq hsplit hs hx ha
        ((hside hs hx ha).1 ⟨y, (h.apply_symm_apply _).symm⟩)
      exact ⟨z, hj.injective (by rw [hf, hz, h.apply_symm_apply])⟩
  have hc : Continuous f := hj.continuous_iff.2 <| by
    rw [show j ∘ f = h ∘ realizationMap (K := K) e from funext hf]
    exact h.continuous.comp (realizationMap e).continuous
  have : CompactSpace (geometricRealization (K.pullback e).toAbstractSimplicialComplex) :=
    isCompact_iff_compactSpace.1 (Stellar.isCompact_geometricRealization _)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hc, hf⟩

end OrderedSimplicialComplex

namespace OrientedSingularManifold.IsOrientedTriangulation

open OrderedSimplicialComplex

variable {T : OrientedSingularManifold V}

/-- An oriented triangulation is carried along an orientation-preserving homeomorphism. -/
theorem transport {M M' : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [TopologicalSpace M']
    [T2Space M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M']
    {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) M'}
    {h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M}
    (hT : T.IsOrientedTriangulation h o) (f : M ≃ₜ M')
    (hf : IsTopologicallyOrientationPreserving o o' f) :
    T.IsOrientedTriangulation (h.trans f) o' := by
  let g : C(M, M') := ⟨f, f.continuous⟩
  have hg : IsFundamentalCycle o' (pushChain g 3
      (∑ t : T.Simplex 3, (T.sign t : ℤ) • SingularSimplex.toChain
        (ContinuousMap.comp ⟨h, h.continuous⟩ t.toRealization))) := by
    refine isFundamentalCycle_iff.2 ⟨?_, fun x _ => ?_⟩
    · show singularBoundary M' 2 (pushChain g 3 _) ∈ _
      have hz : singularBoundary M 2 (∑ t : T.Simplex 3, (T.sign t : ℤ) • SingularSimplex.toChain
          (ContinuousMap.comp ⟨h, h.continuous⟩ t.toRealization)) = 0 :=
        IsFundamentalCycle.isSingularCycle hT
      rw [← pushChain_singularBoundary, hz, map_zero]
      exact zero_mem _
    · have := HasLocalOrientationClass.pushChain_of_injective (f := g) f.injective hf
        (IsFundamentalCycle.hasLocalOrientationClass hT (f.symm x))
      rwa [show g (f.symm x) = x from f.apply_symm_apply x] at this
  unfold IsOrientedTriangulation
  convert hg using 1
  simp only [map_sum, map_zsmul, pushChain_toChain]
  rfl

/-- An oriented triangulation of a disjoint union falls apart into oriented triangulations of
the summands. -/
theorem exists_parts {Y Z : ClosedOrientedManifold 3}
    {h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ (Y.disjointUnion Z).carrier}
    (hT : T.IsOrientedTriangulation h (Y.disjointUnion Z).orientation) :
    ∃ (nY nZ : ℕ) (e : Fin nY ↪ V) (e' : Fin nZ ↪ V) (he : T.IsSplitBy (range e))
      (hc : range e' = (range e)ᶜ)
      (hY : geometricRealization (T.part e he).toAbstractSimplicialComplex ≃ₜ Y.carrier)
      (hZ : geometricRealization (T.part e' (hc ▸ he.compl)).toAbstractSimplicialComplex ≃ₜ
        Z.carrier),
      (T.part e he).IsOrientedTriangulation hY Y.orientation ∧
        (T.part e' (hc ▸ he.compl)).IsOrientedTriangulation hZ Z.orientation := by
  classical
  let A : Set V := {v | h (T.toOrderedSimplicialComplex.vertexPoint v) ∈ range
    (Sum.inl : Y.carrier → Y.carrier ⊕ Z.carrier)}
  let e : Fin (Fintype.card A) ↪ V :=
    (Fintype.equivFin A).symm.toEmbedding.trans (Embedding.subtype _)
  let e' : Fin (Fintype.card ↥Aᶜ) ↪ V :=
    (Fintype.equivFin ↥Aᶜ).symm.toEmbedding.trans (Embedding.subtype _)
  have hre : range e = A := by
    ext v
    exact ⟨fun ⟨i, hi⟩ => hi ▸ ((Fintype.equivFin A).symm i).2,
      fun hv => ⟨Fintype.equivFin A ⟨v, hv⟩, by simp [e]⟩⟩
  have hre' : range e' = Aᶜ := by
    ext v
    exact ⟨fun ⟨i, hi⟩ => hi ▸ ((Fintype.equivFin ↥Aᶜ).symm i).2,
      fun hv => ⟨Fintype.equivFin ↥Aᶜ ⟨v, hv⟩, by simp [e']⟩⟩
  have hl : IsClopen (range (Sum.inl : Y.carrier → Y.carrier ⊕ Z.carrier)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  have he : T.IsSplitBy (range e) := hre.symm ▸ isSplitBy_preimage
    (K := T.toOrderedSimplicialComplex) (⟨h, h.continuous⟩ : C(_, _)) hl
  have hc : range e' = (range e)ᶜ := hre'.trans (congrArg _ hre.symm)
  obtain ⟨φ, hφ⟩ := exists_homeomorph_part (e := e) h (IsEmbedding.inl (Y := Z.carrier)) hl
    fun v => by rw [hre]; rfl
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_part (e := e') h (IsEmbedding.inr (X := Y.carrier))
    ⟨isClosed_range_inr, isOpen_range_inr⟩ fun v => by
      rw [hre', ← Set.isCompl_range_inl_range_inr.compl_eq]
      rfl
  refine ⟨_, _, e, e', he, hc, φ, ψ, ?_⟩
  set cY := ∑ t : (T.part e he).Simplex 3, ((T.part e he).sign t : ℤ) • SingularSimplex.toChain
    (ContinuousMap.comp ⟨φ, φ.continuous⟩ t.toRealization)
  set cZ := ∑ t : (T.part e' (hc ▸ he.compl)).Simplex 3,
    ((T.part e' (hc ▸ he.compl)).sign t : ℤ) • SingularSimplex.toChain
      (ContinuousMap.comp ⟨ψ, ψ.continuous⟩ t.toRealization)
  have hsum : (∑ t : T.Simplex 3, (T.sign t : ℤ) • SingularSimplex.toChain
      (ContinuousMap.comp ⟨h, h.continuous⟩ t.toRealization)) =
      pushChain inlMap 3 cY + pushChain inrMap 3 cZ := by
    rw [← (Equiv.ofBijective _ (mapSimplex_sum_bijective he hc 3)).sum_comp, Fintype.sum_sum_type]
    simp only [cY, cZ, map_sum, map_zsmul, pushChain_toChain]
    congr 1 <;> refine Finset.sum_congr rfl fun t _ => ?_ <;>
      refine congrArg₂ (fun (a : ℤ) b => a • SingularSimplex.toChain b) rfl
        (ContinuousMap.ext fun s => ?_)
    · exact (congrArg h (realizationMap_toRealization e t s)).symm.trans (hφ _).symm
    · exact (congrArg h (realizationMap_toRealization e' t s)).symm.trans (hψ _).symm
  unfold IsOrientedTriangulation at hT
  rw [hsum] at hT
  have hfund : IsFundamentalCycle (Y.orientation.sum Z.orientation)
      (pushChain inlMap 3 cY + pushChain inrMap 3 cZ) := hT
  have h1 := hfund.leftPart
  have h2 := hfund.rightPart
  rw [leftPart_add] at h1
  rw [rightPart_add] at h2
  exact ⟨h1, h2⟩

end OrientedSingularManifold.IsOrientedTriangulation

end Canon

end
