import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphChartCover
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.JetEmbedding
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.LocusClosed
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.IntersectionCohomologyInclusion

/-!
# The jets are the fibre of the graphs over the origin

The graphs of arcs between the windows of levels `a` and `a + N` lie in the locus of loop graphs,
are the points of the locus over the lattice `Λ₀`, and are mapped to it by the projection.

## Main results

* `LanglandsSatake.jetEmbedding_graphLattice`: the jets lie over the origin.
* `LanglandsSatake.range_jetEmbedding_subset`: they lie in the locus of loop graphs.
* `LanglandsSatake.mem_range_jetEmbedding`: they fill the fibre of the locus over the origin.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement ClassicalLanglands

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (a N : ℕ)

/-- A closed point of the jets is the jet of an arc. -/
theorem exists_arcJetPoint_eq [Algebra.Smooth k H] {m : ℕ} {x : (affineJetScheme k H m).left}
    (hx : IsClosed {x})
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H m))))] :
    ∃ η : ArcGroup k H k, (arcJetPoint η m).left (IsLocalRing.closedPoint k) = x := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H m)))
  have hp := pointOfClosedPoint_comp f x hx
  let φ : JetAlgebra k H m →ₐ[k] k :=
    ⟨(Spec.preimage (pointOfClosedPoint f x hx)).hom, fun c => by
      have h : CommRingCat.ofHom (algebraMap k (JetAlgebra k H m)) ≫
          Spec.preimage (pointOfClosedPoint f x hx) = 𝟙 _ :=
        Spec.map_injective (by simpa using hp)
      exact congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of k => f.hom c) h⟩
  obtain ⟨η, hη⟩ := ArcGroup.exists_jetPoint_eq φ
  refine ⟨η, ?_⟩
  change Spec.map (CommRingCat.ofHom (ArcGroup.jetPoint η m).toRingHom) _ = x
  rw [hη, show CommRingCat.ofHom φ.toRingHom = Spec.preimage (pointOfClosedPoint f x hx) from rfl,
    Spec.map_preimage]
  exact pointOfClosedPoint_apply f x hx _

omit [IsAlgClosed k] in
/-- At an arc the embedding is the graph of the arc, as a closed point. -/
theorem jetEmbedding_arcJetPoint_apply (η : ArcGroup k H k)
    (hη : ρ.IsBounded N (ArcGroup.toLoopGroup k H k η)) :
    (jetEmbedding ρ a N).left ((arcJetPoint η (2 * a)).left (IsLocalRing.closedPoint k)) =
      (graphPoint ρ a N (ArcGroup.toLoopGroup k H k η) hη).left
        (IsLocalRing.closedPoint k) := by
  rw [← arcJetPoint_jetEmbedding ρ a N η hη]
  rfl

omit [IsAlgClosed k] in
/-- An arc has every level. -/
theorem isBounded_toLoopGroup_level (η : ArcGroup k H k) :
    ρ.IsBounded N (ArcGroup.toLoopGroup k H k η) := by
  simpa using (isBounded_one ρ N).arc_mul_mul_arc η 1

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X)

include hG P in
/-- **The jets lie over the origin.** -/
theorem jetEmbedding_graphLattice :
    jetEmbedding ρ a N ≫ graphLattice ρ a (a + N) =
      originMap ρ (affineJetScheme k H (2 * a)) (a + N) := by
  have : Algebra.Smooth k H := hG.1
  have hdim := smoothOfRelativeDimension_jets hG (2 * a)
  have : Smooth (affineJetScheme k H (2 * a)).hom :=
    SmoothOfRelativeDimension.smooth (jetsDimension k H (2 * a)) _
  have := isReduced_of_smooth (affineJetScheme k H (2 * a)).hom
  have := ρ.isProper_latticeAmbient (a + N) k
  have := ρ.smooth_latticeAmbient (a + N) k
  have : LocallyOfFiniteType ((jetEmbedding ρ a N ≫ graphLattice ρ a (a + N)).left ≫
      (ρ.latticeAmbient (a + N) k).hom) := by rw [Over.w]; infer_instance
  refine Over.OverMorphism.ext (ext_of_apply_eq (ρ.latticeAmbient (a + N) k).hom Set.univ
    isClosed_univ.isLocallyClosed dense_univ (fun x _ hx => ?_) ?_)
  · have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k
        (JetAlgebra k H (2 * a))))) :=
      inferInstanceAs (LocallyOfFiniteType (affineJetScheme k H (2 * a)).hom)
    obtain ⟨η, rfl⟩ := exists_arcJetPoint_eq hx
    have hη := isBounded_toLoopGroup_level ρ N η
    refine (congrArg (graphLattice ρ a (a + N)).left
      (jetEmbedding_arcJetPoint_apply ρ a N η hη)).trans ?_
    refine (graphLattice_graphPoint_closedPoint ρ hη).trans ?_
    rw [(ρ.loopClosedPoint_eq_iff_class hG P (isBounded_toLoopGroup_level ρ (a + N) η)
      (isBounded_one ρ (a + N))).2
      (loopQuotientPoint_ground_eq_iff.2 ⟨η⁻¹, by rw [map_inv, mul_one]⟩)]
    refine (congrArg (ρ.loopPoint (a + N) (1 : LoopGroup k H k)).left ?_).symm
    exact @Subsingleton.elim (PrimeSpectrum k) _ _ _
  · rw [Over.w, Over.w]

include hG in
/-- **The jets lie in the locus of loop graphs.** -/
theorem range_jetEmbedding_subset :
    Set.range (jetEmbedding ρ a N).left ⊆ loopGraphLocus ρ a N := by
  have : Algebra.Smooth k H := hG.1
  have hdim := smoothOfRelativeDimension_jets hG (2 * a)
  have : Smooth (affineJetScheme k H (2 * a)).hom :=
    SmoothOfRelativeDimension.smooth (jetsDimension k H (2 * a)) _
  have := LocallyOfFiniteType.jacobsonSpace (affineJetScheme k H (2 * a)).hom
  rw [← Set.image_univ, ← closure_closedPoints]
  refine (image_closure_subset_closure_image (jetEmbedding ρ a N).left.continuous).trans
    (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨x, hx, rfl⟩
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k
      (JetAlgebra k H (2 * a))))) :=
    inferInstanceAs (LocallyOfFiniteType (affineJetScheme k H (2 * a)).hom)
  obtain ⟨η, rfl⟩ := exists_arcJetPoint_eq hx
  rw [jetEmbedding_arcJetPoint_apply ρ a N η (isBounded_toLoopGroup_level ρ N η)]
  exact subset_closure ⟨⟨_, isBounded_toLoopGroup_level ρ N η⟩, rfl⟩

include hG P in
/-- **The jets fill the fibre of the locus over the origin.** -/
theorem mem_range_jetEmbedding {x : (graphAmbient ρ a (a + N)).left}
    (hx : x ∈ loopGraphLocus ρ a N) (hxc : IsClosed {x})
    (hq : (graphLattice ρ a (a + N)).left x = ρ.loopClosedPoint (a + N) 1) :
    x ∈ Set.range (jetEmbedding ρ a N).left := by
  obtain ⟨⟨g, hg⟩, rfl⟩ :
      x ∈ Set.range fun g : {g : LoopGroup k H k // ρ.IsBounded N g} =>
      (graphPoint ρ a N g.1 g.2).left.base (IsLocalRing.closedPoint k) :=
    (loopGraphLocus_inter_closedPoints (M := a) (N := N) ρ hG P).le ⟨hx, hxc⟩
  have h := (graphLattice_graphPoint_closedPoint ρ hg).symm.trans hq
  have hga : ρ.IsBounded (a + N) g := hg.mono (Nat.le_add_left N a)
  obtain ⟨η, hη⟩ := (loopQuotientPoint_ground_eq_iff).1
    ((ρ.loopClosedPoint_eq_iff_class hG P hga (isBounded_one ρ (a + N))).1 h)
  rw [mul_one] at hη
  obtain rfl : g = ArcGroup.toLoopGroup k H k η⁻¹ := by rw [map_inv, hη, inv_inv]
  exact ⟨_, jetEmbedding_arcJetPoint_apply ρ a N η⁻¹ hg⟩

end SatakePackage.LanglandsSatake

end
