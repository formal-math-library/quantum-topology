import Canon.ClassicalLanglands.PointsDimension
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.BandClosed
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WindowExtend
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.Schubert.Bridge.LatticePoint

/-!
# Zariski topology and Plücker points on a band

Given that closed subfunctors of `LG/L⁺G` are ind-closed in the lattice model, the `k`-points of
the affine Grassmannian in a band of one degree form a closed set that the Plücker points embed as
a closed subspace of projective space.  So dimensions and irreducible components can be computed
on Plücker points.

## Main results

* `HopfAlgebra.WeightRep.exists_isClosedEmbedding_band`: the embedding.
* `HopfAlgebra.WeightRep.isClosed_image_band`, `HopfAlgebra.WeightRep.isClosed_image_class_iff`:
  closed sets.
* `HopfAlgebra.WeightRep.pointsDimension_image_class`: dimensions.
* `HopfAlgebra.WeightRep.exists_component_points`: components.
-/

noncomputable section

open CategoryTheory Topology

open AlgebraicGeometry (LoopGroup loopQuotient loopQuotientPoint IsClosedSubfunctor
  zariskiTopologyPoints isClosed_zariskiTopologyPoints_iff pointsDimension)

universe u

namespace SatakePackage.HopfAlgebra.WeightRep

open _root_.HopfAlgebra _root_.HopfAlgebra.WeightRep

open SatakePackage

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology
  AlgebraicGeometry.zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ}
  (V : WeightRep D.torus n) [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] [NeZero n]
  (b : D.P.Base)
  (hind : ∀ W : Subfunctor (loopQuotient k H), IsClosedSubfunctor W → V.IsIndClosed
    {g | loopQuotientPoint k H (CommAlgCat.of k k) g ∈ W.obj (CommAlgCat.of k k)})
  {N d : ℕ} {e : ℤ} [Nonempty (Fin d → Fin n × Fin (2 * N))] (hd : (d : ℤ) = n * N + e)

include b hind

omit b [IsAlgClosed k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] [NeZero n]
  [Nonempty (Fin d → Fin n × Fin (2 * N))] in
/-- The band is a closed set of lattices. -/
theorem isClosedSet_band : V.IsClosedSet (V.band N e) := by
  obtain ⟨W, hW, hWk⟩ := isClosed_zariskiTopologyPoints_iff.1
    (isClosed_univ (X := (loopQuotient k H).obj (CommAlgCat.of k k)))
  simpa [hWk] using (hind W hW).2 N e

omit [Nonempty (Fin d → Fin n × Fin (2 * N))] in
/-- The classes of a band form a closed set. -/
theorem isClosed_image_band :
    IsClosed (loopQuotientPoint k H (CommAlgCat.of k k) '' V.band N e) := by
  obtain ⟨W, hW, hWk⟩ := V.exists_subfunctor_of_isClosedSet b (V.isClosedSet_band hind)
    fun g hg g' h => ⟨h ▸ hg.1, (V.degree_eq_of_lattice_eq h).symm.trans hg.2⟩
  refine isClosed_zariskiTopologyPoints_iff.2 ⟨W, hW, Set.ext fun y => ?_⟩
  obtain ⟨g, rfl⟩ := AlgebraicGeometry.loopQuotientPoint_ground_surjective y
  refine (hWk g).trans ⟨fun hg => ⟨g, hg, rfl⟩, fun ⟨g', hg', he⟩ => ?_⟩
  have h := (V.lattice_eq_iff_loopQuotientPoint).2 he
  exact ⟨h ▸ hg'.1, (V.degree_eq_of_lattice_eq h).symm.trans hg'.2⟩

include hd in
/-- The Plücker points embed the classes of a band as a closed subspace of projective space. -/
theorem exists_isClosedEmbedding_band :
    ∃ φ : loopQuotientPoint k H (CommAlgCat.of k k) '' V.band N e →
        Projectivization k ((Fin d → Fin n × Fin (2 * N)) → k),
      IsClosedEmbedding φ ∧ ∀ (g : LoopGroup k H k) (hg : g ∈ V.band N e),
        φ ⟨_, g, hg, rfl⟩ = V.point N d g := by
  choose r hr hrB using fun y : loopQuotientPoint k H (CommAlgCat.of k k) '' V.band N e => y.2
  let φ := fun y => V.point N d (r y)
  have hφ : ∀ (g : LoopGroup k H k) (hg : g ∈ V.band N e), φ ⟨_, g, hg, rfl⟩ = V.point N d g :=
    fun g hg => congrArg (fun Λ => Grassmannian.pluckerPoint d (LaurentSeries.bandWindow N Λ))
      (V.lattice_eq_iff_loopQuotientPoint.2 (hrB ⟨_, g, hg, rfl⟩))
  have hinj : Function.Injective φ := fun y y' h => Subtype.ext (by
    rw [← hrB y, ← hrB y', ← V.lattice_eq_iff_loopQuotientPoint]
    exact V.point_inj b le_rfl hd (hr y) (hr y') h)
  refine ⟨φ, IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_iff_isClosed.2 fun Z hZ => ?_) hinj fun T hT => ?_, hφ⟩
  · -- the loops of the band with Plücker point in a closed set form a closed set
    have hcl : IsClosed (V.points N d {g | g ∈ V.band N e ∧ V.point N d g ∈ Z}) := by
      convert ((V.isClosedSet_band hind).isClosed_points V b subset_rfl le_rfl hd).inter hZ using 1
      rw [points_eq_image, points_eq_image]
      ext p
      constructor
      · rintro ⟨g, ⟨hg, hgZ⟩, rfl⟩
        exact ⟨⟨g, hg, rfl⟩, hgZ⟩
      · rintro ⟨⟨g, hg, rfl⟩, hgZ⟩
        exact ⟨g, ⟨hg, hgZ⟩, rfl⟩
    obtain ⟨W, hW, hWk⟩ := V.exists_subfunctor_of_isClosedSet b
      (V.isClosedSet_of_isClosed_points b (fun g hg => hg.1) le_rfl hd hcl)
      fun g hg g' h => ⟨⟨h ▸ hg.1.1, (V.degree_eq_of_lattice_eq h).symm.trans hg.1.2⟩,
        by simpa only [point, h] using hg.2⟩
    refine isClosed_induced_iff.2
      ⟨_, isClosed_zariskiTopologyPoints_iff.2 ⟨W, hW, rfl⟩, Set.ext fun y => ?_⟩
    rw [Set.mem_preimage, Set.mem_preimage, ← hrB y, hWk]
    exact ⟨fun h => h.2, fun h => ⟨hr y, h⟩⟩
  · obtain ⟨T₀, hT₀, rfl⟩ := isClosed_induced_iff.1 hT
    obtain ⟨W, hW, rfl⟩ := isClosed_zariskiTopologyPoints_iff.1 hT₀
    convert ((hind W hW).2 N e).isClosed_points V b Set.inter_subset_right le_rfl hd using 1
    rw [points_eq_image]
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨r y, ⟨?_, hr y⟩, rfl⟩
      rw [Set.mem_ofPred_eq, hrB]
      exact hy
    · rintro ⟨g, ⟨hg, hgb⟩, rfl⟩
      exact ⟨⟨_, g, hgb, rfl⟩, hg, hφ g hgb⟩

variable {T : Set (LoopGroup k H k)} (hT : T ⊆ V.band N e)

include hd hT

/-- A set of classes in a band and its Plücker points are the two images of one subset of the
band. -/
private theorem exists_two_images :
    ∃ (φ : loopQuotientPoint k H (CommAlgCat.of k k) '' V.band N e →
        Projectivization k ((Fin d → Fin n × Fin (2 * N)) → k))
      (S : Set (loopQuotientPoint k H (CommAlgCat.of k k) '' V.band N e)),
      IsClosedEmbedding φ ∧ loopQuotientPoint k H (CommAlgCat.of k k) '' T = Subtype.val '' S ∧
        V.points N d T = φ '' S := by
  obtain ⟨φ, hφ, hval⟩ := V.exists_isClosedEmbedding_band b hind hd (N := N) (e := e)
  refine ⟨φ, Subtype.val ⁻¹' (loopQuotientPoint k H (CommAlgCat.of k k) '' T), hφ, ?_, ?_⟩
  · rw [Set.image_preimage_eq_of_subset]
    rw [Subtype.range_coe]
    exact Set.image_mono hT
  · rw [points_eq_image]
    refine Set.ext fun p => ⟨?_, ?_⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨_, g, hT hg, rfl⟩, ⟨g, hg, rfl⟩, hval g (hT hg)⟩
    · rintro ⟨y, ⟨g, hg, he⟩, rfl⟩
      exact ⟨g, hg, by rw [← hval g (hT hg)]; exact congrArg φ (Subtype.ext he)⟩

/-- A set of classes in the band is closed exactly when its Plücker points are. -/
theorem isClosed_image_class_iff :
    IsClosed (loopQuotientPoint k H (CommAlgCat.of k k) '' T) ↔ IsClosed (V.points N d T) := by
  obtain ⟨φ, S, hφ, h₁, h₂⟩ := V.exists_two_images b hind hd hT
  rw [h₁, h₂,
    ← (V.isClosed_image_band b hind).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    ← hφ.isClosed_iff_image_isClosed]

/-- The dimension of a set of classes in the band is that of its Plücker points. -/
theorem pointsDimension_image_class :
    pointsDimension (loopQuotient k H) (loopQuotientPoint k H (CommAlgCat.of k k) '' T) =
      topologicalKrullDim (V.points N d T) := by
  obtain ⟨φ, S, hφ, h₁, h₂⟩ := V.exists_two_images b hind hd hT
  rw [h₁, h₂, pointsDimension]
  exact (IsHomeomorph.topologicalKrullDim_eq _
      (IsEmbedding.subtypeVal.homeomorphImage S).isHomeomorph).symm.trans
    (IsHomeomorph.topologicalKrullDim_eq _ (hφ.isEmbedding.homeomorphImage S).isHomeomorph)

/-- A component of a set of classes in the band has the dimension of a component of its Plücker
points. -/
theorem exists_component_points {C : Set (loopQuotientPoint k H (CommAlgCat.of k k) '' T)}
    (hC : C ∈ irreducibleComponents (loopQuotientPoint k H (CommAlgCat.of k k) '' T)) :
    ∃ C' ∈ irreducibleComponents (V.points N d T),
      pointsDimension (loopQuotient k H) (Subtype.val '' C) = topologicalKrullDim C' := by
  obtain ⟨φ, S, hφ, h₁, h₂⟩ := V.exists_two_images b hind hd hT
  let h : loopQuotientPoint k H (CommAlgCat.of k k) '' T ≃ₜ V.points N d T :=
    (Homeomorph.setCongr h₁).trans ((IsEmbedding.subtypeVal.homeomorphImage S).symm.trans
      ((hφ.isEmbedding.homeomorphImage S).trans (Homeomorph.setCongr h₂.symm)))
  refine ⟨h '' C, ?_, ?_⟩
  · rw [Homeomorph.image_eq_preimage_symm]
    exact preimage_mem_irreducibleComponents hC h.symm.isOpenEmbedding
      (by simpa using hC.1.1)
  · rw [pointsDimension]
    exact (IsHomeomorph.topologicalKrullDim_eq _
        (IsEmbedding.subtypeVal.homeomorphImage C).isHomeomorph).symm.trans
      (IsHomeomorph.topologicalKrullDim_eq _ (h.isEmbedding.homeomorphImage C).isHomeomorph)

end SatakePackage.HopfAlgebra.WeightRep
