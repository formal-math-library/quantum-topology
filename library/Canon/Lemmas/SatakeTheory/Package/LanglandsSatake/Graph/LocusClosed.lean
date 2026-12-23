import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.LanglandsSatake.GraphLift
import Canon.Lemmas.LanglandsSatake.Graph.JetSlice
import Canon.Lemmas.LanglandsSatake.Graph.SliceClosed
import Canon.Lemmas.LanglandsStatement.Satake.JetActionPoints
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.LocusBase
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.SectionSlice
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.SliceLoop

/-!
# The locus of loop graphs is the torsor of jets

Near the point of a loop of level `N` the slice of a local section over an open `U` of the
ambient embeds `U × J`, `J` the jets of order `2M`, as a closed subscheme of the preimage of `U`
under the lattice of graphs, compatibly with the projections.  The locus of loop graphs meets
that preimage in the image of the points over the bounded loops; so its closed points are the
graphs of loops.

## Main definitions

* `LanglandsSatake.SliceData.jetPointMap`: the slice of the jets.

## Main results

* `LanglandsSatake.exists_torsorChart`: the local product structure of the locus.
* `LanglandsSatake.loopGraphLocus_inter_closedPoints`: its closed points.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- Two rational points of an affine scheme with one image are equal. -/
theorem algHom_eq_of_closedPoint {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (ψ ψ' : R →ₐ[k] k)
    (h : Spec.map (CommRingCat.ofHom ψ.toRingHom) (IsLocalRing.closedPoint k) =
      Spec.map (CommRingCat.ofHom ψ'.toRingHom) (IsLocalRing.closedPoint k)) : ψ = ψ' := by
  refine AlgHom.ext fun r => ?_
  have hmem : r - algebraMap k R (ψ r) ∈
      (Spec.map (CommRingCat.ofHom ψ.toRingHom) (IsLocalRing.closedPoint k)).asIdeal := by
    change ψ (r - algebraMap k R (ψ r)) ∈ IsLocalRing.maximalIdeal k
    simp
  rw [h] at hmem
  change ψ' (r - algebraMap k R (ψ r)) ∈ IsLocalRing.maximalIdeal k at hmem
  simp only [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, map_sub, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hmem
  exact hmem.symm

/-- A rational point in an open affine is one of the affine. -/
theorem exists_algHom_comp_eq {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    {Z : Over (Spec (CommRingCat.of k))} {u : Spec (CommRingCat.of R) ⟶ Z.left} [IsOpenImmersion u]
    (hu : u ≫ Z.hom = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ Z)
    (hp : p.left (IsLocalRing.closedPoint k) ∈ Set.range u) :
    ∃ ψ : R →ₐ[k] k, Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ u = p.left := by
  have hrange : Set.range p.left ⊆ Set.range u := by
    rintro _ ⟨z, rfl⟩
    obtain rfl : z = IsLocalRing.closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
    exact hp
  obtain ⟨f, hf⟩ := Spec.map_surjective (IsOpenImmersion.lift u p.left hrange)
  have hfac : Spec.map f ≫ u = p.left := by rw [hf, IsOpenImmersion.lift_fac]
  have hw := congrArg (· ≫ Z.hom) hfac
  simp only [Category.assoc, hu] at hw
  rw [← Spec.map_comp, show p.left ≫ Z.hom = _ from Over.w p] at hw
  have hc := Spec.map_injective hw
  exact ⟨{ f.hom with
    commutes' := fun c => RingHom.congr_fun (congrArg CommRingCat.Hom.hom hc) c }, hfac⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {M N : ℕ}

namespace SliceData

variable {R : Type u} [CommRing R] [Algebra k R] (D : SliceData ρ M (M + N) R)

/-- The slice of the universal jet of order `2M` over the data. -/
def jetPointMap :
    Spec (CommRingCat.of (R ⊗[k] JetAlgebra k H (2 * M))) ⟶ (graphAmbient ρ M (M + N)).left :=
  D.point (fun j => jetSliceMatrix ρ M j R) fun j => isUnit_det_jetSliceMatrix ρ M j R

/-- The slice of the jets at a point over a loop of the data. -/
theorem jetPointMap_eq_graphPoint (φ : R ⊗[k] JetAlgebra k H (2 * M) →ₐ[k] k) {y : LoopGroup k H k}
    (η : ArcGroup k H k) (hz : ρ.IsBounded N (y * ArcGroup.toLoopGroup k H k η))
    (ψ : R →ₐ[k] k) (hψ : φ.comp Algebra.TensorProduct.includeLeft = ψ)
    (hη : φ.comp Algebra.TensorProduct.includeRight = ArcGroup.jetPoint η (2 * M))
    (hX : ∀ j p, (fun q => ψ (D.image j p q)) = translateClass ρ y j (M + N)
      (Pi.single p.down.1 (HahnSeries.single ((p.down.2.1 : ℤ) - M) 1)))
    (hY : ∀ j, Submodule.span k (Set.range ((D.upper j).map ψ).row) =
      upperImage ρ y j M (M + N)) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.jetPointMap =
      (graphPoint ρ M N _ hz).left := by
  have hl : ∀ r, φ (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)) r) = ψ r := fun r => by
    rw [← hψ]
    exact congrArg φ (Algebra.TensorProduct.algebraMap_apply r)
  have hC : ∀ j, (jetSliceMatrix ρ M j R).map φ =
      (ρ.jetMatrix j M).map (ArcGroup.jetPoint η (2 * M)) := fun j => by
    rw [jetSliceMatrix, Matrix.map_map, ← hη, AlgHom.coe_comp]
  have hl' : (φ ∘ algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)) : R → k) = ψ := funext hl
  refine point_eq_graphPoint (ρ := ρ) (D := D) (C := fun j => jetSliceMatrix ρ M j R) (ψ := φ)
    (η := η) (hC := fun j => isUnit_det_jetSliceMatrix ρ M j R) hz (y := y)
    (fun j p => (funext fun q => hl (D.image j p q)).trans (hX j p)) (fun j => ?_) hC
  rw [hl']
  exact hY j

end SliceData

variable [IsAlgClosed k] (ρ)

omit [IsAlgClosed k] in
/-- **The local product structure of the locus of loop graphs**: a chart `u` round the point of a
loop, the slice of jets over it, and the correspondence of rational points. -/
theorem exists_torsorChart [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (D : SliceData ρ M (M + N) R)
      (u : Spec (CommRingCat.of R) ⟶ (ρ.latticeAmbient (M + N) k).left) (_ : IsOpenImmersion u),
      ρ.loopClosedPoint (M + N) g ∈ Set.range u ∧
      u ≫ (ρ.latticeAmbient (M + N) k).hom =
        Spec.map (CommRingCat.ofHom (algebraMap k R)) ∧
      (∃ h : D.jetPointMap ≫ (graphLattice ρ M (M + N)).left =
          Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ≫ u,
        IsClosedImmersion (IsOpenImmersion.lift
          ((graphLattice ρ M (M + N)).left ⁻¹ᵁ u.opensRange).ι D.jetPointMap
          (D.range_point_subset_preimage _ _ (graphLattice ρ M (M + N)) u h))) ∧
      (∀ (γ : LoopGroup k H k) (hγ : ρ.IsBounded N γ),
        ρ.loopClosedPoint (M + N) γ ∈ Set.range u →
          (graphPoint ρ M N γ hγ).left.base (IsLocalRing.closedPoint k) ∈
            Set.range D.jetPointMap) ∧
      ∀ (φ : R ⊗[k] JetAlgebra k H (2 * M) →ₐ[k] k) (γ : LoopGroup k H k), ρ.IsBounded N γ →
        u (Spec.map (CommRingCat.ofHom (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
            (IsLocalRing.closedPoint k)) = ρ.loopClosedPoint (M + N) γ →
        ∃ (y : LoopGroup k H k) (hy : ρ.IsBounded N y),
          Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.jetPointMap =
            (graphPoint ρ M N y hy).left := by
  obtain ⟨R, _, _, D, u, hu, huhom, hker, ⟨ψ₀, hψ₀⟩, hsec⟩ :=
    exists_sectionSlice ρ (M := M) hμ hg
  have hpq : D.jetPointMap ≫ (graphLattice ρ M (M + N)).left = _ :=
    D.point_graphLattice _ _ (jetSliceMatrix_eq_zero ρ M · R)
      (isUnit_det_jetSliceMatrix_nonneg ρ M · R) u huhom hker
  refine ⟨R, inferInstance, inferInstance, D, u, hu, ?_, huhom, ⟨hpq, ?_⟩,
    fun γ hγ hmem => ?_, fun φ γ hγ hφ => ?_⟩
  · refine ⟨Spec.map (CommRingCat.ofHom ψ₀.toRingHom) (IsLocalRing.closedPoint k), ?_⟩
    rw [MatrixRealisation.loopClosedPoint, ← hψ₀]
    rfl
  · exact D.isClosedImmersion_point_preimage _ _ (adjoin_jetSliceMatrix ρ M R)
      (graphLattice ρ M (M + N)) u huhom hpq
  · obtain ⟨ψ, hψ⟩ := exists_algHom_comp_eq huhom (ρ.loopPoint (M + N) γ) hmem
    obtain ⟨y, hy, -, hX, hY⟩ := hsec ψ γ hγ hψ
    obtain ⟨η, hη⟩ : y⁻¹ * γ ∈ (ArcGroup.toLoopGroup k H k).range := by
      simpa using inv_mem hy
    obtain rfl : γ = y * ArcGroup.toLoopGroup k H k η := by rw [hη, mul_inv_cancel_left]
    let φ := Algebra.TensorProduct.productMap ψ (ArcGroup.jetPoint η (2 * M))
    have h := D.jetPointMap_eq_graphPoint φ η hγ ψ
      (AlgHom.ext fun r => Algebra.TensorProduct.productMap_left_apply _ _ r)
      (AlgHom.ext fun x => Algebra.TensorProduct.productMap_right_apply _ _ x) hX hY
    refine ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) (IsLocalRing.closedPoint k), ?_⟩
    rw [← h]
    rfl
  · obtain ⟨ψ', hψ'⟩ := exists_algHom_comp_eq huhom (ρ.loopPoint (M + N) γ) ⟨_, hφ⟩
    have hψ : φ.comp Algebra.TensorProduct.includeLeft = ψ' :=
      algHom_eq_of_closedPoint _ _ (u.isOpenEmbedding.injective (by
        rw [hφ, MatrixRealisation.loopClosedPoint, ← hψ']
        rfl))
    obtain ⟨y, -, hyN, hX, hY⟩ := hsec ψ' γ hγ hψ'
    obtain ⟨η, hη⟩ := ArcGroup.exists_jetPoint_eq (φ.comp Algebra.TensorProduct.includeRight)
    have hz : ρ.IsBounded N (y * ArcGroup.toLoopGroup k H k η) := by
      simpa using hyN.arc_mul_mul_arc 1 η
    exact ⟨_, hz, D.jetPointMap_eq_graphPoint φ η hz ψ' hψ hη.symm hX hY⟩

/-- **The closed points of the locus of loop graphs are the graphs of loops.** -/
theorem loopGraphLocus_inter_closedPoints [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X) :
    loopGraphLocus ρ M N ∩ closedPoints (graphAmbient ρ M (M + N)).left =
      Set.range fun g : {g : LoopGroup k H k // ρ.IsBounded N g} =>
        (graphPoint ρ M N g.1 g.2).left.base (IsLocalRing.closedPoint k) := by
  have := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  have := smooth_graphAmbient ρ M (M + N)
  refine subset_antisymm (fun x hxx => ?_) (Set.subset_inter subset_closure ?_)
  swap
  · rintro _ ⟨g, rfl⟩
    exact closedPoint_mem_closedPoints (graphPoint ρ M N g.1 g.2)
  obtain ⟨hx, hxc⟩ := hxx
  obtain ⟨g, hg, hqx⟩ := exists_loopClosedPoint_of_mem_loopGraphLocus hG P ρ hx hxc
  obtain ⟨R, _, _, D, u, _, hgu, huhom, ⟨hpq, hclosed⟩, hin, hout⟩ :=
    exists_torsorChart ρ (M := M) hμ hg
  set V := (graphLattice ρ M (M + N)).left ⁻¹ᵁ u.opensRange
  set κ := IsOpenImmersion.lift V.ι D.jetPointMap
    (D.range_point_subset_preimage _ _ (graphLattice ρ M (M + N)) u hpq)
  have hκ : κ ≫ V.ι = D.jetPointMap := IsOpenImmersion.lift_fac _ _ _
  have hxV : x ∈ V := by
    change (graphLattice ρ M (M + N)).left.base x ∈ Set.range u
    exact hqx ▸ hgu
  have hxκ : ⟨x, hxV⟩ ∈ Set.range κ := by
    refine (κ.isClosedEmbedding.isClosed_range.closure_subset_iff.2 ?_)
      (V.ι.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage hx :
        (⟨x, hxV⟩ : V.toScheme) ∈ closure (V.ι ⁻¹' (Set.range fun g : {g : LoopGroup k H k //
          ρ.IsBounded N g} => (graphPoint ρ M N g.1 g.2).left.base (IsLocalRing.closedPoint k))))
    rintro z ⟨γ, hγ⟩
    have hzu : ρ.loopClosedPoint (M + N) γ.1 ∈ Set.range u := by
      rw [← graphLattice_graphPoint_closedPoint ρ γ.2]
      change (graphLattice ρ M (M + N)).left.base _ ∈ u.opensRange
      have h := z.2
      change (graphLattice ρ M (M + N)).left.base (V.ι z) ∈ u.opensRange at h
      rwa [← hγ] at h
    obtain ⟨w, hw⟩ := hin γ.1 γ.2 hzu
    refine ⟨w, V.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hκ, hw]
    exact hγ
  obtain ⟨w, hw⟩ := hxκ
  have hwx : D.jetPointMap w = x := by
    rw [← hκ, Scheme.Hom.comp_apply, hw]
    rfl
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap k (R ⊗[k] JetAlgebra k H (2 * M))))) := by
    have h : LocallyOfFiniteType (κ ≫ V.ι ≫ (graphAmbient ρ M (M + N)).hom) := inferInstance
    rwa [← Category.assoc, hκ, SliceData.jetPointMap, SliceData.point_hom] at h
  set π := Spec.map (CommRingCat.ofHom (algebraMap k (R ⊗[k] JetAlgebra k H (2 * M))))
  have : JacobsonSpace (Spec (CommRingCat.of (R ⊗[k] JetAlgebra k H (2 * M)))) :=
    LocallyOfFiniteType.jacobsonSpace π
  have hwc : IsClosed {w} := by
    have hx' : IsClosed ({⟨x, hxV⟩} : Set V.toScheme) := by
      convert hxc.preimage V.ι.continuous using 1
      ext z
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    convert hx'.preimage κ.continuous using 1
    ext z
    exact ⟨fun h => (congrArg κ h).trans hw,
      fun h => κ.isClosedEmbedding.injective (Eq.trans h hw.symm)⟩
  have hsurj := pointOfClosedPoint_apply π w hwc (IsLocalRing.closedPoint k)
  obtain ⟨f, hf⟩ := Spec.map_surjective (pointOfClosedPoint π w hwc)
  have hc := pointOfClosedPoint_comp π w hwc
  rw [← hf, ← Spec.map_comp, ← Spec.map_id] at hc
  let φ : R ⊗[k] JetAlgebra k H (2 * M) →ₐ[k] k :=
    { f.hom with
      commutes' := fun c => RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Spec.map_injective hc)) c }
  have hφw : Spec.map (CommRingCat.ofHom φ.toRingHom) (IsLocalRing.closedPoint k) = w := by
    rw [← hsurj, ← hf]
    rfl
  have hl : algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)) =
      (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] JetAlgebra k H (2 * M)).toRingHom :=
    RingHom.ext fun r => Algebra.TensorProduct.algebraMap_apply r
  have e : (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.jetPointMap) ≫
      (graphLattice ρ M (M + N)).left =
        Spec.map (CommRingCat.ofHom (φ.comp Algebra.TensorProduct.includeLeft).toRingHom) ≫ u := by
    rw [Category.assoc, hpq, hl, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hx₁ : (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.jetPointMap)
      (IsLocalRing.closedPoint k) = x := ((congrArg D.jetPointMap hφw).trans hwx :)
  obtain ⟨y, hy, hval⟩ := hout φ g hg
    ((congrArg (fun f : Spec (CommRingCat.of k) ⟶ (ρ.latticeAmbient (M + N) k).left =>
      f (IsLocalRing.closedPoint k)) e).symm.trans
        ((congrArg (graphLattice ρ M (M + N)).left.base hx₁).trans hqx))
  exact ⟨⟨y, hy⟩, (congrArg (fun f : Spec (CommRingCat.of k) ⟶ (graphAmbient ρ M (M + N)).left =>
    f (IsLocalRing.closedPoint k)) hval).symm.trans hx₁⟩

end SatakePackage.LanglandsSatake

end
