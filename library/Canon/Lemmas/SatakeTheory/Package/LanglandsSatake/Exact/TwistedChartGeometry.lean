import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphChartCover
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphFactorSmooth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PairImage
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.InvariantChart
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.JetSliceChart
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.LocusLocal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InvariantAlong.AmbientSubobjects

/-!
# Charts of the map to pairs over the bounded loops

Let the first lattice of a rational point `x` of a pair of lattices of level `M + N` be that of a
loop of level `N`.  Then `x` lies over an open `W` on which the map to pairs has a chart: the slice
of the jets times the lattices of level `M`, which holds the locus of loop graphs there, maps by
the shear to `Spec R × Amb M` and this, open in the pairs of levels `M + N` and `M`, embeds in `W`.
A point of the latter over `x = (y Λ₀, y h Λ₀)` is `(y Λ₀, h Λ₀)`.

## Main results

* `LanglandsSatake.pointHom_graphAct_familySlice`: the action of a slice at a rational point.
* `LanglandsSatake.isTwistedPoint_of_chart`: the points of the chart.
* `LanglandsSatake.exists_twistedChartGeometry`: the chart.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement ClassicalLanglands
  ClassicalLanglands.ProperComparison

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- On the algebra a point times the unit jet is the point. -/
theorem lift_jetPoint_one_comp_algebraMap {R : Type u} [CommRing R] [Algebra k R] (ψ : R →ₐ[k] k)
    (n : ℕ) :
    (Algebra.TensorProduct.lift ψ (ArcGroup.jetPoint (1 : ArcGroup k H k) n)
        fun _ _ => Commute.all _ _).toRingHom.comp (algebraMap R (R ⊗[k] JetAlgebra k H n)) =
      ψ.toRingHom :=
  RingHom.ext fun r => by simp [Algebra.TensorProduct.algebraMap_apply]

section Slice

variable {ρ} {a b : ℕ} {R : Type u} [CommRing R] [Algebra k R] (D : SliceData ρ a b R)

/-- **At a rational point the action of a slice with unit matrices is the graft.** -/
theorem pointHom_graphAct_familySlice [Algebra R k] [IsScalarTower k R k]
    (h : ∀ j, IsUnit (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k).det) :
    prod.lift ((Over.homMk (ρ.latticeAmbient a k).hom (by simp [Algebra.algebraMap_self]) :
        ρ.latticeAmbient a k ⟶ parameterSpace (k := k) k) ≫
          D.pointHom (S := k) (fun _ => 1) h) (𝟙 _) ≫ graphAct ρ a b =
      ρ.familySlice a (IsScalarTower.toAlgHom k R k) ≫ D.graftHom ≫
        ρ.ambientProjection b R := by
  have key := congrArg (ρ.familySlice a (AlgHom.id k k) ≫ ·)
    (D.pointHom_graphAct (S := k) (fun _ => 1) h fun _ => ⟨1, one_mul 1⟩)
  rw [← Category.assoc, prod.comp_lift, MatrixRealisation.familySlice_projection] at key
  have hpar : ρ.familySlice a (AlgHom.id k k) ≫ familyParameter ρ k a =
      (Over.homMk (ρ.latticeAmbient a k).hom (by simp [Algebra.algebraMap_self]) :
        ρ.latticeAmbient a k ⟶ parameterSpace (k := k) k) := by
    refine Over.OverMorphism.ext ((MatrixRealisation.ambientMap_hom ρ a _ _ _).trans ?_)
    exact (congrArg ((ρ.latticeAmbient a k).hom ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)
  rw [← Category.assoc, hpar] at key
  refine key.trans ?_
  rw [← Category.assoc]
  refine congrArg (· ≫ D.graftHom ≫ ρ.ambientProjection b R) (Over.OverMorphism.ext ?_)
  have e : ∀ j, (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k) *
      (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k).map (AlgHom.id k k).toRingHom = 1 := fun j => by
    rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  exact (ρ.ambientMap_comp a _ _ _ _ _ _ fun j => ⟨1, by rw [e j, mul_one]⟩).trans
    (ρ.ambientMap_congr a (RingHom.id_comp _) (funext e) _ _)

/-- The slice of jets at the unit jet is the slice of unit matrices. -/
theorem SliceData.map_jetPointHom_unit [Algebra R k] [IsScalarTower k R k]
    (h : ∀ j, IsUnit (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k).det) :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k R k)
        (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * a)) fun _ _ => Commute.all _ _).toRingHom) ≫
      D.jetPointHom.left = D.point (S := k) (fun _ => 1) h := by
  set φ := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k R k)
    (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * a)) fun _ _ => Commute.all _ _
  let : Algebra (R ⊗[k] JetAlgebra k H (2 * a)) k := φ.toRingHom.toAlgebra
  have : IsScalarTower k (R ⊗[k] JetAlgebra k H (2 * a)) k :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := R ⊗[k] JetAlgebra k H (2 * a)) (A := k)
      fun r => (φ.commutes r).symm
  have : IsScalarTower R (R ⊗[k] JetAlgebra k H (2 * a)) k :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := R ⊗[k] JetAlgebra k H (2 * a)) (A := k)
      fun r => (RingHom.congr_fun
        (lift_jetPoint_one_comp_algebraMap (IsScalarTower.toAlgHom k R k) (2 * a)) r).symm
  have e : ∀ j, (jetSliceMatrix ρ a j R).map
      (algebraMap (R ⊗[k] JetAlgebra k H (2 * a)) k) = 1 := fun j => by
    rw [← jetValue_unitArc ρ a j]
    ext p q
    simp only [jetSliceMatrix, MatrixRealisation.jetValue, Matrix.map_apply]
    rw [RingHom.algebraMap_toAlgebra]
    change φ (1 ⊗ₜ[k] ρ.jetMatrix j a p q) = _
    exact (Algebra.TensorProduct.lift_tmul (IsScalarTower.toAlgHom k R k)
      (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * a)) (fun _ _ => Commute.all _ _) 1
          (ρ.jetMatrix j a p q)).trans
        (by rw [map_one, one_mul])
  refine (D.map_point (fun j => jetSliceMatrix ρ a j R)
    (fun j => isUnit_det_jetSliceMatrix ρ a j R) (A := k) fun j => by rw [e j]; exact h j).trans ?_
  congr 1
  exact funext e

/-- At a rational point a slice of unit matrices acts as the graft. -/
theorem SliceData.lift_graphAct_familySlice [Algebra R k] [IsScalarTower k R k]
    (h : ∀ j, IsUnit (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k).det)
    (G : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ graphAmbient ρ a b)
    (hG : G.left = D.point (S := k) (fun _ => 1) h)
    (p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ ρ.latticeAmbient a k) :
    prod.lift G p ≫ graphAct ρ a b =
      p ≫ ρ.familySlice a (IsScalarTower.toAlgHom k R k) ≫ D.graftHom ≫
        ρ.ambientProjection b R := by
  have key := congrArg (p ≫ ·) (pointHom_graphAct_familySlice D h)
  rw [← Category.assoc, prod.comp_lift] at key
  refine Eq.trans (congrArg₂ (fun q r => prod.lift q r ≫ graphAct ρ a b) ?_
    (Category.comp_id p).symm) key
  refine Over.OverMorphism.ext (hG.trans (Eq.symm ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ((Over.w p).trans ((congrArg (fun r : k →+* k =>
      Spec.map (CommRingCat.ofHom r)) Algebra.algebraMap_self).trans (Spec.map_id _)))).trans
      (Category.id_comp _)))))

end Slice

/-- The image of a rational point is closed. -/
theorem closedPoint_mem_closedPoints_of_hom_eq {Y : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType Y.hom] (f : Spec (CommRingCat.of k) ⟶ Y.left) (hf : f ≫ Y.hom = 𝟙 _) :
    f.base (IsLocalRing.closedPoint k) ∈ closedPoints Y.left :=
  closedPoint_mem_closedPoints (Over.homMk f (hf.trans
    ((congrArg (fun r : k →+* k => Spec.map (CommRingCat.ofHom r))
      Algebra.algebraMap_self).trans (Spec.map_id _)).symm))

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) {M N : ℕ}

include hG P in
/-- **Over a slice the graph at a unit jet is that of a loop of the chart.** -/
theorem exists_graphPoint_eq_jetPointMap {R : Type u} [CommRing R] [Algebra k R]
    (D : SliceData ρ M (M + N) R) (u : Spec (CommRingCat.of R) ⟶ (ρ.latticeAmbient (M + N) k).left)
    (hlocus : loopGraphLocus ρ M N ∩ (graphLattice ρ M (M + N)).left ⁻¹' Set.range u =
      D.jetPointMap '' (Spec.map (CommRingCat.ofHom
        (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ⁻¹'
          (u ⁻¹' closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))))
    (ψ : R →ₐ[k] k) (hψ : u (Spec.map (CommRingCat.ofHom ψ.toRingHom) (IsLocalRing.closedPoint k)) ∈
      closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g})) :
    ∃ (y : LoopGroup k H k) (hy : ρ.IsBounded N y),
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lift ψ
          (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * M))
            fun _ _ => Commute.all _ _).toRingHom) ≫ D.jetPointMap =
        (graphPoint ρ M N y hy).left := by
  set φ := Algebra.TensorProduct.lift ψ (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * M))
    fun _ _ => Commute.all _ _
  let w := Spec.map (CommRingCat.ofHom (R := R ⊗[k] JetAlgebra k H (2 * M)) φ.toRingHom)
    (IsLocalRing.closedPoint k)
  have hpr : Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) w =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) (IsLocalRing.closedPoint k) := by
    have e : φ.toRingHom.comp (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M))) = ψ.toRingHom :=
      lift_jetPoint_one_comp_algebraMap ψ _
    refine (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun q : Spec (CommRingCat.of k) ⟶
      Spec (CommRingCat.of R) => q (IsLocalRing.closedPoint k)) ?_)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, e]
  have hw : D.jetPointMap w ∈ loopGraphLocus ρ M N :=
    (hlocus.symm.subset ⟨w, (congrArg (fun q => u q ∈ closure
      (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g})) hpr).mpr hψ, rfl⟩).1
  have hbase : (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.jetPointMap) ≫
      (graphAmbient ρ M (M + N)).hom = 𝟙 _ := by
    rw [Category.assoc, show D.jetPointMap ≫ (graphAmbient ρ M (M + N)).hom = _ from
      D.point_hom (fun j => jetSliceMatrix ρ M j R) fun j => isUnit_det_jetSliceMatrix ρ M j R,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show φ.toRingHom.comp (algebraMap k _) = RingHom.id k from φ.comp_algebraMap]
    exact Spec.map_id _
  have := smooth_graphAmbient ρ M (M + N)
  have hmem : (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.jetPointMap).base
      (IsLocalRing.closedPoint k) ∈ loopGraphLocus ρ M N ∩
      closedPoints (graphAmbient ρ M (M + N)).left :=
    ⟨(congrArg (· ∈ loopGraphLocus ρ M N) (Scheme.Hom.comp_apply _ _ _)).mpr hw,
      closedPoint_mem_closedPoints_of_hom_eq _ hbase⟩
  rw [loopGraphLocus_inter_closedPoints ρ hG P] at hmem
  obtain ⟨⟨y, hy⟩, hp⟩ := hmem
  exact ⟨y, hy, ext_of_apply_closedPoint_eq (graphAmbient ρ M (M + N)).hom hbase
    ((Over.w (graphPoint ρ M N y hy)).trans (Spec.map_id _)) hp.symm⟩

omit [IsAlgClosed k] [CharZero k] in
/-- The image of a point read through a map is the value at the closed point. -/
theorem map_pointImage {Y : SmoothVariety k} {Z : Over (Spec (CommRingCat.of k))}
    (x : ClassicalLanglands.ProperComparison.point ⟶ Y) (f : Y.obj ⟶ Z) :
    f.left (pointImage x) = (x.hom ≫ f).left (IsLocalRing.closedPoint k) :=
  (congrArg (fun q : PrimeSpectrum k => f.left (toSchemeHom x q)) (Subsingleton.elim _ _)).trans
    (Scheme.Hom.comp_apply _ _ _).symm

set_option maxHeartbeats 400000 in
include hG P in
/-- **The points of a chart over a pair are twisted.** If the first lattice of `x` is that of a
loop of level `N` and `z` on the chart is over `x`, then `z` untwists `x`. -/
theorem isTwistedPoint_of_chart {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    (D : SliceData ρ M (M + N) R) (u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient (M + N) k)
    (hq : D.jetPointHom.left ≫ (graphLattice ρ M (M + N)).left =
      Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ≫ u.left)
    (hlocus : loopGraphLocus ρ M N ∩ (graphLattice ρ M (M + N)).left ⁻¹' Set.range u.left =
      D.jetPointHom.left '' (Spec.map (CommRingCat.ofHom
        (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ⁻¹'
          (u.left ⁻¹' closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))))
    {x : ClassicalLanglands.ProperComparison.point ⟶ latticePairs ρ (M + N)}
    (hx : (prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left
      (pointImage x) ∈ closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))
    (z : ClassicalLanglands.ProperComparison.point ⟶ familyVariety ρ R M)
    (hz : z ≫ (ObjectProperty.homMk (prod.lift (familyParameter ρ R M ≫ u)
        (D.graftHom ≫ ρ.ambientProjection (M + N) R)) :
          familyVariety ρ R M ⟶ latticePairs ρ (M + N)) = x) :
    IsTwistedPoint ρ x (z ≫ (ObjectProperty.homMk (pairInclusion ρ u) :
      familyVariety ρ R M ⟶ ambientPair ρ (M + N) M)) := by
  have := ρ.smooth_latticeAmbient (M + N) k
  -- the parameter of `z` and its graph
  obtain ⟨f, hf⟩ := Spec.map_surjective
    (R := CommRingCat.of R) (S := CommRingCat.of k) (z.hom ≫ familyParameter ρ R M).left
  have hfw : f.hom.comp (algebraMap k R) = RingHom.id k := by
    have h := Over.w (z.hom ≫ familyParameter ρ R M)
    rw [← hf] at h
    change Spec.map f ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = 𝟙 _ at h
    rw [← Spec.map_comp, ← Spec.map_id] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  let ψ : R →ₐ[k] k := { f.hom with commutes' := RingHom.congr_fun hfw }
  have hxfst : (prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left
      (pointImage x) = u.left (Spec.map (CommRingCat.ofHom ψ.toRingHom)
        (IsLocalRing.closedPoint k)) := by
    have e : (x.hom ≫ prod.fst).left = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ u.left := by
      rw [← hz]
      change ((z.hom ≫ prod.lift _ _) ≫ prod.fst).left = _
      rw [Category.assoc, prod.lift_fst, ← Category.assoc, Over.comp_left, ← hf]
      rfl
    exact (map_pointImage x prod.fst).trans
        ((congrArg (fun q : _ ⟶ (ρ.latticeAmbient (M + N) k).left =>
      q (IsLocalRing.closedPoint k)) e).trans (Scheme.Hom.comp_apply _ _ _))
  obtain ⟨y, hy, hyval⟩ := exists_graphPoint_eq_jetPointMap ρ hG P D u.left hlocus ψ (hxfst ▸ hx)
  have hxy : (prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left
      (pointImage x) = ρ.loopClosedPoint (M + N) y := by
    rw [hxfst, ← graphLattice_graphPoint_closedPoint ρ hy, ← hyval]
    change _ = ((Spec.map _ ≫ D.jetPointMap) ≫ (graphLattice ρ M (M + N)).left) _
    rw [Category.assoc, show D.jetPointMap ≫ (graphLattice ρ M (M + N)).left = _ from hq,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact (congrArg (fun r : R →+* k => u.left (Spec.map (CommRingCat.ofHom r)
      (IsLocalRing.closedPoint k))) (lift_jetPoint_one_comp_algebraMap ψ (2 * M)).symm).trans
        (Scheme.Hom.comp_apply _ _ _).symm
  have hyh : ∀ h : LoopGroup k H k, ρ.IsBounded M h → ρ.IsBounded (M + N) (y * h) :=
    fun h hh => Nat.add_comm N M ▸ isBounded_mul ρ hy hh
  refine ⟨y, fun j p q n hn => hy j p q n (by omega), ?_, fun h hh hzh => ⟨hyh h hh, ?_⟩⟩
  · refine Eq.trans ?_ hxy
    rw [← hz]
    have hfst : prod.lift (familyParameter ρ R M ≫ u) (ρ.ambientProjection M R) ≫ prod.fst =
        prod.lift (familyParameter ρ R M ≫ u) (D.graftHom ≫ ρ.ambientProjection (M + N) R) ≫
          prod.fst := (prod.lift_fst _ _).trans (prod.lift_fst _ _).symm
    exact congrArg (fun q : familySource ρ R M ⟶ ρ.latticeAmbient (M + N) k =>
      q.left (pointImage z)) hfst
  · -- the second lattice
    let : Algebra R k := ψ.toRingHom.toAlgebra
    have : IsScalarTower k R k := IsScalarTower.of_algebraMap_eq' ψ.comp_algebraMap.symm
    have hone : ∀ j, IsUnit (1 : Matrix (ρ.Slots j M) (ρ.Slots j M) k).det := fun j => by
      rw [Matrix.det_one]
      exact isUnit_one
    have hproj : (z.hom ≫ ρ.ambientProjection M R).left = (ρ.loopPoint M h).left := by
      refine ext_of_apply_closedPoint_eq (ρ.latticeAmbient M k).hom
        (Over.w (z.hom ≫ ρ.ambientProjection M R))
        ((Over.w (ρ.loopPoint M h)).trans (Spec.map_id _)) ?_
      refine Eq.trans ?_ hzh
      have hsnd : prod.lift (familyParameter ρ R M ≫ u) (ρ.ambientProjection M R) ≫ prod.snd =
          ρ.ambientProjection M R := prod.lift_snd _ _
      exact (map_pointImage z (ρ.ambientProjection M R)).symm.trans (congrArg
        (fun q : familySource ρ R M ⟶ ρ.latticeAmbient M k => q.left (pointImage z)) hsnd.symm)
    have hzeq : z.hom.left = (ρ.loopPoint M h).left ≫
        (ρ.familySlice M (IsScalarTower.toAlgHom k R k)).left := by
      refine (isPullback_ambientProjection ρ M R).hom_ext ?_ ?_
      · exact hproj.trans ((Category.assoc _ _ _).trans
          ((congrArg ((ρ.loopPoint M h).left ≫ ·) (congrArg CommaMorphism.left
            (MatrixRealisation.familySlice_projection (ρ := ρ) M
              (IsScalarTower.toAlgHom k R k)))).trans (Category.comp_id _))).symm
      · refine hf.symm.trans (Eq.symm ((Category.assoc _ _ _).trans
          ((congrArg ((ρ.loopPoint M h).left ≫ ·)
            (MatrixRealisation.ambientMap_hom ρ M _ _ _)).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
              ((Over.w (ρ.loopPoint M h)).trans (Spec.map_id _))).trans
                (Category.id_comp _))))))
    have hG' : (graphPoint ρ M N y hy).left = D.point (S := k) (fun _ => 1) hone :=
      hyval.symm.trans (D.map_jetPointHom_unit hone)
    have key : ρ.loopPoint (M + N) (y * h) = _ := (graphPoint_loopPoint_graphAct ρ hy hh).symm.trans
      (D.lift_graphAct_familySlice hone (graphPoint ρ M N y hy) hG' (ρ.loopPoint M h))
    have hxsnd : (x.hom ≫ prod.snd).left = (ρ.loopPoint (M + N) (y * h)).left := by
      rw [key, ← hz]
      change ((z.hom ≫ prod.lift _ _) ≫ prod.snd).left = _
      rw [Category.assoc, prod.lift_snd]
      exact (congrArg (· ≫ (D.graftHom ≫ ρ.ambientProjection (M + N) R).left) hzeq).trans
        (Category.assoc _ _ _)
    have hxfst' : (x.hom ≫ prod.fst).left = (ρ.loopPoint (M + N) y).left := by
      refine ext_of_apply_closedPoint_eq (ρ.latticeAmbient (M + N) k).hom
        (Over.w (x.hom ≫ prod.fst)) ((Over.w (ρ.loopPoint (M + N) y)).trans
          ((congrArg (fun r : k →+* k => Spec.map (CommRingCat.ofHom r))
            Algebra.algebraMap_self).trans (Spec.map_id _))) ?_
      exact (map_pointImage x prod.fst).symm.trans hxy
    have hx' : toSchemeHom x = (prod.lift (ρ.loopPoint (M + N) y)
        (ρ.loopPoint (M + N) (y * h))).left :=
      prod_left_hom_ext
        (hxfst'.trans (congrArg (fun q : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶
          ρ.latticeAmbient (M + N) k => q.left)
            (prod.lift_fst (ρ.loopPoint (M + N) y) (ρ.loopPoint (M + N) (y * h))).symm))
        (hxsnd.trans (congrArg (fun q : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶
          ρ.latticeAmbient (M + N) k => q.left)
            (prod.lift_snd (ρ.loopPoint (M + N) y) (ρ.loopPoint (M + N) (y * h))).symm))
    refine Eq.trans ?_ (congrArg (fun q : Spec (CommRingCat.of k) ⟶
      (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k).left =>
        q (IsLocalRing.closedPoint k)) hx')
    exact congrArg (fun q : PrimeSpectrum k => toSchemeHom x q) (Subsingleton.elim _ _)

variable (M N)

set_option maxHeartbeats 400000 in
include hG P in
/-- **The chart of the map to pairs** round a rational point whose first lattice is that of a
loop of level `N`. -/
theorem exists_twistedChartGeometry
    (x : ClassicalLanglands.ProperComparison.point ⟶ latticePairs ρ (M + N))
    (hx : (prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left
      (pointImage x) ∈ closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g})) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : Algebra.Smooth k R)
      (_ : Algebra.Smooth k (R ⊗[k] JetAlgebra k H (2 * M))) (D : SliceData ρ M (M + N) R)
      (u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient (M + N) k) (_ : IsOpenImmersion u.left),
      pointImage x ∈ pairBase ρ u ∧
      D.jetPointHom.left ≫ (graphLattice ρ M (M + N)).left =
        Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ≫ u.left ∧
      (∃ hsub : Set.range D.jetPointHom.left ⊆
          Set.range ((graphLattice ρ M (M + N)).left ⁻¹ᵁ u.left.opensRange).ι,
        IsClosedImmersion (IsOpenImmersion.lift _ D.jetPointHom.left hsub)) ∧
      loopGraphLocus ρ M N ∩ (graphLattice ρ M (M + N)).left ⁻¹' Set.range u.left =
        D.jetPointHom.left '' (Spec.map (CommRingCat.ofHom
          (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ⁻¹'
            (u.left ⁻¹' closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))) ∧
      SmoothOfRelativeDimension (jetsDimension k H (2 * M))
        (familyMap ρ M (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] JetAlgebra k H (2 * M))
          (fun j => jetSliceMatrix ρ M j R) (exists_jetSliceMatrix_mul_eq_one M R)).left ∧
      IsOpenImmersion (pairInclusion ρ (a := M) u).left ∧
      ∀ z : ClassicalLanglands.ProperComparison.point ⟶ familyVariety ρ R M,
        z ≫ (ObjectProperty.homMk (prod.lift (familyParameter ρ R M ≫ u)
          (D.graftHom ≫ ρ.ambientProjection (M + N) R)) :
            familyVariety ρ R M ⟶ latticePairs ρ (M + N)) = x →
        IsTwistedPoint ρ x (z ≫ (ObjectProperty.homMk (pairInclusion ρ u) :
            familyVariety ρ R M ⟶ ambientPair ρ (M + N) M)) := by
  have : Algebra.Smooth k H := hG.1
  have := ρ.smooth_latticeAmbient (M + N) k
  -- the first lattice is the point of a loop
  let xf : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶
      ρ.latticeAmbient (M + N) k :=
    Over.homMk (show Spec (CommRingCat.of k) ⟶ _ from (x.hom ≫ prod.fst).left)
      ((Over.w (x.hom ≫ prod.fst)).trans
      ((congrArg (fun r : k →+* k => Spec.map (CommRingCat.ofHom r))
        Algebra.algebraMap_self).trans (Spec.map_id _)).symm)
  have hxf : xf.left.base (IsLocalRing.closedPoint k) ∈
      closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) ∩
        closedPoints (ρ.latticeAmbient (M + N) k).left := by
    refine ⟨?_, closedPoint_mem_closedPoints xf⟩
    convert hx using 1
    exact (map_pointImage x prod.fst).symm
  rw [closure_boundedPoints_inter_closedPoints hG P ρ (L := M + N) (by omega)] at hxf
  obtain ⟨g, hg, hgx⟩ := hxf
  obtain ⟨R, _, _, D, u₀, hu₀, hgu, huhom, ⟨hpq, hclosed⟩, hlocus⟩ :=
    exists_torsorChart_image ρ hG P (M := M) hg
  let u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient (M + N) k := Over.homMk u₀ huhom
  have : IsOpenImmersion u.left := hu₀
  have hR : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
    rw [← huhom]
    infer_instance
  have hRs : Algebra.Smooth k R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth.{u})).1 hR)
  have : Algebra.Smooth k (JetAlgebra k H (2 * M)) := JetAlgebra.smooth k H (2 * M)
  have : Algebra.Smooth k (R ⊗[k] JetAlgebra k H (2 * M)) :=
    Algebra.Smooth.comp k R (R ⊗[k] JetAlgebra k H (2 * M))
  refine ⟨R, inferInstance, inferInstance, hRs, inferInstance, D, u, inferInstance, ?_, hpq,
    ⟨_, hclosed⟩, hlocus, ?_, ?_, ?_⟩
  · exact (congrArg (· ∈ Set.range u₀) (hgx.trans (map_pointImage x prod.fst).symm)).mp hgu
  · exact smoothOfRelativeDimension_familyMap_tensor ρ M R _ _ _
      (smoothOfRelativeDimension_jets hG (2 * M))
  · exact isOpenImmersion_pairInclusion ρ u
  · exact isTwistedPoint_of_chart ρ hG P D u hpq hlocus hx

end SatakePackage.LanglandsSatake

end
