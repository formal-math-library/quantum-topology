/-
Triangulated spheres as extended surfaces and cobordisms without circles.
-/
import Canon.Bordism.TwoBordism
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.SphereChain
import Canon.Lemmas.Bordism.TwoClosed
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Lemmas.Triangulation.SpherePositiveOrdering
import Canon.Lemmas.TuraevViro.EmptySurface
import Canon.TuraevViro.Extended.RelativeComplex

/-!
# Triangulated spheres for the extended Turaev–Viro theory

The sphere `S²` triangulated by the boundary of the tetrahedron is a closed surface without
circles, and `S³`, charted over `[0, ∞) × ([0, ∞) × ℝ)` and triangulated by the boundary of the
4-simplex, is a cobordism with corners between empty surfaces.  Here are their positive orderings,
the cell decomposition of the first and the orientation of the second.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold

/-- `ℝ³` as `ℝ × ℝ²`, first coordinate first. -/
def splitThree : EuclideanSpace ℝ (Fin 3) ≃L[ℝ]
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (WithLp.toLp 2 ![p 0], WithLp.toLp 2 ![p 1, p 2])
      map_add' := fun p q => by
        refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;> simp
      map_smul' := fun c p => by
        refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;> simp
      invFun := fun p => WithLp.toLp 2 ![p.1 0, p.2 0, p.2 1]
      left_inv := fun p => PiLp.ext fun i => by fin_cases i <;> simp
      right_inv := fun p => by
        refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;> simp }

/-- The chart of `[0, ∞) × ([0, ∞) × ℝ)` by `ℝ³`, exponential in the first two coordinates. -/
def cornerExpChart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3))
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) :=
  splitThree.toHomeomorph.toOpenPartialHomeomorph ≫ₕ
    (EuclideanHalfSpace.expChart 1).prod (EuclideanHalfSpace.expChart 2)

theorem source_cornerExpChart : cornerExpChart.source = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨trivial, Set.mem_univ _, Set.mem_univ _⟩

theorem contMDiffOn_cornerExpChart (k : WithTop ℕ∞) :
    ContMDiffOn (𝓡 3) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) k cornerExpChart cornerExpChart.source := by
  refine contMDiffOn_of_contDiffOn_model cornerExpChart.continuousOn ?_
  refine ContDiff.contDiffOn ?_
  have h : ∀ m : ℕ, [NeZero m] → ContDiff ℝ k
      ((𝓡∂ m) ∘ EuclideanHalfSpace.expChart m ∘ (𝓡 m).symm) := fun m _ => by
    rw [← contDiffOn_univ, ← ModelWithCorners.Boundaryless.range_eq_univ (I := 𝓡 m)]
    exact EuclideanHalfSpace.contDiffOn_expChart m k
  exact (((h 1).comp contDiff_fst).prodMk ((h 2).comp contDiff_snd)).comp splitThree.contDiff

theorem contMDiffOn_cornerExpChart_symm (k : WithTop ℕ∞) :
    ContMDiffOn ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡 3) k cornerExpChart.symm cornerExpChart.target := by
  refine contMDiffOn_of_contDiffOn_model cornerExpChart.symm.continuousOn ?_
  refine splitThree.symm.contDiff.comp_contDiffOn (ContDiffOn.prodMk
    ((EuclideanHalfSpace.contDiffOn_expChart_symm 1 k).comp contDiff_fst.contDiffOn ?_)
    ((EuclideanHalfSpace.contDiffOn_expChart_symm 2 k).comp contDiff_snd.contDiffOn ?_))
  · rintro z ⟨hz, w, rfl⟩
    exact ⟨hz.1.1, w.1, rfl⟩
  · rintro z ⟨hz, w, rfl⟩
    exact ⟨hz.1.2, w.2, rfl⟩

/-- The unit sphere of `ℝ⁴`. -/
abbrev UnitThreeSphere : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1

theorem chartAt_mem_source_cornerExpChart (x : UnitThreeSphere) :
    chartAt (EuclideanSpace ℝ (Fin 3)) x x ∈ cornerExpChart.source :=
  source_cornerExpChart.symm ▸ Set.mem_univ _

/-- The sphere `S³` charted over `[0, ∞) × ([0, ∞) × ℝ)`. -/
abbrev CornerThreeSphere : Type :=
  ModelChange cornerExpChart UnitThreeSphere chartAt_mem_source_cornerExpChart

instance CornerThreeSphere.instIsManifold {k : WithTop ℕ∞} [IsManifold (𝓡 3) k UnitThreeSphere] :
    IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) k CornerThreeSphere :=
  ModelChange.isManifold (𝓡 3) _ (contMDiffOn_cornerExpChart k)
    (contMDiffOn_cornerExpChart_symm k) _ _

instance CornerThreeSphere.instBoundaryless :
    BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) CornerThreeSphere where
  isInteriorPoint' x := by
    have h : chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) x x ∈
        cornerExpChart.target :=
      cornerExpChart.map_source (chartAt_mem_source_cornerExpChart x)
    change extChartAt _ x x ∈ interior (Set.range ((𝓡∂ 1).prod (𝓡∂ (1 + 1))))
    rw [ModelWithCorners.range_prod, interior_prod_eq,
      interior_range_modelWithCornersEuclideanHalfSpace,
      interior_range_modelWithCornersEuclideanHalfSpace]
    exact h.1

/-- The standard orientation of `S³` in these charts. -/
def cornerThreeSphereOrientation :
    Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) CornerThreeSphere :=
  ModelChange.orientation (contMDiffOn_cornerExpChart 1) (contMDiffOn_cornerExpChart_symm 1)
    (sphereOrientation 3)

end Manifold

namespace TuraevViro.SphereTriangulation

open Manifold BordismB PreAbstractSimplicialComplex

/-- The positive orderings of the triangulated sphere bordism `S²`. -/
theorem setOf_isPositiveOrdering_sphere :
    {s | (BordismB.sphere.triangulation 1).IsPositiveOrdering (BordismB.sphere 1).orientation s} =
      positiveFacets 2 :=
  setOf_isPositiveOrdering_sphereTriangulation _ Function.injective_id
    (fun _ hc => ModelChange.preserves_equiv_comp_iff (contMDiffOn_expChart 2 1)
      (contMDiffOn_expChart_symm 2 1) hc)
    _ fun _ => rfl

/-- A set of `n + 1` vertices of the boundary of a simplex has an ordering of positive
determinant, in dimension two. -/
theorem exists_positiveFacet_two : ∀ s : Finset (Fin 4), s.card = 3 →
    ∃ v : Fin 3 → Fin 4, Finset.univ.image v = s ∧ v ∈ positiveFacets 2 := by
  decide +kernel

/-- The triangulated sphere bordism is compatible with its smooth structure. -/
theorem isSmoothlyOrientable_sphere :
    (BordismB.sphere.triangulation 1).IsSmoothlyOrientable (BordismB.sphere 1).orientation id 2 := by
  intro s hs
  refine ⟨?_, fun h => ?_⟩
  · exact Nat.le_of_lt_succ (lt_of_lt_of_eq
      ((Finset.card_lt_iff_ne_univ s).2 (show s ≠ Finset.univ from hs.2)) (Fintype.card_fin 4))
  · obtain ⟨v, hv, hv'⟩ := exists_positiveFacet_two s h
    exact ⟨v, hv, (Set.ext_iff.1 setOf_isPositiveOrdering_sphere v).2 hv'⟩

/-- The third vertex of the triangle to the left of the edge from `a` to `b`. -/
def third : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 3, 1, 2], ![2, 1, 3, 0], ![3, 0, 2, 1], ![1, 2, 0, 3]]

/-- The complex of the triangulated sphere. -/
abbrev sphereComplex : PreAbstractSimplicialComplex (Fin 4) :=
  (BordismB.sphere.triangulation 1).complex.toPreAbstractSimplicialComplex

theorem mem_sphereComplex {s : Finset (Fin 4)} :
    s ∈ sphereComplex.faces ↔ s.Nonempty ∧ s ≠ Finset.univ :=
  Iff.rfl

local instance decidableFace (s : Finset (Fin 4)) : Decidable (s ∈ sphereComplex.faces) :=
  decidable_of_iff _ mem_sphereComplex.symm

local instance triangleFintype : Fintype sphereComplex.OrdTriangle :=
  inferInstanceAs (Fintype {p : Fin 4 × Fin 4 × Fin 4 // p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
    ({p.1, p.2.1, p.2.2} : Finset (Fin 4)) ∈ sphereComplex.faces})

/-- A pair of distinct vertices is a dart. -/
abbrev dart (a b : Fin 4) (h : a ≠ b) : sphereComplex.Dart :=
  ⟨(a, b), h, mem_sphereComplex.2 ⟨Finset.insert_nonempty _ _, fun he => by
    have := congrArg Finset.card he
    rw [Finset.card_pair h] at this
    simp at this⟩⟩

/-- The next edge around the first vertex. -/
def turn : Equiv.Perm sphereComplex.Dart where
  toFun d := dart d.1.1 (third d.1.1 d.1.2)
    (by obtain ⟨⟨a, b⟩, h, _⟩ := d; revert h; revert a b; decide)
  invFun d := dart d.1.1 (third d.1.1 (third d.1.1 d.1.2))
    (by obtain ⟨⟨a, b⟩, h, _⟩ := d; revert h; revert a b; decide)
  left_inv d := Subtype.ext (Prod.ext rfl
    (by obtain ⟨⟨a, b⟩, h, _⟩ := d; revert h; revert a b; decide))
  right_inv d := Subtype.ext (Prod.ext rfl
    (by obtain ⟨⟨a, b⟩, h, _⟩ := d; revert h; revert a b; decide))

/-- The triangle to the left of a dart, listed increasingly. -/
def sortedFace (d : sphereComplex.Dart) : Fin 4 × Fin 4 × Fin 4 :=
  let c := third d.1.1 d.1.2
  (min d.1.1 (min d.1.2 c), max (min d.1.1 d.1.2) (min (max d.1.1 d.1.2) c),
    max d.1.1 (max d.1.2 c))

theorem sortedFace_mem : ∀ d : sphereComplex.Dart, (sortedFace d).1 < (sortedFace d).2.1 ∧
    (sortedFace d).2.1 < (sortedFace d).2.2 ∧
      ({(sortedFace d).1, (sortedFace d).2.1, (sortedFace d).2.2} : Finset (Fin 4)) ∈
        sphereComplex.faces := by
  decide +kernel

/-- A triangle has positive determinant exactly when its third vertex is to the left. -/
theorem mem_positiveFacets_two_iff : ∀ x y z : Fin 4, x < y → y < z →
    (![x, y, z] ∈ positiveFacets 2 ↔ third x y = z) := by
  decide +kernel

/-- The boundary of the tetrahedron with no disc, as the cell decomposition of `S²`. -/
def sphereClosure :
    DiscClosure sphereComplex (positiveFacets 2) (Fin.elim0 : Fin 0 → Fin 4) where
  rot := turn
  face d := Sum.inl ⟨sortedFace d, sortedFace_mem d⟩
  discBase j := j.elim0
  vert_surjective := by decide +kernel
  card_le_three s hs := by
    by_contra hc
    exact (mem_sphereComplex.1 hs).2 (Finset.eq_univ_of_card s
      (le_antisymm (Finset.card_le_univ s) (by simp only [Fintype.card_fin]; omega)))
  vert_eq_iff := by decide +kernel
  face_eq_iff d d' := by
    have h : ∀ d d' : sphereComplex.Dart, sortedFace d = sortedFace d' ↔
        (turn⁻¹ * Dart.flip sphereComplex).SameCycle d d' := by
      decide +kernel
    rw [← h d d']
    exact Sum.inl.inj_iff.trans Subtype.ext_iff
  face_side t := by
    have h : ∀ t : sphereComplex.OrdTriangle, ∀ b : Bool,
        b = decide (third t.1.1 t.1.2.1 = t.1.2.2) → sortedFace (t.side b 0) = t.1 := by
      decide +kernel
    refine congrArg Sum.inl (Subtype.ext (h t _ ?_))
    simp only [decide_eq_decide]
    exact mem_positiveFacets_two_iff _ _ _ t.2.1 t.2.2.1
  next_side t i := by
    have h : ∀ t : sphereComplex.OrdTriangle, ∀ b : Bool, ∀ i,
        b = decide (third t.1.1 t.1.2.1 = t.1.2.2) →
          (turn⁻¹ * Dart.flip sphereComplex) (t.side b i) = t.side b (i + 1) := by
      decide +kernel
    refine h t _ i ?_
    simp only [decide_eq_decide]
    exact mem_positiveFacets_two_iff _ _ _ t.2.1 t.2.2.1
  face_discBase j := j.elim0
  vert_discBase j := j.elim0
  disc_vertex_inj _ _ j := j.elim0
  disc_opposite _ j := j.elim0

/-- An ordering with positive determinant of a facet of the 4-simplex is a standard positive
one. -/
theorem positiveFacets_three_eq : positiveFacets 3 = simplexBoundaryOrientation 4 := by
  have hdet (s : Fin 4 → Fin 5) (e : Equiv.Perm (Fin 4)) :
      facetDet (s ∘ e) = Equiv.Perm.sign e * facetDet s :=
    Matrix.det_permute' e (Matrix.of fun i j : Fin 4 =>
      if s j = 0 then (-1 : ℤ) else if s j = i.succ then 1 else 0)
  have hp : ∀ p : Fin 5, facetDet (⇑(Equiv.swap 0 p) ∘ Fin.succ) = if p = 0 then 1 else -1 := by
    decide +kernel
  have h (σ : Equiv.Perm (Fin 5)) : 0 < facetDet (⇑σ ∘ Fin.succ) ↔ Equiv.Perm.sign σ = 1 := by
    obtain ⟨⟨p, e⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
    have hσ : ⇑(Equiv.Perm.decomposeFin.symm (p, e)) ∘ Fin.succ =
        (⇑(Equiv.swap 0 p) ∘ Fin.succ) ∘ e :=
      funext (Equiv.Perm.decomposeFin_symm_apply_succ e p)
    rw [hσ, hdet, hp, Equiv.Perm.decomposeFin.symm_sign]
    obtain he | he := Int.units_eq_one_or (Equiv.Perm.sign e) <;> split_ifs <;> simp [he]
  ext v
  constructor
  · rintro ⟨hv, hd⟩
    obtain ⟨σ, rfl⟩ := Fin.exists_perm_comp_succ_eq hv
    exact (comp_succ_mem_simplexBoundaryOrientation σ).2 ((h σ).1 hd)
  · intro hv
    have hinj := injective_of_mem_simplexBoundaryOrientation hv
    obtain ⟨σ, rfl⟩ := Fin.exists_perm_comp_succ_eq hinj
    exact ⟨hinj, (h σ).2 ((comp_succ_mem_simplexBoundaryOrientation σ).1 hv)⟩

/-- The boundary of the 4-simplex with the orderings of positive determinant is oriented. -/
theorem isOrientation_positiveFacets_three :
    (AbstractSimplicialComplex.simplexBoundaryB 3).toPreAbstractSimplicialComplex.IsOrientation
      (positiveFacets 3) := by
  have hfaces : ∀ s : Finset (Fin 5), s ∈ (AbstractSimplicialComplex.simplexBoundaryB 3).faces ↔
      s ∈ (skeleton (Fin 5) 3).faces := fun s => by
    refine and_congr_right fun _ => ?_
    rw [← Finset.card_lt_iff_ne_univ, Fintype.card_fin]
    exact Nat.lt_succ_iff
  obtain ⟨h1, h2, h3, h4, h5⟩ := isOrientation_skeleton
  rw [positiveFacets_three_eq]
  exact ⟨fun v hv => ⟨(h1 v hv).1, (hfaces _).2 (h1 v hv).2⟩,
    fun v hv hf => h2 v hv ((hfaces _).1 hf),
    fun v w hv hf hw hf' => h3 v w hv ((hfaces _).1 hf) hw ((hfaces _).1 hf'),
    h4.subset fun s hs => (hfaces s).1 hs, fun s hs => h5 s ((hfaces s).1 hs)⟩

/-- `S³` as a bordism between surfaces without points. -/
def threeSphere : TwoBordism (emptyBordism (ClosedOrientedManifold.empty 1)
    (ClosedOrientedManifold.empty 1))
    (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)) :=
  TwoBordism.ofClosed _ _ CornerThreeSphere cornerThreeSphereOrientation

/-- Collapsing nothing leaves the space as it is. -/
def homeomorphQuot {X : Type*} [TopologicalSpace X] (r : X → X → Prop) (hr : ∀ a b, ¬ r a b) :
    X ≃ₜ Quot r where
  toFun := Quot.mk r
  invFun := Quot.lift id fun a b h => (hr a b h).elim
  left_inv _ := rfl
  right_inv := Quot.ind fun _ => rfl
  continuous_toFun := continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_id

/-- The triangulation of `S³`, moved to a quotient that collapses nothing. -/
def threeSphereTriangulation (r : threeSphere.carrier → threeSphere.carrier → Prop)
    (hr : ∀ a b, ¬ r a b) : TriangulationB (Quot r) :=
  (sphereTriangulation 3).mapHomeomorph
    ((ModelChange.homeomorph cornerExpChart UnitThreeSphere
      chartAt_mem_source_cornerExpChart).trans (homeomorphQuot r hr))

/-- The positive orderings of the triangulated `S³`. -/
theorem setOf_isPositiveOrdering_threeSphere (r : threeSphere.carrier → threeSphere.carrier → Prop)
    (hr : ∀ a b, ¬ r a b) :
    {s | (threeSphereTriangulation r hr).IsPositiveOrderingOver threeSphere.orientation (Quot.mk r) s} =
      positiveFacets 3 :=
  setOf_isPositiveOrdering_sphereTriangulation (n := 3) (M := CornerThreeSphere)
    cornerThreeSphereOrientation (π := Quot.mk r) (homeomorphQuot r hr).injective
    (Φ := ModelChange.equiv cornerExpChart UnitThreeSphere chartAt_mem_source_cornerExpChart)
    (fun _ hc => ModelChange.preserves_equiv_comp_iff (contMDiffOn_cornerExpChart 1)
      (contMDiffOn_cornerExpChart_symm 1) hc)
    _ fun _ => rfl

end TuraevViro.SphereTriangulation
