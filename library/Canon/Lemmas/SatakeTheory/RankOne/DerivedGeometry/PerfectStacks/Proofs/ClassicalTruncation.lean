import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Connective
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineOpenImmersion
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.DiscretePiZero
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalInitial
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.SchemeChartSystem
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothDescent.AtlasVanishing

/-!
# Classical dg points under the points of a prestack

Under every point of a prestack there is a classical dg point with the same ring of functions, and
every edge from the point to a classical dg point factors through it, on rings, by an edge of
classical dg points.  So a property of classical dg points that passes along their edges is
transported to the points of the prestack.

See more: Ben-Zvi–Francis–Nadler, Corollary 3.22.

## Main results

* `DerivedGeometry.PerfectStacks.exists_classicalDGPoint`: the classical point under a point.
* `DerivedGeometry.PerfectStacks.exists_classicalDGEdge`: the factorisation.
* `DerivedGeometry.PerfectStacks.exists_algebraMap_of_classicalDGEdge`: such edges on rings.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry
open _root_.DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Prestack k}

variable (X) in
/-- The point under a classical dg point. -/
abbrev classicalUnderlying : (classicalDGPoints X : SSet.{u + 1}) ⟶ X.points :=
  (classicalDGPoints X).ι ≫ (dgPoints X).ι ≫ fst _ _

omit [Algebra ℚ k] in
/-- An invertible edge of points has an edge back that inverts it on rings. -/
theorem exists_edge_pointMap_inverse {x y : X.points _⦋0⦌} (a : Edge x y)
    (ha : InfinityCat.IsInvertibleEdge a) :
    ∃ b : Edge y x,
      pointMap (animatedAlgebras.piZero k) X.proj a ≫
          pointMap (animatedAlgebras.piZero k) X.proj b = 𝟙 _ ∧
        pointMap (animatedAlgebras.piZero k) X.proj b ≫
          pointMap (animatedAlgebras.piZero k) X.proj a = 𝟙 _ := by
  have := animatedAlgebras.quasicategory k
  have := X.property.innerFibration
  have : Quasicategory X.points := quasicategory_of_innerFibration X.proj
  obtain ⟨I⟩ := ha.nonempty_invStruct
  exact ⟨I.inv, (nerve.homEquiv_comp (I.homInvId.map (X.proj ≫ animatedAlgebras.piZero k))).trans
      (pointMap_id _ _ x),
    (nerve.homEquiv_comp (I.invHomId.map (X.proj ≫ animatedAlgebras.piZero k))).trans
      (pointMap_id _ _ y)⟩

omit [Algebra ℚ k] in
/-- An edge of points over discrete algebras that is invertible on rings is invertible. -/
theorem isInvertibleEdge_of_isIso_pointMap {x y : X.points _⦋0⦌} (a : Edge x y)
    (hx : X.proj.app _ x ∈ discreteAnimatedObjects k)
    (hy : X.proj.app _ y ∈ discreteAnimatedObjects k)
    (ha : IsIso (pointMap (animatedAlgebras.piZero k) X.proj a)) : InfinityCat.IsInvertibleEdge a :=
    by
  have := animatedAlgebras.quasicategory k
  have := X.property.innerFibration
  have : Quasicategory X.points := quasicategory_of_innerFibration X.proj
  exact (isInvertibleEdge_iff_edge a).2 (X.property.isInvertibleEdge_of_map
    ((isInvertibleEdge_iff_edge (a.map X.proj)).1
      (isInvertibleEdge_of_isIso_piZero (a.map X.proj) hx hy ha)))

/-- The points under classical dg points lie over discrete algebras. -/
theorem classicalUnderlying_mem_discrete (z : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌) :
    X.proj.app _ z.1.1.1 ∈ discreteAnimatedObjects k :=
  Set.mem_of_eq_of_mem z.1.2
    (toAnimated_mem_discreteAnimatedObjects ((vertex_mem_fullSubcomplex_iff _).1 z.2))

variable (hT : InfinityCat.IsEquivalence (toAnimated k))

include hT

/-- **The classical point under a point**: an edge to a classical dg point that is invertible on
rings. -/
theorem exists_classicalDGPoint (x : X.points _⦋0⦌) :
    ∃ (t : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌) (a : Edge x t.1.1.1),
      IsIso (pointMap (animatedAlgebras.piZero k) X.proj a) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨w, j, hj⟩ := exists_dgPoint_model hT x
  obtain ⟨z, E, f, e, hE, hz, hf⟩ := exists_classical_edge (MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints X) X.2) w (schemeRing w) (RingHom.id _)
  obtain ⟨b, hb₁, hb₂⟩ := exists_edge_pointMap_inverse j hj
  let ε : Edge w.1.1 z.1.1 := E.map ((dgPoints X).ι ≫ fst _ _)
  have hε : IsIso (pointMap (animatedAlgebras.piZero k) X.proj ε) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    let A := dgPoints.piZeroEquiv w
    let B := dgPoints.piZeroEquiv z
    have h : ∀ r, (pointMap (animatedAlgebras.piZero k) X.proj ε).hom (A r) =
        B (zeroHomologyMap f r) := dgPoints.pointMap_piZeroEquiv E hE ε rfl
    have hf' : Function.Bijective (zeroHomologyMap f) := by
      rw [show ⇑(zeroHomologyMap f) = e.symm from funext fun r => e.eq_symm_apply.2 (hf r)]
      exact e.symm.bijective
    exact (Function.Bijective.of_comp_iff _ A.bijective).1
      ((congrArg Function.Bijective (funext h)).mpr (B.bijective.comp hf'))
  obtain ⟨a, ha⟩ := exists_edge_pointMap_eq_comp j ε
  refine ⟨⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩, a, ?_⟩
  have : IsIso (pointMap (animatedAlgebras.piZero k) X.proj j) := ⟨_, hb₁, hb₂⟩
  rw [ha]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ this hε

/-- **Factorisation**: an edge from a point to a classical dg point factors on rings through the
classical point under it, by an edge of classical dg points. -/
theorem exists_classicalDGEdge {x : X.points _⦋0⦌}
    {t z : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌} (a : Edge x t.1.1.1)
    (ha : IsIso (pointMap (animatedAlgebras.piZero k) X.proj a)) (c : Edge x z.1.1.1) :
    ∃ ε : Edge t z, pointMap (animatedAlgebras.piZero k) X.proj a ≫
        pointMap (animatedAlgebras.piZero k) X.proj (ε.map (classicalUnderlying X)) =
      pointMap (animatedAlgebras.piZero k) X.proj c := by
  let π := animatedAlgebras.piZero k
  obtain ⟨T, A, hA, hnat⟩ := exists_toClassicalPoint X
  have hd : ∀ x', X.proj.app _ (X.classicalPointVertex (T x')) ∈ discreteAnimatedObjects k :=
    fun x' => Set.mem_of_eq_of_mem (T x').2 (ofAlgebraFunctor_mem_discreteAnimatedObjects k _)
  obtain ⟨a', ha'⟩ := hnat a
  obtain ⟨c', hc'⟩ := hnat c
  have hia' : IsIso (pointMap π X.proj a') := by
    have h₁ := hA x
    have h₂ := hA t.1.1.1
    have : IsIso (pointMap π X.proj (A x) ≫ pointMap π X.proj a') := by
      rw [← ha']
      infer_instance
    exact IsIso.of_isIso_comp_left (pointMap π X.proj (A x)) _
  obtain ⟨b₁, hb₁, -⟩ := exists_edge_pointMap_inverse a'
    (isInvertibleEdge_of_isIso_pointMap a' (hd _) (hd _) hia')
  obtain ⟨b₂, hb₂, -⟩ := exists_edge_pointMap_inverse (A z.1.1.1)
    (isInvertibleEdge_of_isIso_pointMap _ (classicalUnderlying_mem_discrete z) (hd _)
      (hA z.1.1.1))
  obtain ⟨d₁, hd₁⟩ := exists_edge_pointMap_eq_comp (A t.1.1.1) b₁
  obtain ⟨d₂, hd₂⟩ := exists_edge_pointMap_eq_comp d₁ c'
  obtain ⟨d, hd'⟩ := exists_edge_pointMap_eq_comp d₂ b₂
  have hd₃ : pointMap π X.proj a ≫ pointMap π X.proj d = pointMap π X.proj c := by
    rw [hd', hd₂, hd₁, Category.assoc, Category.assoc, ← Category.assoc (pointMap π X.proj a), ha',
      Category.assoc, ← Category.assoc (pointMap π X.proj a'), hb₁, Category.id_comp,
      ← Category.assoc, ← hc', Category.assoc, hb₂, Category.comp_id]
  have := (isEquivalence_dgPoints_fst hT X).1
  have := animatedAlgebras.quasicategory k
  have := X.property.innerFibration
  have : Quasicategory X.points := quasicategory_of_innerFibration X.proj
  obtain ⟨e, he⟩ := exists_dgPointsEdge_of_hom hT (w := t.1) (w' := z.1) (homMk d.toTruncated)
  let ε₀ : Edge t.1.1.1 z.1.1.1 := e.map ((dgPoints X).ι ≫ fst _ _)
  obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff ε₀ (Edge.id _) d).2
    ((congrArg₂ (· ≫ ·) he (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
  refine ⟨Edge.mk ⟨e.edge, mem_fullSubcomplex_of_edge e
      ((vertex_mem_fullSubcomplex_iff _).1 t.2) ((vertex_mem_fullSubcomplex_iff _).1 z.2)⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq), ?_⟩
  refine (congrArg (pointMap π X.proj a ≫ ·) ?_).trans hd₃
  refine ((Category.comp_id _).symm.trans ?_).trans
    (nerve.homEquiv_comp (σ.map (X.proj ≫ π)))
  exact congrArg (pointMap π X.proj ε₀ ≫ ·) (pointMap_id _ _ _).symm

omit hT in
/-- Edges of classical dg points are maps of algebras, and `π₀` of them on rings. -/
theorem exists_algebraMap_of_classicalDGEdge
    {t z : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌} (ε : Edge t z) :
    ∃ φ : (algebraOf ((dgPoints.algebra X).app _ t.1)).1 ⟶
        (algebraOf ((dgPoints.algebra X).app _ z.1)).1,
      (dgPoints.algebra X).app _ ε.edge.1 = (algebraEdge φ).edge ∧
      ∀ r, (pointMap (animatedAlgebras.piZero k) X.proj (ε.map (classicalUnderlying X))).hom
          (dgPoints.piZeroEquiv t.1 r) = dgPoints.piZeroEquiv z.1 (zeroHomologyMap φ r) := by
  have key : ∀ {v w : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (E : Edge v w),
      ∃ φ : (algebraOf ((dgPoints.algebra X).app _ v)).1 ⟶
          (algebraOf ((dgPoints.algebra X).app _ w)).1,
        (dgPoints.algebra X).app _ E.edge = (algebraEdge φ).edge ∧
        ∀ r, (pointMap (animatedAlgebras.piZero k) X.proj (E.map ((dgPoints X).ι ≫ fst _ _))).hom
            (dgPoints.piZeroEquiv v r) = dgPoints.piZeroEquiv w (zeroHomologyMap φ r) := by
    intro v w E
    obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq
      (R := algebraOf ((dgPoints.algebra X).app _ v)) (S :=
        algebraOf ((dgPoints.algebra X).app _ w))
      (Edge.mk (E.map (dgPoints.algebra X)).edge
        ((E.map (dgPoints.algebra X)).src_eq.trans (CoherentNerve.eq_vertexOf_obj _))
        ((E.map (dgPoints.algebra X)).tgt_eq.trans (CoherentNerve.eq_vertexOf_obj _)))
    exact ⟨φ, hφ.symm, fun r => dgPoints.pointMap_piZeroEquiv E hφ.symm _ rfl r⟩
  exact key (v := t.1) (w := z.1) (ε.map (classicalDGPoints X).ι)

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
