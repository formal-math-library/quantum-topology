import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CoordinateCover
import Canon.Lemmas.ClassicalLanglands.FormalDiscAtPoint.Laurent
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.UniformizerCoordinates
import Canon.Lemmas.SatakeTheory.PairAtlas.Residues
import Canon.Lemmas.SatakeTheory.TorusTorsors.SectionDivisor

/-!
# Existence of two charts at a point of a curve

Near a point of a curve there is a coordinate that vanishes only there, to first order. The two
charts may be chosen in open subsets with a given property.

## Main results

* `SatakeTheory.exists_isCoordinate_span_eq`: the coordinate.
* `SatakeTheory.exists_pointedCover`: the charts.
* `SatakeTheory.PointedCover.pointOrder_coordinate`: the orders of the coordinate.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicSet ClassicalLanglands CurveBridge LanglandsStatement

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : testScheme (.of k k) ⟶ X)

/-- Near a point of a curve there is a coordinate that vanishes there to first order. -/
theorem exists_isCoordinate_span_eq :
    ∃ (U : X.left.Opens) (hU : x.left (IsLocalRing.closedPoint k) ∈ U) (_ : IsAffineOpen U)
      (t : Γ(X.left, U)), IsCoordinate X.hom t ∧
        Ideal.span {X.left.presheaf.germ U _ hU t} = IsLocalRing.maximalIdeal _ := by
  have := CurveBridge.isIntegral X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  let y := PointFibre.ratPoint x
  have hp := isDiscreteValuationRing_stalk X.hom (curvePointEquiv X x).2
  rw [coe_curvePointEquiv] at hp
  have : IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage y)) := hp
  obtain ⟨t, ht⟩ := exists_isUniformizerAt y
  obtain ⟨W, hW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf t
  obtain ⟨U, hUW, hxU, hU, c, hc⟩ := CoarseFunctor.exists_coordinateSystem_of_isUniformizerAt ht
  let _ := DerivedGeometry.sectionsAlgebra X U
  refine ⟨U, hxU, hU, c.coord 0, ⟨c.basis, c.basis_apply 0⟩, ?_⟩
  rw [hc]
  refine Eq.trans ?_ ht.span_eq
  congr 2
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

/-- **Two charts at a point**, with a given property of small open subsets. -/
theorem exists_pointedCover {p : X.left.Opens → Prop} (hp : ∀ {U V}, V ≤ U → p U → p V)
    (h : ∀ S : Finset (testScheme (.of k k) ⟶ X),
      ∃ U, p U ∧ ∀ y ∈ S, y.left (IsLocalRing.closedPoint k) ∈ U) :
    ∃ D : PointedCover x, p D.U₀ ∧ p D.U₁ := by
  classical
  have := CurveBridge.isIntegral X.hom
  obtain ⟨W, hxW, hW, t, ht, hspan⟩ := exists_isCoordinate_span_eq x
  obtain ⟨A, hA, hxA⟩ := h {x}
  let x₀ := x.left (IsLocalRing.closedPoint k)
  have hx₀ : IsClosed {x₀} := (curvePointEquiv X x).2
  have hdvr : IsDiscreteValuationRing (X.left.presheaf.stalk x₀) :=
    isDiscreteValuationRing_stalk X.hom hx₀
  have hxB : x₀ ∉ X.left.basicOpen t := fun h ↦ (IsLocalRing.mem_maximalIdeal _).1
    (hspan ▸ Ideal.mem_span_singleton_self _) ((Scheme.mem_basicOpen _ _ _ hxW).1 h)
  have hB : (X.left.basicOpen t : Set X.left).Nonempty := by
    refine (Opens.ne_bot_iff_nonempty _).1 fun h ↦ IsDiscreteValuationRing.not_a_field
      (X.left.presheaf.stalk x₀) (hspan.symm.trans ?_)
    rw [(basicOpen_eq_bot_iff _).1 h, map_zero, Ideal.span_singleton_zero]
  let Z : Set X.left := {y | y ∉ X.left.basicOpen t ∧ y ≠ x₀}
  have hZ : IsClosed Z := by
    rw [← Set.biUnion_of_singleton Z]
    refine Set.Finite.isClosed_biUnion
      ((finite_compl_of_nonempty X.hom _ hB).subset fun y hy ↦ ⟨trivial, hy.1⟩)
      fun y hy ↦ (eq_genericPoint_or_isClosed X.hom y).resolve_left ?_
    rintro rfl
    exact hy.1 (((genericPoint_spec X.left).mem_open_set_iff (X.left.basicOpen t).2).2
      (by simpa using hB))
  let V : X.left.Opens := W ⊓ A ⊓ ⟨Zᶜ, hZ.isOpen_compl⟩
  have hV : x₀ ∈ V := ⟨⟨hxW, hxA x (Finset.mem_singleton_self x)⟩, fun h ↦ h.2 rfl⟩
  have : Nonempty V := ⟨⟨x₀, hV⟩⟩
  have := infinite_curvePoint X
  obtain ⟨z, hz⟩ := exists_ne x
  obtain ⟨N, hN, hSN⟩ := h (insert z (finite_setOf_curvePoint_notMem V).toFinset)
  let N' : X.left.Opens := N ⊓ ⟨{x₀}ᶜ, hx₀.isOpen_compl⟩
  have : Nonempty N' := ⟨⟨_, hSN z (Finset.mem_insert_self _ _), fun h ↦
    hz ((curvePointEquiv X).injective (Subtype.ext h))⟩⟩
  have hcov : N' ⊔ V = ⊤ := by
    refine top_le_iff.1 fun y _ ↦ or_iff_not_imp_right.2 fun hy ↦ ?_
    rcases eq_genericPoint_or_isClosed X.hom y with rfl | hcl
    · exact (hy (genericPoint_mem V)).elim
    obtain ⟨q, hq⟩ := (curvePointEquiv X).surjective ⟨y, hcl⟩
    obtain rfl : q.left (IsLocalRing.closedPoint k) = y := congrArg Subtype.val hq
    exact ⟨hSN q (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 hy)),
      fun h ↦ hy (h ▸ hV)⟩
  obtain ⟨C, hC₀, hC₁⟩ := Picard.exists_twoChartCover_le X.hom hcov
  have hCW : C.U₁ ≤ W := hC₁.trans (inf_le_left.trans inf_le_left)
  have hr (y : Spec (CommRingCat.of k)) : x.left y = x₀ :=
    congrArg (PointFibre.pointMap x) (Subsingleton.elim y _)
  let D : PointedCover x :=
    { toTwoChartCover := C
      notMem := fun y hy ↦ (hC₀ hy).2 (hr y)
      coordinate := X.left.presheaf.map (homOfLE hCW).op t
      isCoordinate := ht.res hW C.isAffineOpen₁ hCW
      notMem_basicOpen_iff := fun y hy ↦ by
        rw [Scheme.basicOpen_res]
        refine ⟨fun h ↦ ⟨IsLocalRing.closedPoint k, ?_⟩, ?_⟩
        · by_contra h'
          exact (hC₁ hy).2 ⟨fun h'' ↦ h ⟨hy, h''⟩, Ne.symm h'⟩
        · rintro ⟨z, rfl⟩ h
          exact hxB (hr z ▸ h.2) }
  exact ⟨D, hp (hC₀.trans inf_le_left) hN, hp (hC₁.trans (inf_le_left.trans inf_le_right)) hA⟩

variable {x}

/-- The order of the coordinate at the points of the second chart. -/
theorem PointedCover.pointOrder_coordinate [IsIntegral X.left] (D : PointedCover x)
    [Nonempty D.U₁] {f : X.left.functionFieldˣ}
    (hf : X.left.germToFunctionField D.U₁ D.coordinate = f) {q : testScheme (.of k k) ⟶ X}
    (hq : q.left (IsLocalRing.closedPoint k) ∈ D.U₁)
    [IsDiscreteValuationRing (X.left.presheaf.stalk (q.left (IsLocalRing.closedPoint k)))] :
    pointOrder (q.left (IsLocalRing.closedPoint k)) f = .ofAdd (Finsupp.single x (1 : ℤ) q) := by
  rcases eq_or_ne q x with rfl | hne
  · have h := D.isCoordinate.isUniformizerAt D.isAffineOpen₁ (x := PointFibre.ratPoint q) hq
      ((D.notMem_basicOpen_iff _ hq).2 ⟨_, rfl⟩)
    rw [Finsupp.single_eq_same, pointOrder_eq_iff, ← hf,
      ← X.left.algebraMap_germ_eq_germToFunctionField hq]
    exact Ring.ordFrac_irreducible
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 h.span_eq.symm)
  · rw [Finsupp.single_eq_of_ne hne]
    have h : q.left (IsLocalRing.closedPoint k) ∈ X.left.basicOpen D.coordinate := by
      by_contra h
      obtain ⟨y, hy⟩ := (D.notMem_basicOpen_iff _ hq).1 h
      refine hne ((curvePointEquiv X).injective (Subtype.ext (hy.symm.trans ?_)))
      exact congrArg (PointFibre.pointMap x)
        (Subsingleton.elim (α := Spec (CommRingCat.of k)) y _)
    refine pointOrder_eq_one_of_isRationalUnit h @fun _ ↦ ?_
    obtain ⟨u, hu⟩ := X.left.toRingedSpace.isUnit_res_basicOpen D.coordinate
    exact ⟨u, (congrArg (X.left.germToFunctionField (X.left.basicOpen D.coordinate)) hu).trans
      ((germToFunctionField_res (X.left.basicOpen_le _) _).trans hf)⟩

end SatakeTheory
