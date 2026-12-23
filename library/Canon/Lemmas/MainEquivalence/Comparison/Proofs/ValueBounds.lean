import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.ValueRank
import Canon.Lemmas.MainEquivalence.Separated.Proofs.IrreducibleFamilies
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.BundleDegrees
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.CompactBounds
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.RigidTests

/-!
# Values at local systems are finite

The values at a sheaf are the maps from the vacuum object, which is compact, to the shifts of its
image.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_value_eq_zero`: there are none in high degrees.
* `SatakeTheory.MainEquivalence.finite_value`: those at an irreducible local system over the ground
  field have finite dimension.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- Maps to the image of an object with scalar endomorphisms only. -/
theorem IsFiniteFrom.finite {R C D : Type*} [CommRing R] [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [Linear R C] [Linear R D] {F : C ⥤ D} [F.Additive] [F.Linear R] {Y : D} {M : C}
    (h : IsFiniteFrom F Y M) (hM : ∀ f : M ⟶ M, ∃ r : R, f = r • 𝟙 M) :
    Module.Finite R (Y ⟶ F.obj M) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨⟨s, top_le_iff.1 fun a _ => ?_⟩⟩
  refine (AddSubgroup.closure_le (Submodule.span R _).toAddSubgroup).2 ?_
    (hs ▸ AddSubgroup.mem_top a : a ∈ AddSubgroup.closure _)
  rintro _ ⟨b, hb, f, rfl⟩
  obtain ⟨r, rfl⟩ := hM f
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hb)

/-- **The sheaf of a point** is connective. -/
theorem connectiveHo_of_isPointSheaf {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    (hY : HasAffineDiagonal Y.proj) {z : Y.points _⦋0⦌}
    {N : StableHomotopy (isStableCategory_qcoh Y)} (hN : IsPointSheaf Y z N) :
    connectiveHo Y N := by
  obtain ⟨G, adj, ⟨i⟩⟩ := hN
  exact (connectiveHo Y).prop_of_iso i.symm <| Tori.connectiveHo_of_affine hY
    (HomInitial.isStronglyInitial_identity _) (a := adj.counit.app _)
    (fun N => (adj.homEquiv N _).symm.bijective) (Tori.connectiveHo_unitSheaf _)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (D : LanglandsDatum X P Pd)

include hG hGd hdual

/-- **There are no values in high degrees** at connective sheaves. -/
theorem exists_forall_value_eq_zero :
    ∃ b, ∀ N, connectiveHo D.LS N → ∀ i, b < i → ∀ a : D.Value N i, a = 0 := by
  have : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  have : Algebra.Smooth k Hd := hGd.1
  have hY := isPerfectArtinStack_localSystems (X := X) hGd D.isClassifyingStack
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted D.L) (isCocomplete_halfTwisted D.L)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh D.LS) hY.2.1.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D.L) (hD := isStableCategory_qcoh D.LS)
    D.preservesSmallColimits
  have := FurtherTheory.StableHomotopy.preservesCoproducts
    (hC := isStableCategory_halfTwisted D.L) (hD := isStableCategory_qcoh D.LS)
    (isCocomplete_halfTwisted D.L) D.preservesSmallColimits
  obtain ⟨d, hd⟩ := exists_forall_le_of_connectiveHo D.nonempty_iso hG hGd hdual
    D.isClassifyingStack D.isDetLine D.isSatakeMap D.isVacuumCoefficient D.preservesSmallColimits
    D.hasLanglandsLaws D.adj
  obtain ⟨a, ha⟩ := exists_forall_hom_eq_zero hG D.isDetLine
    (isReadOn_halfTwistedTStructure hG D.L)
    (Triangulated.factorsFiniteSums_obj D.adj (factorsFiniteSums_structureSheaf hY))
  exact ⟨d + a, fun N hN i hi => ha _
    (.inl ⟨(halfTwistedTStructure hG D.L).le_monotone (by omega) _
      ((halfTwistedTStructure hG D.L).le_shift d i (d - i) (by omega) _ (hd N hN))⟩)⟩

/-- **The values at an irreducible local system** over the ground field have finite dimension. -/
theorem finite_value [Algebra.FiniteType k Hd]
    [LieAlgebra.IsKilling k (HopfAlgebra.PointDerivation k Hd)]
    {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ D.LS.obj} (hf : IsLocalSystemDictionary D.η f)
    {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} (hA : IsClosedPoint A)
    (hA' : A.IsIrreducible) {N : D.Sheaves} (hN : IsPointSheaf D.LS (localSystemPoint f A).pt N)
    (i : ℤ) : Module.Finite k (D.Value N i) := by
  obtain ⟨G, adj, ⟨j⟩⟩ := hN
  obtain ⟨ψ⟩ := exists_algEquiv_end (localSystemPoint f A)
  have := adj.right_adjoint_additive
  have := CategoryTheory.Adjunction.linear_rightAdjoint (R := k) adj
  have := D.additive
  have := linear_leftAdjoint_of_hasLanglandsLaws hG hGd D.isClassifyingStack D.isDetLine
    D.isSatakeMap D.hasLanglandsLaws D.adj
  have : Algebra.Smooth k A.toBunPoint.algebra := .of_equiv (.ofBijective (Algebra.ofId k _) hA)
  have : Module.Finite k (D.vacuum⟦-i⟧ ⟶ D.e.obj (G.obj (CoarseFunctor.unitObject _))) :=
    (isFiniteFrom_of_isIrreducible D.nonempty_iso hG hGd hdual D.isClassifyingStack D.isDetLine
      D.isSatakeMap D.isVacuumCoefficient D.preservesSmallColimits
      D.hasLanglandsLaws D.adj hf hA' adj (-i)).finite fun g => by
        obtain ⟨c, hc⟩ := hA.2 (ψ.symm g)
        exact ⟨c, (ψ.eq_symm_apply.1 hc).symm.trans
          ((ψ.commutes c).trans (Algebra.algebraMap_eq_smul_one c))⟩
  obtain ⟨t⟩ := Linear.nonempty_shift_equiv (k := k) D.vacuum (D.e.obj N) i
  exact .equiv ((Linear.homCongr k (Iso.refl _) (D.e.mapIso j.symm)).trans t)

end SatakeTheory.MainEquivalence
