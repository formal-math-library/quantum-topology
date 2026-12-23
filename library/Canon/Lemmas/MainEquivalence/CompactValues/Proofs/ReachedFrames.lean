import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.TorsorIsomorphisms
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FlatNeighbourhood
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FrameFibres
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.ReachedFamilies
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.UnitBijective
import Canon.Lemmas.MainEquivalence.Groups.GeneralLinear

/-!
# Families of local systems are reached from their frames

Let `σ` be a noetherian family of local systems with a reductive group.  This group is a closed
subgroup of a general linear group.  The local systems with an isomorphism of their vector bundle
with that of a member of `σ` form a flat neighbour of `σ`, so `σ` is reached from the functions on
these frames.

## Main results

* `SatakeTheory.MainEquivalence.exists_reachedObjects_frames`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat FDComod
  HopfAlgebra InfinityCat LanglandsStatement LanglandsSpectral SatakeTheory.DerivedFoundations
  Simplicial TensorProduct SatakeTheory.Tori Limits Pretriangulated Triangulated.CompactThick
open SSet (hoObj)

open _root_.MainEquivalence (IsGeneralLinear)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{u} D]

/-- **Noetherian families of local systems are reached from their frames.** -/
theorem exists_reachedObjects_frames (hH : IsReductive k H) {BG : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    {F : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F] {P : D}
    (hP : factorsFiniteSums.{u} D P) {T : Prestack k} {σ : T ⟶ localSystems X BG}
    (hσ : SSet.leftFibrations (Hom.points σ)) {x : (dgPoints T : SSet.{u + 1}) _⦋0⦌}
    (hx : IsStronglyInitial x) {B} (hxB : (dgPoints.algebra T).app _ x = algebraVertex B)
    (hB : IsNoetherianRing B.1.zeroHomology)
    (S : ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BG))))
    {Q} (adj : inverseImage σ ⊣ Q) :
    ∃ (n : ℕ) (C : Type u) (_ : CommRing C) (_ : HopfAlgebra k C) (u : Fin n → Fin n → C)
      (_ : IsGeneralLinear (k := k) u) (φ : C →ₐc[k] H) (_ : Function.Surjective φ)
      (L : Prestack k) (ηL : classifyingPoints k C ⟶ L.obj) (_ : IsClassifyingStack k C ηL)
      (g : BG ⟶ L) (_ : IsInducedClassifyingMap φ η ηL g) (R : _)
      (_ : inverseImage (fibreProduct.fst (localSystemsMap X g) (σ ≫ localSystemsMap X g)) ⊣ R),
      reachedObjects S F P (R.obj (hoObj (structureSheaf _))) →
        reachedObjects S F P (Q.obj (hoObj (structureSheaf T))) := by
  obtain ⟨n, v, hv, hgen⟩ := exists_comatrix_adjoin_eq_top k H
  obtain ⟨C, _, _, u, hu, _, _, hC⟩ := _root_.MainEquivalence.exists_isGeneralLinear k n
  obtain ⟨φ, hφ⟩ := hu.exists_bialgHom hv
  obtain ⟨L, ηL, -, hηL, -⟩ := exists_classifyingStack_point k C (isEquivalence_toAnimated k)
  obtain ⟨g, hg⟩ := LanglandsTheory.exists_inducedMap hη hηL φ
  obtain ⟨ζ, hζ⟩ := _root_.MainEquivalence.exists_isAffineQuotient_fibreProduct hu hv hφ hη hηL hg
  have hgen' : Algebra.adjoin k (insert (antipode k (Matrix.of v).det)
      (Set.range fun p : Fin n × Fin n => v p.1 p.2)) = ⊤ :=
    top_unique (hgen.ge.trans (Algebra.adjoin_mono (Set.subset_insert _ _)))
  have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  have : Algebra.Smooth k H := hH.1
  have hY := isPerfectArtinStack_localSystems (X := X) hH hη
  obtain ⟨y, hy⟩ := exists_isStronglyInitial_fibreProduct hH hv hgen' hη hζ hσ hx
  obtain ⟨A, hyA⟩ : ∃ A, (dgPoints.algebra _).app _ y = algebraVertex A :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨C', φ', χ, ψ, c, i, j, hi, hj, hφ', ⟨z⟩⟩ :=
    exists_flat_neighbour_fibreProduct hH hv hgen' hη hζ hx hxB hB hy hyA
  obtain ⟨R, ⟨a⟩⟩ := exists_rightAdjoint_inverseImage hY _ hy hyA
  refine ⟨n, C, _, _, u, hu, φ, ?_, L, ηL, hηL, g, hg, R, a, fun h =>
    reachedObjects_of_isFlatMap hY hx hxB hy hyA hφ' z i j hi hj hP a h adj⟩
  have h : (⊤ : Subalgebra k H) ≤ (φ : C →ₐ[k] H).range := by
    rw [← hgen, Algebra.adjoin_le_iff]
    rintro _ ⟨p, rfl⟩
    exact ⟨u p.1 p.2, hφ p.1 p.2⟩
  exact fun b => h trivial

end SatakeTheory.MainEquivalence

end
