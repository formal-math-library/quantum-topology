import Canon.Lemmas.ClassicalLanglands.InvariantAlong.TransferPullback
import Canon.Lemmas.LanglandsStatement.Satake.JetActionPoints
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellIntersectionCohomology
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.SmoothPullbackIntermediate

/-!
# Intersection cohomology modules are objects of the Satake category

The action of the jets and the projection are smooth, and a Schubert cell has the same preimage
under both, an irreducible one.  So the two inverse images of `IC_m` are both the intermediate
extension of that preimage, hence isomorphic: `IC_m` is equivariant, and it is an object of the
Satake category.

## Main results

* `MatrixRealisation.preimage_ambientAction_schubertCell`.
* `MatrixRealisation.IsIntersectionCohomology.isInvariantAlong_familyAction`: invariance along
  any family that keeps the cell.
* `MatrixRealisation.IsIntersectionCohomology.isSatakeModule`,
  `MatrixRealisation.exists_isIntersectionCohomology_isSatakeModule`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands Opposite Topology

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {m : X →+ ℤ}

attribute [local instance] zariskiTopologyPoints

include hG

/-- A translation by a jet keeps the closed points of a Schubert cell. -/
theorem jetTranslation_mem_schubertCell_iff (hm : P.IsDominant m) (h : ArcGroup k H k)
    {z : (ρ.latticeAmbient N k).left} (hz : z ∈ closedPoints (ρ.latticeAmbient N k).left) :
    (ρ.jetTranslation N (ArcGroup.jetPoint h (2 * N))).hom.left z ∈ ρ.schubertCell P N m ↔
      z ∈ ρ.schubertCell P N m := by
  let σ := ρ.jetTranslation N (ArcGroup.jetPoint h (2 * N))
  have : IsIso σ.hom.left := inferInstanceAs (IsIso ((Over.forget _).map σ.hom))
  have hpts := ρ.schubertCell_inter_closedPoints hG P (N := N) hm
  refine ⟨fun hσ => ?_, fun hz' =>
    (hpts.superset (ρ.jetTranslation_mem_levelPoints P h (hpts.subset ⟨hz', hz⟩))).1⟩
  have hcl : σ.hom.left z ∈ closedPoints (ρ.latticeAmbient N k).left := by
    rw [mem_closedPoints_iff, ← Set.image_singleton (f := σ.hom.left)]
    exact σ.hom.left.homeomorph.isClosedMap _ (mem_closedPoints_iff.1 hz)
  obtain ⟨u, ⟨hu, b, hb⟩, huz⟩ := hpts.subset ⟨hσ, hcl⟩
  have hmem : ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k h⁻¹ * u) ∈
      ρ.levelPoints N (P.arcOrbit m) := by
    refine ⟨_, ⟨ρ.isBounded_toLoopGroup_mul hu _, h⁻¹ * b, ?_⟩, rfl⟩
    obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1 hb
    refine loopQuotientPoint_ground_eq_iff.2 ⟨c, ?_⟩
    rw [map_mul, hc]
    group
  have hz' : ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k h⁻¹ * u) = z := by
    refine σ.hom.left.homeomorph.injective ?_
    change σ.hom.left _ = σ.hom.left z
    rw [ρ.jetTranslation_loopClosedPoint N _ fun j =>
      ((ρ.isBounded_iff N).1 (ρ.isBounded_toLoopGroup_mul hu _) j).1,
      ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul, huz]
  exact (hpts.superset (hz' ▸ hmem)).1

section Family

variable {K' : Type u} [CommRing K'] [Algebra k K'] [Algebra.Smooth k K']
  {C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K'} {hC : ∀ j, ∃ D, C j * D = 1}

omit hG in
/-- A family whose rational values keep the closed points of a Schubert cell pulls it back to the
same set as the projection. -/
theorem preimage_familyAction_schubertCell
    (h : ∀ ε : K' →ₐ[k] k, ∀ z ∈ closedPoints (ρ.latticeAmbient N k).left,
      (ρ.linearTranslation N (fun j => (C j).map ε) (ρ.map_rightInverse N hC ε)).left z ∈
          ρ.schubertCell P N m ↔ z ∈ ρ.schubertCell P N m) :
    (ρ.familyAction N C hC).left ⁻¹' ρ.schubertCell P N m =
      (ρ.ambientProjection N K').left ⁻¹' ρ.schubertCell P N m := by
  let a := ρ.familyAction N C hC
  let p := ρ.ambientProjection N K'
  let Z := (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K')))).obj
    (ρ.latticeAmbient N K')
  have := ρ.smooth_latticeAmbient N k
  have : Smooth Z.hom := ρ.smooth_latticeAmbient_of_smooth N K'
  have : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace Z.hom
  have : JacobsonSpace (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.jacobsonSpace (ρ.latticeAmbient N k).hom
  have : Smooth p.left := ρ.smooth_projection N K'
  have hloc := ρ.isLocallyClosed_schubertCell P (N := N) m
  have key : ∀ y ∈ closedPoints Z.left,
      (a.left y ∈ ρ.schubertCell P N m ↔ p.left y ∈ ρ.schubertCell P N m) := by
    intro y hy
    obtain ⟨ε, hε⟩ := ρ.exists_familySlice_eq N (mem_closedPoints_iff.1 hy)
    have hpy : p.left y ∈ closedPoints (ρ.latticeAmbient N k).left :=
      p.left.closePoints_subset_preimage_closedPoints hy
    have hay : a.left y =
        (ρ.linearTranslation N (fun j => (C j).map ε) (ρ.map_rightInverse N hC ε)).left
          (p.left y) :=
      (congrArg a.left hε.symm).trans
        congr($(ρ.familySlice_action N C hC ε).left (p.left y))
    rw [hay]
    exact h ε _ hpy
  have ha := hloc.preimage a.left.continuous
  have hp := hloc.preimage p.left.continuous
  exact subset_antisymm
    (ha.subset_of_inter_closedPoints_subset hp fun y hy => (key y hy.2).1 hy.1)
    (hp.subset_of_inter_closedPoints_subset ha fun y hy => (key y hy.2).2 hy.1)

/-- Over a domain the preimage of a Schubert cell under the projection is irreducible. -/
theorem isIrreducible_preimage_projection_schubertCell [IsDomain K'] (ε : K' →ₐ[k] k)
    (hm : P.IsDominant m) (hb : ρ.IsBounded N (P.loopPoint m)) :
    IsIrreducible ((ρ.ambientProjection N K').left ⁻¹' ρ.schubertCell P N m) := by
  have := ρ.smooth_latticeAmbient N k
  have : JacobsonSpace (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.jacobsonSpace (ρ.latticeAmbient N k).hom
  let p := ρ.ambientProjection N K'
  have : Smooth p.left := ρ.smooth_projection N K'
  have hirr := ρ.isIrreducible_schubertCell hG P hm hb
  obtain ⟨x, hx⟩ := hirr.nonempty
  refine ⟨⟨(ρ.familySlice N ε).left x, ?_⟩,
    hirr.isPreirreducible.preimage_of_dense_isPreirreducible_fiber _ p.left.isOpenMap ?_⟩
  · change p.left ((ρ.familySlice N ε).left x) ∈ ρ.schubertCell P N m
    rwa [show p.left ((ρ.familySlice N ε).left x) = x from
      congr($(ρ.familySlice_projection N ε).left x)]
  · refine subset_closure.trans ((JacobsonSpace.closure_inter_closedPoints_eq_closure
      (ρ.isLocallyClosed_schubertCell P m)).ge.trans (closure_mono ?_))
    exact fun z hz =>
      ⟨hz.1, ρ.isPreirreducible_preimage_projection N _ (mem_closedPoints_iff.1 hz.2)⟩

/-- **`IC_m` is invariant along a family that keeps the cell.** -/
theorem IsIntersectionCohomology.isInvariantAlong_familyAction [IsDomain K'] (ε : K' →ₐ[k] k)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (h : (ρ.familyAction N C hC).left ⁻¹' ρ.schubertCell P N m =
      (ρ.ambientProjection N K').left ⁻¹' ρ.schubertCell P N m)
    (hm : P.IsDominant m) (hM : ρ.IsIntersectionCohomology P N m M) :
    IsInvariantAlong (ρ.familyAction N C hC) (ρ.ambientProjection N K') M := by
  let a := ρ.familyAction N C hC
  let p := ρ.ambientProjection N K'
  let Z := (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K')))).obj
    (ρ.latticeAmbient N K')
  have := ρ.smooth_latticeAmbient N k
  have := ρ.isProper_latticeAmbient N k
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := {}
  have : Smooth Z.hom := ρ.smooth_latticeAmbient_of_smooth N K'
  have : Smooth a.left := ρ.smooth_familyAction N C hC
  have : Smooth p.left := ρ.smooth_projection N K'
  have := ρ.isProper_latticeAmbient N K'
  have : QuasiCompact Z.hom := inferInstanceAs (QuasiCompact
    ((ρ.latticeAmbient N K').hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k K'))))
  have hqc : ∀ g : Z ⟶ ρ.latticeAmbient N k, QuasiCompact g.left := fun g =>
    have : QuasiCompact (g.left ≫ (ρ.latticeAmbient N k).hom) := by rw [Over.w g]; infer_instance
    QuasiCompact.of_comp g.left (ρ.latticeAmbient N k).hom
  have := hqc a
  have := hqc p
  have hqcM : isQuasicoherentDModule _ M :=
    hM.2.isHolonomic.isQuasicoherent
  have h₁ := IsIntermediateExtensionOfStructure.transferPullback a hM.2
  have h₂ := IsIntermediateExtensionOfStructure.transferPullback p hM.2
  rw [h] at h₁
  obtain ⟨e⟩ := h₁.nonempty_iso
    ((ρ.isLocallyClosed_schubertCell P m).preimage p.left.continuous)
    (ρ.isIrreducible_preimage_projection_schubertCell hG P ε hm hM.1) h₂
  exact ⟨_, transferUnit a M, DModuleMap.postHom (transferUnit p M) e.inv,
    isUniversal_transferUnit a hqcM, (isUniversal_transferUnit p hqcM).postHom_iso e.symm⟩

end Family

/-- **The action and the projection pull a Schubert cell back to the same set.** -/
theorem preimage_ambientAction_schubertCell (hm : P.IsDominant m) :
    (ρ.ambientAction N).left ⁻¹' ρ.schubertCell P N m =
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ⁻¹' ρ.schubertCell P N m := by
  have : Algebra.Smooth k H := hG.1
  have := JetAlgebra.smooth k H (2 * N)
  refine preimage_familyAction_schubertCell P ρ (C := fun j => ρ.jetMatrix j N)
    (hC := fun j => ρ.jetMatrix_rightInverse j N) fun φ z hz => ?_
  obtain ⟨h, rfl⟩ := ArcGroup.exists_jetPoint_eq φ
  exact ρ.jetTranslation_mem_schubertCell_iff hG P hm h hz

variable {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

/-- **`IC_m` is equivariant for the jets.** -/
theorem IsIntersectionCohomology.isInvariantAlong (hm : P.IsDominant m)
    (hM : ρ.IsIntersectionCohomology P N m M) :
    IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := JetAlgebra.isDomain_of_smooth k H (2 * N)
  have := JetAlgebra.smooth k H (2 * N)
  exact IsIntersectionCohomology.isInvariantAlong_familyAction hG P ρ
    (C := fun j => ρ.jetMatrix j N) (hC := fun j => ρ.jetMatrix_rightInverse j N)
    (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N))
    (ρ.preimage_ambientAction_schubertCell hG P hm) hm hM

/-- **`IC_m` is an object of the Satake category.** -/
theorem IsIntersectionCohomology.isSatakeModule (hm : P.IsDominant m)
    (hM : ρ.IsIntersectionCohomology P N m M) : ρ.IsSatakeModule P N M := by
  refine ⟨hM.2.isHolonomic, ⟨{m}, fun V hV => ?_⟩,
    IsIntersectionCohomology.isInvariantAlong hG P ρ hm hM⟩
  intro W hW
  refine hM.2.isZeroOn W fun x hx hcl => Set.disjoint_left.1 hV (hW hx) ?_
  exact Set.mem_biUnion (Finset.mem_singleton_self m)
    (closure_minimal Set.sdiff_subset isClosed_closure hcl)

/-- **`IC_m` exists in the Satake category** of each level at which `t^m` lives. -/
theorem exists_isIntersectionCohomology_isSatakeModule (hm : P.IsDominant m)
    (hb : ρ.IsBounded N (P.loopPoint m)) :
    ∃ A, ρ.IsIntersectionCohomology P N m A ∧ ρ.IsSatakeModule P N A :=
  let ⟨A, hA⟩ := ρ.exists_isIntersectionCohomology hG P hm hb
  ⟨A, hA, IsIntersectionCohomology.isSatakeModule hG P ρ hm hA⟩

end SatakePackage.LanglandsStatement.MatrixRealisation

end
