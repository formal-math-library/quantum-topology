import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameMatrices
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.UniversalTorsorMatrix
import Canon.Lemmas.InfinityCat.SectionSliceUniversal
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Proofs.UniversalLoops

/-!
# The loops of the family of free modules of trivial torsors

When the points of `G` are exactly the invertible matrices, the family of free modules over the
trivial torsors has universal loops: the arrow out of the trivial torsor at the universal point has
the matrix of that point, so the component of the free section at it has that matrix and the unit
arrow becomes the inverse matrix, which is universal.

## Main results

* `DerivedGeometry.Frame.app_torsor_eq_freeVertex`: the vertices of the family.
* `DerivedGeometry.Frame.edgeMatrix_torsorFamily`: its edges.
* `DerivedGeometry.Frame.hasUniversalLoops_torsorFamily`: the theorem.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat InfinityCat.LeftLocalization
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Frame

open _root_.DerivedGeometry _root_.DerivedGeometry.Frame

variable {k : Type u} [CommRing k] [Algebra ℚ k] {ι : Type u} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] [Algebra ℚ k] in
/-- Composition in the homotopy category does not depend on the names of the vertices. -/
theorem homMk_comp_ofEq {X : SSet.{u + 1}} [Quasicategory X] {x y z x' y' z' : X _⦋0⦌}
    (hx : x = x') (hy : y = y') (hz : z = z') {a : SSet.Edge x y} {b : SSet.Edge y z}
    {c : SSet.Edge x z} (h : homMk a.toTruncated ≫ homMk b.toTruncated = homMk c.toTruncated) :
    homMk (a.ofEq hx hy).toTruncated ≫ homMk (b.ofEq hy hz).toTruncated =
      homMk (c.ofEq hx hz).toTruncated := by
  subst hx hy hz
  exact h

/-- The quasicategory of families of single modules. -/
theorem quasicategory_singleModuleFamilies : Quasicategory (singleModuleFamilies k) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensorObj _ _
  have := (leftFibrations_markedFamiliesProj (isCoCartesianFibration_moduleFamilyProj k)
    (singlePosition k) Δ[0]).innerFibration
  exact quasicategory_of_innerFibration (markedFamiliesProj _ _ _)

/-- An arrow with unit matrix to a free family is universal to the ends of the arrows out of the
free family over an initial algebra, when the matrix of the arrow of the end is the inverse of a
universal one. -/
theorem isUniversalArrow_sliceEnd_of_matrices {A₀ A C : CommAlgCat.{u} k}
    (hd : IsStronglyInitial (dgVertex (resolvedObj k A₀))) {v : (singleModuleFamilies k) _⦋0⦌}
    (hv : v = (freeFamilies k ι).app _ (dgVertex (resolvedObj k A₀)))
    {a : (LeftLocalization.slice v) _⦋0⦌}
    {x : (singleModuleFamilies k) _⦋0⦌} (e : SSet.Edge x ((sliceEnd v).app _ a))
    (hx : x = freeVertex (frameObj ι (resolvedObj k A)))
    (ha : (sliceEnd v).app _ a = freeVertex (frameObj ι (resolvedObj k C)))
    (g : (zeroHomology k ι).obj (frameObj ι (resolvedObj k A)) ⟶
      (zeroHomology k ι).obj (frameObj ι (resolvedObj k C)))
    (hg : MatrixAlgebra.Hom.IsUniversal g)
    (he₁ : (edgeMatrix (e.ofEq hx ha)).entries = 1)
    (he₂ : (edgeMatrix (e.ofEq hx ha)).base = g.base)
    (hσ : g.entries * (edgeMatrix ((sliceEdge a).ofEq hv ha)).entries = 1) :
    IsUniversalArrow (sliceEnd v) e := by
  subst hv
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensorObj _ _
  have : Quasicategory (singleModuleFamilies k) := quasicategory_singleModuleFamilies
  let s := freeFamilies k ι
  let p := markedFamiliesProj (moduleFamilyProj k) (singlePosition k) Δ[0]
  refine isUniversalArrow_sliceEnd_of_section (p := p) (leftFibrations_markedFamiliesProj
    (isCoCartesianFibration_moduleFamilyProj k) (singlePosition k) Δ[0])
    freeFamilies_proj hd e fun η hη _ hε e' he' => ?_
  have hpa : p.app _ ((sliceEnd (s.app _ (dgVertex (resolvedObj k A₀)))).app _ a) =
      dgVertex (resolvedObj k C) :=
    (congrArg (p.app _) ha).trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (freeFamilies_proj (k := k) (ι := ι)) (op ⦋0⦌))
      (dgVertex (resolvedObj k C)))
  let C' := frameObj ι (resolvedObj k C)
  have hsa : s.app _ (p.app _ ((sliceEnd (s.app _ (dgVertex (resolvedObj k A₀)))).app _ a)) =
      freeVertex C' := congrArg (s.app _) hpa
  let η' := η.ofEq hsa ha
  let E := e'.ofEq hx hsa
  obtain ⟨ε⟩ := IsStronglyInitial.nonempty_edge hd (dgVertex (resolvedObj k C))
  have h₁ := edgeMatrix_comp _ _ _
    (homMk_comp_ofEq rfl hsa ha (hε (ε.ofEq rfl hpa.symm)))
  have h₂ := edgeMatrix_comp _ _ _ (homMk_comp_ofEq hx hsa ha he')
  -- the component has the matrix of the end, the composite the inverse one
  have hη₁ : (edgeMatrix η').entries = (edgeMatrix ((sliceEdge a).ofEq rfl ha)).entries := by
    refine Eq.trans ?_ (congrArg MatrixAlgebra.Hom.entries h₁)
    show _ = (edgeMatrix η').entries *
      (edgeMatrix (((ε.ofEq rfl hpa.symm).map s).ofEq rfl hsa)).entries.map _
    have hfree : (edgeMatrix (((ε.ofEq rfl hpa.symm).map s).ofEq rfl hsa)).entries = 1 :=
      (congrArg (fun e => (edgeMatrix e).entries) (SSet.Edge.ext rfl)).trans
        (entries_edgeMatrix_free ε)
    rw [hfree, Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  let ψ := (edgeMatrix η').base
  have : IsIso ψ := isIso_base_edgeMatrix (isInvertibleEdge_of_edge_eq (f := η) rfl hη)
  have hM : (edgeMatrix η').entries * (edgeMatrix E).entries.map ψ.hom = 1 :=
    (congrArg MatrixAlgebra.Hom.entries h₂).trans he₁
  have hM' : (edgeMatrix E).entries.map ψ.hom = g.entries := by
    rw [hη₁] at hM
    exact (left_inv_eq_right_inv hσ hM).symm
  have hB : (edgeMatrix E).base ≫ ψ = g.base :=
    (congrArg MatrixAlgebra.Hom.base h₂).trans he₂
  have hE : MatrixAlgebra.Hom.IsUniversal (edgeMatrix E) := by
    refine hg.of_iso (inv ψ) ((IsIso.eq_comp_inv ψ).2 hB) ?_
    rw [← hM', Matrix.map_map]
    exact ((congrArg (fun f => (edgeMatrix E).entries.map f) (congrArg
      (fun f : _ ⟶ _ => ⇑(CommAlgCat.Hom.hom f)) (IsIso.hom_inv_id ψ))).trans
        (Matrix.map_id _)).symm
  exact (isUniversalArrow_of_edgeMatrix E hE).of_edge_eq_of_eq hx.symm
    (e' := e'.ofEq rfl hsa) rfl |>.of_edge_eq hpa rfl

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : ∀ R : CommAlgCat.{u} k, (affineGroupFunctor k H).obj R →* (Matrix ι ι R)ˣ)
  (hρ : IsNaturalAction ρ)
  {L : nerve (TrivialTorsors k H) ⟶ SimplicialNerve (resolvedFrames k ι).Obj}
  (hL : L ≫ toResolvedArrows k ι = nerveMap (torsorMatrices ρ hρ))
  {F : nerve (TrivialTorsors k H) ⟶ singleModuleFamilies k}
  (hF : F ≫ moduleValue k =
    (L ≫ CoherentNerve.mapOfEnriched (resolvedInclusion k ι)) ≫ toFamily k ι)

include hL hF in
/-- The vertices of the family are the free families over the resolutions. -/
theorem app_torsor_eq_freeVertex (R : TrivialTorsors k H) :
    F.app (op ⦋0⦌) (nerveEquiv.symm R) = freeVertex (frameObj ι (resolvedObj k R.base)) := by
  refine eq_of_moduleValue_eq ?_
  rw [moduleValue_freeVertex]
  refine (app_eq_of_comp_eq hF (d := op ⦋0⦌) (nerveEquiv.symm R)).symm.trans
    (congrArg ((toFamily k ι).app _) ?_)
  obtain ⟨C, hC⟩ := CoherentNerve.exists_eq_vertexOf (L.app (op ⦋0⦌) (nerveEquiv.symm R))
  have h : (toResolvedArrows k ι).app (op ⦋0⦌) (L.app _ (nerveEquiv.symm R)) =
      (nerveMap (torsorMatrices ρ hρ)).app (op ⦋0⦌) (nerveEquiv.symm R) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) (nerveEquiv.symm R)
  rw [hC] at h
  obtain rfl : C = R.base := congrArg (fun X => X.obj 0) h
  exact (congrArg ((CoherentNerve.mapOfEnriched (resolvedInclusion k ι)).app (op ⦋0⦌)) hC).trans
    (CoherentNerve.vertexOf_mapOfEnriched _ _)

include hL hF in
/-- **The edges of the family have the matrices of the maps of torsors.** -/
theorem edgeMatrix_torsorFamily {a b : TrivialTorsors k H} (g : a ⟶ b)
    (e : SSet.Edge (freeVertex (frameObj ι (resolvedObj k a.base)))
      (freeVertex (frameObj ι (resolvedObj k b.base))))
    (he : e.edge = F.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) :
    edgeMatrix e = torsorMatrix ρ g := by
  obtain ⟨f, hf⟩ := exists_hom_of_edge e
  rw [edgeMatrix_eq e f hf]
  refine mk₁_injective ((toMatrices_edge f).symm.trans
    (Eq.trans ?_ (toMatrices_edge_of_comp_eq ρ hρ hL g)))
  exact congrArg ((toMatrices k ι).app _) (toFamily_injective _ (hf.symm.trans
    ((congrArg ((moduleValue k).app _) he).trans
      (app_eq_of_comp_eq hF (d := op ⦋1⦌) (ComposableArrows.mk₁ g)).symm)))

include hL hF in
/-- **The family of free modules of trivial torsors has universal loops**, when the points are
exactly the invertible matrices and the resolved ground ring is strongly initial. -/
theorem hasUniversalLoops_torsorFamily (hbij : ∀ R, Function.Bijective (ρ R))
    (hd : IsStronglyInitial (dgVertex (resolvedObj k (CommAlgCat.of k k)))) :
    HasUniversalLoops F := by
  intro R
  let b := Translation.universalObj k H R
  let g : (resolvedMatrices k ι).obj R.base ⟶ (resolvedMatrices k ι).obj b.base :=
    ⟨(torsorMatrix ρ (Translation.unitHom R)).base,
      ((ρ b.base (Translation.groupPoint b)⁻¹ : (Matrix ι ι b.base)ˣ) : Matrix ι ι b.base).map
        (zeroClassIso b.base).inv.hom⟩
  have hv := app_torsor_eq_freeVertex ρ hρ hL hF (Translation.torsor (CommAlgCat.of k k))
  have hx := app_torsor_eq_freeVertex ρ hρ hL hF R
  have ha := (sliceEnd_originSlice F b).trans
    (app_torsor_eq_freeVertex ρ hρ hL hF ((Translation.forgetPoint k H).obj b))
  refine isUniversalArrow_sliceEnd_of_matrices hd hv _ hx ha g
    (isUniversal_inv_universalPoint ρ hρ hbij R g rfl rfl) ?_ ?_ ?_
  · rw [edgeMatrix_torsorFamily ρ hρ hL hF (Translation.unitHom R) _ rfl]
    show ((ρ b.base 1 : (Matrix ι ι b.base)ˣ) : Matrix ι ι b.base).map _ = 1
    rw [map_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  · rw [edgeMatrix_torsorFamily ρ hρ hL hF (Translation.unitHom R) _ rfl]
  · rw [edgeMatrix_torsorFamily ρ hρ hL hF ((Translation.originArrow H).app b) _
      (sliceEdge_originSlice F b)]
    show ((ρ b.base (Translation.groupPoint b)⁻¹ : (Matrix ι ι b.base)ˣ) :
        Matrix ι ι b.base).map (zeroClassIso b.base).inv.hom *
      ((ρ b.base (Translation.groupPoint b) : (Matrix ι ι b.base)ˣ) :
        Matrix ι ι b.base).map (zeroClassIso b.base).inv.hom = 1
    rw [← Matrix.map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _)]

end SatakeTheory.RankOne.DerivedGeometry.Frame

end
