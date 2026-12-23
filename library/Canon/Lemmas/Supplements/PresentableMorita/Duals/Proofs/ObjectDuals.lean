import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ArrowAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ObjectAdjoints

/-!
# Duals of objects of Morita categories in a closed set

In the Morita category of the algebras with two multiplications an object whose identity lies in a
set that contains the data of duals has a dual, and the identity of this, the evaluation and the
coevaluation lie in the set again.

## Main results

* `Supplements.IsClosedUnderDuals.isAdjointIn_object`
* `Supplements.IsClosedUnderDuals.isAdjointIn`: the same in all dimensions.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.PointedMorita
open Canon (bindingShape bindingMap)
open Canon.FoldGrid (fstCollapse bindingShape_len_le_one)
open Canon.Planar (Curve curveVertex)
open StandardForms.AnySize (IsAdjointIn)

noncomputable section

namespace Supplements

variable {S : Canon.SymmetricMonoidalQuasicategory.{u}}
  {hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2)}
  {P : Set (SSet.π₀ (moritaLevel S 1 1 0))} (hP : IsClosedUnderDuals S hgood P)

/-- The indices of the plane of duals. -/
def planeShapeHom (b : ℕ) : bindingShape b 0 ⟶ planeIndex 2 ⦋b⦌ := fun i =>
  match i with
  | 0 => 𝟙 ⦋b⦌
  | 1 => 𝟙 ⦋0⦌
  | 2 => 𝟙 ⦋0⦌

/-- Maps to the index zero agree. -/
theorem hom_planeIndex_zero_ext {κ : Canon.MultiSimplex 3} (t t' : κ ⟶ planeIndex 2 ⦋0⦌) :
    t = t' := by
  funext i
  match i with
  | 0 => exact Subsingleton.elim (α := κ 0 ⟶ ⦋0⦌) _ _
  | 1 => exact Subsingleton.elim (α := κ 1 ⟶ ⦋0⦌) _ _
  | 2 => exact Subsingleton.elim (α := κ 2 ⟶ ⦋0⦌) _ _

/-- The cell of a curve in the plane of duals is that of the curve at the object. -/
theorem restrictPoint_planeEdge {C : Curve (Canon.SegalGamma.mk 1) (Canon.SegalGamma.mk 1) ⦋1⦌}
    (hC : C.IsValid) (f : ZeroAlgebra S 2) :
    S.restrictPoint (planeShapeHom 1) (planeEdge (a := 1) one_le_two hgood f C hC) =
      curveVertex C hC fstCollapse 0 (𝟙 ⦋1⦌) hgood (bindingShape_len_le_one le_rfl zero_le_one)
        (S.restrictPoint (planeShapeHom 0) f) := by
  have hv := bindingShape_len_le_one (a := 1) (b := 0) le_rfl zero_le_one
  have h₁ := Canon.Planar.map_curveVertex_restricts hgood hC hC (.refl C) (planeConst 2 ⦋1⦌)
    (planeDirection one_le_two) (𝟙 ⦋1⦌) (planeShapeHom 1) (𝟙 ⦋1⦌) rfl
    (fun _ => len_planeIndex_le le_rfl _) hv f
  have h₀ := Canon.Planar.map_curveCell_eq_curveVertex hgood hC hC (.refl C) (planeShapeHom 0)
    fstCollapse (0 : Fin 2) (𝟙 ⦋1⦌) (𝟙 _) (𝟙 ⦋1⦌) rfl rfl f
    (Canon.Planar.isRelativeTensorComposite_curveFamily C hC _ _ _ _ hv) hv
  have e : planeShapeHom 1 ≫ planeConst 2 ⦋1⦌ = 𝟙 _ ≫ fstCollapse ≫ planeShapeHom 0 :=
    hom_planeIndex_zero_ext _ _
  rw [← e] at h₀
  exact h₁.trans (h₀.symm.trans (restrictPoint_id _))

include hP in
/-- The 1-morphisms cut out of a cell of the plane of duals lie in the set when its own does. -/
theorem IsClosedUnderDuals.restrictPoint_plane_mem
    {y : ((S.moritaGamma 2).obj (Canon.SegalGamma.mk 1, op (planeIndex 2 ⦋1⦌))) _⦋0⦌}
    (h : SSet.π₀.mk (S.restrictPoint (planeShapeHom 1) y) ∈ P)
    (t : bindingShape 1 0 ⟶ planeIndex 2 ⦋1⦌) : SSet.π₀.mk (S.restrictPoint t y) ∈ P := by
  have e : t = bindingMap (t 0) (𝟙 ⦋0⦌) ≫ planeShapeHom 1 := by
    funext i
    match i with
    | 0 => exact (Category.comp_id (t 0)).symm
    | 1 => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
    | 2 => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  rw [e, ← restrictPoint_restrictPoint]
  exact hP.restrictPoint_mem h _

/-- The operators of the Morita category on path components of algebras. -/
theorem mapπ₀_moritaDiagram {v v' : Canon.MultiSimplex 3} (t : v' ⟶ v)
    (y : ((S.moritaGamma 2).obj (Canon.SegalGamma.mk 1, op v)) _⦋0⦌) :
    SSet.mapπ₀ (((moritaDiagram S).obj (1 : ℕ)).map t.op) (SSet.π₀.mk y) =
      SSet.π₀.mk (S.restrictPoint t y) :=
  rfl

include hP in
/-- The unit and the counit of the adjunction of the four strands lie in the set when the identity
of the algebra does. -/
theorem IsClosedUnderDuals.exists_unitCounitCellOf {f : ZeroAlgebra S 2}
    (hf : ∀ t : bindingShape 1 0 ⟶ planeIndex 2 ⦋0⦌, SSet.π₀.mk (S.restrictPoint t f) ∈ P)
    (o : Bool) :
    ∃ η ε, UnitCounitCellOf (moritaPlane S 2) (strandSimplex one_le_two hgood f o) η ε ∧
      ∀ t : bindingShape 1 0 ⟶ planeIndex 2 ⦋1⦌,
        SSet.mapπ₀ (((moritaDiagram S).obj (1 : ℕ)).map t.op) η.edgeClass ∈ P ∧
          SSet.mapπ₀ (((moritaDiagram S).obj (1 : ℕ)).map t.op) ε.edgeClass ∈ P := by
  have h : SSet.π₀.mk (moritaId (S.restrictPoint (planeShapeHom 0) f)) ∈ P := by
    rw [moritaId, restrictPoint_restrictPoint]
    exact hf _
  obtain ⟨η, ε, H, hη, hε⟩ := exists_unitCounitCellOf_strandSimplex one_le_two hgood f o
  have key : ∀ {φ : Canon.SegalGamma.mk 1 ⟶ Canon.SegalGamma.mk 1}, φ = 𝟙 _ →
      ∀ t : bindingShape 1 0 ⟶ planeIndex 2 ⦋1⦌,
        SSet.π₀.mk (S.restrictPoint t (planeEdge (a := 1) one_le_two hgood f (Curve.cup φ)
          (Curve.isValid_cup φ))) ∈ P ∧
        SSet.π₀.mk (S.restrictPoint t (planeEdge (a := 1) one_le_two hgood f (Curve.cap φ)
          (Curve.isValid_cap φ))) ∈ P := by
    rintro _ rfl t
    exact ⟨hP.restrictPoint_plane_mem ((congrArg (SSet.π₀.mk · ∈ P)
        (restrictPoint_planeEdge (Curve.isValid_cup _) f)).mpr (hP.cup _ h)) t,
      hP.restrictPoint_plane_mem ((congrArg (SSet.π₀.mk · ∈ P)
        (restrictPoint_planeEdge (Curve.isValid_cap _) f)).mpr (hP.cap _ h)) t⟩
  have e : DualsShapes.tag (some (0 : Fin 1)) = 𝟙 (Canon.SegalGamma.mk 1) := DualsShapes.tag_ext rfl
  refine ⟨η, ε, H, fun t => ⟨?_, ?_⟩⟩
  · exact (congrArg (fun c => SSet.mapπ₀ (((moritaDiagram S).obj (1 : ℕ)).map t.op) c ∈ P)
      hη).mpr (key e t).1
  · exact (congrArg (fun c => SSet.mapπ₀ (((moritaDiagram S).obj (1 : ℕ)).map t.op) c ∈ P)
      hε).mpr (key e t).2

include hP in
/-- The identity of the reversed algebra lies in the set with that of the algebra. -/
theorem IsClosedUnderDuals.revLevel_plane_mem (σ : Fin 3 → Bool) (hσ : σ (Fin.last 2) = false)
    {f : ZeroAlgebra S 2}
    (h : ∀ t : bindingShape 1 0 ⟶ planeIndex 2 ⦋0⦌, SSet.π₀.mk (S.restrictPoint t f) ∈ P)
    (t : bindingShape 1 0 ⟶ planeIndex 2 ⦋0⦌) :
    SSet.π₀.mk (S.restrictPoint t ((S.revLevel σ hσ _ _).app (op ⦋0⦌) f)) ∈ P :=
  (congrArg (SSet.π₀.mk · ∈ P) (restrictPoint_revLevel σ hσ t f)).mpr (hP.reverse σ hσ _ (h _))

include hP in
/-- Adjunctions of an object and its reversal, among all cubes. -/
theorem IsClosedUnderDuals.isAdjointIn_cubesWithin
    {c : SSet.π₀ ((((deloopingSpace (moritaDiagram S)).cells 1) _⦋1⦌) _⦋0⦌)}
    (hc : c ∈ cubesWithin (moritaDiagram S) (κ := bindingShape 1 0) P 1) :
    IsAdjointIn (cubesWithin (moritaDiagram S) (κ := bindingShape 1 0) P) 1 2 2 3 c ∧
      IsAdjointIn (cubesWithin (moritaDiagram S) (κ := bindingShape 1 0) P) 2 3 1 2 c := by
  have key : ∀ (o : Bool) {p q p' q' : Fin 5}, (∀ f : ZeroAlgebra S 2,
      SSet.π₀.mk (edgeOf _ (strandSimplex one_le_two hgood f o) p q) = SSet.π₀.mk f ∧
        SSet.π₀.mk (edgeOf _ (strandSimplex one_le_two hgood f o) p' q') =
          SSet.π₀.mk ((S.revLevel (Canon.Planar.reversedPlace (planeDirection one_le_two))
            (Canon.Planar.reversedPlace_last _) _ _).app (op ⦋0⦌) f)) →
      IsAdjointIn (cubesWithin (moritaDiagram S) (κ := bindingShape 1 0) P) p q p' q' c := by
    intro o p q p' q' edges
    refine isAdjointIn_of_deloopingPlane (m := 2) (A := moritaDiagram S) (κ := bindingShape 1 0)
      (P := P) hP.unit_mem (fun f hf => ?_) hc
    obtain ⟨η, ε, H, hηε⟩ := hP.exists_unitCounitCellOf (f := f) hf o
    exact ⟨_, η, ε, H, (edges f).1, fun t => (congrArg (fun c => SSet.mapπ₀
      (((moritaDiagram S).obj (1 : ℕ)).map t.op) c ∈ P) (edges f).2).mpr
        (hP.revLevel_plane_mem _ _ hf t), hηε⟩
  exact ⟨key false fun f => π₀_edgeOf_strandSimplex_false one_le_two hgood f,
    key true fun f => π₀_edgeOf_strandSimplex_true one_le_two hgood f⟩

include hP in
/-- **Duals on both sides in the set**: an object whose identity lies in the set has a dual, and the
identity of this, the evaluation and the coevaluation lie in the set again. -/
theorem IsClosedUnderDuals.isAdjointIn_object
    {c : SSet.π₀ ((((deloopingSpace (moritaDiagram S ⋙ underlyingSegal 3)).cells 1) _⦋1⦌) _⦋0⦌)}
    (hc : c ∈ cellsWithin (moritaDiagram S) (κ := bindingShape 1 0) P 1) :
    IsAdjointIn (cellsWithin (moritaDiagram S) (κ := bindingShape 1 0) P) 1 2 2 3 c ∧
      IsAdjointIn (cellsWithin (moritaDiagram S) (κ := bindingShape 1 0) P) 2 3 1 2 c := by
  have hA : ∀ p k, SSet.KanComplex (((moritaDiagram S).obj p).obj k) := fun p k =>
    (isNUpleSegal_moritaGamma S one_le_two hgood p).kanComplex_obj 0 k.unop
  have h := hP.isAdjointIn_cubesWithin
    (c := StandardForms.AnySize.mapCells (deloopingι (moritaDiagram S)) 1 c) hc
  exact ⟨isAdjointIn_of_cubesWithin hA h.1, isAdjointIn_of_cubesWithin hA h.2⟩

include hP in
/-- **The duals and adjoints of the set lie in the set**, for objects and for 1-morphisms. -/
theorem IsClosedUnderDuals.isAdjointIn {k : ℕ} (h₀ : 0 < k) (h₃ : k < 3)
    {c : SSet.π₀ ((((deloopingSpace (moritaDiagram S ⋙ underlyingSegal 3)).cells k) _⦋1⦌) _⦋0⦌)}
    (hc : c ∈ cellsWithin (moritaDiagram S) (κ := bindingShape 1 0) P k) :
    IsAdjointIn (cellsWithin (moritaDiagram S) (κ := bindingShape 1 0) P) 1 2 2 3 c ∧
      IsAdjointIn (cellsWithin (moritaDiagram S) (κ := bindingShape 1 0) P) 2 3 1 2 c := by
  obtain rfl | rfl : k = 1 ∨ k = 1 + 1 := by omega
  · exact hP.isAdjointIn_object hc
  · exact hP.isAdjointIn_arrow hc

end Supplements
