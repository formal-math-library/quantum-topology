/-
The cone at a block of the family of a grid in characteristic two, and its reduction.
-/
import Canon.Lemmas.Dowlin.BlockHom
import Canon.Lemmas.Dowlin.BlockMatrix
import Canon.Lemmas.Dowlin.BlockShort
import Canon.Lemmas.Dowlin.Family.Push
import Canon.Lemmas.Dowlin.Family.Retract
import Canon.Lemmas.Dowlin.GridCone
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.BlockCone
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.Family

/-!
# The cone at a block in characteristic two

At a block of the family of a grid, interpolated with coefficient one, the two values are the
boundaries `skewA`, `skewB` of the block algebra with the scalar `g + lowerRow`, the map between
them is `skewMap` (`FarTopology.KH.edgeMap_push`), and the bend of this map is nilpotent
(`FarTopology.KH.skewBend_pow_eq_zero`).  So the cone has the reduced cone as a retract, in the
sense of families (`FarTopology.KH.isRetraction_skewCone`).

## Main declarations

* `FarTopology.KH.skewBend_pow_eq_zero`.
* `FarTopology.KH.cone_mat_eq_coordMatrix`.
* `FarTopology.KH.isRetraction_skewCone`, `FarTopology.KH.reducedSkewCone`.
-/

open Finset Function Grid Matrix

noncomputable section

namespace FarTopology.KH

section Shift

/-- **The bend of the skew crossing map is nilpotent** on the block algebra of a grid. -/
theorem skewBend_pow_eq_zero {A : Type*} [CommRing A] {n : ℕ} (c : Fin n × Fin n)
    (S : SignAssignment n) (w : Fin n × Fin n → A) (hn : 2 ≤ n) (a : A) :
    skewBend (blockAlgebra c S w hn) a ^ Fintype.card (Equiv.Perm (Fin n)) = 0 := by
  obtain ⟨G, hp, hq⟩ := exists_diagram_block c hn
  have hr := fun m hm => raises_blockOp c S w G hn hp hq m hm
  have hS := hr (0, 1, 0, 1) (by decide)
  have hW := hr (0, 1, 1, 0) (by decide)
  have hE := hr (1, 0, 0, 1) (by decide)
  have hI := hr (1, 1, 1, 1) (by decide)
  exact Raises.pow_eq_zero (M := G.maslov)
    ((((hS.comp hW).add (hE.comp hW)).add (hE.comp hS)).add
      (((hW.comp hI).add (hE.comp hI)).smul _))

variable {R R' : Type*} [CommRing R] [CommRing R'] {X Y X' Y' : Type*} [AddCommGroup X]
  [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup X'] [Module R' X'] [AddCommGroup Y']
  [Module R' Y'] {σ : R →+* R'} {B : BlockAlgebra R X Y} {B' : BlockAlgebra R' X' Y'}
  (f : BlockAlgebra.Hom σ B B') (a : R) (N : ℕ)

/-- The skew bend is natural. -/
theorem map_skewBend (y : Y) : f.onY (skewBend B a y) = skewBend B' (σ a) (f.onY y) := by
  simp [skewBend_apply, f.south, f.west, f.east, f.inner, f.rS]

/-- The inverse of the skew bend is natural. -/
theorem map_skewInv (y : Y) : f.onY (skewInv B a N y) = skewInv B' (σ a) N (f.onY y) := by
  have key : ∀ i, f.onY (((-skewBend B a : Module.End R Y) ^ i) y) =
      ((-skewBend B' (σ a) : Module.End R' Y') ^ i) (f.onY y) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, LinearMap.neg_apply,
        LinearMap.neg_apply, map_neg, map_skewBend, ih]
  simp [skewInv, key]

/-- The inclusion of the reduced skew cone is natural. -/
theorem map_skewIncl (v : X × X) :
    f.onCone (skewIncl B a N v) = skewIncl B' (σ a) N (f.onSmoothing v) := by
  obtain ⟨x₁, x₀⟩ := v
  simp [skewIncl, skewIn, BlockAlgebra.psiSum, map_skewInv, f.psiP, f.psiQ, f.east]

/-- The projection to the reduced skew cone is natural. -/
theorem map_skewProj (v : (X × Y) × (X × Y)) :
    f.onSmoothing (skewProj B a N v) = skewProj B' (σ a) N (f.onCone v) := by
  obtain ⟨⟨x₁, y₁⟩, x₀, y₀⟩ := v
  simp [skewProj, skewOut, BlockAlgebra.phiSum, map_skewInv, f.phiR, f.phiS, f.west]

end Shift

section Diff

variable {R R' : Type*} [CommRing R] [CommRing R'] {X Y X' Y' : Type*} [AddCommGroup X]
  [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup X'] [Module R' X'] [AddCommGroup Y']
  [Module R' Y']

/-- The divided difference of `boundary g (g + e) 1 1` in `e`. -/
def skewDiffA (B : BlockAlgebra R X Y) (g : R) : (X × Y) →ₗ[R] X × Y :=
  LinearMap.prod 0 (LinearMap.coprod B.psiQ (B.south + B.west + g • B.inner))

/-- The divided difference of `boundary 1 1 g (g + e)` in `e`. -/
def skewDiffB (B : BlockAlgebra R X Y) (g : R) : (X × Y) →ₗ[R] X × Y :=
  LinearMap.prod (LinearMap.coprod 0 B.phiS)
    (LinearMap.coprod 0 (B.south + B.east + g • B.inner))

/-- `boundary g (g + e) 1 1` is its value at zero plus `e` times `skewDiffA`. -/
theorem boundary_eq_add_skewDiffA (B : BlockAlgebra R X Y) (g e : R) (v : X × Y) :
    B.boundary g (g + e) 1 1 v = B.boundary g g 1 1 v + e • skewDiffA B g v := by
  obtain ⟨x, y⟩ := v
  simp only [BlockAlgebra.boundary_apply, skewDiffA, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.zero_apply, LinearMap.coprod_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_zero, add_zero]
  exact ⟨trivial, by module⟩

/-- `boundary 1 1 g (g + e)` is its value at zero plus `e` times `skewDiffB`. -/
theorem boundary_eq_add_skewDiffB (B : BlockAlgebra R X Y) (g e : R) (v : X × Y) :
    B.boundary 1 1 g (g + e) v = B.boundary 1 1 g g v + e • skewDiffB B g v := by
  obtain ⟨x, y⟩ := v
  simp only [BlockAlgebra.boundary_apply, skewDiffB, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.zero_apply, LinearMap.coprod_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, zero_add]
  constructor <;> module

variable {σ : R →+* R'} {B : BlockAlgebra R X Y} {B' : BlockAlgebra R' X' Y'}
  (f : BlockAlgebra.Hom σ B B')

/-- The first divided difference is natural. -/
theorem map_skewDiffA (g : R) (v : X × Y) :
    f.onPair (skewDiffA B g v) = skewDiffA B' (σ g) (f.onPair v) := by
  obtain ⟨x, y⟩ := v
  simp [skewDiffA, f.psiQ, f.south, f.west, f.inner]

/-- The second divided difference is natural. -/
theorem map_skewDiffB (g : R) (v : X × Y) :
    f.onPair (skewDiffB B g v) = skewDiffB B' (σ g) (f.onPair v) := by
  obtain ⟨x, y⟩ := v
  simp [skewDiffB, f.phiS, f.south, f.east, f.inner]

/-- The map of the interpolation is the skew crossing map. -/
theorem skewDiffB_blockGauge_skewDiffA [CharP R 2] (B : BlockAlgebra R X Y) (g : R) :
    BlockAlgebra.blockGauge g + skewDiffB B g ∘ₗ BlockAlgebra.blockGauge g ∘ₗ skewDiffA B g =
      skewMap B (g + B.rS) := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨x, y⟩ := v
  simp only [skewDiffA, skewDiffB, skewMap_apply, skewBend_apply, BlockAlgebra.blockGauge,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.coprod_apply, LinearMap.smul_apply, LinearMap.zero_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, map_add, map_smul, map_zero, smul_zero, zero_add, add_zero,
    Prod.mk_add_mk, Prod.mk.injEq, B.phiS_south, B.phiS_inner, B.phiS_psiQ, B.south_psiQ,
    B.inner_psiQ, B.south_south, B.inner_inner, B.east_psiQ, B.east_south,
    B.south_inner, B.west_inner, B.east_inner, neg_eq_self' (R := R)]
  constructor
  · module
  · match_scalars <;> rw [← sub_eq_zero] <;> ring_nf <;> simp [CharTwo.two_eq_zero]

end Diff

open Dowlin MvPolynomial

variable {A : Type} [CommRing A] {n k m : ℕ} (G : BlockGrid A n k) (g : Fin k → A)
  {e : Fin k → Fin m} (S : SignAssignment n) (j : Fin k) (c : Fin m → Bool)

/-- The weights of the family read along `e`. -/
def skewPushWeight (e : Fin k → Fin m) (c : Fin m → Bool) :
    Fin n × Fin n → MvPolynomial (Fin m) A :=
  skewWeightAt G C g (c ∘ e) (X ∘ e)

/-- The block algebra at a block of the grid, over polynomials. -/
def skewBlock (e : Fin k → Fin m) (c : Fin m → Bool) :
    BlockAlgebra (MvPolynomial (Fin m) A) (ThroughState (G.point j) →₀ MvPolynomial (Fin m) A)
      (OffState (G.point j) →₀ MvPolynomial (Fin m) A) :=
  blockAlgebra (G.point j) S (skewPushWeight G g e c) G.two_le

/-- The scalar of the skew crossing map at a block. -/
def skewScalar : A := g j + G.lowerRow j

/-- The lines at a block. -/
theorem skewBlock_lines :
    (skewBlock G g S j e c).rN = C (G.upperRow j) ∧
    (skewBlock G g S j e c).rS = C (G.lowerRow j) ∧
    (skewBlock G g S j e c).cW = C (G.leftCol j) ∧
    (skewBlock G g S j e c).cE = C (G.rightCol j) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [skewBlock, skewPushWeight, skewWeightAt, blockAlgebra, BlockGrid.upperRow,
      BlockGrid.lowerRow, BlockGrid.leftCol, BlockGrid.rightCol,
      rowProd_cornersWeight G C _ j (i := (G.point j).2) (by simp [pointRows]),
      rowProd_cornersWeight G C _ j (i := predCircle (G.point j).2) (by simp [pointRows]),
      colProd_cornersWeight G C _ j (i := (G.point j).1) (by simp [pointCols]),
      colProd_cornersWeight G C _ j (i := predCircle (G.point j).1) (by simp [pointCols])]

variable (he : Injective e)

include he in
/-- The choice of the block itself is not seen outside it. -/
theorem offBlock_skewPushWeight_update (b : Bool) :
    offBlock (skewPushWeight G g e (update c (e j) b)) (G.point j) =
      offBlock (skewPushWeight G g e c) (G.point j) :=
  offBlock_cornersWeight_congr G C j fun t ht => by simp [update_of_ne (he.ne ht)]

include he in
/-- The substitution at the variable of the block fixes the weights outside it. -/
theorem substVar_comp_offBlock (x : MvPolynomial (Fin m) A) :
    (substVar (e j) x).toRingHom ∘ offBlock (skewPushWeight G g e c) (G.point j) =
      offBlock (skewPushWeight G g e c) (G.point j) := by
  have hid : (substVar (e j) x).toRingHom.comp (C : A →+* MvPolynomial (Fin m) A) = C := by
    ext a
    simp
  rw [BlockGrid.comp_offBlock, skewPushWeight, map_skewWeightAt, hid]
  exact offBlock_cornersWeight_congr G C j fun t ht => by
    simp [substVar_X_of_ne (he.ne ht)]

/-- The morphism of the substitution at the variable of the block. -/
def skewSubstHom (x : MvPolynomial (Fin m) A) :
    BlockAlgebra.Hom (substVar (e j) x).toRingHom (skewBlock G g S j e c) (skewBlock G g S j e c) :=
  BlockGrid.mapHom S _ _ G.two_le (substVar_comp_offBlock G g j c he x)

/-- A map over the substitution at the block has the substituted matrix. -/
theorem map_substVar_coordMatrix (x : MvPolynomial (Fin m) A)
    {f f' : ((ThroughState (G.point j) →₀ MvPolynomial (Fin m) A) ×
        (OffState (G.point j) →₀ MvPolynomial (Fin m) A)) →ₗ[MvPolynomial (Fin m) A]
      (ThroughState (G.point j) →₀ MvPolynomial (Fin m) A) ×
        (OffState (G.point j) →₀ MvPolynomial (Fin m) A)}
    (h : ∀ v, (skewSubstHom G g S j c he x).onPair (f v) =
      f' ((skewSubstHom G g S j c he x).onPair v)) :
    (coordMatrix (stateCoords (G.point j)) (stateCoords (G.point j)) f).map (substVar (e j) x) =
      coordMatrix (stateCoords (G.point j)) (stateCoords (G.point j)) f' :=
  BlockGrid.map_coordMatrix S (substVar (e j) x).toRingHom (hn := G.two_le)
    (substVar_comp_offBlock G g j c he x) h

variable [CharP A 2]

/-- The matrices of the family read along `e`. -/
theorem push_skewFamily_mat :
    ((skewFamily G g S).push e he).mat c = weightedMatrix S (skewPushWeight G g e c) := by
  rw [Family.push_mat, show ((rename (R := A) e) : _ → _) = (rename (R := A) e).toRingHom from rfl,
    map_skewFamily_mat, skewPushWeight]
  congr 2
  · ext a
    simp
  · funext t
    simp

/-- The slope of the block is kept. -/
theorem push_skewSlope : ((skewFamily G g S).push e he).slope (e j) = skewSlope G j :=
  he.extend_apply _ _ _

/-- The matrices of the two choices at the block in block form. -/
theorem push_mat_update (b : Bool) :
    ((skewFamily G g S).push e he).mat (update c (e j) b) =
      coordMatrix (stateCoords (G.point j)) (stateCoords (G.point j))
        (bif b then (skewBlock G g S j e c).boundary 1 1 (C (g j)) (C (g j) + X (e j))
          else (skewBlock G g S j e c).boundary (C (g j)) (C (g j) + X (e j)) 1 1) := by
  rw [push_skewFamily_mat, coordMatrix_boundary _ S G.two_le
    (offBlock_skewPushWeight_update G g j c he b)]
  have h := cornersWeight_point G (C : A →+* MvPolynomial (Fin m) A)
    (fun t => skewValues ((update c (e j) b ∘ e) t) (C (g t)) ((X ∘ e) t)) j
  simp only [Prod.ext_iff] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simp only [skewPushWeight, skewWeightAt] at h₁ h₂ h₃ h₄ ⊢
  rw [h₁, h₂, h₃, h₄]
  cases b <;> simp [skewValues, skewBlock, skewPushWeight, skewWeightAt]

/-- **The values at the block** are `skewA`, `skewB`. -/
theorem evalMat_push (b : Bool) :
    ((skewFamily G g S).push e he).evalMat 1 (e j) c b =
      coordMatrix (stateCoords (G.point j)) (stateCoords (G.point j))
        (bif b then skewB (skewBlock G g S j e c) (C (skewScalar G g j))
          else skewA (skewBlock G g S j e c) (C (skewScalar G g j))) := by
  rw [Family.evalMat, push_mat_update G g S j c he b, push_skewSlope, one_mul]
  refine map_substVar_coordMatrix G g S j c he _ fun v => ?_
  obtain ⟨-, hS, hW, hE⟩ := skewBlock_lines G g S j c (e := e)
  cases b <;> simp only [cond_false, cond_true, skewA, skewB] <;>
    rw [(skewSubstHom G g S j c he _).boundary] <;>
    simp [hS, hW, hE, skewScalar, skewSlope, add_assoc, CharTwo.add_self_eq_zero]

/-- The divided differences at the block. -/
theorem evalDiff_push (b : Bool) :
    ((skewFamily G g S).push e he).evalDiff 1 (e j) c b =
      coordMatrix (stateCoords (G.point j)) (stateCoords (G.point j))
        (bif b then skewDiffB (skewBlock G g S j e c) (C (g j))
          else skewDiffA (skewBlock G g S j e c) (C (g j))) := by
  set B := skewBlock G g S j e c with hB
  set st := stateCoords (A := MvPolynomial (Fin m) A) (G.point j)
  set K := bif b then skewDiffB B (C (g j)) else skewDiffA B (C (g j)) with hK
  set M := ((skewFamily G g S).push e he).mat (update c (e j) b) with hM
  have h0 : M.map (substVar (e j) 0) = coordMatrix st st
      (bif b then B.boundary 1 1 (C (g j)) (C (g j))
        else B.boundary (C (g j)) (C (g j)) 1 1) := by
    rw [hM, push_mat_update G g S j c he b]
    refine map_substVar_coordMatrix G g S j c he _ fun v => ?_
    cases b <;> simp only [cond_true, cond_false] <;>
      rw [(skewSubstHom G g S j c he 0).boundary] <;>
      simp only [map_add, map_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substVar_C,
        substVar_X_self, add_zero] <;> rfl
  have h1 : M.map (divDiff (e j)) = coordMatrix st st K := by
    have h2 : M = M.map (substVar (e j) 0) + (X (e j) : MvPolynomial (Fin m) A) •
        coordMatrix st st K := by
      rw [h0, hM, push_mat_update G g S j c he b, ← coordMatrix_smul, ← coordMatrix_add]
      refine congrArg _ (LinearMap.ext fun v => ?_)
      cases b
      · simpa [hK] using boundary_eq_add_skewDiffA B (C (g j)) (X (e j)) v
      · simpa [hK] using boundary_eq_add_skewDiffB B (C (g j)) (X (e j)) v
    refine Matrix.ext fun x y => eq_of_X_mul_eq (j := e j) ?_
    have h3 := congrFun (congrFun h2 x) y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h3
    rw [Matrix.map_apply, X_mul_divDiff]
    linear_combination h3
  have hdef : ((skewFamily G g S).push e he).evalDiff 1 (e j) c b =
      (M.map (divDiff (e j))).map
        (substVar (e j) (C (1 * ((skewFamily G g S).push e he).slope (e j) (!b)))) := by
    rw [Family.evalDiff, hM, Matrix.map_map]
    rfl
  rw [hdef, h1]
  refine map_substVar_coordMatrix G g S j c he _ fun v => ?_
  cases b
  · simp only [hK, cond_false, hB]
    rw [map_skewDiffA (skewSubstHom G g S j c he _)]
    simp
  · simp only [hK, cond_true, hB]
    rw [map_skewDiffB (skewSubstHom G g S j c he _)]
    simp

/-- **The map between the two choices** is the skew crossing map. -/
theorem edgeMap_push :
    ((skewFamily G g S).push e he).edgeMap 1 (e j) c =
      coordMatrix (stateCoords (G.point j)) (stateCoords (G.point j))
        (skewMap (skewBlock G g S j e c) (C (skewScalar G g j))) := by
  set st := stateCoords (A := MvPolynomial (Fin m) A) (G.point j)
  have hg : (diagonal fun x => C (((skewFamily G g S).push e he).gauge (e j) x) :
      Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) (MvPolynomial (Fin m) A)) =
        coordMatrix st st (BlockAlgebra.blockGauge (C (g j))) := by
    refine eq_coordMatrix _ _ fun v => ?_
    have hv : ∀ x, ((skewFamily G g S).push e he).gauge (e j) x =
        if x (G.point j).1 = (G.point j).2 then g j else 1 := fun x => by
      simp only [Family.push, he.extend_apply]
      rfl
    classical
    refine Prod.ext (Finsupp.ext fun x => ?_) (Finsupp.ext fun x => ?_) <;>
      simp [st, stateCoords, splitEquiv_apply, BlockAlgebra.blockGauge, vecMul_diagonal, hv,
        x.2, mul_comm]
  rw [show C (skewScalar G g j) = C (g j) + (skewBlock G g S j e c).rS by
    rw [(skewBlock_lines G g S j c).2.1, skewScalar, C_add],
    ← skewDiffB_blockGauge_skewDiffA, Family.edgeMap, evalDiff_push G g S j c he,
    evalDiff_push G g S j c he, hg, C_1, one_smul, coordMatrix_add,
    coordMatrix_comp st st st, coordMatrix_comp st st st]
  rfl

/-- **The cone at the block** is the cone of the skew crossing map. -/
theorem cone_mat_eq_coordMatrix :
    (((skewFamily G g S).push e he).cone 1 (e j)).mat c =
      coordMatrix (coneCoords (G.point j)) (coneCoords (G.point j))
        (skewCone (skewBlock G g S j e c) (C (skewScalar G g j))) := by
  refine eq_coordMatrix _ _ fun v => ?_
  show coneCoords (G.point j) (v ᵥ* fromBlocks _ _ _ _) = _
  rw [evalMat_push G g S j c he, evalMat_push G g S j c he, edgeMap_push G g S j c he,
    vecMul_fromBlocks]
  simp [coneCoords, skewCone, LinearEquiv.sumArrowLequivProdArrow,
    Equiv.sumArrowEquivProdArrow, Function.comp_def, vecMul_coordMatrix,
    neg_eq_self' (R := MvPolynomial (Fin m) A)]
  simp [← Pi.add_def]

end FarTopology.KH

end
