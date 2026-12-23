/-
Deleting and absorbing a block of the family of a grid in characteristic two.
-/
import Canon.Lemmas.Dowlin.GridConeDelete
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.Reduced

/-!
# Deleting and absorbing a block

In characteristic two the signs of the grid complexes are invisible
(`FarTopology.KH.skewFamily_sign`).  Deleting a block, the centre weighted by one, keeps the lines
of the other blocks, and the reduced cone at the block is the family of the deleted grid extended
by the pair of the scalar `g + lowerRow` and the total of the four lines
(`FarTopology.KH.reducedSkewCone_eq`).  The value at a block for one choice is the family of the
grid with the weights of the choice put into the cells (`FarTopology.KH.evalAt_push_skewFamily`).

## Main declarations

* `FarTopology.KH.skewDelete`, `FarTopology.KH.skewAbsorb`.
* `FarTopology.KH.reducedSkewCone_eq`, `FarTopology.KH.evalAt_push_skewFamily`.
-/

open Finset Function Grid Matrix

noncomputable section

namespace FarTopology.KH

open Dowlin MvPolynomial

/-- In characteristic two the weighted matrix does not depend on the signs. -/
theorem weightedMatrix_sign {A : Type*} [CommRing A] [CharP A 2] {n : ℕ}
    (S S' : SignAssignment n) (w : Fin n × Fin n → A) :
    weightedMatrix S w = weightedMatrix S' w := by
  refine Matrix.ext fun x y => ?_
  simp only [weightedMatrix, rectMatrix_apply]
  refine sum_congr rfl fun r _ => if_congr Iff.rfl ?_ rfl
  have h : ∀ u : ℤˣ, ((u : ℤ) : A) = 1 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [CharTwo.neg_eq]
  rw [zsmul_eq_mul, zsmul_eq_mul, h, h]

/-- In characteristic two a count of rectangles does not depend on the signs. -/
theorem rectCount_sign {A : Type*} [CommRing A] [CharP A 2] {n : ℕ}
    (S S' : SignAssignment n) (w : EmptyRectB n → A) : rectCount S w = rectCount S' w := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, rectCount_single]
  refine sum_congr rfl fun r _ => ?_
  rcases Int.units_eq_one_or (S.sign r) with h | h <;>
    rcases Int.units_eq_one_or (S'.sign r) with h' | h' <;>
    simp [h, h', neg_eq_self' (R := A)]

/-- In characteristic two the block algebra does not depend on the signs. -/
theorem blockAlgebra_sign {A : Type*} [CommRing A] [CharP A 2] {n : ℕ} (c : Fin n × Fin n)
    (S S' : SignAssignment n) (w : Fin n × Fin n → A) (hn : 2 ≤ n) :
    blockAlgebra c S w hn = blockAlgebra c S' w hn := by
  simp [blockAlgebra, blockOp, rectCount_sign S S']

variable {A : Type} [CommRing A] {n k m : ℕ}

/-- In characteristic two the family of a grid does not depend on the signs. -/
theorem skewFamily_sign [CharP A 2] (G : BlockGrid A n k) (g : Fin k → A)
    (S S' : SignAssignment n) : skewFamily G g S = skewFamily G g S' :=
  Family.eq_of_data
    (fun c x y => congrFun (congrFun (weightedMatrix_sign S S' (skewFamilyWeight G g c)) x) y)
    rfl rfl fun _ _ => rfl

section Delete

variable {G : BlockGrid A (n + 1) (k + 1)} {a b : Fin n} {j : Fin (k + 1)}
  (hj : G.point j = (a.succ, b.succ)) (hG : G.IsInterior) (hn : 2 ≤ n)

include hj hG in
/-- The centre of the deleted block is in no other block. -/
theorem cornerWeight_centre {B : Type*} [CommRing B] (i : Fin k) (v : B × B × B × B) :
    cornerWeight (mergePoint a b (G.point (j.succAbove i))) v (a, b) = 1 := by
  have hA := BlockGrid.apart hj hG i
  have p1 := val_predCircle (i := (G.point (j.succAbove i)).1) (by have := hA.col; omega)
  have hcol := hA.col
  simp only [cornerWeight, mergePoint, predCircle_predAbove hA.col, Prod.ext_iff, Fin.ext_iff,
    val_predAbove, p1]
  rw [if_neg ?_, if_neg ?_, if_neg ?_, if_neg ?_] <;> split_ifs <;> omega

/-- **Deleting the block `j`**, the centre weighted by one. -/
def skewDelete : BlockGrid A n k where
  point := (G.delete hj hG hn).point
  weight := update (mergeWeight a b G.weight) (a, b) 1
  two_le := hn
  rows_disjoint := (G.delete hj hG hn).rows_disjoint
  cols_disjoint := (G.delete hj hG hn).cols_disjoint
  weight_block i := by
    funext x
    have h := congrFun ((G.delete hj hG hn).weight_block i) x
    simp only [offBlock] at h ⊢
    split_ifs at h ⊢ with hx
    · rcases eq_or_ne x (a, b) with rfl | hne
      · rw [update_self]
      · rw [update_of_ne hne]
        rwa [show (G.delete hj hG hn).weight = update (mergeWeight a b G.weight) (a, b) (-2) from
          rfl, update_of_ne hne] at h
    · rfl

/-- The deleted grid has no block on the first circles. -/
theorem isInterior_skewDelete : (skewDelete hj hG hn).IsInterior :=
  BlockGrid.isInterior_delete hj hG hn

include hj hG in
/-- Deleting a block keeps the products along the lines of the other blocks. -/
theorem lines_skewDelete (i : Fin k) :
    (skewDelete hj hG hn).upperRow i = G.upperRow (j.succAbove i) ∧
    (skewDelete hj hG hn).lowerRow i = G.lowerRow (j.succAbove i) ∧
    (skewDelete hj hG hn).leftCol i = G.leftCol (j.succAbove i) ∧
    (skewDelete hj hG hn).rightCol i = G.rightCol (j.succAbove i) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := BlockGrid.lines_delete hj hG hn i
  have hA := BlockGrid.apart hj hG i
  have hcol := hA.col
  have hrow := hA.row
  have p1 := val_predCircle (i := (G.point (j.succAbove i)).1) (by omega)
  have p2 := val_predCircle (i := (G.point (j.succAbove i)).2) (by omega)
  have hkeep : ∀ x : Fin n × Fin n,
      x.1 ∈ pointCols (mergePoint a b (G.point (j.succAbove i))) ∨
        x.2 ∈ pointRows (mergePoint a b (G.point (j.succAbove i))) →
      (skewDelete hj hG hn).weight x = (G.delete hj hG hn).weight x := fun x hx => by
    have hne : x ≠ (a, b) := by
      rintro rfl
      simp only [pointCols, pointRows, mergePoint, predCircle_predAbove hA.col,
        predCircle_predAbove hA.row, mem_insert, mem_singleton, Fin.ext_iff, val_predAbove,
        p1, p2] at hx
      split_ifs at hx <;> omega
    show update (mergeWeight a b G.weight) (a, b) 1 x =
      update (mergeWeight a b G.weight) (a, b) (-2) x
    rw [update_of_ne hne, update_of_ne hne]
  refine ⟨h₁ ▸ prod_congr rfl fun x _ => hkeep _ (Or.inr ?_),
    h₂ ▸ prod_congr rfl fun x _ => hkeep _ (Or.inr ?_),
    h₃ ▸ prod_congr rfl fun x _ => hkeep _ (Or.inl ?_),
    h₄ ▸ prod_congr rfl fun x _ => hkeep _ (Or.inl ?_)⟩ <;>
    simp [pointRows, pointCols, skewDelete, BlockGrid.delete]

include hj hG in
/-- The slopes of the other blocks are kept. -/
theorem skewSlope_skewDelete (i : Fin k) (c : Bool) :
    skewSlope (skewDelete hj hG hn) i c = skewSlope G (j.succAbove i) c := by
  obtain ⟨-, h₂, h₃, h₄⟩ := lines_skewDelete hj hG hn i
  cases c <;> simp [skewSlope, h₂, h₃, h₄]

include hj hG in
/-- **Merging the weights of the choices gives the weights of the deleted grid.** -/
theorem mergeWeight_cornersWeight {B : Type*} [CommRing B] (φ : A →+* B)
    (v : Fin (k + 1) → B × B × B × B) :
    update (mergeWeight a b (cornersWeight G φ v)) (a, b) 1 =
      cornersWeight (skewDelete hj hG hn) φ (v ∘ j.succAbove) := by
  have hmap : mergeWeight a b (φ ∘ G.weight) = φ ∘ mergeWeight a b G.weight := by
    funext q
    simp only [mergeWeight, Function.comp_apply, map_prod, offBlock, apply_ite φ, map_one]
  rw [cornersWeight, cornersWeight, mergeWeight_mul, mergeWeight_prod,
    Fin.prod_univ_succAbove _ j, hj, mergeWeight_cornerWeight_self, one_mul,
    prod_congr rfl fun i _ => (BlockGrid.apart hj hG i).mergeWeight_cornerWeight hn _, hmap]
  funext q
  by_cases hq : q = (a, b)
  · subst hq
    simp [skewDelete, BlockGrid.delete, Finset.prod_apply, cornerWeight_centre hj hG]
  · simp [skewDelete, BlockGrid.delete, hq, Finset.prod_apply]

/-- The states of the small grid as the states through the point, twice. -/
def skewSmoothingEquiv {z : Fin (n + 1) × Fin (n + 1)} (hz : z = (a.succ, b.succ)) :
    Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n) ≃ ThroughState z ⊕ ThroughState z :=
  let θ : Equiv.Perm (Fin n) ≃ ThroughState z :=
    (throughStateEquiv a b).trans (Equiv.subtypeEquivRight fun _ => by rw [hz])
  Equiv.sumCongr θ θ

/-- **The reduced cone is the deleted grid extended by a pair.** -/
theorem coordMatrix_skewSmoothing {P : Type} [CommRing P] [CharP P 2]
    {z : Fin (n + 1) × Fin (n + 1)} (hz : z = (a.succ, b.succ)) {S : SignAssignment n}
    {T : SignAssignment (n + 1)} (hS : IsSignRestriction a.succ b.succ S.sign T.sign)
    (hS₁ : IsSignRestrictionThrough a.succ b.succ S.sign T.sign) (hn : 2 ≤ n + 1)
    (w : Fin (n + 1) × Fin (n + 1) → P) (s : P) :
    (coordMatrix (smoothingCoords z) (smoothingCoords z)
        (skewSmoothing (blockAlgebra z T w hn) s)).submatrix (skewSmoothingEquiv hz)
          (skewSmoothingEquiv hz) =
      fromBlocks (weightedMatrix S (update (mergeWeight a b w) (a, b) 1))
        (s • 1) ((blockAlgebra z T w hn).total • 1)
        (-weightedMatrix S (update (mergeWeight a b w) (a, b) 1)) := by
  subst hz
  set B := blockAlgebra (a.succ, b.succ) T w hn with hB
  let θ := throughStateEquiv a b
  have hE : ∀ x y, (B.dX + B.centre) (Finsupp.single (θ x) 1) (θ y) =
      weightedMatrix S (update (mergeWeight a b w) (a, b) 1) x y := by
    intro x y
    have h := blockAlgebra_deletePoint hS hS₁ hn w (1 : P) (Finsupp.single x 1)
    rw [throughEquiv_single, ← hB, one_smul] at h
    show (B.dX + B.centre) (Finsupp.single ⟨_, _⟩ 1) (θ y) = _
    rw [h]
    simp [throughEquiv, θ, weightedMatrix, rectMatrix, weightedBoundary]
  classical
  refine Matrix.ext fun x y => ?_
  have hl : ∀ x : ThroughState (a.succ, b.succ),
      smoothingCoords (a.succ, b.succ) (Pi.single (Sum.inl x) (1 : P)) =
        (Finsupp.single x 1, 0) := fun x => by
    refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_) <;>
      simp [smoothingCoords, LinearEquiv.sumArrowLequivProdArrow, Pi.single_apply,
        Finsupp.single_apply, eq_comm]
  have hr : ∀ x : ThroughState (a.succ, b.succ),
      smoothingCoords (a.succ, b.succ) (Pi.single (Sum.inr x) (1 : P)) =
        (0, Finsupp.single x 1) := fun x => by
    refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_) <;>
      simp [smoothingCoords, LinearEquiv.sumArrowLequivProdArrow, Pi.single_apply,
        Finsupp.single_apply, eq_comm]
  have key : ∀ (p : (ThroughState (a.succ, b.succ) →₀ P) × (ThroughState (a.succ, b.succ) →₀ P)),
      (∀ y, (smoothingCoords (a.succ, b.succ)).symm p (Sum.inl y) = p.1 y) ∧
        ∀ y, (smoothingCoords (a.succ, b.succ)).symm p (Sum.inr y) = p.2 y := fun p =>
    ⟨fun y => by simp [smoothingCoords, LinearEquiv.sumArrowLequivProdArrow],
      fun y => by simp [smoothingCoords, LinearEquiv.sumArrowLequivProdArrow]⟩
  rcases x with x | x <;> rcases y with y | y <;>
    simp [skewSmoothingEquiv, coordMatrix, hl, hr, key, skewSmoothing, ← hE, θ,
      Equiv.subtypeEquivRight_apply,
      Finsupp.single_apply, Matrix.one_apply, apply_ite (fun u : P => B.total * u),
      apply_ite (fun u : P => s * u)]

variable [CharP A 2] (g : Fin (k + 1) → A)

include hj hG in
/-- **The reduced cone is the family of the deleted grid extended by a pair.** -/
theorem reducedSkewCone_eq (S : SignAssignment n) (T : SignAssignment (n + 1))
    {e : Fin (k + 1) → Fin m} (he : Injective e) :
    (reducedSkewCone G g he T j).reindex (skewSmoothingEquiv hj).symm =
      ((skewFamily (skewDelete hj hG hn) (g ∘ j.succAbove) S).push (e ∘ j.succAbove)
        (he.comp Fin.succAbove_right_injective)).pair (skewScalar G g j)
          (G.upperRow j + G.lowerRow j + G.leftCol j + G.rightCol j) := by
  obtain ⟨S₀, T₀, hS, hS₁, -⟩ := exists_signAssignment_isSignRestriction_three n a.succ b.succ
  have he' : Injective (e ∘ j.succAbove) := he.comp Fin.succAbove_right_injective
  set D := (skewFamily (skewDelete hj hG hn) (g ∘ j.succAbove) S).push (e ∘ j.succAbove) he'
    with hD
  set e₀ := skewSmoothingEquiv hj
  set tot := G.upperRow j + G.lowerRow j + G.leftCol j + G.rightCol j with htot
  have hmat : ∀ c, ((reducedSkewCone G g he T j).reindex e₀.symm).mat c =
      (D.pair (skewScalar G g j) tot).mat c := by
    intro c
    have hw : update (mergeWeight a b (skewPushWeight G g e c)) (a, b) 1 =
        skewPushWeight (skewDelete hj hG hn) (g ∘ j.succAbove) (e ∘ j.succAbove) c := by
      rw [skewPushWeight, skewWeightAt, mergeWeight_cornersWeight hj hG hn]
      rfl
    obtain ⟨hN, hS', hW, hE⟩ := skewBlock_lines G g T₀ j c (e := e)
    have hd : (skewBlock G g T₀ j e c).total = C tot := by
      simp [BlockAlgebra.total, hN, hS', hW, hE, htot]
    show ((reducedSkewCone G g he T j).mat c).submatrix e₀.symm.symm e₀.symm.symm =
      fromBlocks (D.mat c) _ _ (-D.mat c)
    have hsign : (reducedSkewCone G g he T j).mat c = (reducedSkewCone G g he T₀ j).mat c := by
      simp only [reducedSkewCone, skewFamily_sign G g T T₀]
      show skewInclMatrix G g T j e c * _ * skewProjMatrix G g T j e c =
        skewInclMatrix G g T₀ j e c * _ * skewProjMatrix G g T₀ j e c
      rw [show skewInclMatrix G g T j e c = skewInclMatrix G g T₀ j e c by
          simp only [skewInclMatrix, skewBlock, blockAlgebra_sign (G.point j) T T₀],
        show skewProjMatrix G g T j e c = skewProjMatrix G g T₀ j e c by
          simp only [skewProjMatrix, skewBlock, blockAlgebra_sign (G.point j) T T₀]]
    rw [hsign, reducedSkewCone_mat, hD, push_skewFamily_mat,
      weightedMatrix_sign S S₀, ← hw, ← hd, Equiv.symm_symm]
    exact coordMatrix_skewSmoothing hj hS hS₁ G.two_le _ _
  have hgauge : ∀ i x, ((reducedSkewCone G g he T j).reindex e₀.symm).gauge i x =
      (D.pair (skewScalar G g j) tot).gauge i x := by
    intro i x
    have key : ∀ y : Equiv.Perm (Fin n),
        otherSkewGauge G g he T j i (insertPoint a.succ b.succ y) = D.gauge i y := by
      intro y
      by_cases hi : ∃ t, e (j.succAbove t) = i
      · obtain ⟨t, rfl⟩ := hi
        have hA := BlockGrid.apart hj hG t
        simp only [otherSkewGauge, if_neg (he.ne (Fin.succAbove_ne j t)), hD, Family.push,
          he.extend_apply]
        rw [show e (j.succAbove t) = (e ∘ j.succAbove) t from rfl, he'.extend_apply]
        simp only [skewFamily, Function.comp_apply]
        refine if_congr ?_ rfl rfl
        have hc := hA.col
        have hr := hA.row
        have e1 : (G.point (j.succAbove t)).1 =
            a.succ.succAbove (a.predAbove (G.point (j.succAbove t)).1) :=
          (eq_succAbove_predAbove a _).resolve_right fun h => by
            simp [Fin.ext_iff] at h; omega
        have e2 : (G.point (j.succAbove t)).2 =
            b.succ.succAbove (b.predAbove (G.point (j.succAbove t)).2) :=
          (eq_succAbove_predAbove b _).resolve_right fun h => by
            simp [Fin.ext_iff] at h; omega
        show _ ↔ y (a.predAbove _) = b.predAbove _
        rw [e1, e2, insertPoint_apply_succAbove, ← e1, ← e2]
        conv_lhs => rw [e2]
        exact Fin.succAbove_right_injective.eq_iff
      · push Not at hi
        simp only [otherSkewGauge, hD, Family.push]
        rw [extend_apply' (f := e ∘ j.succAbove) _ _ _ fun ⟨t, ht⟩ => hi t ht]
        split_ifs with h
        · rfl
        · rw [extend_apply' (f := e) _ _ _ ?_]
          rintro ⟨t, ht⟩
          obtain ⟨t', rfl⟩ := Fin.exists_succAbove_eq (x := t) (y := j)
            fun ht' => h (by rw [← ht, ht'])
          exact hi t' ht
    rcases x with x | x <;> exact key x
  have hne : Nonempty (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)) := ⟨Sum.inl 1⟩
  obtain ⟨hω, hs⟩ := Family.omega_slope_of_mat_eq hmat
  exact Family.eq_of_data (fun c x y => by rw [hmat]) hω hs hgauge

end Delete

section Absorb

variable (G : BlockGrid A n (k + 1)) (g : Fin (k + 1) → A) (j : Fin (k + 1)) (v : Bool)

/-- The grid in which the block `j` has the constant weights of the choice `v` at the slope of the
other choice and is no longer a block. -/
def skewAbsorb : BlockGrid A n k where
  point i := G.point (j.succAbove i)
  weight := G.weight * cornerWeight (G.point j) (skewValues v (g j) (skewSlope G j (!v)))
  two_le := G.two_le
  rows_disjoint _ _ h := G.rows_disjoint _ _ (Fin.succAbove_right_injective.ne h)
  cols_disjoint _ _ h := G.cols_disjoint _ _ (Fin.succAbove_right_injective.ne h)
  weight_block i := by
    funext x
    simp only [offBlock]
    split_ifs with hx
    · obtain ⟨h, h'⟩ := BlockGrid.mem_block_iff.1 hx
      rw [Pi.mul_apply, G.weight_eq_one _ h h',
        G.cornerWeight_other (j.succAbove i) (Fin.succAbove_ne j i).symm _ (Or.inl h), one_mul]
    · rfl

/-- In the lines of another block the weights are kept. -/
theorem skewAbsorb_weight_of_mem (i : Fin k) {x : Fin n × Fin n}
    (hx : x.1 ∈ pointCols (G.point (j.succAbove i)) ∨ x.2 ∈ pointRows (G.point (j.succAbove i))) :
    (skewAbsorb G g j v).weight x = G.weight x := by
  show (G.weight * _) x = _
  rw [Pi.mul_apply, G.cornerWeight_other _ (Fin.succAbove_ne j i).symm _ hx, mul_one]

/-- The lines of the remaining blocks are kept. -/
theorem lines_skewAbsorb (i : Fin k) :
    (skewAbsorb G g j v).upperRow i = G.upperRow (j.succAbove i) ∧
    (skewAbsorb G g j v).lowerRow i = G.lowerRow (j.succAbove i) ∧
    (skewAbsorb G g j v).leftCol i = G.leftCol (j.succAbove i) ∧
    (skewAbsorb G g j v).rightCol i = G.rightCol (j.succAbove i) :=
  ⟨prod_congr rfl fun _ _ =>
      skewAbsorb_weight_of_mem G g j v i (.inr (by simp [skewAbsorb, pointRows])),
    prod_congr rfl fun _ _ =>
      skewAbsorb_weight_of_mem G g j v i (.inr (by simp [skewAbsorb, pointRows])),
    prod_congr rfl fun _ _ =>
      skewAbsorb_weight_of_mem G g j v i (.inl (by simp [skewAbsorb, pointCols])),
    prod_congr rfl fun _ _ =>
      skewAbsorb_weight_of_mem G g j v i (.inl (by simp [skewAbsorb, pointCols]))⟩

variable {G}

/-- The grid with a block absorbed has no block on the first circles. -/
theorem isInterior_skewAbsorb (hG : G.IsInterior) : (skewAbsorb G g j v).IsInterior :=
  fun i => hG (j.succAbove i)

variable {e : Fin (k + 1) → Fin m} (he : Injective e)

include he in
/-- The weights of the value at a block are those of the grid with the block absorbed. -/
theorem substVar_comp_skewPushWeight_absorb (c : Fin m → Bool) :
    (substVar (e j) (C (skewSlope G j (!v)))).toRingHom ∘
        skewPushWeight G g e (update c (e j) v) =
      skewPushWeight (skewAbsorb G g j v) (g ∘ j.succAbove) (e ∘ j.succAbove) c := by
  have hid : (substVar (e j) (C (skewSlope G j (!v)) : MvPolynomial (Fin m) A)).toRingHom.comp C =
      C := by
    ext a
    simp
  rw [skewPushWeight, map_skewWeightAt, hid, skewPushWeight, skewWeightAt, skewWeightAt,
    cornersWeight, cornersWeight, Fin.prod_univ_succAbove _ j]
  funext x
  simp only [Pi.mul_apply, Finset.prod_apply, Function.comp_apply, update_self,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substVar_X_self,
    update_of_ne (he.ne (Fin.succAbove_ne j _)), substVar_X_of_ne (he.ne (Fin.succAbove_ne j _))]
  simp only [skewAbsorb, Pi.mul_apply, map_mul, map_cornerWeight, map_skewValues]
  rw [mul_assoc]

variable [CharP A 2]

/-- **The value of the family at a block** is the family of the grid with the block absorbed. -/
theorem evalAt_push_skewFamily (S : SignAssignment n) :
    ((skewFamily G g S).push e he).evalAt 1 (e j) v =
      (skewFamily (skewAbsorb G g j v) (g ∘ j.succAbove) S).push (e ∘ j.succAbove)
        (he.comp Fin.succAbove_right_injective) := by
  have he' : Injective (e ∘ j.succAbove) := he.comp Fin.succAbove_right_injective
  have hmat : ∀ c, (((skewFamily G g S).push e he).evalAt 1 (e j) v).mat c =
      ((skewFamily (skewAbsorb G g j v) (g ∘ j.succAbove) S).push (e ∘ j.succAbove) he').mat c := by
    intro c
    show ((skewFamily G g S).push e he).evalMat 1 (e j) c v = _
    rw [Family.evalMat, push_skewFamily_mat, push_skewFamily_mat, push_skewSlope, one_mul,
      show ((substVar (e j) (C (skewSlope G j (!v)))) : _ → _) =
        (substVar (e j) (C (skewSlope G j (!v)))).toRingHom from rfl,
      weightedMatrix_map, substVar_comp_skewPushWeight_absorb g j v he c]
  obtain ⟨hω, hs⟩ := Family.omega_slope_of_mat_eq hmat
  refine Family.eq_of_data (fun c x y => by rw [hmat]) hω hs fun i x => ?_
  by_cases hi : ∃ t, e t = i
  · obtain ⟨t, rfl⟩ := hi
    rcases eq_or_ne t j with rfl | ht
    · simp only [Family.evalAt, Family.push, if_pos]
      rw [extend_apply' (f := e ∘ t.succAbove) _ _ _
        fun ⟨u, hu⟩ => Fin.succAbove_ne t u (he hu)]
    · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq ht
      simp only [Family.evalAt, Family.push, if_neg (he.ne ht), he.extend_apply]
      rw [show e (j.succAbove u) = (e ∘ j.succAbove) u from rfl, he'.extend_apply]
      rfl
  · have hij : i ≠ e j := fun h => hi ⟨j, h.symm⟩
    simp only [Family.evalAt, Family.push, if_neg hij]
    rw [extend_apply' _ _ _ hi,
      extend_apply' (f := e ∘ j.succAbove) _ _ _ fun ⟨u, hu⟩ => hi ⟨j.succAbove u, hu⟩]

end Absorb

end FarTopology.KH

end
