import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.BigCellOpen
import Canon.Lemmas.MainEquivalence.OpenCell.Factorisation
import Canon.Lemmas.MainEquivalence.Reduced.WeightMatrix
import Canon.Lemmas.MainEquivalence.Regular.BorelAttractor
import Canon.Lemmas.MainEquivalence.Transversality.Characters

/-!
# The open cell in terms of highest weights

Let `l` be a cocharacter of the torus of a split reductive group that is negative on the simple
roots in `J` and zero on the others. The open cell of the attractor of `l` is where certain minors
of a faithful representation are units. A power of each of these minors is a character times powers
of the highest coefficients of the fundamental representations of `J`, because both are
semi-invariant under the two unipotent subgroups and agree on the torus.

## Main results

* `HopfAlgebra.CellDatum.coeff_cellPt`, `HopfAlgebra.CellDatum.lowMinor_cellPt`: the coefficients
  and the minors on the big cell.
* `HopfAlgebra.CellDatum.exists_attractor_mul_unipotent`
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open Multiplicative (ofAdd)

namespace HopfAlgebra

section Attractor

variable {k H X R : Type u} {ι Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [AddCommGroup Y] [CommRing R] [Algebra k R] (D : CellDatum k H ι X Y)
  {l : X →+ ℤ}

/-- Root points of roots on which a cocharacter is not negative are points of its attractor. -/
theorem CellDatum.rootSubgroup_le_attractor {S : Set ι} (hS : ∀ i ∈ S, 0 ≤ l (D.P.root i)) :
    D.rootSubgroup S ≤
      (subgroupPoints (R := R) (attractorIdeal (innerAction D.torus) l)).range := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨i, hi, r, rfl⟩
  obtain ⟨m, hm, -⟩ := exists_subgroupPoints_eq_of_orbit (innerAction D.torus) l (g := D.x i r)
    (p := D.x i (Polynomial.X ^ (l (D.P.root i)).toNat * Polynomial.C r)) (by
      change _ = D.tor _ * pointsMap k H _ _ * (D.tor _)⁻¹
      rw [D.map_x, D.map_x, D.tor_x]
      refine congrArg (D.x i) ?_
      change Polynomial.toLaurent _ = LaurentPolynomial.T (l (D.P.root i)) * LaurentPolynomial.C r
      rw [map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C,
        Int.toNat_of_nonneg (hS i hi)])
  exact ⟨m, hm⟩

/-- The elements for the reflections in roots on which a cocharacter vanishes are points of its
attractor. -/
theorem CellDatum.w_mem_attractor {j : ι} (hj : l (D.P.root j) = 0) :
    D.w j ∈ (subgroupPoints (R := R) (attractorIdeal (innerAction D.torus) l)).range := by
  refine D.rootSubgroup_le_attractor (S := {i | l (D.P.root i) = 0}) (fun i hi => hi.ge) ?_
  have h : l (D.P.root (D.opp j)) = 0 := by simp [CellDatum.opp, hj]
  exact mul_mem (mul_mem (D.x_mem_rootSubgroup hj 1) (D.x_mem_rootSubgroup h (-1)))
    (D.x_mem_rootSubgroup hj 1)

namespace WeightRep

variable {D} {n : ℕ} (W : WeightRep D.torus n) (e : ℤ)

/-- The minors are functions on the group. -/
theorem pointHom_lowMinor (g : Points k H R) :
    pointHom g (W.lowMinor l e (universalPoint k H)) = W.lowMinor l e g :=
  (W.lowMinor_pointsMap (pointHom g) e (universalPoint k H)).symm

/-- The minors of the points of the torus. -/
theorem lowMinor_tor (t : Multiplicative X →* R) :
    W.lowMinor l e (D.tor t) = t (ofAdd (∑ i : {i // l (W.χ i) < e}, W.χ i)) := by
  have h : (W.mat (D.tor t)).toSquareBlockProp (fun i => l (W.χ i) < e) =
      Matrix.diagonal fun i : {i // l (W.χ i) < e} => t (ofAdd (W.χ i)) := by
    rw [CellDatum.tor, W.mat_torusPoint]
    ext i j
    change Matrix.diagonal (fun i => t (ofAdd (W.χ i))) i.1 j.1 = _
    rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
    simp only [Subtype.ext_iff]
  rw [lowMinor, h, Matrix.det_diagonal, ofAdd_sum, map_prod]

/-- The minors of products of root points for a set of positive roots. -/
theorem lowMinor_of_mem_rootSubgroup {S : Set ι} {r : Y} (hr : ∀ i ∈ S, 0 < D.P.root' i r)
    {u : Points k H R} (hu : u ∈ D.rootSubgroup S) : W.lowMinor l e u = 1 := by
  classical
  let deg (i : Fin n) : ℤ := D.P.toLinearMap (W.χ i) r
  have h0 {i j : Fin n} (h : deg i ≤ deg j) : W.mat u i j = (1 : Matrix (Fin n) (Fin n) R) i j :=
    D.pointMatrix_apply_of_le W.torus_c W.isComatrix hr hu h
  have h : ((W.mat u).toSquareBlockProp fun i => l (W.χ i) < e).BlockTriangular
      fun i => -deg i := fun i j hij => by
    change W.mat u i j = 0
    rw [h0 (neg_lt_neg_iff.1 hij).le, Matrix.one_apply_ne]
    rintro h
    exact hij.ne (congrArg (fun i => -deg i) h.symm)
  rw [lowMinor, h.det]
  refine Finset.prod_eq_one fun a _ => ?_
  refine Eq.trans (congrArg Matrix.det ?_) Matrix.det_one
  ext i j
  change W.mat u i.1 j.1 = _
  rw [h0 (neg_injective (i.2.trans j.2.symm)).le]
  simp [Matrix.one_apply, Subtype.ext_iff]

/-- The weight of a minor is orthogonal to the roots on which the cocharacter vanishes. -/
theorem coroot'_sum_eq_zero [Module.Free ℤ X] {j : ι} (hj : l (D.P.root j) = 0) :
    D.P.coroot' j (∑ i : {i // l (W.χ i) < e}, W.χ i) = 0 := by
  set χ := ∑ i : {i // l (W.χ i) < e}, W.χ i
  let t := AddMonoidAlgebra.of k X
  have hw (a) (ha : a ∈ attractorIdeal (innerAction D.torus) l) :
      pointHom (D.w (R := AddMonoidAlgebra k X) j) a = 0 := by
    obtain ⟨m, hm⟩ := D.w_mem_attractor (R := AddMonoidAlgebra k X) hj
    exact hm ▸ subgroupPoints_vanish _ m ha
  obtain ⟨m, hm, -⟩ := D.exists_attractor_eq_mul_tor (l := l) (I := ∅) (by simp) (one_mem _)
    (D.reflect j t)
  rw [one_mul] at hm
  have h := congrArg (W.lowMinor l e) (D.w_tor j t)
  rw [W.lowMinor_mul_left hw, W.lowMinor_mul_left (p := D.tor (D.reflect j t))
    (fun a ha => hm ▸ subgroupPoints_vanish _ m ha), mul_comm] at h
  have h1 := (W.isUnit_lowMinor hw e).mul_right_cancel h
  rw [lowMinor_tor, lowMinor_tor] at h1
  have h2 : χ = D.P.reflection j χ := congrArg Multiplicative.toAdd
    (AddMonoidAlgebra.of_injective (R := k) h1)
  rw [RootPairing.reflection_apply, eq_comm, sub_eq_self] at h2
  exact (smul_eq_zero.1 h2).resolve_right (D.P.ne_zero j)

end WeightRep

namespace CellDatum

variable (R) in
/-- Points of the big cell are products of root points and a point of the torus. -/
theorem exists_cellPt_eq (t : Multiplicative X →* R) (a : ι → R) :
    ∃ v ∈ D.rootSubgroup {i | i ∈ D.lneg}, ∃ u ∈ D.rootSubgroup {i | i ∈ D.lpos},
      D.cellPt t a = v * D.tor t * u := by
  refine ⟨_, Subgroup.list_prod_mem _ fun g hg => ?_, _, Subgroup.list_prod_mem _ fun g hg => ?_,
    rfl⟩ <;>
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
    exact D.x_mem_rootSubgroup hi _

variable {D} {r : Y} (hneg : ∀ i ∈ D.lneg, D.P.root' i r < 0)
  (hpos : ∀ i ∈ D.lpos, 0 < D.P.root' i r)

include hneg hpos

/-- **The highest diagonal coefficient** of a point of the big cell is the value of the highest
weight on the part in the torus. -/
theorem coeff_cellPt {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    {χ : Fin n → X}
    (hχ : ∀ p q, D.torus (c p q) = if p = q then AddMonoidAlgebra.single (χ p) 1 else 0)
    {p : Fin n} (hp : ∀ q, D.P.toLinearMap (χ q) r ≤ D.P.toLinearMap (χ p) r)
    (t : Multiplicative X →* R) (a : ι → R) :
    pointHom (D.cellPt t a) (c p p) = t (ofAdd (χ p)) := by
  obtain ⟨v, hv, u, hu, h⟩ := D.exists_cellPt_eq R t a
  have hv' : pointMatrix c v p p = 1 := (D.pointMatrix_apply_of_le hχ hc (r := -r)
    (fun i hi => by rw [map_neg]; exact neg_pos.2 (hneg i hi)) hv le_rfl).trans
      (Matrix.one_apply_eq p)
  have hu' (q) : pointMatrix c u q p = (1 : Matrix (Fin n) (Fin n) R) q p :=
    D.pointMatrix_apply_of_le hχ hc hpos hu (hp q)
  change pointMatrix c (D.cellPt t a) p p = _
  rw [h, pointMatrix_mul hc, pointMatrix_mul hc, D.pointMatrix_tor hχ, Matrix.mul_apply,
    Finset.sum_congr rfl fun q _ => congrArg _ (hu' q), ← Matrix.mul_apply, Matrix.mul_one,
    Matrix.mul_diagonal, hv', one_mul]

/-- The minors of a point of the big cell. -/
theorem lowMinor_cellPt {n : ℕ} (W : WeightRep D.torus n)
    (hneg' : ∀ i ∈ D.lneg, 0 ≤ l (D.P.root i)) (hpos' : ∀ i ∈ D.lpos, l (D.P.root i) ≤ 0) (e : ℤ)
    (t : Multiplicative X →* R) (a : ι → R) : W.lowMinor l e (D.cellPt t a) =
      t (ofAdd (∑ i : {i // l (W.χ i) < e}, W.χ i)) := by
  obtain ⟨v, hv, u, hu, h⟩ := D.exists_cellPt_eq R t a
  obtain ⟨m, hm⟩ := D.rootSubgroup_le_attractor (l := l) hneg' hv
  obtain ⟨q, hq⟩ := D.rootSubgroup_le_attractor (l := -l)
    (fun i hi => by simpa using hpos' i hi) hu
  rw [h, mul_assoc, W.lowMinor_mul_left fun a ha => hm ▸ subgroupPoints_vanish _ m ha,
    W.lowMinor_mul_right fun a ha => hq ▸ subgroupPoints_vanish _ q ha, W.lowMinor_tor,
    W.lowMinor_of_mem_rootSubgroup e (r := -r)
      (fun i hi => by rw [map_neg]; exact neg_pos.2 (hneg i hi)) hv,
    W.lowMinor_of_mem_rootSubgroup e hpos hu, one_mul, mul_one]

end CellDatum

end Attractor

namespace CellDatum

variable {k H ι X Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X]
  [AddCommGroup Y] [Finite ι] [Module.Finite ℤ X] [Module.Free ℤ X] {D : CellDatum k H ι X Y}
  [D.P.IsReduced] (R : RootDecomposition D.torus D.P) {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {J : Set b.support} {l : X →+ ℤ}
  (hJ : ∀ j ∈ J, l (D.P.root j) < 0) (hJ' : ∀ j ∉ J, l (D.P.root j) = 0)

include R hJ hJ'

/-- A power of a minor is the product of a character and powers of the highest coefficients of the
fundamental representations of `J`. -/
theorem exists_lowMinor_pow_eq {m : ℕ} (W : WeightRep D.torus m) (e : ℤ) :
    ∃ (N : ℕ) (a a' : b.support → ℕ) (κ : H), 0 < N ∧ (∀ j ∉ J, a j = 0) ∧
      FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ) ∧
      W.lowMinor l e (universalPoint k H) ^ N * ∏ j, (V j).c 0 0 ^ a' j =
        κ * ∏ j, (V j).c 0 0 ^ a j := by
  classical
  have := Fintype.ofFinite ι
  set χ := ∑ i : {i // l (W.χ i) < e}, W.χ i
  obtain ⟨N, hN, z, hz, h⟩ := b.exists_nsmul_sub_sum (fun i ↦ (V i).coroot'_pos)
    (fun i ↦ (V i).coroot'_eq_zero) χ
  obtain ⟨κ, hκ, hκ'⟩ := exists_weightCharacter R h
  refine ⟨N, fun i ↦ (z i).toNat, fun i ↦ (-z i).toNat, κ, hN, fun j hj ↦ ?_, hκ, ?_⟩
  · exact congrArg Int.toNat (hz j (W.coroot'_sum_eq_zero e (hJ' j hj)))
  -- the big cell for the base
  let D' : CellDatum k H ι X Y :=
    { P := D.P
      torus := D.torus
      root := R.rootCurve
      lneg := (Finset.univ.filter fun i ↦ ¬ b.IsPos i).toList
      lpos := (Finset.univ.filter b.IsPos).toList
      isRootHom := R.isRootHom_rootCurve
      relation := R.rootCurve_relation
      lneg_nodup := Finset.nodup_toList _
      lpos_nodup := Finset.nodup_toList _
      mem_lneg_iff := fun i ↦ by simp
      cell := R.isDenseBasicOpenImmersion_bigCellMap b _ _ (Finset.nodup_toList _)
        (Finset.nodup_toList _) (fun i ↦ by simp) fun i ↦ by simp }
  have hneg {i} (hi : i ∈ D'.lneg) : b.IsPos (D.P.reflectionPerm i i) :=
    (RootPairing.Base.IsPos.neg_iff_not b i).2 (by simpa [D'] using hi)
  have hpos {i} (hi : i ∈ D'.lpos) : b.IsPos i := by simpa [D'] using hi
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  have hs (j) (hj : j ∈ b.support) : l (D.P.root j) ≤ 0 := by
    by_cases h : (⟨j, hj⟩ : b.support) ∈ J
    · exact (hJ _ h).le
    · exact (hJ' _ h).le
  have hl {i} (hi : b.IsPos i) : l (D.P.root i) ≤ 0 :=
    hi.induction_on_add (p := fun i ↦ l (D.P.root i) ≤ 0) hs fun i j i' h hi hj ↦ by
      rw [h, map_add]
      exact add_nonpos hi (hs j hj)
  have hr' : ∀ i ∈ D'.lneg, D'.P.root' i r < 0 := fun i hi ↦ by
    have h := hr _ (hneg hi)
    rwa [D.root'_opp_apply, neg_pos] at h
  have hl' : ∀ i ∈ D'.lneg, 0 ≤ l (D'.P.root i) := fun i hi ↦ by
    have h := hl (hneg hi)
    rwa [D.P.root_reflectionPerm, D.P.reflection_apply_self, map_neg, neg_nonpos] at h
  let t : Multiplicative X →* MvPolynomial ι (AddMonoidAlgebra k X) :=
    (MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k X)
  let g := D'.cellPt t MvPolynomial.X
  have hW : pointHom g (W.lowMinor l e (universalPoint k H)) = t (ofAdd χ) :=
    (W.pointHom_lowMinor e g).trans (lowMinor_cellPt (D := D') hr' (fun i hi ↦ hr i (hpos hi)) W hl'
      (fun i hi ↦ hl (hpos hi)) e t _)
  have hV (j) : pointHom g ((V j).c 0 0) = t (ofAdd ((V j).weight 0)) :=
    coeff_cellPt (D := D') hr' (fun i hi ↦ hr i (hpos hi)) (V j).isComatrix (V j).torus_c
      (fun q ↦ by
        rcases eq_or_ne q 0 with rfl | hq
        · exact le_rfl
        obtain ⟨m, -, hm⟩ := (V j).exists_eq_add q hq
        rw [hm, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply]
        refine le_add_of_nonneg_right (Finset.sum_nonneg fun i hi ↦ ?_)
        rw [map_nsmul, LinearMap.smul_apply]
        exact nsmul_nonneg (hr i (b.isPos_of_mem_support hi)).le _) t _
  have hκ : pointHom g κ = t (ofAdd (N • χ - ∑ i, z i • (V i).weight 0)) :=
    coeff_cellPt (D := D') hr' (fun i hi ↦ hr i (hpos hi)) hκ
      (χ := fun _ ↦ N • χ - ∑ i, z i • (V i).weight 0) (p := 0)
      (fun p q ↦ by rw [if_pos (Subsingleton.elim p q)]; exact hκ') (fun q ↦ le_rfl) t _
  refine D'.cell.1 ?_
  change pointHom g _ = pointHom g _
  simp only [map_mul, map_pow, map_prod, hW, hV, hκ]
  simp only [← map_pow, ← map_prod, ← map_mul, ← ofAdd_nsmul, ← ofAdd_sum, ← ofAdd_add]
  refine congrArg (fun y ↦ t (ofAdd y)) ?_
  rw [sub_add_eq_add_sub, eq_sub_iff_add_eq, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← natCast_zsmul, ← natCast_zsmul, ← add_smul]
  congr 1
  omega

/-- **The open cell in terms of highest weights**: a point on which the highest coefficients of the
fundamental representations of `J` are units is a product of a point of the attractor of `l` and a
point with limit `1` for `-l`. -/
theorem exists_attractor_mul_unipotent {A : Type u} [CommRing A] [Algebra k A]
    {g : Points k H A} (hg : ∀ j ∈ J, IsUnit (pointHom g ((V j).c 0 0))) :
    ∃ p u : Points k H A, (∀ a ∈ attractorIdeal (innerAction D.torus) l, pointHom p a = 0) ∧
      (∀ a ∈ unipotentIdeal (innerAction D.torus) (-l), pointHom u a = 0) ∧ p * u = g := by
  obtain ⟨m, -, W, -⟩ := exists_weightRep D.torus
  refine W.exists_attractor_mul_unipotent l g fun e ↦ ?_
  obtain ⟨N, a, a', κ, hN, ha, hκ, h⟩ := exists_lowMinor_pow_eq R V hJ hJ' W e
  have hκ' : IsUnit (pointHom g κ) := by
    have h1 := congrFun₂ (pointMatrix_mul hκ g g⁻¹) 0 0
    rw [mul_inv_cancel, pointMatrix_one hκ, Matrix.mul_apply, Fin.sum_univ_one] at h1
    exact .of_mul_eq_one _ h1.symm
  have h1 : IsUnit (pointHom g (κ * ∏ j, (V j).c 0 0 ^ a j)) := by
    rw [map_mul, map_prod]
    refine hκ'.mul (IsUnit.prod_univ_iff.2 fun j ↦ ?_)
    rw [map_pow]
    by_cases hj : j ∈ J
    · exact (hg j hj).pow _
    · rw [ha j hj, pow_zero]
      exact isUnit_one
  rw [← h, map_mul, map_pow] at h1
  exact W.pointHom_lowMinor e g ▸ (isUnit_pow_iff hN.ne').1 (isUnit_of_mul_isUnit_left h1)

end CellDatum

end HopfAlgebra

end
