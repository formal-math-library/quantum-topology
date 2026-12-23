import Canon.Lemmas.MainEquivalence.Regular.NilpotentBorel
import Canon.Lemmas.MainEquivalence.Regular.RationalCoordinates

/-!
# Regular nilpotent tangent vectors over any field

The matrix of a regular nilpotent tangent vector in a suitable representation has a power whose
rows are multiples of the highest weight covector, moved to the Borel subgroup of the vector. So
this subgroup is defined over the field of the vector, and the vector is conjugate to a sum of
negative root vectors over this field.

## Main results

* `HopfAlgebra.IsReductive.exists_tangentAdjoint_eq_of_pow_ne_zero`
-/

noncomputable section

universe u

namespace HopfAlgebra

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι Y : Type*} [AddCommGroup Λ]
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y}

/-- Powers of the matrices of conjugate tangent vectors. -/
theorem WeightRep.tangentMat_pow_eq {n : ℕ} (V : WeightRep D.torus n) {R : Type*} [CommRing R]
    [Algebra k R] (g : Points k H R) (v : tangentSpace k H R) (m : ℕ) :
    V.tangentMat v ^ m = V.mat g⁻¹ * V.tangentMat (tangentAdjoint g v) ^ m * V.mat g := by
  have h : V.mat g * V.tangentMat v ^ m = V.tangentMat (tangentAdjoint g v) ^ m * V.mat g :=
    (SemiconjBy.pow_right (a := V.mat g) (V.tangentMat_tangentAdjoint_mul g v).symm m).eq
  rw [mul_assoc, ← h, ← mul_assoc, V.mat_inv_mul, one_mul]

variable [Fintype ι] {b : D.P.Base}

/-- Points of the opposite unipotent subgroup keep the highest weight covector. -/
theorem RegularityTest.mat_prod_top (T : RegularityTest D b) {K : Type u} [Field K] [Algebra k K]
    {l : List ι} (hl : ∀ i ∈ l, ¬ b.IsPos i) (a : ι → K) (q : Fin T.n) :
    T.rep.mat (l.map fun i ↦ D.x i (a i)).prod T.top q =
      (1 : Matrix (Fin T.n) (Fin T.n) K) T.top q := by
  induction l generalizing q with
  | nil => rw [List.map_nil, List.prod_nil, T.rep.mat_one]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, T.rep.mat_mul, Matrix.mul_apply]
    simp only [T.mat_x_top (hl i List.mem_cons_self)]
    rw [← Matrix.mul_apply, one_mul]
    exact ih (fun i hi ↦ hl i (List.mem_cons_of_mem _ hi)) q

/-- The rows of the power of a regular nilpotent vector are multiples of the highest weight
covector, moved to its Borel subgroup. -/
theorem RegularityTest.exists_mul_mat_top_eq (T : RegularityTest D b) {L : Type u} [Field L]
    [Algebra k L] {v : tangentSpace k H L} {g : Points k H L} {a : ι → L}
    (ha : ∀ i, b.IsPos i → a i = 0) (h : tangentAdjoint g v = bigCellTangent D.isRootHom (0, a))
    (p : Fin T.n) : ∃ c, ∀ q, (T.rep.tangentMat v ^ T.exponent) p q = c * T.rep.mat g T.top q := by
  refine ⟨(T.rep.mat g⁻¹ * T.rep.tangentMat (tangentAdjoint g v) ^ T.exponent) p T.top,
    fun q ↦ ?_⟩
  rw [T.rep.tangentMat_pow_eq g, Matrix.mul_apply, Finset.sum_eq_single T.top (fun r _ hr ↦ ?_)
    fun hr ↦ (hr (Finset.mem_univ _)).elim]
  rw [Matrix.mul_apply, Finset.sum_eq_zero fun s _ ↦ ?_, zero_mul]
  rw [h, T.pow_apply_eq_zero ha s hr, mul_zero]

/-- Unipotent points keep the sums of positive root vectors. -/
theorem WeightRep.exists_tangentAdjoint_bigCellTangent [NeZero (2 : k)] {n : ℕ}
    (V : WeightRep D.torus n) {R : Type u} [CommRing R] [Algebra k R] {q : Points k H R}
    (hq : q ∈ D.rootSubgroup {i | b.IsPos i}) {a : ι → R} (ha : ∀ i, ¬ b.IsPos i → a i = 0) :
    ∃ a' : ι → R, (∀ i, ¬ b.IsPos i → a' i = 0) ∧
      tangentAdjoint q (bigCellTangent D.isRootHom (0, a)) =
        bigCellTangent D.isRootHom (0, a') := by
  have h : V.tangentMat (bigCellTangent D.isRootHom (0, a)) ∈ Matrix.raising R (V.level b) 2 := by
    rw [V.tangentMat_bigCellTangent]
    intro i j h
    simp only [AddMonoidHom.zero_apply, Matrix.diagonal_zero, zero_add, Matrix.sum_apply] at h
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : V.rootMat p i j ≠ 0 := fun h0 ↦ hp (by simp [h0])
    have h2 : b.IsPos p := by_contra fun h0 ↦ hp (by simp [ha p h0])
    have h3 : 0 < b.height p := h2
    have := V.level_sub_of_rootMat_ne_zero b h1
    omega
  obtain ⟨w, hw, hqw⟩ := V.exists_tangentAdjoint_eq_add b hq h
  obtain ⟨c, a', h'⟩ := D.exists_bigCellTangent_eq
    (tangentAdjoint q (bigCellTangent D.isRootHom (0, a)))
  have h1 : V.tangentMat (bigCellTangent D.isRootHom (c, a')) ∈ Matrix.raising R (V.level b) 2 := by
    rw [h', hqw, map_add]
    exact add_mem h (Matrix.raising_anti (by norm_num) hw)
  obtain ⟨h2, h3⟩ := V.coord_eq_zero_of_mem_raising b h1
  obtain rfl := h2 two_pos
  refine ⟨a', fun i hi ↦ h3 i ?_, h'.symm⟩
  have : ¬ 0 < b.height i := hi
  omega

/-- A tangent vector that the opposite Borel subgroup moves to a sum of negative root vectors is
such a sum. -/
theorem WeightRep.exists_eq_bigCellTangent [NeZero (2 : k)] [D.P.IsReduced] {n : ℕ}
    (V : WeightRep D.torus n) {K : Type u} [Field K] [Algebra k K] {q : Points k H K}
    (hq : q ∈ D.rootSubgroup {i | ¬ b.IsPos i}) {t : Multiplicative Λ →* K} {v : tangentSpace k H K}
    {a : ι → K} (ha : ∀ i, b.IsPos i → a i = 0)
    (h : tangentAdjoint (q * D.tor t) v = bigCellTangent D.isRootHom (0, a)) :
    ∃ a' : ι → K, (∀ i, b.IsPos i → a' i = 0) ∧ v = bigCellTangent D.isRootHom (0, a') := by
  let := D.P.indexNeg
  obtain ⟨b', hb'⟩ := RootPairing.exists_base_isPos_iff (P := D.P) (S := {i | ¬ b.IsPos i})
    (fun i hi j hj m hm hpos ↦ by
      have := b.height_add hm
      simp only [Set.mem_ofPred_eq, RootPairing.Base.isPos_iff] at hi hj hpos
      omega)
    (fun i ↦ by
      change ¬b.IsPos i ↔ ¬¬b.IsPos (-i)
      rw [not_not]
      exact (RootPairing.Base.IsPos.neg_iff_not b i).symm)
  have hb (i) : ¬ b'.IsPos i ↔ b.IsPos i := by rw [hb', Set.mem_ofPred_eq, not_not]
  obtain ⟨a₁, h₁, e₁⟩ := V.exists_tangentAdjoint_bigCellTangent (b := b') (q := q⁻¹) (a := a)
    (inv_mem (by simpa only [← hb, not_not] using hq)) fun i hi ↦ ha i ((hb i).1 hi)
  obtain ⟨c, a', rfl⟩ := D.exists_bigCellTangent_eq v
  rw [← h, tangentAdjoint_mul_apply, tangentAdjoint_inv_tangentAdjoint, CellDatum.tor,
    tangentAdjoint_torusPoint_bigCellTangent] at e₁
  have e₂ := D.bigCellTangent_injective e₁
  obtain rfl : c = 0 := congrArg Prod.fst e₂
  refine ⟨a', fun i hi ↦ ?_, rfl⟩
  have e₃ : t _ * a' i = a₁ i := congrFun (congrArg Prod.snd e₂) i
  rw [h₁ i ((hb i).2 hi)] at e₃
  exact (mul_eq_zero.1 e₃).resolve_left (t.toHomUnits _).ne_zero

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Finite ℤ Λ] [D.P.IsReduced] {F : RootDecomposition D.torus D.P}

/-- **A regular nilpotent tangent vector over any field** is conjugate over this field to a sum of
negative root vectors, with all simple ones. -/
theorem IsReductive.exists_tangentAdjoint_eq_of_pow_ne_zero (hG : IsReductive k H)
    (hF : D.root = F.rootCurve) (T : RegularityTest D b) (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    {K : Type u} [Field K] [Algebra k K] {v : tangentSpace k H K}
    (hv : IsNilpotent (T.rep.tangentMat v)) (hv' : T.rep.tangentMat v ^ T.exponent ≠ 0) :
    ∃ (g : Points k H K) (a : ι → K),
      (∀ i, b.IsPos i → a i = 0) ∧ (∀ i, b.height i = -1 → a i ≠ 0) ∧
        tangentAdjoint g v = bigCellTangent D.isRootHom (0, a) := by
  let L := AlgebraicClosure K
  let j : K →ₐ[k] L := IsScalarTower.toAlgHom k K L
  have hpow (m : ℕ) : T.rep.tangentMat (tangentBaseChange j v) ^ m =
      (T.rep.tangentMat v ^ m).map j := (map_pow j.mapMatrix (T.rep.tangentMat v) m).symm
  -- the Borel subgroup over the algebraic closure
  obtain ⟨g, a, ha, hg⟩ := hG.exists_tangentAdjoint_eq_bigCellTangent hF b T.adjoin_eq_top
    (K := L) (v := tangentBaseChange j v) (hv.map j.mapMatrix)
  obtain ⟨p, q₀, h₀⟩ : ∃ p q, (T.rep.tangentMat v ^ T.exponent) p q ≠ 0 := by
    by_contra! h
    exact hv' (Matrix.ext h)
  obtain ⟨c, hc⟩ := T.exists_mul_mat_top_eq ha hg p
  simp only [hpow, Matrix.map_apply] at hc
  have hj : Function.Injective j := j.toRingHom.injective
  have hc0 : c ≠ 0 := fun h ↦ h₀ (hj ((hc q₀).trans (by rw [h, zero_mul, map_zero])))
  -- its coordinates
  obtain ⟨t₀, a₀, t, a', h⟩ := D.exists_mul_constant_eq_cellPt g
  let y : Points k H K := pointsMap k H (Algebra.ofId k K) (D.cellPt t₀ a₀)
  let u : Points k H L := (D.lneg.map fun i ↦ D.x i (a' i)).prod
  let u' : Points k H L := (D.lpos.map fun i ↦ D.x i (a' i)).prod
  have hy : g * pointsMap k H j y = u * D.tor t * u' := by
    rw [pointsMap_pointsMap, Subsingleton.elim (j.comp (Algebra.ofId k K)) (Algebra.ofId k L)]
    exact h
  have hrow (q : Fin T.n) : T.rep.mat (g * pointsMap k H j y) T.top q =
      t (Multiplicative.ofAdd (T.rep.χ T.top)) * T.rep.mat u' T.top q := by
    rw [hy, T.rep.mat_mul, T.rep.mat_mul, T.rep.mat_tor, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, u]
    simp only [T.mat_prod_top (fun i hi ↦ fun h ↦ (D.mem_lneg_iff i).1 hi ((hb i).2 h)),
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hd (q : Fin T.n) : j ((T.rep.tangentMat v ^ T.exponent * T.rep.mat y) p q) =
      c * t (Multiplicative.ofAdd (T.rep.χ T.top)) * T.rep.mat u' T.top q := by
    rw [mul_assoc, ← hrow, T.rep.mat_mul, Matrix.mul_apply, Matrix.mul_apply, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, hc, mul_assoc, T.rep.map_mat]
    rfl
  have hu' : u' ∈ D.rootSubgroup {i | b.IsPos i} := list_prod_mem fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact D.x_mem_rootSubgroup ((hb i).1 hi) _
  have hu : u ∈ D.rootSubgroup {i | ¬ b.IsPos i} := list_prod_mem fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact D.x_mem_rootSubgroup (S := {i | ¬ b.IsPos i})
      (fun h ↦ (D.mem_lneg_iff i).1 hi ((hb i).2 h)) _
  have hone : T.rep.mat u' T.top T.top = 1 := by
    by_contra h0
    have h1 := T.rep.mat_sub_one_mem b hu' T.top T.top
      (by rwa [Matrix.sub_apply, Matrix.one_apply_eq, sub_ne_zero])
    omega
  have hmem := T.mem_range_of_mat_top_mem j D.lpos_nodup (fun i hi ↦ (hb i).1 hi) (a := a')
    fun q ↦ ⟨(T.rep.tangentMat v ^ T.exponent * T.rep.mat y) p q /
      (T.rep.tangentMat v ^ T.exponent * T.rep.mat y) p T.top, by
        have h0 : t (Multiplicative.ofAdd (T.rep.χ T.top)) ≠ 0 := (t.toHomUnits _).ne_zero
        refine (map_div₀ j _ _).trans ?_
        rw [hd, hd, hone, mul_one, mul_div_cancel_left₀ _ (mul_ne_zero hc0 h0)]⟩
  choose! e he using hmem
  -- the conjugating element
  let w : Points k H K := (D.lpos.map fun i ↦ D.x i (e i)).prod
  have hw : pointsMap k H j w = u' := by
    refine (map_list_prod _ _).trans ?_
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i hi ↦
      (D.map_x j i (e i)).trans (congrArg (D.x i) (he i hi)))
  obtain ⟨a₁, ha₁, h₁⟩ := T.rep.exists_eq_bigCellTangent hu (t := t) (a := a)
    (v := tangentBaseChange j (tangentAdjoint (w * y⁻¹) v)) ha (by
      rw [tangentMap_tangentAdjoint, ← tangentAdjoint_mul_apply, map_mul, map_inv, hw, ← mul_assoc,
        ← hy, mul_inv_cancel_right, hg])
  obtain ⟨s, a₂, h₂⟩ := D.exists_bigCellTangent_eq (tangentAdjoint (w * y⁻¹) v)
  rw [← h₂, tangentMap_bigCellTangent] at h₁
  have h₃ := D.bigCellTangent_injective h₁
  obtain rfl : s = 0 := AddMonoidHom.ext fun x ↦
    hj ((DFunLike.congr_fun (congrArg Prod.fst h₃) x).trans (map_zero j).symm)
  have ha₂ (i) (hi : b.IsPos i) : a₂ i = 0 :=
    hj ((congrFun (congrArg Prod.snd h₃) i).trans ((ha₁ i hi).trans (map_zero j).symm))
  refine ⟨w * y⁻¹, a₂, ha₂, fun i hi ↦ T.ne_zero_of_pow_ne_zero ha₂ ?_ hi, h₂.symm⟩
  intro h₀
  rw [T.rep.tangentMat_pow_eq (w * y⁻¹), ← h₂, h₀, mul_zero, zero_mul] at hv'
  exact hv' rfl

end HopfAlgebra
