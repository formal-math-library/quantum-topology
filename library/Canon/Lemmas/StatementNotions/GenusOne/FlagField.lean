/-
The coordinates of a general point of a reductive group with a flag.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Polar
import Canon.Lemmas.StatementNotions.GenusOne.FlagPoint

/-!
# The field of definition of a general flag

Lemmas only.  A general point of a split reductive group keeps a flag.  The flag is defined over
each field that contains the coordinates of the point and its eigenvalues, because it consists of
sums of eigenspaces.

## Main results

* `StatementNotions.GenusOne.mem_of_mul_eq_mul`: the case of a matrix.
* `StatementNotions.GenusOne.coord_mem_of_flagPt`
-/

noncomputable section

open HopfAlgebra Matrix

universe u

namespace StatementNotions.GenusOne

/-- **A flag in general position is defined over the field of the matrix and its eigenvalues.**
The matrix `M` is `N U N⁻¹` with `U` in the algebra of a flag and `N` in the opposite unipotent
group. -/
theorem mem_of_mul_eq_mul {E : Type*} [Field E] (F : Subfield E) {n : ℕ} {ρ : Fin n → ℤ}
    {M N U : Matrix (Fin n) (Fin n) E} (hM : ∀ i j, M i j ∈ F) (hU : U ∈ flagAlgebra E ρ)
    (hd : ∀ i, U i i ∈ F) (hne : ∀ i j, ρ i ≠ ρ j → U i i ≠ U j j)
    (hN : ∀ i j, ρ j ≤ ρ i → N i j = if i = j then 1 else 0) (h : M * N = N * U) (i j : Fin n) :
    N i j ∈ F := by
  classical
  have hsum {A : Matrix (Fin n) (Fin n) E} {z : Fin n → E} {i : Fin n}
      (h : ∀ l ≠ i, z l ≠ 0 → A i l = 0) : (A *ᵥ z) i = A i i * z i := by
    rw [mulVec, dotProduct, Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)]
    by_cases hzl : z l = 0
    exacts [by rw [hzl, mul_zero], by rw [h l hl hzl, zero_mul]]
  -- the entries of highest and lowest degree
  have hA {z : Fin n → E} (hz : z ≠ 0) : ∃ i, z i ≠ 0 ∧ (∀ l, z l ≠ 0 → ρ l ≤ ρ i) ∧
      (N *ᵥ z) i = z i := by
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image {l | z l ≠ 0} ρ
      (by simpa [Finset.filter_nonempty_iff] using Function.ne_iff.1 hz)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmax
    refine ⟨i, hi, hmax, ?_⟩
    rw [hsum fun l hl h => by rw [hN i l (hmax l h), if_neg hl.symm], hN i i le_rfl, if_pos rfl,
      one_mul]
  have hB {z : Fin n → E} (hz : z ≠ 0) : ∃ i, z i ≠ 0 ∧ (∀ l, z l ≠ 0 → ρ i ≤ ρ l) ∧
      (U *ᵥ z) i = U i i * z i := by
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image {l | z l ≠ 0} ρ
      (by simpa [Finset.filter_nonempty_iff] using Function.ne_iff.1 hz)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmin
    exact ⟨i, hi, hmin, hsum fun l hl h => hU i l hl.symm (hmin l h)⟩
  have hinj : Function.Injective N.mulVec := fun x y hxy => by
    by_contra hne
    obtain ⟨i, hi, -, h⟩ := hA (sub_ne_zero.2 hne)
    rw [mulVec_sub, hxy, sub_self] at h
    exact hi h.symm
  have hsurj := mulVec_surjective_iff_isUnit.2 (mulVec_injective_iff_isUnit.1 hinj)
  -- a projection to `F`
  obtain ⟨g, hg⟩ := (Algebra.linearMap F E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap F E).injective)
  let φ : E →ₗ[F] E := Algebra.linearMap F E ∘ₗ g
  have hφ {x : E} (hx : x ∈ F) : φ x = x :=
    congrArg (algebraMap F E) (LinearMap.congr_fun hg ⟨x, hx⟩)
  have hφ' {x : E} (hx : x ∈ F) (y : E) : φ (x * y) = x * φ y := φ.map_smul ⟨x, hx⟩ y
  -- induction from the highest degree
  let r (l j : Fin n) : Prop := ρ j < ρ l
  have : IsTrans (Fin n) r := ⟨fun _ _ _ h h' => lt_trans h' h⟩
  have : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  induction j using (Finite.wellFounded_of_trans_of_irrefl r).induction generalizing i with
  | _ j ih =>
  obtain ⟨z, hz⟩ := hsurj fun i => N i j - φ (N i j)
  suffices hz0 : z = 0 by
    rw [hz0, mulVec_zero] at hz
    rw [sub_eq_zero.1 (congrFun hz i).symm]
    exact (g (N i j)).2
  by_contra hz0
  have h1 : U *ᵥ z = U j j • z + fun l => if ρ j < ρ l then U l j - φ (U l j) else 0 := by
    refine hinj ?_
    rw [mulVec_mulVec, ← h, ← mulVec_mulVec, hz, mulVec_add, mulVec_smul, hz]
    ext i
    have h2 : (M *ᵥ fun i => N i j - φ (N i j)) i = (M * N) i j - φ ((M * N) i j) := by
      rw [mul_apply, map_sum, ← Finset.sum_sub_distrib, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hφ' (hM i l)]
      exact mul_sub _ _ _
    rw [h2, h, mul_apply, map_sum, ← Finset.sum_sub_distrib, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mulVec, dotProduct, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add (a := j) Finset.univ (fun l => N i l * _) (Finset.mem_univ j)]
    rw [if_neg (lt_irrefl _), mul_zero, add_zero, add_comm, mul_comm (N i j), hφ' (hd j), mul_sub]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun l hl => ?_)
    split_ifs with hlj
    · rw [hφ' (ih l hlj i), mul_sub]
    · rw [hU l j (Finset.ne_of_mem_erase hl) (not_lt.1 hlj), mul_zero, map_zero, sub_zero]
  obtain ⟨i, hi, hmin, h2⟩ := hB hz0
  have h3 : ρ j ≤ ρ i := by
    by_contra h3
    have h4 := congrFun h1 i
    rw [h2, Pi.add_apply, Pi.smul_apply, if_neg (by omega), add_zero, smul_eq_mul] at h4
    exact hne i j (by omega) (mul_right_cancel₀ hi h4)
  obtain ⟨i', hi', -, h4⟩ := hA hz0
  refine hi' (h4.symm.trans ?_)
  have h5 : N i' j ∈ F := by
    rw [hN i' j (h3.trans (hmin i' hi'))]
    split_ifs
    exacts [F.one_mem, F.zero_mem]
  rw [hz]
  exact sub_eq_zero.2 (hφ h5).symm

/-- **The coordinates of a general point with a flag** are functions of the point and its
eigenvalues. -/
theorem coord_mem_of_flagPt {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {ι X Y : Type*} [Finite ι] [AddCommGroup X]
    [Module.Finite ℤ X] [AddCommGroup Y] (D : CellDatum k H ι X Y) {b : D.P.Base}
    (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r)
    {E : Type u} [Field E] [Algebra k E] {t : Multiplicative X →* E} (ht : Function.Injective t)
    {a : ι → E} {F : IntermediateField k E} (hF : ∀ x, t x ∈ F)
    (hx : ∀ f, (D.flagPt t a).toAlgHom f ∈ F) (i : ι) : a i ∈ F := by
  obtain ⟨n, -, V, hV⟩ := exists_weightRep D.torus
  have hneg (i) (hi : i ∈ D.lneg) : 0 < D.P.root' i (-r) := by
    have h1 : ¬ b.IsPos i := fun h => (D.mem_lneg_iff i).1 hi ((hb i).2 h)
    let _ := D.P.indexNeg
    have h2 := hr (-i) ((RootPairing.Base.IsPos.neg_iff_not b i).2 h1)
    simpa [RootPairing.root'] using h2
  -- products of root points
  have hprod {s : Y} {l : List ι} (hl : ∀ i ∈ l, 0 < D.P.root' i s) :
      V.IsFlagged s (l.map fun i => D.x i (a i)).prod 1 := by
    induction l with
    | nil =>
      have h : D.tor (1 : Multiplicative X →* E) = 1 := torusPoint_one D.torus
      rw [List.map_nil, List.prod_nil, ← h]
      exact WeightRep.isFlagged_tor 1
    | cons i l ih =>
      simp only [List.forall_mem_cons] at hl
      simpa using (WeightRep.isFlagged_x_of_pos (V := V) hl.1 (a i)).mul (ih hl.2)
  have hN : V.IsFlagged (-r) (D.lowerPt a) 1 := hprod hneg
  have hU : V.IsFlagged r (D.borelPt t a) t := by
    have h := (WeightRep.isFlagged_tor (V := V) (r := r) t).mul
      (hprod fun i hi => hr i ((hb i).1 hi))
    rwa [mul_one] at h
  -- the lower unipotent point is defined over `F`
  have h1 (i j) : V.mat (D.lowerPt a) i j ∈ F := by
    refine mem_of_mul_eq_mul F.toSubfield (M := V.mat (D.flagPt t a)) (ρ := V.exps r)
      (fun i j => hx (V.c i j)) hU.1 (fun i => hU.2 i ▸ hF _) (fun i j hij => ?_)
      (fun i j hij => ?_) ?_ i j
    · rw [hU.2, hU.2]
      exact fun h => hij (congrArg (D.P.toLinearMap · r) (Multiplicative.ofAdd.injective (ht h)))
    · split_ifs with h
      · exact h ▸ hN.2 i
      · refine hN.1 i j h ?_
        simpa [WeightRep.exps] using hij
    · rw [← V.mat_mul, ← V.mat_mul, CellDatum.flagPt, inv_mul_cancel_right]
  have h2 (f : H) : (D.lowerPt a).toAlgHom f ∈ F := by
    have h : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) ≤
        F.toSubalgebra.comap (D.lowerPt a).toAlgHom := Algebra.adjoin_le (by
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact h1 i j)
    exact h (hV ▸ Algebra.mem_top)
  have hF' {g : Points k H E} (h : ∀ f, g.toAlgHom f ∈ F) : ∃ g', pointsMap k H F.val g' = g :=
    CellDatum.exists_pointsMap_eq F.val.injective g fun f => ⟨⟨_, h f⟩, rfl⟩
  obtain ⟨p, hp⟩ := hF' h2
  obtain ⟨q, hq⟩ := hF' hx
  have h3 : pointsMap k H F.val (q * p) = D.cellPt t a := by
    rw [map_mul, hp, hq, CellDatum.flagPt, inv_mul_cancel_right, CellDatum.lowerPt_mul_borelPt]
  obtain ⟨hinj, f, hf, hsurj⟩ := D.cell
  have h4 : IsUnit ((q * p).toAlgHom f) := by
    have h := hf.map (cellEval t a)
    rw [← AlgHom.comp_apply, ← toAlgHom_cellPoint, ← CellDatum.cellPt, ← h3] at h
    exact isUnit_iff_ne_zero.2 fun h0 => h.ne_zero (congrArg F.val h0)
  obtain ⟨t', a', h5⟩ := exists_cellPoint_eq hinj hf hsurj (q * p) h4
  have h6 := D.cellPoint_inj (h3.symm.trans ((congrArg _ h5.symm).trans (D.map_cellPt F.val t' a')))
  rw [h6.2]
  exact (a' i).2

end StatementNotions.GenusOne
