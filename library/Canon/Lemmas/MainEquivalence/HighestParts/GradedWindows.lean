import Canon.Lemmas.MainEquivalence.HighestParts.FixedLattices
import Canon.Lemmas.MainEquivalence.OpenCell.Minors

/-!
# Windows of products with a point of a Levi subgroup

In a weight basis a point `n` with the limit `1` for a one-parameter group `l` raises `l`, and a
point `g` fixed by `l` keeps it.  So `l` filters the windows of the lattices of `n g`, and the
associated graded spaces are the windows of `g`.  In a chart of the lattice model whose coordinates
that lower `l` vanish at the point of `n g`, the point of `g` has the same coordinates that keep `l`
and no others.

## Main results

* `LanglandsStatement.MatrixRealisation.frameWindow_eq_span_of_mul`: the windows.
* `LanglandsStatement.MatrixRealisation.loopClosedPoint_eq_frameChart_of_mul`: the points.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra LaurentSeries PositiveGradedBialgebra SatakeTheory.Parabolic
open Grassmannian (ProductVariables variableWeight)
open HopfAlgebra.WeightRep (forall_pointHom_inv)

namespace Matrix.IsRaising

variable {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R] {f : m → ℤ} {U A : Matrix m m R}
  (hU : U.IsRaising f) (hA : ∀ a b, f a ≠ f b → A a b = 0) {a b : m} (h : f a ≤ f b)

include hU hA h

/-- A raising matrix times one that keeps the levels. -/
theorem mul_apply_of_le : (U * A) a b = A a b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a (fun c _ hc => ?_) (by simp), hU a a le_rfl,
    one_apply_eq, one_mul]
  by_cases hcb : f c = f b
  · rw [hU a c (hcb ▸ h), one_apply_ne hc.symm, zero_mul]
  · rw [hA c b hcb, mul_zero]

/-- A matrix that keeps the levels times a raising one. -/
theorem apply_mul_of_le : (A * U) a b = A a b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b (fun c _ hc => ?_) (by simp), hU b b le_rfl,
    one_apply_eq, mul_one]
  by_cases hac : f a = f c
  · rw [hU c b (hac ▸ h), one_apply_ne hc, mul_zero]
  · rw [hA a c hac, zero_mul]

end Matrix.IsRaising

namespace LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : BorelTorus k H X}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) {N : ℕ} {l : X →+ ℤ} {n g : LoopGroup k H k}
  (hn : ∀ a ∈ unipotentIdeal (innerAction P.torus) l, pointHom n a = 0)
  (hg : ∀ a ∈ fixedIdeal (innerAction P.torus) l, pointHom g a = 0)
  (hb : ρ.IsBounded N (n * g))

include hn hg

/-- The entries that do not lower `l` of the matrices of a product. -/
theorem pointMatrix_mul_of_le {j : Fin ρ.count} {a b : Fin (ρ.size j)}
    (h : l ((F j).weight a) ≤ l ((F j).weight b)) :
    (F j).pointMatrix (n * g) a b = (F j).pointMatrix g a b ∧
      (F j).pointMatrix (n * g)⁻¹ a b = (F j).pointMatrix g⁻¹ a b := by
  have hc := ρ.isComatrix j
  rw [_root_.mul_inv_rev, (F j).pointMatrix_mul hc, (F j).pointMatrix_mul hc]
  exact ⟨((F j).isRaising_of_unipotent hc hn).mul_apply_of_le
      (fun a b h => (F j).pointMatrix_of_fixed hc hg h) h,
    ((F j).isRaising_of_unipotent hc (forall_pointHom_inv hn)).apply_mul_of_le
      (fun a b h => (F j).pointMatrix_of_fixed hc (forall_pointHom_inv hg) h) h⟩

include hb

/-- The factor that keeps the levels of a bounded product is bounded. -/
theorem isBounded_of_mul : ρ.IsBounded N g := by
  let F j := (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some
  refine MainEquivalence.isBounded_of_pointMatrix F fun j a b => ?_
  by_cases h : l ((F j).weight a) = l ((F j).weight b)
  · obtain ⟨h1, h2⟩ := pointMatrix_mul_of_le F hn hg h.le
    exact h1 ▸ h2 ▸ pointMatrix_mem_degreeGE F hb j a b
  · exact ⟨(F j).pointMatrix_of_fixed (ρ.isComatrix j) hg h ▸ zero_mem _,
      (F j).pointMatrix_of_fixed (ρ.isComatrix j) (forall_pointHom_inv hg) h ▸ zero_mem _⟩

/-- **The graded part of a window**: if a basis of the window of a product does not lower `l`, its
parts of the same levels are a basis of the window of the factor that keeps the levels. -/
theorem frameWindow_eq_span_of_mul {j : Fin ρ.count} {m : Type*} [Finite m] {s : m → ρ.Slots j N}
    {B B' : m → ρ.Slots j N → k} (hs : ∀ a, B a (s a) = 1) (hs' : ∀ a b, a ≠ b → B a (s b) = 0)
    (hB : ∀ a q, B a q ≠ 0 → l ((F j).weight (s a).down.1) ≤ l ((F j).weight q.down.1))
    (hB' : ∀ a q, B' a q =
      if l ((F j).weight q.down.1) = l ((F j).weight (s a).down.1) then B a q else 0)
    (h : frameWindow F N (n * g) j = Submodule.span k (Set.range B)) :
    frameWindow F N g j = Submodule.span k (Set.range B') := by
  classical
  have := Fintype.ofFinite m
  have hgb := isBounded_of_mul hn hg hb
  have hc := ρ.isComatrix j
  have hA := pointMatrix_mem_degreeGE F hgb j
  have hg0 {a b : Fin (ρ.size j)} (h : l ((F j).weight a) ≠ l ((F j).weight b)) :=
    And.intro ((F j).pointMatrix_of_fixed hc hg h)
      ((F j).pointMatrix_of_fixed hc (forall_pointHom_inv hg) h)
  refine le_antisymm (fun w hw => ?_) (Submodule.span_le.2 ?_)
  · rw [mem_frameWindow_iff F hgb, ← LaurentSeries.mem_span_truncatedColumns_iff
      ((F j).pointMatrix_mul_inv hc g) ((F j).pointMatrix_inv_mul hc g) (fun a b => (hA a b).1)
      fun a b => (hA a b).2] at hw
    suffices hle : Submodule.span k (Set.range (LaurentSeries.truncatedColumn N
        ((F j).pointMatrix g))) ≤ (Submodule.span k (Set.range B')).comap
          (LinearEquiv.funCongrLeft k k Equiv.ulift).toLinearMap from hle hw
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨b, i⟩, rfl⟩
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
      (h ▸ frameColumn_mem F N (n * g) j b i)
    have ht' (a) : t a = ((F j).pointMatrix (n * g) (s a).down.1 b).coeff
        (((s a).down.2 : ℤ) - N - i) := by
      rw [← congrFun ht (s a), Finset.sum_apply, Finset.sum_eq_single a (fun c _ hc => ?_)
        (by simp), Pi.smul_apply, hs, smul_eq_mul, mul_one]
      rw [Pi.smul_apply, hs' c a hc, smul_zero]
    refine (Submodule.mem_span_range_iff_exists_fun k).2 ⟨fun a =>
      if l ((F j).weight (s a).down.1) = l ((F j).weight b) then t a else 0, funext fun q => ?_⟩
    change _ = ((F j).pointMatrix g q.down.1 b).coeff ((q.down.2 : ℤ) - N - i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hB']
    by_cases hq : l ((F j).weight q.down.1) = l ((F j).weight b)
    · rw [← (pointMatrix_mul_of_le F hn hg hq.le).1, ← congrFun ht q, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      rcases lt_trichotomy (l ((F j).weight (s a).down.1)) (l ((F j).weight b)) with hlt | heq | hgt
      · rw [if_neg hlt.ne, zero_mul, ht', (pointMatrix_mul_of_le F hn hg hlt.le).1,
          (hg0 hlt.ne).1, HahnSeries.coeff_zero, zero_mul]
      · rw [if_pos heq, if_pos (hq.trans heq.symm)]
      · rw [if_neg hgt.ne', zero_mul, not_not.1 fun h0 => ((hB a q h0).trans hq.le).not_gt hgt,
          mul_zero]
    · rw [(hg0 hq).1, HahnSeries.coeff_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with h1 h2
      · exact absurd (h2.trans h1) hq
      all_goals simp
  · rintro _ ⟨a, rfl⟩
    have ha := (mem_frameWindow_iff F hb j _).1
      (h ▸ Submodule.subset_span (Set.mem_range_self a) : B a ∈ frameWindow F N (n * g) j)
    refine (mem_frameWindow_iff F hgb j _).2 fun c => ?_
    have hW (b) : LaurentSeries.windowVec N (fun p => B' a ⟨p⟩) b =
        if l ((F j).weight b) = l ((F j).weight (s a).down.1) then
          LaurentSeries.windowVec N (fun p => B a ⟨p⟩) b else 0 := by
      simp only [LaurentSeries.windowVec, LinearMap.coe_mk, AddHom.coe_mk, hB']
      split_ifs <;> simp
    have hW' (b) (hlt : l ((F j).weight b) < l ((F j).weight (s a).down.1)) :
        LaurentSeries.windowVec N (fun p => B a ⟨p⟩) b = 0 := by
      simp only [LaurentSeries.windowVec, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [not_not.1 fun h0 => (hB a ⟨b, i⟩ h0).not_gt hlt, HahnSeries.single_eq_zero]
    by_cases hca : l ((F j).weight c) = l ((F j).weight (s a).down.1)
    · convert ha c using 1
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hW]
      rcases lt_trichotomy (l ((F j).weight b)) (l ((F j).weight (s a).down.1)) with hlt | heq | hgt
      · rw [if_neg hlt.ne, hW' b hlt, mul_zero, mul_zero]
      · rw [if_pos heq, (pointMatrix_mul_of_le F hn hg (hca.trans heq.symm).le).2]
      · rw [if_neg hgt.ne', mul_zero, (pointMatrix_mul_of_le F hn hg (hca.trans_lt hgt).le).2,
          (hg0 (hca.trans_lt hgt).ne).2, zero_mul]
    · convert zero_mem (degreeGE (k := k) 0) using 1
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hW]
      split_ifs with h1
      · rw [(hg0 (h1 ▸ hca)).2, zero_mul]
      · rw [mul_zero]

variable {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}
  (hJ : ∀ j, Function.Injective (J j))

/-- **The limit of a product in a chart**: if the coordinates of the point of a product that lower
`l` vanish, the point of the factor that keeps the levels has the coordinates that keep `l`. -/
theorem loopClosedPoint_eq_frameChart_of_mul {y : ProductVariables J → k}
    (hy : ρ.loopClosedPoint N (n * g) =
      ρ.frameChart N k hJ (weightSlotFrame F N) (MvPolynomial.pointToPoint y))
    (hy0 : ∀ i, variableWeight J (fun j p => l ((F j).weight p.down.1)) i < 0 → y i = 0) :
    ρ.loopClosedPoint N g = ρ.frameChart N k hJ (weightSlotFrame F N)
      (MvPolynomial.pointToPoint fun i =>
        if variableWeight J (fun j p => l ((F j).weight p.down.1)) i = 0 then y i else 0) := by
  classical
  have hrow (y' : ProductVariables J → k) (j) (a) (q) : ρ.pointMatrix J y' j a q =
      if h : q ∈ Set.range (J j) then if J j a = q then 1 else 0 else y' ⟨j, (a, ⟨q, h⟩)⟩ := by
    split_ifs with h h1
    · subst h1
      have := congrFun (congrFun (ρ.pointMatrix_submatrix hJ y' j) a) a
      simpa using this
    · obtain ⟨b, rfl⟩ := h
      have := congrFun (congrFun (ρ.pointMatrix_submatrix hJ y' j) a) b
      rw [Matrix.submatrix_apply, id, Matrix.one_apply_ne fun e => h1 (congrArg _ e)] at this
      exact this
    · rw [MatrixRealisation.pointMatrix, Matrix.map_apply,
        Grassmannian.productNormal_apply J j _ h, MvPolynomial.eval_X]
  refine (ρ.loopClosedPoint_eq_frameChart_iff hJ _ _ _).2 fun j => ?_
  refine (window_eq_span_iff F fun a => ρ.pointMatrix J _ j a).2 ?_
  refine frameWindow_eq_span_of_mul F hn hg hb (s := J j) (B := fun a => ρ.pointMatrix J y j a)
    (fun a => ?_) (fun a b hab => ?_) (fun a q hq => ?_) (fun a q => ?_)
    ((window_eq_span_iff F fun a => ρ.pointMatrix J y j a).1
      ((ρ.loopClosedPoint_eq_frameChart_iff hJ _ _ y).1 hy j))
  · simp [hrow]
  · simp [hrow, (hJ j).ne hab]
  · rw [hrow] at hq
    split_ifs at hq with h h1
    · exact h1 ▸ le_rfl
    · exact absurd rfl hq
    · have := mt (hy0 _) hq
      simpa [variableWeight] using this
  · rw [hrow, hrow]
    by_cases h : q ∈ Set.range (J j)
    · rw [dif_pos h, dif_pos h]
      by_cases h1 : J j a = q
      · rw [if_pos h1, if_pos (h1 ▸ rfl)]
      · rw [if_neg h1, ite_self]
    · simp only [dif_neg h, variableWeight, sub_eq_zero]

end LanglandsStatement.MatrixRealisation
