/-
The scheme of flags over an étale neighbourhood in a reductive group.
-/
import Canon.Lemmas.RingTheory.EssSmooth
import Canon.Lemmas.StatementNotions.GenusOne.CellEmbedding
import Canon.Lemmas.StatementNotions.GenusOne.FlagFibres
import Canon.Lemmas.StatementNotions.GenusOne.FlagLineField

/-!
# The scheme of flags

Lemmas only.  Over a field `L` let the general point of a split reductive group keep a flag, as in
`FlagFunctionField.lean`, and let `x` be the coordinates of the highest line of a representation in
this flag.

## Main results

* `StatementNotions.GenusOne.sum_flagPt_mul_lowerPt`: the line is an eigenline of the point.
* `StatementNotions.GenusOne.hasSmallFibres_of_flagPt`: the family of flags has small fibres.
* `StatementNotions.GenusOne.isFractionRing_chartRing_of_flagPt`: its charts have all functions as
  fractions.
* `StatementNotions.GenusOne.exists_flagCoordinates`: integral coordinates of the line.
-/

noncomputable section

open HopfAlgebra
open Multiplicative (ofAdd)

universe u

namespace StatementNotions.GenusOne

section Line

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (D : CellDatum k H ι X Y) {b : D.P.Base} (hb : ∀ i ∈ D.lpos, b.IsPos i) {r : Y}
  (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {N : ℕ} {c : Fin N → Fin N → H}
  (hc : FDComod.IsComatrix (k := k) c) {χ : Fin N → X}
  (hχ : ∀ i j, D.torus (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)
  {i₀ : Fin N} (hi₀ : ∀ i ≠ i₀, D.P.toLinearMap (χ i) r < D.P.toLinearMap (χ i₀) r)

/-- The matrix of a point. -/
private def mat (c : Fin N → Fin N → H) {E : Type*} [CommRing E] [Algebra k E]
    (g : HopfAlgebra.Points k H E) : Matrix (Fin N) (Fin N) E :=
  (Matrix.of c).map g.toAlgHom

omit [CharZero k] [Algebra.FiniteType k H] in
include hc in
private theorem mat_mul {E : Type*} [CommRing E] [Algebra k E] (g h : HopfAlgebra.Points k H E) :
    mat c (g * h) = mat c g * mat c h :=
  map_comatrix_convMul hc g.val h.val

include hb hr hc hχ

/-- The points of the Borel subgroup are triangular. -/
private theorem mat_borelPt {E : Type u} [CommRing E] [Algebra k E] (t : Multiplicative X →* E)
    (a : ι → E) : mat c (D.borelPt t a) ∈ flagAlgebra E (fun i => D.P.toLinearMap (χ i) r) ∧
      ∀ i, mat c (D.borelPt t a) i i = t (ofAdd (χ i)) := by
  obtain ⟨n, V, σ, -, hσ, hVc, hVχ, -⟩ := exists_weightRep_of_comatrix hc hχ
  have hU : V.IsFlagged r (D.borelPt t a) t := by
    have h (l : List ι) (hl : ∀ i ∈ l, b.IsPos i) :
        V.IsFlagged r (l.map fun i => D.x i (a i)).prod 1 := by
      induction l with
      | nil =>
        have h : D.tor (1 : Multiplicative X →* E) = 1 := torusPoint_one D.torus
        rw [List.map_nil, List.prod_nil, ← h]
        exact WeightRep.isFlagged_tor 1
      | cons i l ih =>
        simp only [List.forall_mem_cons] at hl
        simpa using (WeightRep.isFlagged_x (V := V) hr hl.1 (a i)).mul (ih hl.2)
    have h1 := (WeightRep.isFlagged_tor (V := V) (r := r) t).mul (h D.lpos hb)
    rwa [mul_one] at h1
  have hy (i j : Fin N) : mat c (D.borelPt t a) i j = V.mat (D.borelPt t a) (σ i) (σ j) := by
    rw [V.mat_apply, hVc]
    rfl
  refine ⟨fun i j hij hle => (hy i j).trans (hU.1 _ _ (hσ.ne hij) ?_), fun i => ?_⟩
  · simpa only [WeightRep.exps, hVχ] using hle
  · rw [hy, hU.2, hVχ]

include hi₀

/-- The highest line of a point of the big cell. -/
theorem cellPt_apply_eq {E : Type u} [CommRing E] [Algebra k E] (t : Multiplicative X →* E)
    (a : ι → E) (i : Fin N) : (D.cellPt t a).toAlgHom (c i i₀) =
      t (ofAdd (χ i₀)) * (D.lowerPt a).toAlgHom (c i i₀) := by
  obtain ⟨h1, h2⟩ := mat_borelPt D hb hr hc hχ t a
  have h3 := congrFun₂ (mat_mul hc (D.lowerPt a) (D.borelPt t a)) i i₀
  rw [D.lowerPt_mul_borelPt, Matrix.mul_apply, Finset.sum_eq_single i₀, h2, mul_comm] at h3
  · exact h3
  · exact fun l _ hl => by rw [h1 l i₀ hl (hi₀ l hl).le, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- **The highest line** of a general point with a flag is an eigenline of this point. -/
theorem sum_flagPt_mul_lowerPt {E : Type u} [CommRing E] [Algebra k E] (t : Multiplicative X →* E)
    (a : ι → E) (i : Fin N) :
    ∑ j, (D.flagPt t a).toAlgHom (c i j) * (D.lowerPt a).toAlgHom (c j i₀) =
      t (ofAdd (χ i₀)) * (D.lowerPt a).toAlgHom (c i i₀) := by
  have h := congrFun₂ (mat_mul hc (D.flagPt t a) (D.lowerPt a)) i i₀
  have h0 : D.flagPt t a * D.lowerPt a = D.cellPt t a := by
    rw [CellDatum.flagPt, inv_mul_cancel_right, D.lowerPt_mul_borelPt]
  rw [h0, Matrix.mul_apply] at h
  exact h.symm.trans (cellPt_apply_eq D hb hr hc hχ hi₀ t a i)

/-- **The highest line is the whole eigenspace** if the eigenvalues are independent. -/
theorem exists_eq_mul_lowerPt {E : Type u} [Field E] [Algebra k E] {t : Multiplicative X →* E}
    (ht : Function.Injective t) (a : ι → E) {v : Fin N → E} (hv : ∀ i,
      ∑ j, (D.flagPt t a).toAlgHom (c i j) * v j = t (ofAdd (χ i₀)) * v i) :
    ∃ u, ∀ i, v i = u * (D.lowerPt a).toAlgHom (c i i₀) := by
  classical
  obtain ⟨h1, h2⟩ := mat_borelPt D hb hr hc hχ t a
  let ρ (i : Fin N) := D.P.toLinearMap (χ i) r
  let w := (mat c (D.lowerPt a)⁻¹).mulVec v
  have hv' : (mat c (D.flagPt t a)).mulVec v = t (ofAdd (χ i₀)) • v := funext hv
  have hw : (mat c (D.borelPt t a)).mulVec w = t (ofAdd (χ i₀)) • w := by
    rw [Matrix.mulVec_mulVec, ← mat_mul hc, ← Matrix.mulVec_smul, ← hv', Matrix.mulVec_mulVec,
      ← mat_mul hc, CellDatum.flagPt, mul_assoc, inv_mul_cancel_left]
  have hwv : (mat c (D.lowerPt a)).mulVec w = v := by
    have h : mat c (1 : HopfAlgebra.Points k H E) = 1 := map_comatrix_convOne hc
    rw [Matrix.mulVec_mulVec, ← mat_mul hc, mul_inv_cancel, h, Matrix.one_mulVec]
  have hsupp (i : Fin N) (hi : i ≠ i₀) : w i = 0 := by
    by_contra h0
    obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image {i | w i ≠ 0} ρ ⟨i, by simpa using h0⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl hmin
    have h3 := congrFun hw l
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single l, h2, Pi.smul_apply, smul_eq_mul] at h3
    · have h4 : χ l = χ i₀ := ofAdd.injective (ht (mul_right_cancel₀ hl h3))
      have h5 := hmin i h0
      simp only [ρ, h4] at h5
      exact (hi₀ i hi).not_ge h5
    · intro j _ hj
      by_cases hwj : w j = 0
      · rw [hwj, mul_zero]
      · rw [h1 l j hj.symm (hmin j hwj), zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  refine ⟨w i₀, fun i => ?_⟩
  rw [← congrFun hwv i, Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀, mul_comm]
  · rfl
  · exact fun j _ hj => by rw [hsupp j hj, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

variable {R L : Type u} [CommRing R] [Algebra H R] [Field L] [Algebra k L] [Algebra H L]
  [Algebra R L] [IsScalarTower H R L]

/-- **The family of flags** over an étale neighbourhood has small fibres. -/
theorem hasSmallFibres_of_flagPt [IsScalarTower k H L] [D.P.IsReduced] [Finite ι]
    [Module.Finite ℤ X]
    (hD : Function.Surjective D.torus) [Algebra.EssFiniteType H R] [Algebra.FormallyEtale H R]
    {t : Multiplicative X →* L} {a : ι → L}
    (ha : ∀ f, (D.flagPt t a).toAlgHom f = algebraMap H L f) {x : Fin N → L} {s : L}
    (hx : ∀ i, x i = s * (D.lowerPt a).toAlgHom (c i i₀)) : HasSmallFibres R x := by
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  have : IsNoetherianRing R := Algebra.EssFiniteType.isNoetherianRing H R
  have : Module.Flat H R := Algebra.FormallySmooth.flat_of_essFiniteType H R
  exact (hasSmallFibres_of_flag D hD b hr hc hχ hi₀ (D.borelPt_mem_borel hb t a) ha hx).of_flat

/-- **The charts of the family of flags** have all functions on it as fractions, if the stabiliser
of the highest weight is trivial. -/
theorem isFractionRing_chartRing_of_flagPt [Module.Free ℤ X] [FaithfulSMul R L]
    [Algebra (torusGerm k X) L] [FaithfulSMul (torusGerm k X) L] {W : Subgroup (X ≃ₗ[ℤ] X)}
    [Finite W] [MulSemiringAction W L]
    (hK : ∀ (w : W) (x : torusGerm k X), w • algebraMap _ L x = algebraMap _ L (w • x))
    (hinv : ∀ u : L, (∀ w : W, w • u = u) → ∃ r s : R, s ≠ 0 ∧
      algebraMap R L s * u = algebraMap R L r) (hμ : ∀ w ∈ W, w (χ i₀) = χ i₀ → w = 1)
    {t : Multiplicative X →* kˣ} {l : ℕ} (hl : l ≠ 0) {a : ι → L}
    (ha : ∀ f, (D.flagPt ((algebraMap (torusGerm k X) L : _ →* L).comp (torusGerm.point t l))
      a).toAlgHom f = algebraMap H L f) {x : Fin N → L} {s : L}
    (hx : ∀ i, x i = s * (D.lowerPt a).toAlgHom (c i i₀)) {i : Fin N} (hi : x i ≠ 0) :
    IsFractionRing (chartRing R x i) L := by
  refine isFractionRing_chartRing hK hinv hi t hl hμ (c := fun j => algebraMap H R (c i j)) ?_
  have h := congrArg (s * ·) (sum_flagPt_mul_lowerPt D hb hr hc hχ hi₀
    ((algebraMap (torusGerm k X) L : _ →* L).comp (torusGerm.point t l)) a i)
  simp only [ha, Finset.mul_sum] at h
  simp only [hx, ← IsScalarTower.algebraMap_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => mul_left_comm ..) (h.trans (mul_left_comm ..))

end Line

section Field

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
  [Module.Free ℤ X] [Module.Finite ℤ X]
  (D : CellDatum k H ι X Y) {b : D.P.Base} (hb : ∀ i ∈ D.lpos, b.IsPos i) {r : Y}
  (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {N : ℕ} {c : Fin N → Fin N → H}
  (hc : FDComod.IsComatrix (k := k) c) {χ : Fin N → X}
  (hχ : ∀ i j, D.torus (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)
  {i₀ : Fin N} (hi₀ : ∀ i ≠ i₀, D.P.toLinearMap (χ i) r < D.P.toLinearMap (χ i₀) r)
  {L : Type u} [Field L] [Algebra k L] [Algebra H L] {t : Multiplicative X →* L} {a : ι → L}
  (ha : ∀ f, (D.flagPt t a).toAlgHom f = algebraMap H L f)

include hb hr hc hχ hi₀ ha

/-- The coordinates of the highest line are not zero in general position. -/
theorem lowerPt_apply_ne_zero [FaithfulSMul H L] {i : Fin N} (hi : c i i₀ ≠ 0) :
    (D.lowerPt a).toAlgHom (c i i₀) ≠ 0 := by
  let A := MvPolynomial ι (AddMonoidAlgebra k X)
  let τ : Multiplicative X →* A :=
    ((algebraMap (AddMonoidAlgebra k X) A : AddMonoidAlgebra k X →+* A) : _ →* A).comp
      (AddMonoidAlgebra.of k X)
  have h1 : Function.Injective (cellEval (k := k) t a) := by
    refine D.cellEval_injective (D.flagPt τ MvPolynomial.X).toAlgHom ?_
    have h := D.map_flagPt (cellEval (k := k) t a) τ MvPolynomial.X
    have hτ : (cellEval (k := k) t a : A →* L).comp τ = t := MonoidHom.ext fun x => by
      change cellEval (k := k) t a (MvPolynomial.C (AddMonoidAlgebra.single x.toAdd 1)) = t x
      simp
    have ha' : (fun i => cellEval (k := k) t a (MvPolynomial.X i)) = a :=
      funext fun i => cellEval_X t a i
    rw [← Points.toAlgHom_pointsMap, h, hτ, ha']
    exact fun f g h => FaithfulSMul.algebraMap_injective H L ((ha f).symm.trans (h.trans (ha g)))
  have h2 : (D.cellPt t a).toAlgHom (c i i₀) ≠ 0 := by
    rw [CellDatum.cellPt, toAlgHom_cellPoint]
    exact fun h0 => hi (D.cell.1 (h1 (h0.trans (by rw [map_zero, map_zero]))))
  rw [cellPt_apply_eq D hb hr hc hχ hi₀] at h2
  exact right_ne_zero_of_mul h2

/-- **Integral coordinates of the highest line** of the general point: they are an eigenvector of
its matrix, and they span the eigenspace. -/
theorem exists_flagCoordinates [FaithfulSMul H L] (ht : Function.Injective t)
    (hcol : ∀ i, c i i₀ ≠ 0) {R E : Type u} [CommRing R] [Algebra H R] [Algebra R L]
    [IsScalarTower H R L] [CommRing E] [Algebra R E] [Algebra E L] [IsScalarTower R E L]
    [IsFractionRing E L] {τ : E} (hτ : algebraMap E L τ = t (ofAdd (χ i₀))) :
    ∃ (h : Fin N → E) (s : L), s ≠ 0 ∧ (∀ i, h i ≠ 0) ∧
      (∀ i, algebraMap E L (h i) = s * (D.lowerPt a).toAlgHom (c i i₀)) ∧
      (((Matrix.of c).map (algebraMap H R)).map (algebraMap R E)).mulVec h = τ • h ∧
      ∀ v, (((Matrix.of c).map (algebraMap H R)).map (algebraMap R E)).mulVec v = τ • v →
        ∀ i j, v i * h j = v j * h i := by
  have hE : Function.Injective (algebraMap E L) := IsFractionRing.injective E L
  have hcE (i j) : algebraMap E L (algebraMap R E (algebraMap H R (c i j))) =
      (D.flagPt t a).toAlgHom (c i j) := by
    rw [ha, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hmul (v : Fin N → E) (i) : algebraMap E L
      ((((Matrix.of c).map (algebraMap H R)).map (algebraMap R E)).mulVec v i) =
        ∑ j, (D.flagPt t a).toAlgHom (c i j) * algebraMap E L (v j) := by
    rw [Matrix.mulVec, dotProduct, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, ← hcE]; rfl
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors E)
    fun i => (D.lowerPt a).toAlgHom (c i i₀)
  choose h hh using hs
  have : Nontrivial E := (algebraMap E L).domain_nontrivial
  have hs0 : algebraMap E L s ≠ 0 := (map_ne_zero_iff _ hE).2 (nonZeroDivisors.coe_ne_zero s)
  have hh (i) : algebraMap E L (h i) = algebraMap E L s * (D.lowerPt a).toAlgHom (c i i₀) :=
    (hh i).trans (Algebra.smul_def _ _)
  refine ⟨h, algebraMap E L s, hs0, fun i h0 => ?_, hh, funext fun i => hE ?_,
    fun v hv i j => hE ?_⟩
  · have h1 := hh i
    rw [h0, map_zero] at h1
    exact mul_ne_zero hs0 (lowerPt_apply_ne_zero D hb hr hc hχ hi₀ ha (hcol i)) h1.symm
  · simp only [hmul, Pi.smul_apply, smul_eq_mul, map_mul, hτ, hh,
      mul_left_comm _ (algebraMap E L s)]
    rw [← Finset.mul_sum, sum_flagPt_mul_lowerPt D hb hr hc hχ hi₀]
  · obtain ⟨u, hu⟩ := exists_eq_mul_lowerPt D hb hr hc hχ hi₀ ht a
      (v := fun i => algebraMap E L (v i)) fun i => by
        rw [← hmul, hv, Pi.smul_apply, smul_eq_mul, map_mul, hτ]
    simp only [map_mul, hh, hu]
    ring

end Field

end StatementNotions.GenusOne
