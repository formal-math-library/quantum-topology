import Canon.Lemmas.MainEquivalence.CasselmanShalika.AlcoveOrbits
import Canon.Lemmas.MainEquivalence.Chart.RootSubgroups

/-!
# The character of the loops of positive depth

Let a torus of an affine group act on the functions `h` of the group by conjugation.  At a point
`z / S` of the coweights a loop has depth at least `δ` if for all functions `h` of weight `x` the
series `h (g) - h (1)` has terms `t ^ n` with `δ ≤ S n + ⟨x, z⟩` only.  Below `2 δ` the coefficients
of `h (g) - h (1)` are additive in `g`.  So the sum of the coordinates along the simple roots, at
the powers of `t` given by their lowest affine roots, is a character of these loops.

## Main definitions

* `HopfAlgebra.CellDatum.IsDeep`: the loops of depth at least `δ`.

## Main results

* `HopfAlgebra.CellDatum.isDeep_of_mem_monomials`: products of root points are deep.
* `HopfAlgebra.CellDatum.exists_character`: the character, with its values at the root points and at
  the loops that fix a translation modulo arcs.
-/

universe u

noncomputable section

open AlgebraicGeometry (LoopGroup ArcGroup)
open Multiplicative (ofAdd)
open PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace HopfAlgebra

section

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {R : Type u}
  [CommRing R] [Algebra k R]

/-- The difference of the value of a function at a point and its value at the unit. -/
def deviation (g : Points k H R) : H →ₗ[k] R :=
  (pointHom g).toLinearMap - Algebra.linearMap k R ∘ₗ (Coalgebra.counit : H →ₗ[k] k)

theorem deviation_apply (g : Points k H R) (h : H) : deviation g h =
    pointHom g h - algebraMap k R (Coalgebra.counit h) := rfl

/-- The deviation of a product. -/
theorem deviation_mul (g g' : Points k H R) (h : H) :
    deviation (g * g') h = deviation g h + deviation g' h +
      LinearMap.mul' k R (TensorProduct.map (deviation g) (deviation g') (Coalgebra.comul h)) := by
  have key (z : H ⊗[k] H) : Algebra.TensorProduct.lift (pointHom g) (pointHom g')
      (fun _ _ => Commute.all _ _) z =
        LinearMap.mul' k R (TensorProduct.map (deviation g) (deviation g') z) +
          pointHom g' (TensorProduct.lid k H (LinearMap.rTensor H Coalgebra.counit z)) +
          pointHom g (TensorProduct.rid k H (LinearMap.lTensor H Coalgebra.counit z)) -
          algebraMap k _ (Coalgebra.counit
            (TensorProduct.lid k H (LinearMap.rTensor H Coalgebra.counit z))) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]; ring
    | tmul a b => simp [deviation_apply, Algebra.smul_def]; ring
  rw [deviation_apply, pointHom_mul, key, Coalgebra.rTensor_counit_comul,
    Coalgebra.lTensor_counit_comul]
  simp [deviation_apply]
  ring

/-- The deviation is additive up to products of deviations. -/
theorem deviation_mul_sub_mem {X : Type u} [AddCommGroup X] (T : CharacterAction k H X)
    {V V' : X → Set R} {U : AddSubgroup R} (hU' : ∀ (c : k), ∀ r ∈ U, algebraMap k R c * r ∈ U)
    {g g' : Points k H R} {x : X}
    (hV : ∀ x, ∀ h ∈ T.grading x, deviation g h ∈ V x)
    (hV' : ∀ x, ∀ h ∈ T.grading x, deviation g' h ∈ V' x)
    (hU : ∀ v w, v + w = x → ∀ r ∈ V v, ∀ r' ∈ V' w, r * r' ∈ U) {h : H} (hh : h ∈ T.grading x) :
    deviation (g * g') h - (deviation g h + deviation g' h) ∈ U := by
  classical
  have h0 := T.comul_mem x hh
  rw [deviation_mul, add_sub_cancel_left]
  generalize Coalgebra.comul (R := k) h = t at h0
  induction h0 using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨v, w, hvw, a, ha, b, hb, rfl⟩ := ht
    exact hU v w hvw _ (hV v a ha) _ (hV' w b hb)
  | zero => simp
  | add t t' _ _ ht ht' => rw [map_add, map_add]; exact add_mem ht ht'
  | smul c t _ ht => rw [map_smul, map_smul, Algebra.smul_def]; exact hU' c _ ht

end

namespace CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] {ι Y : Type u} [AddCommGroup Y] (D : CellDatum k H ι X Y) (S δ : ℤ) (z : Y)

/-- The loops of depth at least `δ` at the point `z / S`. -/
def IsDeep (g : LoopGroup k H k) : Prop :=
  ∀ x, ∀ h ∈ (innerAction D.torus).grading x, ∀ n : ℤ, S * n + D.P.toLinearMap x z < δ →
    (deviation g h).coeff n = 0

variable {D S δ z} {g g' : LoopGroup k H k}

/-- Below twice the depth the deviation is additive. -/
theorem IsDeep.coeff_deviation_mul (hg : D.IsDeep S δ z g) (hg' : D.IsDeep S δ z g') {x : X} {h : H}
    (hh : h ∈ (innerAction D.torus).grading x) {n : ℤ}
    (hn : S * n + D.P.toLinearMap x z < 2 * δ) : (deviation (g * g') h).coeff n =
      (deviation g h).coeff n + (deviation g' h).coeff n := by
  let V (v : X) : Set (LaurentSeries k) :=
    {r | ∀ p : ℤ, S * p + D.P.toLinearMap v z < δ → r.coeff p = 0}
  let U : AddSubgroup (LaurentSeries k) :=
    { carrier := {r | r.coeff n = 0}
      add_mem' := fun {r r'} h h' => by
        rw [Set.mem_ofPred_eq] at h h' ⊢
        rw [HahnSeries.coeff_add, h, h', add_zero]
      zero_mem' := rfl
      neg_mem' := fun {r} h => by
        rw [Set.mem_ofPred_eq] at h ⊢
        rw [HahnSeries.coeff_neg, h, neg_zero] }
  have key := deviation_mul_sub_mem (innerAction D.torus) (x := x) (V := V) (V' := V) (U := U)
    (fun c r hr => ?_) hg hg' (fun v w hvw r hr r' hr' => ?_) hh
  · have : (deviation (g * g') h - (deviation g h + deviation g' h)).coeff n = 0 := key
    rwa [HahnSeries.coeff_sub, HahnSeries.coeff_add, sub_eq_zero] at this
  · change (algebraMap k (LaurentSeries k) c * r).coeff n = 0
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      show r.coeff n = 0 from hr, smul_zero]
  · change (r * r').coeff n = 0
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' : p.1 + p.2 = n := (Finset.mem_antidiagonal.1 hp).2.2
    have hx : D.P.toLinearMap x z = D.P.toLinearMap v z + D.P.toLinearMap w z := by
      rw [← hvw, map_add, LinearMap.add_apply]
    have : S * p.1 + D.P.toLinearMap v z < δ ∨ S * p.2 + D.P.toLinearMap w z < δ := by
      by_contra h
      push Not at h
      rw [hx, ← hp', mul_add] at hn
      omega
    rcases this with h | h
    · rw [hr _ h, zero_mul]
    · rw [hr' _ h, mul_zero]

/-- The deviation of a monomial root point. -/
theorem coeff_deviation_x (i : ι) (n : ℤ) (c : k) (h : H) (m : ℤ) :
    (deviation (D.x i (HahnSeries.single n c)) h).coeff m =
      ∑ p ∈ Finset.range (D.root i h).natDegree, if m = (p + 1) * n then
        (D.root i h).coeff (p + 1) * c ^ (p + 1) else 0 := by
  have h0 : (D.root i h).coeff 0 = Coalgebra.counit (R := k) h := by
    have := congrArg (fun g => pointHom g h) (D.x_zero (R := k) i)
    simpa [pointHom_x, pointHom_one, Polynomial.coeff_zero_eq_aeval_zero] using this
  have h1 : deviation (D.x i (HahnSeries.single n c)) h =
      ∑ p ∈ Finset.range (D.root i h).natDegree, HahnSeries.single ((p + 1) * n)
        ((D.root i h).coeff (p + 1) * c ^ (p + 1)) := by
    rw [deviation_apply, pointHom_x, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ', h0,
      pow_zero, Algebra.smul_def, mul_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Algebra.smul_def, LaurentSeries.algebraMap_apply, HahnSeries.single_pow, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, nsmul_eq_mul]
    push_cast
    rfl
  rw [h1, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h <;> simp [h]

/-- Monomial root points are deep. -/
theorem isDeep_x {i : ι} {n : ℤ} (hn : δ ≤ S * n + D.P.root' i z) (hδ : 0 ≤ δ) (c : k) :
    D.IsDeep S δ z (D.x i (HahnSeries.single n c)) := by
  intro x h hh m hm
  rw [coeff_deviation_x]
  refine Finset.sum_eq_zero fun p _ => ?_
  split_ifs with hp
  · by_cases h0 : (D.root i h).coeff (p + 1) = 0
    · rw [h0, zero_mul]
    · have hx := D.nsmul_root_eq_of_coeff_ne_zero hh h0
      refine absurd hm (not_lt.2 ?_)
      have h1 : D.P.toLinearMap x z = (p + 1) * D.P.root' i z := by
        rw [← hx, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
        push_cast
        rfl
      rw [h1, hp]
      nlinarith
  · rfl

/-- Products of deep loops are deep. -/
theorem IsDeep.mul (hδ : 0 ≤ δ) (hg : D.IsDeep S δ z g) (hg' : D.IsDeep S δ z g') :
    D.IsDeep S δ z (g * g') := fun x h hh n hn => by
  rw [hg.coeff_deviation_mul hg' hh (by omega), hg x h hh n hn, hg' x h hh n hn, add_zero]

/-- Products of root points are deep. -/
theorem isDeep_of_mem_monomials (hδ : 0 ≤ δ) {A : Set (ι × ℤ)}
    (hA : ∀ p ∈ A, δ ≤ S * p.2 + D.P.root' p.1 z) (hg : g ∈ D.monomials A) : D.IsDeep S δ z g :=
  monomials_induction hg (fun p hp c => isDeep_x (hA p hp) hδ c)
    (fun x h _ n _ => by rw [deviation_apply, pointHom_one, sub_self, HahnSeries.coeff_zero])
    fun _ _ h h' => h.mul hδ h'

variable (D) in
/-- A function of the weight of a root that is a coordinate on its root subgroup and vanishes on the
others. -/
theorem exists_rootFunction [D.P.IsReduced] [IsAddTorsionFree X] (j : ι) :
    ∃ u ∈ (innerAction D.torus).grading (D.P.root j), D.root j u = Polynomial.X ∧
      ∀ i ≠ j, D.root i u = 0 := by
  obtain ⟨h, hh⟩ := (D.isRootHom j).1 Polynomial.X
  have hu := (innerAction D.torus).coeff_coaction_mem h (D.P.root j)
  have h0 {i : ι} {p : ℕ} (h1 : (D.root i (((innerAction D.torus).coaction h).coeff
      (D.P.root j))).coeff p ≠ 0) : i = j ∧ p = 1 := by
    have h2 := D.nsmul_root_eq_of_coeff_ne_zero hu h1
    rcases p with _ | _ | p
    · exact absurd h2.symm (by simpa using D.P.ne_zero j)
    · exact ⟨D.P.root.injective (by simpa using h2), rfl⟩
    · exact absurd ⟨j, h2.symm⟩ (D.P.nsmul_notMem_range_root (n := p + 2))
  refine ⟨_, hu, Polynomial.ext fun p => ?_, fun i hi => Polynomial.ext fun p =>
    by_contra fun h1 => hi (h0 h1).1⟩
  by_cases hp : p = 1
  · subst hp
    have h1 := congrArg (fun h => (D.root j h).coeff 1) ((innerAction D.torus).sum_coaction h)
    rw [Finsupp.sum, map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single (D.P.root j)
      (fun x _ hx => ?_) fun hx => by rw [Finsupp.notMem_support_iff.1 hx, map_zero,
        Polynomial.coeff_zero]] at h1
    · rw [h1, hh]
    · by_contra h2
      exact hx (by rw [← D.nsmul_root_eq_of_coeff_ne_zero
        ((innerAction D.torus).coeff_coaction_mem h x) h2, one_smul])
  · rw [Polynomial.coeff_X_of_ne_one hp]
    exact by_contra fun h1 => hp (h0 h1).2

/-- **The character of the loops of positive depth**: the sum of the coordinates along the simple
affine roots that are not the lowest one. -/
theorem exists_character [D.P.IsReduced] [IsAddTorsionFree X] (b : D.P.Base) (m : ι → ℤ)
    (hm : ∀ j ∈ b.support, D.P.root' j z < S * m j + 2 * δ) :
    ∃ ψ : LoopGroup k H k → k,
      (∀ g g', D.IsDeep S δ z g → D.IsDeep S δ z g' → ψ (g * g') = ψ g + ψ g') ∧
      (∀ i r, ψ (D.x i r) = open Classical in if i ∈ b.support then r.coeff (-m i) else 0) ∧
      ∀ ν, (∀ j ∈ b.support, 0 < m j + D.P.root' j ν) → ∀ g ∈ (ArcGroup.toLoopGroup k H k).range,
        ψ (D.tpow (ofAdd ν) * g * (D.tpow (ofAdd ν))⁻¹) = 0 := by
  classical
  choose u hu hu' hu'' using D.exists_rootFunction
  have hε (j : ι) : Coalgebra.counit (R := k) (u j) = 0 :=
    counit_eq_zero_of_mem _ (hu j) (D.P.ne_zero j)
  refine ⟨fun g => ∑ j : b.support, (pointHom g (u j)).coeff (-m j), fun g g' hg hg' => ?_,
    fun i r => ?_, fun ν hν g hg => ?_⟩
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hm _ j.2
    have key := hg.coeff_deviation_mul hg' (hu j) (n := -m j) (by
      change S * -m j + D.P.root' j z < 2 * δ
      linarith)
    simpa only [deviation_apply, hε, map_zero, sub_zero] using key
  · beta_reduce
    by_cases hi : i ∈ b.support
    · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ _) h,
        pointHom_x, hu', Polynomial.aeval_X, if_pos hi]
      rw [pointHom_x, hu'' _ _ fun h => hj (Subtype.ext h.symm), map_zero, HahnSeries.coeff_zero]
    · rw [if_neg hi]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [pointHom_x, hu'' _ _ fun h : i = j.1 => hi (h ▸ j.2), map_zero, HahnSeries.coeff_zero]
  · refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨a, rfl⟩ := hg
    have h1 := (innerAction D.torus).pointHom_act_apply
      (cocharacterPoint (D.P.toLinearMap.flip ν) (LaurentSeries.unitT k))
      (ArcGroup.toLoopGroup k H k a) (u j)
    rw [(innerAction D.torus).mem_grading.1 (hu j), AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp)] at h1
    refine (congrArg (fun r => HahnSeries.coeff r (-m j)) h1).trans ?_
    have h2 : pointHom (ArcGroup.toLoopGroup k H k a) (u j) ∈ LaurentSeries.degreeGE 0 :=
      LaurentSeries.mem_degreeGE_zero_iff.2 ⟨pointHom a (u j), rfl⟩
    rw [show cocharacterPoint (D.P.toLinearMap.flip ν) (LaurentSeries.unitT k)
      (ofAdd (D.P.root j)) = ((LaurentSeries.unitT k ^ D.P.toLinearMap.flip ν (D.P.root j) :
        (LaurentSeries k)ˣ) : LaurentSeries k) from rfl, LaurentSeries.coe_unitT_zpow,
      show -m j = (-m j - D.P.toLinearMap.flip ν (D.P.root j)) +
        D.P.toLinearMap.flip ν (D.P.root j) by ring, HahnSeries.coeff_mul_single_add, mul_one]
    refine LaurentSeries.mem_degreeGE.1 h2 _ ?_
    have := hν _ j.2
    change 0 < m j + D.P.toLinearMap.flip ν (D.P.root j) at this
    linarith

end CellDatum

end HopfAlgebra
