/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.TowerBottom.GradedFiniteness
import Canon.Lemmas.OblomkovRozansky.TowerBottom.Pieces

/-!
# The differential and the torus on the pieces

The differential of forms with constant coefficients on the triples with further copies, read in
the part that keeps the degree in the roots of those copies, is on each piece the hypercohomology
differential of the functions of the triples, and the pieces of a cochain of a weight have a weight.

## Main definitions

* `OblomkovRozansky.outerDegree`: the projection on a degree in the further roots.
* `OblomkovRozansky.keptDifferential`: the part of the differential that keeps that degree.
* `OblomkovRozansky.pieceCharacter`: the weight of a piece.

## Main results

* `OblomkovRozansky.pieceMap_coverDifferential`, `OblomkovRozansky.pieceMap_mem_weightVectors`.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace LocalizedCech MvPolynomial

namespace OblomkovRozansky

open FreeTriple

set_option synthInstance.maxHeartbeats 200000

variable {n l : ℕ} {C : RootCoefficients n (l + 1)}

/-! ### The grading by the further roots -/

variable (C) in
/-- The projection on the forms of a degree in the roots of the further copies. -/
def outerDegree (p : ℕ) :
    Module.End (MvPolynomial (ChartIndex n) ℂ) (bottomModule C).carrier where
  toFun m U := if (Root.outerPart 0 U).card = p then m U else 0
  map_add' m m' := funext fun U => by
    show (if _ then m U + m' U else 0) = (if _ then m U else 0) + if _ then m' U else 0
    split_ifs <;> simp
  map_smul' f m := funext fun U => by
    show (if _ then (bottomCover n l).evalRing f • m U else 0) =
      (bottomCover n l).evalRing f • if _ then m U else 0
    split_ifs <;> simp

theorem outerDegree_apply (p : ℕ) (m : (bottomModule C).carrier) (U : Finset (Root n (l + 1))) :
    outerDegree C p m U = if (Root.outerPart 0 U).card = p then m U else 0 :=
  rfl

theorem outerDegree_mul (p q : ℕ) :
    outerDegree C p * outerDegree C q = if p = q then outerDegree C p else 0 := by
  refine LinearMap.ext fun m => funext fun U => ?_
  rw [Module.End.mul_apply, outerDegree_apply, outerDegree_apply]
  by_cases hp : (Root.outerPart 0 U).card = p
  · by_cases hpq : p = q
    · rw [if_pos hp, if_pos (hp.trans hpq), if_pos hpq, outerDegree_apply, if_pos hp]
    · rw [if_pos hp, if_neg (hp.trans_ne hpq), if_neg hpq]
      rfl
  · rw [if_neg hp]
    split_ifs with hpq
    · rw [outerDegree_apply, if_neg hp]
    · rfl

theorem sum_outerDegree :
    ∑ p ∈ Finset.range (Fintype.card (Root n l) + 1), outerDegree C p = 1 := by
  refine LinearMap.ext fun m => funext fun U => ?_
  rw [LinearMap.sum_apply, Module.End.one_apply]
  refine (Finset.sum_apply _ _ _).trans ?_
  exact (Finset.sum_ite_eq _ (Root.outerPart 0 U).card fun _ => m U).trans
    (if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ _))))

theorem outerDegree_action (p : ℕ) (x : FormsTorus n (l + 1)) (m : (bottomModule C).carrier) :
    outerDegree C p ((bottomModule C).action x m) =
      (bottomModule C).action x (outerDegree C p m) := funext fun U => by
  rw [outerDegree_apply]
  show _ = (formWeight U x : ℂ) • (C.baseChange (frameTower n l [])).action x.1 (if _ then _ else 0)
  split_ifs
  · rfl
  · simp

variable (C) in
/-- The part of the differential that keeps the degree in the further roots. -/
def keptDifferential : Module.End (MvPolynomial (ChartIndex n) ℂ) (bottomModule C).carrier :=
  ∑ p ∈ Finset.range (Fintype.card (Root n l) + 1),
    outerDegree C p * (bottomModule C).differential * outerDegree C p

theorem keptDifferential_action (x : FormsTorus n (l + 1)) (m : (bottomModule C).carrier) :
    keptDifferential C ((bottomModule C).action x m) =
      (formsDegree n (l + 1) x : ℂ) • (bottomModule C).action x (keptDifferential C m) := by
  simp only [keptDifferential, LinearMap.sum_apply, map_sum, Finset.smul_sum,
    Module.End.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [outerDegree_action, (bottomModule C).differential_action, LinearMap.map_smul_of_tower,
    outerDegree_action]

theorem outerDegree_mul_keptDifferential (p : ℕ) :
    outerDegree C p * keptDifferential C =
      if p < Fintype.card (Root n l) + 1 then
        outerDegree C p * (bottomModule C).differential * outerDegree C p else 0 := by
  rw [keptDifferential, Finset.mul_sum]
  refine ((Finset.sum_congr rfl fun q _ => ?_).trans (Finset.sum_ite_eq _ p fun q =>
    outerDegree C q * (bottomModule C).differential * outerDegree C q)).trans
    (if_congr Finset.mem_range rfl rfl)
  rw [← mul_assoc, ← mul_assoc]
  refine (congrArg (fun y => y * (bottomModule C).differential * outerDegree C q)
    (outerDegree_mul p q)).trans ?_
  split_ifs with h
  · rw [h]
  · exact LinearMap.ext fun _ => rfl

theorem keptDifferential_mul_outerDegree (p : ℕ) :
    keptDifferential C * outerDegree C p =
      if p < Fintype.card (Root n l) + 1 then
        outerDegree C p * (bottomModule C).differential * outerDegree C p else 0 := by
  rw [keptDifferential, Finset.sum_mul]
  refine ((Finset.sum_congr rfl fun q _ => ?_).trans (Finset.sum_ite_eq' _ p fun q =>
    outerDegree C q * (bottomModule C).differential * outerDegree C q)).trans
    (if_congr Finset.mem_range rfl rfl)
  rw [mul_assoc]
  refine (congrArg (fun y => outerDegree C q * (bottomModule C).differential * y)
    (outerDegree_mul q p)).trans ?_
  split_ifs with h
  · rw [h]
  · exact mul_zero _

theorem outerDegree_eq_zero {p : ℕ} (hp : ¬p < Fintype.card (Root n l) + 1) :
    outerDegree C p = 0 :=
  LinearMap.ext fun _ => funext fun U => if_neg fun h : (Root.outerPart 0 U).card = p =>
    hp (h ▸ Nat.lt_succ_of_le (Finset.card_le_univ _))

theorem outerDegree_differential_diag (p : ℕ) :
    outerDegree C p * (bottomModule C).differential * outerDegree C p =
      keptDifferential C * outerDegree C p := by
  rw [keptDifferential_mul_outerDegree]
  split_ifs with h
  · rfl
  · rw [outerDegree_eq_zero h, mul_zero]

theorem outerDegree_keptDifferential_comm (p : ℕ) :
    outerDegree C p * keptDifferential C = keptDifferential C * outerDegree C p := by
  rw [outerDegree_mul_keptDifferential, keptDifferential_mul_outerDegree]

variable (ι : C.carrier ≃ₗ[ℂ] ℂ) (h0 : ∀ a, C.operator a = 0)

include ι h0 in
/-- The differential does not lower the degree in the further roots. -/
theorem outerDegree_differential_lower (p q : ℕ) (hpq : p < q) :
    outerDegree C p * (bottomModule C).differential * outerDegree C q = 0 := by
  refine LinearMap.ext fun m => funext fun U => ?_
  show (if (Root.outerPart 0 U).card = p then
    rootDifferential (C.baseChange (frameTower n l [])).operator (outerDegree C q m) U else 0) = 0
  split_ifs with hU
  · have hy : ∀ U', (Root.outerPart 0 U').card < q → outerDegree C q m U' = 0 := fun U' h =>
      if_neg h.ne
    have h := congrFun (formsSlice_rootDifferential (z := Root.outerPart 0 U)
      (L₁ := fun a => (C.baseChange (frameTower n l [])).operator (Root.inner 0 a))
      (fun _ => rfl) (fun a => operator_outer_eq_zero ι h0 a)
      (y := outerDegree C q m) fun U' h => hy U' (h.trans (hU ▸ hpq)))
      (Root.innerPart 0 U)
    rw [formsSlice_apply, Root.join_parts] at h
    refine h.trans ((congrArg (fun y => rootDifferential
      (fun a => (C.baseChange (frameTower n l [])).operator (Root.inner 0 a)) y
        (Root.innerPart 0 U)) (funext fun V => hy _ ?_ :
      formsSlice (Root.outerPart 0 U) (outerDegree C q m) = 0)).trans
        (congrFun (map_zero _) _))
    rw [Root.outerPart_join, hU]
    exact hpq
  · rfl

/-! ### The pieces -/

theorem pieceForm_outerDegree (z : Finset (Root n l)) (J : Finset (ChartIndex n)) (p : ℕ)
    (m : (bottomModule C).carrier) :
    pieceForm ι z J (outerDegree C p m) =
      if z.card = p then pieceForm ι z J m else 0 := funext fun V => by
  show (functionsComplex n).toLocal J (lineCoordinate ι (outerDegree C p m _)) = _
  rw [outerDegree_apply, Root.outerPart_join]
  split_ifs with h
  · rfl
  · rw [map_zero]
    exact map_zero _

theorem rootLie_toLocal {P : PeriodicComplex n} (J : Finset (ChartIndex n)) (a : Root n 1)
    (m : P.carrier) :
    rootLie (P.isRationalRep_localRep J) a (P.toLocal J m) =
      P.toLocal J (rootLie P.rational a m) := by
  rw [rootLie_eq, rootLie_eq]
  refine Eq.trans ?_ (curveDeriv_linearMap ((P.toLocal J).restrictScalars ℂ)
    (orbit_mem_regularMaps P.rational a m))
  exact congrArg curveDeriv (funext fun t => P.localRep_toLocal J _ m)

theorem ceMap_eq_rootDifferential {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup Unit n 1) W} (hρ : IsRationalRep unitFunctions ρ) :
    ceMap hρ = rootDifferential (rootLie hρ) := by
  rw [ceMap_eq, rootDifferential, rootBracket, Finset.sum_sub_distrib]

include h0 in
/-- On forms without components of smaller outer degree the differential is that of the triples on
the pieces. -/
theorem pieceForm_differential {z : Finset (Root n l)} {m : (bottomModule C).carrier}
    (hm : ∀ U, (Root.outerPart 0 U).card < z.card → m U = 0) (J : Finset (ChartIndex n)) :
    pieceForm ι z J ((bottomModule C).differential m) =
      ceMap ((functionsComplex n).isRationalRep_localRep J) (pieceForm ι z J m) := by
  rw [ceMap_eq_rootDifferential]
  funext V
  let f : (C.baseChange (frameTower n l [])).carrier →ₗ[ℂ] (functionsComplex n).Local J :=
    ((functionsComplex n).toLocal J).restrictScalars ℂ ∘ₗ (lineCoordinate ι).toLinearMap
  show f (rootDifferential (C.baseChange (frameTower n l [])).operator m (Root.join 0 z V)) = _
  refine (congrArg f (congrFun (formsSlice_rootDifferential
    (L := (C.baseChange (frameTower n l [])).operator)
    (L₁ := fun a => (C.baseChange (frameTower n l [])).operator (Root.inner 0 a))
    (fun _ => rfl) (fun a => operator_outer_eq_zero ι h0 a) (z := z) (y := m) hm) V)).trans ?_
  refine rootDifferential_map f (fun a w => ?_) (formsSlice z m) V
  show (functionsComplex n).toLocal J (lineCoordinate ι _) = rootLie _ a
    ((functionsComplex n).toLocal J (lineCoordinate ι w))
  rw [lineCoordinate_operator ι h0]
  exact (congrArg _ (rootDerivation_bottom_inner a _)).trans
    (rootLie_toLocal (P := functionsComplex n) J a (lineCoordinate ι w)).symm

include h0 in
theorem pieceForm_keptDifferential (z : Finset (Root n l)) (J : Finset (ChartIndex n))
    (m : (bottomModule C).carrier) :
    pieceForm ι z J (keptDifferential C m) =
      ceMap ((functionsComplex n).isRationalRep_localRep J) (pieceForm ι z J m) := by
  have hz : z.card < Fintype.card (Root n l) + 1 := Nat.lt_succ_of_le (Finset.card_le_univ _)
  rw [keptDifferential, LinearMap.sum_apply, map_sum, Finset.sum_eq_single z.card]
  · rw [Module.End.mul_apply, Module.End.mul_apply, pieceForm_outerDegree, if_pos rfl,
      pieceForm_differential ι h0 (m := outerDegree C z.card m) (fun U hU => if_neg hU.ne) J,
      pieceForm_outerDegree, if_pos rfl]
  · intro p _ hp
    rw [Module.End.mul_apply, Module.End.mul_apply, pieceForm_outerDegree, if_neg (Ne.symm hp)]
  · exact fun h => absurd (Finset.mem_range.2 hz) h

/-- A map of the pieces that commutes with the powers of the charts extends to the sections. -/
theorem pieceLocal_localEnd {z : Finset (Root n l)} {J : Finset (ChartIndex n)}
    (f : Module.End (MvPolynomial (ChartIndex n) ℂ) (bottomModule C).carrier)
    (L : Module.End ℂ (Finset (Root n 1) → (functionsComplex n).Local J))
    (hf : ∀ m, pieceForm ι z J (f m) = L (pieceForm ι z J m))
    (hL : ∀ k y, L (coverFunction J ^ k • y) = coverFunction J ^ k • L y)
    (x : (bottomModule C).Local J) :
    pieceLocal ι z J ((bottomModule C).localOp J f x) = L (pieceLocal ι z J x) := by
  obtain ⟨k, m, hk⟩ := WeightedModule.exists_smul_pow_eq_toLocal (bottomModule C) x
  refine (coverFunction_pow_bijective J k).1 ?_
  show coverFunction J ^ k • _ = coverFunction J ^ k • L _
  rw [pow_smul_pieceLocal ι (show WeightedModule.indexProd J ^ k •
    (bottomModule C).localOp J f x = (bottomModule C).toLocal J (f m) by
      rw [← map_smul, hk]
      exact localEnd_apply _ _ _ _ _) z, hf, ← pow_smul_pieceLocal ι hk, hL]

theorem ceMap_smul_coverFunction (J : Finset (ChartIndex n)) (k : ℕ)
    (y : Finset (Root n 1) → (functionsComplex n).Local J) :
    ceMap ((functionsComplex n).isRationalRep_localRep J) (coverFunction J ^ k • y) =
      coverFunction J ^ k • ceMap ((functionsComplex n).isRationalRep_localRep J) y := by
  funext V
  refine ceMap_map ((functionsComplex n).isRationalRep_localRep J)
    ((functionsComplex n).isRationalRep_localRep J)
    ((LinearMap.lsmul (functions n) ((functionsComplex n).Local J)
      (coverFunction J ^ k)).restrictScalars ℂ) (fun a t w => ?_) y V
  show coverFunction J ^ k • _ = (functionsComplex n).localAct J _ (coverFunction J ^ k • w)
  rw [PeriodicComplex.localAct_smul, functionRep_coverFunction, rootSubgroup_inv,
    show coverWeight J (rootSubgroup a (-t)) = 1 by simp [coverWeight, chartWeight_rootSubgroup],
    one_pow, one_smul]
  rfl

theorem pieceLocal_restrict (z : Finset (Root n l)) {I J : Finset (ChartIndex n)} (h : I ⊆ J)
    (x : (bottomModule C).Local I) (V : Finset (Root n 1)) :
    pieceLocal ι z J (restrict (fun i => (X i : MvPolynomial (ChartIndex n) ℂ))
        (bottomModule C).toLocal I J x) V =
      (functionsComplex n).restriction I J (pieceLocal ι z I x V) := by
  obtain ⟨k, m, hk⟩ := WeightedModule.exists_smul_pow_eq_toLocal (bottomModule C) x
  have hk' := congrArg (restrict (fun i => (X i : MvPolynomial (ChartIndex n) ℂ))
    (bottomModule C).toLocal I J) hk
  rw [map_smul, restrict_apply _ _ h] at hk'
  have hp := congrArg (fun y => pieceLocal ι z J y V) hk'
  rw [pieceLocal_smul, pieceLocal_toLocal, map_pow, bottomEval_indexProd] at hp
  have hI : coverFunction I ^ k • pieceLocal ι z I x = pieceForm ι z I m :=
    pow_smul_pieceLocal ι hk z
  have hr := congrArg (fun y => (functionsComplex n).restriction I J (y V)) hI
  have hu : Function.Injective fun y : (functionsComplex n).Local J => coverFunction I ^ k • y :=
    ((Module.End.isUnit_iff _).1 (isUnit_prod_of_subset (fun w : ChartIndex n => chartFunction w)
      (functionsComplex n).toLocal h (⟨_, k, rfl⟩ : Submonoid.powers (coverFunction I)))).1
  refine hu ?_
  show coverFunction I ^ k • _ = coverFunction I ^ k • _
  refine hp.trans (Eq.trans ?_ ((map_smul (restrict (fun w : ChartIndex n => chartFunction w)
    (functionsComplex n).toLocal I J) (coverFunction I ^ k) _)))
  refine Eq.trans ?_ hr.symm
  exact (restrict_apply (fun w : ChartIndex n => chartFunction w)
    (functionsComplex n).toLocal h _).symm

include h0 in
/-- **The pieces of the kept differential are the differential of the pieces.** -/
theorem pieceMap_coverDifferential (z : Finset (Root n l)) {x : (bottomModule C).Cochain}
    (hx : x ∅ = 0) :
    pieceMap ι z (((bottomModule C).withDifferential (keptDifferential C)
      keptDifferential_action).coverDifferential Finset.univ x) =
      (functionsComplex n).hyperDifferential (pieceMap ι z x) := by
  funext J V
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · rw [PeriodicComplex.hyperDifferential_empty (functionsComplex n) fun T => by
      rw [pieceMap_apply, hx, map_zero, Pi.zero_apply]]
    rw [pieceMap_apply, WeightedModule.coverDifferential_apply,
      proj_apply_of_notMem fun h => Finset.not_nonempty_empty h.1, map_zero]
    rfl
  rw [PeriodicComplex.hyperDifferential_apply, pieceMap_apply,
    (bottomModule C).coverDifferential_withDifferential_apply keptDifferential_action x
      (show J ∈ cover Finset.univ from ⟨hJ, Finset.subset_univ J⟩), map_add, map_sum]
  have hneg : ∀ (k : ℕ) (y : (bottomModule C).Local J),
      pieceLocal ι z J ((-1 : MvPolynomial (ChartIndex n) ℂ) ^ k • y) =
        (-1 : ℂ) ^ k • pieceLocal ι z J y := fun k y => by
    rw [pieceLocal_smul, ← algebraMap_smul (functions n) ((-1 : ℂ) ^ k), map_pow, map_pow, map_neg,
      map_neg, map_one, map_one]
  simp only [LocalizedCech.sign, hneg]
  rw [pieceLocal_localEnd ι (keptDifferential C) _ (pieceForm_keptDifferential ι h0 z J)
    (ceMap_smul_coverFunction J), Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    show (functionsComplex n).localMap J (functionsComplex n).differential = 0 from map_zero _,
    LinearMap.zero_apply, smul_zero, zero_add, add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  rw [Pi.smul_apply]
  refine congrArg _ ?_
  rw [pieceMap_apply, pieceLocal_restrict]
  · have hI : ∀ {I I' : Finset (ChartIndex n)}, I = I' →
        (functionsComplex n).restriction I J (pieceLocal ι z I (x I) V) =
          (functionsComplex n).restriction I' J (pieceLocal ι z I' (x I') V) := by
      rintro I _ rfl
      rfl
    refine hI ?_
    ext a
    simp
  · intro a ha
    simp only [Finset.mem_erase] at ha
    exact ha.2

/-! ### The weights -/

variable (n l) in
/-- The torus of the first copy in that of all copies, with no parity and no counter. -/
def firstCopyForms : StrongGroup Unit n 1 →* FormsTorus n (l + 1) where
  toFun s := (((fun i => if i = 0 then s.2.1 0 else 1, s.2.2), 1), 1)
  map_one' := by
    refine Prod.ext (Prod.ext (Prod.ext (funext fun i => ?_) rfl) rfl) rfl
    by_cases h : i = 0 <;> simp [h]
  map_mul' s s' := by
    refine Prod.ext (Prod.ext (Prod.ext (funext fun i => ?_) rfl) (one_mul _).symm) (one_mul _).symm
    by_cases h : i = 0 <;> simp [h]

theorem firstTorus_firstCopyForms (s : StrongGroup Unit n 1) :
    firstTorus n l (firstCopyForms n l s).1.1 = s :=
  Prod.ext rfl (Prod.ext (funext fun i => by
    rw [Subsingleton.elim i 0]
    simp [firstTorus, firstCopyForms]) rfl)

/-- The weight of the piece of a cochain of weight `c` beside a monomial. -/
def pieceCharacter (z : Finset (Root n l)) (c : FormsTorus n (l + 1) →* ℂˣ) :
    StrongGroup Unit n 1 →* ℂ :=
  toCharacter ((c * ((lineWeight ι).comp (MonoidHom.fst _ _) *
    formWeight (z.map (Root.outer 0)))⁻¹).comp (firstCopyForms n l))

theorem formWeight_inner_firstCopyForms (V : Finset (Root n 1)) (s : StrongGroup Unit n 1) :
    formWeight (V.map (Root.inner (0 : Fin (l + 1)))) (firstCopyForms n l s) =
      monomialWeight Unit V s := by
  simp only [formWeight, monomialWeight, MonoidHom.finsetProd_apply, Finset.prod_map]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hc : a.copy = 0 := Subsingleton.elim _ _
  simp [generatorWeight, rootWeight, rootScale, firstCopyForms, Root.mapCopy, innerCopy, hc]

theorem weightProd_firstCopyForms (J : Finset (ChartIndex n)) (s : StrongGroup Unit n 1) :
    (WeightedModule.weightProd (bottomCover n l).formsCharacter J (firstCopyForms n l s) : ℂ) =
      (coverWeight J (strongIncl Unit n 1 s))⁻¹ := by
  simp only [WeightedModule.weightProd, MonoidHom.finsetProd_apply, Units.coe_prod, coverWeight,
    ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  show ((tripleCover n).weight w ((towerTriple (n := n) (l := l) []).torusHom
    (firstCopyForms n l s).1.1) : ℂ) = _
  rw [coe_tripleCover_weight]
  simp only [coverWeight, Finset.prod_singleton]
  refine congrArg (fun h => (chartWeight (ofLex w.1) h)⁻¹) ?_
  exact Prod.ext rfl (Prod.ext (funext fun i => by
    rw [Subsingleton.elim i 0]
    simp [CopyMap.torusHom, torusIncl, strongIncl, firstCopyForms, towerTriple]) rfl)

theorem formsDegree_firstCopyForms (s : StrongGroup Unit n 1) :
    (formsDegree n (l + 1) (firstCopyForms n l s) : ℂ) = (s.2.2.2 : ℂ) := by
  simp [formsDegree, MatrixFactorization.degreeCharacter, firstCopyForms]

/-- **The pieces of a cochain of a weight have a weight.** -/
theorem pieceMap_mem_weightVectors {c : FormsTorus n (l + 1) →* ℂˣ}
    {x : (bottomModule C).Cochain} (hx : x ∈ (bottomModule C).graded Finset.univ c)
    (z : Finset (Root n l)) :
    pieceMap ι z x ∈ weightVectors (functionsComplex n).cochainTorus (pieceCharacter ι z c) := by
  intro s
  funext J V
  obtain ⟨k, m, hm, hk⟩ := hx.2 J
  have hcw : coverWeight J (strongIncl Unit n 1 s) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (coverWeight_mul_inv J _)
  have hinj := ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units
    ((functionsComplex n).toLocal J)
    (⟨_, k, rfl⟩ : Submonoid.powers (coverFunction J)))).1
  refine hinj ?_
  show coverFunction J ^ k • (functionsComplex n).cochainTorus s (pieceMap ι z x) J V =
    coverFunction J ^ k • (pieceCharacter ι z c s • pieceMap ι z x J V)
  have hpiece : coverFunction J ^ k • pieceMap ι z x J V = (functionsComplex n).toLocal J
      (lineCoordinate ι (m (Root.join 0 z V))) := congrFun (pow_smul_pieceLocal ι hk z) V
  have hact : coverFunction J ^ k •
      (functionsComplex n).localRep J (strongIncl Unit n 1 s) (pieceMap ι z x J V) =
      coverWeight J (strongIncl Unit n 1 s) ^ k • (functionsComplex n).toLocal J
        (functionRep n (strongIncl Unit n 1 s) (lineCoordinate ι (m (Root.join 0 z V)))) := by
    have h := PeriodicComplex.localAct_smul (functionsComplex n) J (strongIncl Unit n 1 s)
      (coverFunction J ^ k) (pieceMap ι z x J V)
    rw [hpiece, functionRep_coverFunction, smul_assoc] at h
    have h' := congrArg (coverWeight J (strongIncl Unit n 1 s) ^ k • ·) h
    simp only [smul_smul, ← mul_pow, coverWeight_mul_inv, one_pow, one_smul] at h'
    exact h'.symm.trans (congrArg _ ((functionsComplex n).localRep_toLocal J _ _))
  have hval : functionRep n (strongIncl Unit n 1 s) (lineCoordinate ι (m (Root.join 0 z V))) =
      ((c (firstCopyForms n l s) : ℂ) * (s.2.2.2 : ℂ) ^ J.card *
        ((coverWeight J (strongIncl Unit n 1 s))⁻¹) ^ k *
        ((monomialWeight Unit V s : ℂ) * (formWeight (z.map (Root.outer 0))
          (firstCopyForms n l s) : ℂ) * (lineWeight ι (firstCopyForms n l s).1 : ℂ))⁻¹) •
        lineCoordinate ι (m (Root.join 0 z V)) := by
    have h := congrArg (lineCoordinate ι) (congrFun (hm (firstCopyForms n l s)) (Root.join 0 z V))
    change lineCoordinate ι ((formWeight (Root.join 0 z V) (firstCopyForms n l s) : ℂ) •
      (C.baseChange (frameTower n l [])).action (firstCopyForms n l s).1
        (m (Root.join 0 z V))) = lineCoordinate ι
      ((((c * formsDegree n (l + 1) ^ J.card *
        WeightedModule.weightProd (bottomCover n l).formsCharacter J ^ k)
          (firstCopyForms n l s) : ℂˣ) : ℂ) • m (Root.join 0 z V)) at h
    rw [map_smul, map_smul, lineCoordinate_action, firstTorus_firstCopyForms, smul_smul] at h
    have hjoin : (formWeight (Root.join 0 z V) (firstCopyForms n l s) : ℂ) =
        (formWeight (z.map (Root.outer 0)) (firstCopyForms n l s) : ℂ) *
          (monomialWeight Unit V s : ℂ) := by
      rw [← formWeight_inner_firstCopyForms (l := l), ← Units.val_mul, formWeight, formWeight,
        formWeight, Root.join, Finset.prod_union (Root.disjoint_outer_inner 0 z V)]
      rfl
    rw [hjoin] at h
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val,
      formsDegree_firstCopyForms, weightProd_firstCopyForms] at h
    refine smul_right_injective (functions n) (mul_ne_zero (mul_ne_zero (Units.ne_zero _)
      (Units.ne_zero _)) (Units.ne_zero _) : ((formWeight (z.map (Root.outer 0))
        (firstCopyForms n l s) : ℂ) * (monomialWeight Unit V s : ℂ) *
          (lineWeight ι (firstCopyForms n l s).1 : ℂ)) ≠ 0) ?_
    refine Eq.trans h ?_
    show _ = _ • (_ • _)
    rw [smul_smul]
    congr 1
    field_simp
  have hmap : ∀ (a : ℂ) (u : (functionsComplex n).carrier),
      (functionsComplex n).toLocal J (a • u) = a • (functionsComplex n).toLocal J u := fun a u => by
    rw [← algebraMap_smul (functions n) a u, map_smul, algebraMap_smul]
  rw [PeriodicComplex.cochainTorus_apply, smul_comm (coverFunction J ^ k), smul_comm
    (coverFunction J ^ k), smul_comm (coverFunction J ^ k), hpiece,
    hact.trans (congrArg (coverWeight J (strongIncl Unit n 1 s) ^ k • ·)
      ((congrArg _ hval).trans (hmap _ _)))]
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  simp only [pieceCharacter, MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, mul_inv]
  have := Units.ne_zero (monomialWeight Unit V s)
  have := Units.ne_zero s.2.2.2
  simp
  field_simp

end OblomkovRozansky
