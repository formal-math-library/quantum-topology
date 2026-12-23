import Canon.Other.Proofs.Lemmas.Algebra.Adic.Sum
import Canon.Other.Proofs.Lemmas.Algebra.TensorLegs.Merge
import Canon.Other.Proofs.Lemmas.Algebra.SeriesEndomorphisms
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Antipode
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootMaps

/-!
# Actions of the legs of one power of `U_√ℏ` on another

Each leg of the `N`-th completed tensor power of `U_√ℏ` acts on the `M`-th one either by
multiplication from the left in some leg or by multiplication from the right with the antipode in
some leg. When no two legs share both the target and the side these actions commute and make an
action of the whole power: this gives the antipode in any legs and the expressions `u z S (v)`.

## Main definitions

* `Canon.FormalQuantumGroup.legAction`: the action.

## Main statements

* `Canon.FormalQuantumGroup.rootPower_linearMap_ext`, `rootPower_algHom_ext`: linear and algebra
  maps out of a power are determined on its legs.
* `Canon.FormalQuantumGroup.legAction_rootLeg_left`, `legAction_rootLeg_right`: the value on one
  leg.
-/

open scoped TensorProduct
open PowerSeries MulOpposite

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {N M : ℕ}

section Ext

variable {a a' : I → I → ℤ} {d d' : I → kˣ}

/-- A class is the sum of its coefficients times the powers of the parameter. -/
theorem hasAdicSum_rootMk (u : PowerSeries (⨂[k] _ : Fin N, Free I k)) :
    HasAdicSum (X : PowerSeries k)
      (fun m ↦ (X : PowerSeries k) ^ m • rootMk a d N (C (coeff m u))) (rootMk a d N u) := by
  classical
  intro n
  refine ⟨Finset.range n, fun s hs ↦ ?_⟩
  have hdvd : (X : PowerSeries (⨂[k] _ : Fin N, Free I k)) ^ n ∣
      u - ∑ m ∈ s, X ^ m * C (coeff m u) := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, map_sum, Finset.sum_eq_single m]
    · simp
    · intro l _ hne
      rw [coeff_X_pow_mul', coeff_C]
      split_ifs <;> first | rfl | omega
    · exact fun h ↦ absurd (hs (Finset.mem_range.2 hm)) h
  obtain ⟨v, hv⟩ := hdvd
  refine ⟨rootMk a d N v, ?_⟩
  simp_rw [X_pow_smul_rootMk]
  rw [← map_sum, ← map_sub, hv]

/-- A subalgebra that contains the legs contains the classes of the constant series. -/
theorem rootMk_C_mem (S : Subalgebra k (RootPower a d N)) (hS : ∀ i x, rootLeg a d i x ∈ S)
    (b : ⨂[k] _ : Fin N, Free I k) : rootMk a d N (C b) ∈ S := by
  let φ : (⨂[k] _ : Fin N, Free I k) →ₐ[k] RootPower a d N :=
    (rootMk a d N).comp (constSeries k _)
  have hφ : Algebra.adjoin k (⋃ i ∈ (Finset.univ : Finset (Fin N)),
      Set.range (LegMerge.inLeg (k := k) (A := Free I k) i)) ≤ S.comap φ := by
    refine Algebra.adjoin_le ?_
    simp only [Set.iUnion_subset_iff, Set.range_subset_iff]
    intro i _ x
    show rootMk a d N (C (LegMerge.inLeg i x)) ∈ S
    have := hS i (FormalQuantumGroup.mk a d (C x))
    rwa [rootLeg_mk, legSeries_C_apply, HAdic.squareParameter_C] at this
  refine hφ ?_
  induction b using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    exact Subalgebra.smul_mem _ (LegMerge.tprod_mem (S := Finset.univ) fun i hi ↦
      absurd (Finset.mem_univ i) hi) c
  | add x y hx hy => exact add_mem hx hy

/-- Linear maps out of a power that agree on the classes of constant series are equal. -/
theorem rootPower_linearMap_ext {L L' : RootPower a d N →ₗ[PowerSeries k] RootPower a' d' M}
    (h : ∀ b, L (rootMk a d N (C b)) = L' (rootMk a d N (C b))) : L = L' :=
  LinearMap.ext fun x ↦ by
    obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) x
    have e := hasAdicSum_rootMk (a := a) (d := d) u
    refine hasAdicSum_rootPower_unique (HasAdicSum.map e L) ?_
    simpa only [map_smul, h] using HasAdicSum.map e L'

/-- Algebra maps between powers that agree on the legs are equal. -/
theorem rootPower_algHom_ext {φ ψ : RootPower a d N →ₐ[PowerSeries k] RootPower a' d' M}
    (h : ∀ i x, φ (rootLeg a d i x) = ψ (rootLeg a d i x)) : φ = ψ := by
  refine AlgHom.toLinearMap_injective (rootPower_linearMap_ext fun b ↦ ?_)
  exact rootMk_C_mem (AlgHom.equalizer (φ.restrictScalars k) (ψ.restrictScalars k)) h b

/-- Actions of a power on another that agree on the legs are equal. -/
theorem rootPower_actionHom_ext
    {φ ψ : RootPower a d N →ₐ[PowerSeries k] Module.End (PowerSeries k) (RootPower a' d' M)}
    (h : ∀ i x, φ (rootLeg a d i x) = ψ (rootLeg a d i x)) : φ = ψ := by
  refine AlgHom.ext fun x ↦ LinearMap.ext fun z ↦ ?_
  refine LinearMap.congr_fun (rootPower_linearMap_ext (L := φ.toLinearMap.flip z)
    (L' := ψ.toLinearMap.flip z) fun b ↦ ?_) x
  exact LinearMap.congr_fun
    (rootMk_C_mem (AlgHom.equalizer (φ.restrictScalars k) (ψ.restrictScalars k)) h b) z

end Ext

section Series

variable (d : I → kˣ) (σ : Fin N → Fin M) (side : Fin N → Bool)

/-- The leg `i` as operators: from the left in the leg `σ i`, or from the right there through
the antipode, with `ℏ` the square of the parameter. -/
def actionLeg (i : Fin N) :
    Free I k →ₐ[k] PowerSeries (Module.End k (⨂[k] _ : Fin M, Free I k)) :=
  if side i then
    (mapAlgHom ((HAdic.mulRightEnd (k := k)).comp (AlgHom.op (LegMerge.inLeg (σ i))))).comp
      ((HAdic.squareParameter (k := k)).comp (antipode d))
  else (constSeries k (Module.End k (⨂[k] _ : Fin M, Free I k))).comp
    ((Algebra.lmul k (⨂[k] _ : Fin M, Free I k)).comp (LegMerge.inLeg (σ i)))

/-- Each coefficient of the operators of a leg is a multiplication in the target leg. -/
theorem exists_coeff_actionLeg (i : Fin N) (x : Free I k) (p : ℕ) :
    ∃ y : Free I k, coeff p (actionLeg d σ side i x) =
      if side i then HAdic.mulRightEnd (k := k) (op (LegMerge.inLeg (σ i) y))
      else Algebra.lmul k (⨂[k] _ : Fin M, Free I k) (LegMerge.inLeg (σ i) y) := by
  cases hi : side i
  · refine ⟨if p = 0 then x else 0, ?_⟩
    simp only [actionLeg, hi, Bool.false_eq_true, if_false, AlgHom.comp_apply]
    change coeff p (C _) = _
    rw [coeff_C]
    split_ifs <;> simp [-PiTensorProduct.singleAlgHom_apply]
  · refine ⟨(coeff p (HAdic.squareParameter (k := k) (antipode d x))).unop, ?_⟩
    simp only [actionLeg, hi, if_true, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
    rfl

variable {σ side} (hinj : ∀ i j, i ≠ j → σ i ≠ σ j ∨ side i ≠ side j)

include hinj in
theorem commute_actionLeg (i j : Fin N) (hij : i ≠ j) (x y : Free I k) :
    Commute (actionLeg d σ side i x) (actionLeg d σ side j y) := by
  refine HAdic.commute_of_coeff (B := Module.End k (⨂[k] _ : Fin M, Free I k)) fun p q ↦ ?_
  obtain ⟨u, hu⟩ := exists_coeff_actionLeg d σ side i x p
  obtain ⟨v, hv⟩ := exists_coeff_actionLeg d σ side j y q
  rw [hu, hv]
  cases hi : side i <;> cases hj : side j <;> simp only [if_true, Bool.false_eq_true, if_false]
  · exact Commute.map
      (LegMerge.commute_inLeg ((hinj i j hij).resolve_right (by simp [hi, hj])) u v)
      (Algebra.lmul k (⨂[k] _ : Fin M, Free I k))
  · exact HAdic.commute_lmul_mulRightEnd _ _
  · exact (HAdic.commute_lmul_mulRightEnd _ _).symm
  · exact Commute.map (Commute.op
      (LegMerge.commute_inLeg ((hinj i j hij).resolve_right (by simp [hi, hj])) u v))
      (HAdic.mulRightEnd (k := k) (A := ⨂[k] _ : Fin M, Free I k))

/-- The operators of all the legs. -/
def actionLegs : (⨂[k] _ : Fin N, Free I k) →ₐ[k]
    PowerSeries (Module.End k (⨂[k] _ : Fin M, Free I k)) :=
  tensorPowerLift (B := PowerSeries (Module.End k (⨂[k] _ : Fin M, Free I k)))
    (actionLeg d σ side) (commute_actionLeg d hinj)

/-- Series over a power acting on series over another. -/
def actionSeries : PowerSeries (⨂[k] _ : Fin N, Free I k) →ₐ[k]
    Module.End k (PowerSeries (⨂[k] _ : Fin M, Free I k)) :=
  HAdic.seriesEndAct.comp (HAdic.extend (B := Module.End k (⨂[k] _ : Fin M, Free I k))
    (actionLegs d hinj))

/-- The action of a series in a left leg. -/
theorem actionSeries_leg_left {i : Fin N} (hi : side i = false) (u : PowerSeries (Free I k))
    (z : PowerSeries (⨂[k] _ : Fin M, Free I k)) :
    actionSeries d hinj (legSeries i u) z = legSeries (σ i) u * z := by
  have e : (actionLegs d hinj).comp (inLeg i) = actionLeg d σ side i :=
    AlgHom.ext fun x ↦ by rw [AlgHom.comp_apply, actionLegs, tensorPowerLift_single]
  rw [actionSeries, AlgHom.comp_apply, legSeries, HAdic.extend_map_right, e, actionLeg, hi]
  simp only [Bool.false_eq_true, if_false]
  rw [HAdic.extend_constSeries_comp, HAdic.seriesEndAct_lmul_comp]
  rfl

/-- The action of a substituted series in a right leg. -/
theorem actionSeries_leg_right {i : Fin N} (hi : side i = true) (u : PowerSeries (Free I k))
    (z : PowerSeries (⨂[k] _ : Fin M, Free I k)) :
    actionSeries d hinj (legSeries i (HAdic.squareParameter (k := k) u)) z =
      z * HAdic.squareParameter (k := k) (legSeries (σ i) (antipodeSeries d u).unop) := by
  have e : (actionLegs d hinj).comp (inLeg i) = actionLeg d σ side i :=
    AlgHom.ext fun x ↦ by rw [AlgHom.comp_apply, actionLegs, tensorPowerLift_single]
  rw [actionSeries, AlgHom.comp_apply, legSeries, HAdic.extend_map_right, e, actionLeg, hi]
  simp only [if_true]
  rw [HAdic.extend_map_left, HAdic.extend_squareParameter,
    HAdic.seriesEndAct_mulRightEnd_comp, legSeries, ← HAdic.mapAlgHom_squareParameter]
  congr 2
  ext m : 1
  simp only [HAdic.coeff_unop_unopSeriesHom, HAdic.coeff_squareParameter, antipodeSeries,
    AlgHom.comp_apply]
  split_ifs <;> simp

/-- The action of a scalar series is multiplication by it. -/
theorem actionSeries_scalarSeries (r : PowerSeries k)
    (z : PowerSeries (⨂[k] _ : Fin M, Free I k)) :
    actionSeries d hinj (scalarSeries r) z = scalarSeries r * z := by
  rw [actionSeries, AlgHom.comp_apply, HAdic.extend_scalarSeries,
    ← mapAlgHom_scalarSeries (Algebra.lmul k (⨂[k] _ : Fin M, Free I k)) r,
    HAdic.seriesEndAct_lmul]

/-- The action commutes with the parameter. -/
theorem actionSeries_X_mul (w : PowerSeries (⨂[k] _ : Fin N, Free I k))
    (z : PowerSeries (⨂[k] _ : Fin M, Free I k)) :
    actionSeries d hinj (X * w) z = X * actionSeries d hinj w z := by
  have hX : ∀ {A : Type _} [Ring A] [Algebra k A],
      (X : PowerSeries A) = scalarSeries (X : PowerSeries k) := by
    intro A _ _
    simp [scalarSeries]
  rw [map_mul, Module.End.mul_apply, hX, actionSeries_scalarSeries, ← hX]

end Series

section Descent

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → kˣ} {w : List I}
  (h : IsStandardData D d w) {σ : Fin N → Fin M} {side : Fin N → Bool}
  (hinj : ∀ i j, i ≠ j → σ i ≠ σ j ∨ side i ≠ side j)

include h in
omit [Fintype I] [DecidableEq I] in
/-- The action respects the relations in both arguments. -/
theorem actionSeries_mem {u : PowerSeries (⨂[k] _ : Fin N, Free I k)}
    {z : PowerSeries (⨂[k] _ : Fin M, Free I k)}
    (huz : u ∈ rootRelationIdeal D.a d N ∨ z ∈ rootRelationIdeal D.a d M) :
    actionSeries d hinj u z ∈ rootRelationIdeal D.a d M := by
  refine (TwoSidedIdeal.mem_iInf _).2 fun L ↦ ?_
  set T := TwoSidedIdeal.span (HAdic.squareParameter (k := k) ''
    {x | ∃ (i : Fin M) (r : _), Rel d D.a r ∧ legSeries (k := k) i r = x} ∪
      {(X : PowerSeries (⨂[k] _ : Fin M, Free I k)) ^ L})
  have hTN : (X : PowerSeries (⨂[k] _ : Fin M, Free I k)) ^ L ∈ T :=
    TwoSidedIdeal.subset_span (Or.inr rfl)
  have hmem : ∀ {y}, y ∈ rootRelationIdeal D.a d M → y ∈ T := fun hy ↦
    (TwoSidedIdeal.mem_iInf _).1 hy L
  let S : Subalgebra k (⨂[k] _ : Fin N, Free I k) :=
    { carrier := {b | ∀ z ∈ T, actionSeries d hinj (C b) z ∈ T}
      mul_mem' := fun hb hc z hz ↦ by
        rw [map_mul, map_mul, Module.End.mul_apply]; exact hb _ (hc z hz)
      add_mem' := fun hb hc z hz ↦ by
        rw [map_add, map_add, LinearMap.add_apply]; exact T.add_mem (hb z hz) (hc z hz)
      algebraMap_mem' := fun r z hz ↦ by
        rw [show C (algebraMap k (⨂[k] _ : Fin N, Free I k) r) =
            algebraMap k (PowerSeries (⨂[k] _ : Fin N, Free I k)) r from
            PowerSeries.algebraMap_apply.symm, AlgHom.commutes, Module.algebraMap_end_apply]
        exact HAdic.smul_mem_ideal T r hz }
  have hS : ∀ b, b ∈ S := by
    intro b
    have hgen : LegMerge.legSubalgebra k (Free I k) (Finset.univ : Finset (Fin N)) ≤ S := by
      refine Algebra.adjoin_le ?_
      simp only [Set.iUnion_subset_iff, Set.range_subset_iff]
      intro i _ x z hz
      rw [← legSeries_C_apply]
      cases hi : side i
      · rw [actionSeries_leg_left d hinj hi]; exact T.mul_mem_left _ _ hz
      · rw [← HAdic.squareParameter_C (k := k) x, actionSeries_leg_right d hinj hi]
        exact T.mul_mem_right _ _ hz
    induction b using PiTensorProduct.induction_on with
    | smul_tprod c f =>
      exact Subalgebra.smul_mem _ (hgen (LegMerge.tprod_mem fun i hi ↦
        absurd (Finset.mem_univ i) hi)) c
    | add x y hx hy => exact add_mem hx hy
  have pres : ∀ v, ∀ z ∈ T, actionSeries d hinj v z ∈ T :=
    HAdic.apply_mem_of_apply_C_mem (actionSeries d hinj).toLinearMap
      (actionSeries_X_mul d hinj) hTN fun b ↦ hS b
  rcases huz with hu | hz
  swap
  · exact pres u z (hmem hz)
  let J : TwoSidedIdeal (PowerSeries (⨂[k] _ : Fin N, Free I k)) :=
    .mk' {v | ∀ z, actionSeries d hinj v z ∈ T}
      (fun z ↦ by simp [T.zero_mem]) (fun hx hy z ↦ by simpa using T.add_mem (hx z) (hy z))
      (fun hx z ↦ by simpa using T.neg_mem (hx z))
      (fun hy z ↦ by rw [map_mul, Module.End.mul_apply]; exact pres _ _ (hy z))
      (fun hx z ↦ by rw [map_mul, Module.End.mul_apply]; exact hx _)
  have hJ : TwoSidedIdeal.span (HAdic.squareParameter (k := k) ''
      {x | ∃ (i : Fin N) (r : _), Rel d D.a r ∧ legSeries (k := k) i r = x} ∪
      {(X : PowerSeries (⨂[k] _ : Fin N, Free I k)) ^ L}) ≤ J := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro _ (⟨_, ⟨i, r, hr, rfl⟩, rfl⟩ | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
    · intro z
      rw [legSeries, ← HAdic.mapAlgHom_squareParameter]
      cases hi : side i
      · rw [← legSeries, actionSeries_leg_left d hinj hi, legSeries,
          HAdic.mapAlgHom_squareParameter]
        exact T.mul_mem_right _ _ (TwoSidedIdeal.subset_span (Or.inl ⟨_, ⟨σ i, r, hr, rfl⟩, rfl⟩))
      · rw [← legSeries, actionSeries_leg_right d hinj hi]
        exact T.mul_mem_left _ _ (hmem (squareParameter_legSeries_mem _
          (antipodeSeries_mem h.symmetric (fun i j hij ↦ D.a_nonpos hij)
            (HAdic.subset_closedSpan _ hr))))
    · intro z
      have hXi : ∀ i, actionSeries d hinj (X ^ i) z = X ^ i * z := fun i ↦ by
        induction i with
        | zero => simp
        | succ i ih => rw [pow_succ', actionSeries_X_mul, ih, ← mul_assoc, ← pow_succ']
      rw [hXi]
      exact T.mul_mem_right _ _ hTN
  have := hJ ((TwoSidedIdeal.mem_iInf _).1 hu L)
  rw [TwoSidedIdeal.mem_mk'] at this
  exact this z

/-- The operator of a series on a power. -/
def legActionEnd (u : PowerSeries (⨂[k] _ : Fin N, Free I k)) :
    Module.End (PowerSeries k) (RootPower D.a d M) where
  toFun := Quotient.lift (fun z ↦ rootMk D.a d M (actionSeries d hinj u z)) fun y z hyz ↦ by
    refine rootMk_eq_rootMk_iff.2 ?_
    rw [← map_sub]
    exact actionSeries_mem h hinj (Or.inr ((TwoSidedIdeal.rel_iff _ _ _).1 hyz))
  map_add' x y := by
    obtain ⟨v, rfl⟩ := rootMk_surjective (a := D.a) (d := d) x
    obtain ⟨v', rfl⟩ := rootMk_surjective (a := D.a) (d := d) y
    change rootMk D.a d M (actionSeries d hinj u (v + v')) = _
    rw [map_add, map_add]
    rfl
  map_smul' r x := by
    obtain ⟨v, rfl⟩ := rootMk_surjective (a := D.a) (d := d) x
    rw [Algebra.smul_def, algebraMap_rootPower, ← map_mul]
    change rootMk D.a d M (actionSeries d hinj u (scalarSeries r * v)) =
      r • rootMk D.a d M (actionSeries d hinj u v)
    rw [Algebra.smul_def, algebraMap_rootPower, ← map_mul,
      ← actionSeries_scalarSeries d hinj r v, ← Module.End.mul_apply, ← map_mul,
      ← (scalarSeries_commute r u).eq, map_mul, Module.End.mul_apply, actionSeries_scalarSeries]

theorem legActionEnd_rootMk (u : PowerSeries (⨂[k] _ : Fin N, Free I k))
    (z : PowerSeries (⨂[k] _ : Fin M, Free I k)) :
    legActionEnd h hinj u (rootMk D.a d M z) = rootMk D.a d M (actionSeries d hinj u z) := rfl

/-- The `N`-th power acting on the `M`-th: the leg `i` by multiplication from the left in the leg
`σ i`, or from the right there with the antipode, according to `side i`. -/
def legAction : RootPower D.a d N →ₐ[PowerSeries k]
    Module.End (PowerSeries k) (RootPower D.a d M) :=
  let f : RootPower D.a d N →+* Module.End (PowerSeries k) (RootPower D.a d M) :=
    (rootRelationIdeal D.a d N).ringCon.lift
      { toFun := legActionEnd h hinj
        map_one' := LinearMap.ext fun x ↦ by
          obtain ⟨v, rfl⟩ := rootMk_surjective (a := D.a) (d := d) x
          rw [legActionEnd_rootMk, map_one]
          rfl
        map_mul' := fun u v ↦ LinearMap.ext fun x ↦ by
          obtain ⟨z, rfl⟩ := rootMk_surjective (a := D.a) (d := d) x
          rw [legActionEnd_rootMk, map_mul, Module.End.mul_apply]
          rfl
        map_zero' := LinearMap.ext fun x ↦ by
          obtain ⟨v, rfl⟩ := rootMk_surjective (a := D.a) (d := d) x
          rw [legActionEnd_rootMk, map_zero, LinearMap.zero_apply, map_zero]
          rfl
        map_add' := fun u v ↦ LinearMap.ext fun x ↦ by
          obtain ⟨z, rfl⟩ := rootMk_surjective (a := D.a) (d := d) x
          rw [legActionEnd_rootMk, map_add, LinearMap.add_apply, map_add]
          rfl }
      fun u v huv ↦ LinearMap.ext fun x ↦ by
        obtain ⟨z, rfl⟩ := rootMk_surjective (a := D.a) (d := d) x
        refine rootMk_eq_rootMk_iff.2 ?_
        rw [← LinearMap.sub_apply, ← map_sub (actionSeries d hinj)]
        exact actionSeries_mem h hinj (Or.inl ((TwoSidedIdeal.rel_iff _ _ _).1 huv))
  { f with
    commutes' := fun r ↦ LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := rootMk_surjective (a := D.a) (d := d) x
      change rootMk D.a d M (actionSeries d hinj (scalarSeries r) z) = r • rootMk D.a d M z
      rw [actionSeries_scalarSeries, map_mul, Algebra.smul_def, algebraMap_rootPower] }

theorem legAction_rootMk (u : PowerSeries (⨂[k] _ : Fin N, Free I k))
    (z : PowerSeries (⨂[k] _ : Fin M, Free I k)) :
    legAction h hinj (rootMk D.a d N u) (rootMk D.a d M z) =
      rootMk D.a d M (actionSeries d hinj u z) := rfl

/-- A left leg multiplies from the left. -/
theorem legAction_rootLeg_left {i : Fin N} (hi : side i = false) (x : FormalQuantumGroup D.a d)
    (z : RootPower D.a d M) :
    legAction h hinj (rootLeg D.a d i x) z = rootLeg D.a d (σ i) x * z := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) x
  obtain ⟨v, rfl⟩ := rootMk_surjective (a := D.a) (d := d) z
  change legAction h hinj (rootLeg D.a d i (FormalQuantumGroup.mk D.a d u)) _ =
    rootLeg D.a d (σ i) (FormalQuantumGroup.mk D.a d u) * _
  rw [rootLeg_mk, rootLeg_mk, legAction_rootMk, legSeries, ← HAdic.mapAlgHom_squareParameter,
    ← legSeries, actionSeries_leg_left d hinj hi, legSeries, HAdic.mapAlgHom_squareParameter,
    map_mul]

/-- A right leg multiplies from the right with the antipode. -/
theorem legAction_rootLeg_right {i : Fin N} (hi : side i = true) (u : PowerSeries (Free I k))
    (z : RootPower D.a d M) :
    legAction h hinj (rootLeg D.a d i (FormalQuantumGroup.mk D.a d u)) z =
      z * rootLeg D.a d (σ i) (FormalQuantumGroup.mk D.a d (antipodeSeries d u).unop) := by
  obtain ⟨v, rfl⟩ := rootMk_surjective (a := D.a) (d := d) z
  rw [rootLeg_mk, rootLeg_mk, legAction_rootMk, legSeries, ← HAdic.mapAlgHom_squareParameter,
    ← legSeries, actionSeries_leg_right d hinj hi, map_mul]

end Descent

end Canon.FormalQuantumGroup

end
