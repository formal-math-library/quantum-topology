import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AntipodeSquare
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanElements
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.CommutatorTwoLegs
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Membership
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Upsilon
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistedRMatrix

/-!
# The beads normalise the tensor powers of the core subalgebra

The antipode in both legs reverses the products of the square and fixes the R-matrix, and the
square of the antipode is a conjugation by a group-like element of the core. So when conjugation
by the two beads seen from a leg takes the core in that leg into the square of the core, the
beads normalise every tensor power of the core.

## Main definitions

* `Canon.FormalQuantumGroup.rootAntipodeBoth`: the antipode in both legs of the square.

## Main statements

* `Canon.FormalQuantumGroup.rootAntipodeBoth_rootRMatrix`: `(S ⊗ S) R = R`.
* `Canon.FormalQuantumGroup.rootAntipode_rootAntipode`: `S² = Ad g`.
* `Canon.FormalQuantumGroup.IsStandardData.conj_legBead_mem`: the beads normalise the core powers.
* `Canon.FormalQuantumGroup.IsStandardData.conj_singleLeg_mem_of_expansion`: one leg.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*}

/-- Additive maps of series turning `ℏ` into `ℏ²` that agree on constants agree. -/
theorem addMonoidHom_ext_sq {A B : Type*} [Ring A] [Ring B]
    {f g : PowerSeries B →+ PowerSeries A} (hf : ∀ v, f (X * v) = X ^ 2 * f v)
    (hg : ∀ v, g (X * v) = X ^ 2 * g v) (h : ∀ b, f (C b) = g (C b)) : f = g := by
  refine AddMonoidHom.ext fun v ↦ PowerSeries.ext fun j ↦ ?_
  induction j using Nat.strong_induction_on generalizing v with
  | _ j ih =>
    rw [v.eq_X_mul_shift_add_const, map_add f, map_add g, map_add, map_add, hf, hg, h,
      coeff_X_pow_mul', coeff_X_pow_mul']
    split_ifs with hj
    · rw [ih (j - 2) (by omega)]
    · rfl

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → kˣ} {w : List I}
  (h : IsStandardData D d w)

/-- The antipode in both legs of the square. -/
def rootAntipodeBoth : RootPower D.a d 2 →ₗ[PowerSeries k] RootPower D.a d 2 :=
  (legAction h (σ := id) (side := fun _ ↦ true) fun _ _ hij ↦ Or.inl hij).toLinearMap.flip 1

/-- The antipode of a pure pair. -/
theorem rootAntipodeBoth_pair (x y : RootPower D.a d 1) :
    rootAntipodeBoth h
        (rootPlace D.a d (singleLeg 0) x * rootPlace D.a d (singleLeg 1) y) =
      rootPlace D.a d (singleLeg 0) (rootAntipode h x) *
        rootPlace D.a d (singleLeg 1) (rootAntipode h y) := by
  rw [rootAntipodeBoth, LinearMap.flip_apply, AlgHom.toLinearMap_apply, map_mul,
    Module.End.mul_apply, legAction_singleLeg_right h _ (i := (1 : Fin 2)) rfl,
    legAction_singleLeg_right h _ (i := (0 : Fin 2)) rfl, one_mul]
  exact (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _).eq

theorem rootAntipode_one : rootAntipode h 1 = 1 := by
  simp [rootAntipode]

theorem rootAntipodeBoth_singleLeg (x : RootPower D.a d 1) :
    rootAntipodeBoth h (rootPlace D.a d (singleLeg 0) x) =
      rootPlace D.a d (singleLeg 0) (rootAntipode h x) := by
  simpa [rootAntipode_one] using rootAntipodeBoth_pair h x 1

/-- The antipode in both legs reverses products. -/
theorem rootAntipodeBoth_mul (a b : RootPower D.a d 2) :
    rootAntipodeBoth h (a * b) = rootAntipodeBoth h b * rootAntipodeBoth h a := by
  set act := legAction h (σ := id) (side := fun _ : Fin 2 ↦ true) fun _ _ hij ↦ Or.inl hij
  have key : ∀ a z, act a z = z * rootAntipodeBoth h a := fun a z ↦ by
    refine LinearMap.congr_fun (linearMap_ext_pair (F := act.toLinearMap.flip z)
      (G := LinearMap.mulLeft (PowerSeries k) z ∘ₗ rootAntipodeBoth h) fun x y ↦ ?_) a
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, rootAntipodeBoth_pair,
      LinearMap.flip_apply, AlgHom.toLinearMap_apply, map_mul, Module.End.mul_apply,
      legAction_singleLeg_right h _ (i := (1 : Fin 2)) rfl,
      legAction_singleLeg_right h _ (i := (0 : Fin 2)) rfl, mul_assoc]
    exact congrArg _
      (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _).eq
  change act (a * b) 1 = _
  rw [map_mul, Module.End.mul_apply]
  exact key a _

/-- The antipode in both legs commutes with their exchange. -/
theorem rootAntipodeBoth_flip (z : RootPower D.a d 2) :
    rootAntipodeBoth h (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) z) =
      rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) (rootAntipodeBoth h z) := by
  refine LinearMap.congr_fun (linearMap_ext_pair (F := rootAntipodeBoth h ∘ₗ
      (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toLinearMap)
    (G := (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toLinearMap ∘ₗ
      rootAntipodeBoth h) fun x y ↦ ?_) z
  have h0 : (singleLeg (0 : Fin 2)).trans (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) =
      singleLeg 1 :=
    Function.Embedding.ext fun _ ↦ rfl
  have h1 : (singleLeg (1 : Fin 2)).trans (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) =
      singleLeg 0 :=
    Function.Embedding.ext fun _ ↦ rfl
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, rootPlace_rootPlace, h0, h1,
    rootAntipodeBoth_pair]
  rw [(commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) x y).eq,
    rootAntipodeBoth_pair]
  exact (commute_rootPlace (show singleLeg (0 : Fin 2) 0 ≠ singleLeg 1 0 by decide) _ _).eq

/-- The antipode in both legs of a series in `ℏ`. -/
theorem rootAntipodeBoth_rootMk (v : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    rootAntipodeBoth h (rootMk D.a d 2 (HAdic.squareParameter (k := k) v)) =
      rootMk D.a d 2 (HAdic.squareParameter (k := k) (antipodeBoth d v)) := by
  have hid : ∀ i j : Fin 2, i ≠ j → id i ≠ id j ∨ (fun _ ↦ true) i ≠ (fun _ : Fin 2 ↦ true) j :=
    fun _ _ hij ↦ Or.inl hij
  rw [rootAntipodeBoth, LinearMap.flip_apply, AlgHom.toLinearMap_apply,
    ← map_one (rootMk D.a d 2), legAction_rootMk]
  congr 1
  let f : PowerSeries (⨂[k] _ : Fin 2, Free I k) →+ PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
    AddMonoidHom.mk' (fun v ↦ actionSeries d hid (HAdic.squareParameter (k := k) v) 1)
      fun v v' ↦ by simp only [map_add, LinearMap.add_apply]
  let g : PowerSeries (⨂[k] _ : Fin 2, Free I k) →+ PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
    AddMonoidHom.mk' (fun v ↦ HAdic.squareParameter (k := k) (antipodeBoth d v))
      fun v v' ↦ by simp only [antipodeBoth, map_add, LinearMap.add_apply]
  have hsq : ∀ v : PowerSeries (⨂[k] _ : Fin 2, Free I k),
      HAdic.squareParameter (k := k) (X * v) = X ^ 2 * HAdic.squareParameter (k := k) v :=
    fun v ↦ by
    have := HAdic.squareParameter_X_pow (k := k) (A := ⨂[k] _ : Fin 2, Free I k) 1
    rw [pow_one, mul_one] at this
    rw [map_mul, this]
  refine DFunLike.congr_fun (addMonoidHom_ext_sq (f := f) (g := g) (fun v ↦ ?_) (fun v ↦ ?_)
    fun b ↦ ?_) v
  · simp only [f, AddMonoidHom.mk'_apply, hsq, pow_two, mul_assoc, actionSeries_X_mul]
  · change HAdic.squareParameter (k := k) (antipodeBoth d (X * v)) =
      X ^ 2 * HAdic.squareParameter (k := k) (antipodeBoth d v)
    rw [← hsq, antipodeBoth, map_mul HAdic.leg13, show HAdic.leg13 (k := k)
      (X : PowerSeries (⨂[k] _ : Fin 2, Free I k)) = X from mapAlgHom_X _, cubeRight_X_mul]
    rfl
  induction b using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add, map_add f, map_add g, hx, hy]
  | smul_tprod c t =>
    have key : f (C (PiTensorProduct.tprod k t)) = g (C (PiTensorProduct.tprod k t)) := by
      change actionSeries d hid (HAdic.squareParameter (k := k) (C (PiTensorProduct.tprod k t))) 1 =
        HAdic.squareParameter (k := k) (antipodeBoth d (C (PiTensorProduct.tprod k t)))
      rw [C_tprod_two, antipodeBoth_legs, map_mul (HAdic.squareParameter (k := k)),
        map_mul (actionSeries d hid), Module.End.mul_apply]
      have e : ∀ (i : Fin 2) (u : PowerSeries (Free I k)),
          HAdic.squareParameter (k := k) (legSeries i u) =
            legSeries i (HAdic.squareParameter (k := k) u) := fun i u ↦
        (HAdic.mapAlgHom_squareParameter _ _).symm
      rw [e 1 (C (t 1)), e 0 (C (t 0)),
        actionSeries_leg_right d hid (i := (1 : Fin 2)) rfl,
        actionSeries_leg_right d hid (i := (0 : Fin 2)) rfl, one_mul, ← map_mul]
      refine congrArg _ (HAdic.commute_of_coeff fun i j ↦ ?_).eq
      simpa [legSeries, mapAlgHom_apply, -PiTensorProduct.singleAlgHom_apply] using
        (commute_inLeg (I := I) (k := k) _ _).symm
    change actionSeries d hid (HAdic.squareParameter (k := k) _) 1 =
      HAdic.squareParameter (k := k)
        (cubeRight d (commute_inLeg (I := I) (k := k)) (HAdic.leg13 _) 1) at key ⊢
    rw [← smul_constant, map_smul, map_smul, LinearMap.smul_apply, map_smul, map_smul,
      LinearMap.smul_apply, map_smul, key]

/-- `(S ⊗ S) R = R`. -/
theorem rootAntipodeBoth_rootRMatrix :
    rootAntipodeBoth h (rootRMatrix h : RootPower D.a d 2) = rootRMatrix h := by
  rw [coe_rootRMatrix, rootAntipodeBoth_rootMk, ← sub_eq_zero, ← map_sub, ← map_sub]
  exact (congrArg (toRootPower D.a d 2) ((RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 (by
    rw [sub_zero]
    exact antipodeBoth_sub_mem h.isFiniteType (isStandardRMatrix_rMatrixSeries h))))).trans
    (map_zero _)

/-- The antipode in both legs fixes the inverse of a unit that it fixes. -/
theorem rootAntipodeBoth_inv {B : (RootPower D.a d 2)ˣ}
    (hB : rootAntipodeBoth h (B : RootPower D.a d 2) = B) :
    rootAntipodeBoth h (↑B⁻¹ : RootPower D.a d 2) = ↑B⁻¹ := by
  have e := rootAntipodeBoth_mul h (↑B⁻¹ : RootPower D.a d 2) B
  rw [Units.inv_mul, hB,
    show rootAntipodeBoth h (1 : RootPower D.a d 2) = 1 by simp [rootAntipodeBoth]] at e
  exact (Units.eq_inv_of_mul_eq_one_left e.symm : rootAntipodeBoth h (↑B⁻¹ : RootPower D.a d 2) = _)

/-- The antipode in both legs fixes the two beads seen from a leg. -/
theorem rootAntipodeBoth_bead₁ (b : Bool) :
    rootAntipodeBoth h (bead₁ h (0 : Fin 2) 1 b : RootPower D.a d 2) =
      (bead₁ h (0 : Fin 2) 1 b : RootPower D.a d 2) := by
  cases b
  · refine rootAntipodeBoth_inv h ?_
    rw [coe_legBead_of_ne h (show (1 : Fin 2) ≠ 0 by decide), rootAntipodeBoth_flip,
      rootAntipodeBoth_rootRMatrix]
  · change rootAntipodeBoth h (legBead h (0 : Fin 2) 1 : RootPower D.a d 2) =
      legBead h (0 : Fin 2) 1
    rw [coe_legBead_of_ne h (show (0 : Fin 2) ≠ 1 by decide),
      show pairLeg (show (0 : Fin 2) ≠ 1 by decide) = Function.Embedding.refl _ by
        ext i; fin_cases i <;> rfl,
      show rootPlace D.a d (Function.Embedding.refl (Fin 2)) = AlgHom.id _ _ from
        rootPower_algHom_ext fun i x ↦ by rw [rootPlace_rootLeg]; rfl]
    exact rootAntipodeBoth_rootRMatrix h

/-- The antipode of `U_√ℏ` squares to the conjugation by the balanced element. -/
theorem rootAntipode_rootAntipode (x : RootPower D.a d 1) :
    rootAntipode h (rootAntipode h x) =
      rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d (balancedSeries D d w 1)) * x *
        rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1))) := by
  refine LinearMap.congr_fun (rootPower_linearMap_ext (L := rootAntipode h ∘ₗ rootAntipode h)
    (L' := LinearMap.mulRight (PowerSeries k) _ ∘ₗ LinearMap.mulLeft (PowerSeries k) _)
    fun b ↦ ?_) x
  induction b using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_tprod c f =>
    rw [← smul_constant, map_smul, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
    congr 1
    rw [rootMk_C_tprod, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    have hS : ∀ u : PowerSeries (Free I k),
        rootAntipode h (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d u)) =
          rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d (antipodeSeries d u).unop) := fun u ↦ by
      rw [rootAntipode, LinearMap.flip_apply, AlgHom.toLinearMap_apply,
        legAction_rootLeg_right h _ (i := (0 : Fin 1)) rfl, one_mul]
      rfl
    rw [hS, hS, mk_antipode_antipode d D h.isFiniteType h.isLongestWord h.symmetric, map_mul,
      map_mul, map_mul, map_mul]

namespace IsStandardData

variable (hmul : ∀ x ∈ coreTensorPower D d w h 1, ∀ y ∈ coreTensorPower D d w h 1,
    x * y ∈ coreTensorPower D d w h 1)
  (hS : ∀ x ∈ coreTensorPower D d w h 1, rootAntipode h x ∈ coreTensorPower D d w h 1)

include hmul hS in
/-- The antipode maps the core subalgebra onto itself. -/
theorem exists_rootAntipode_eq {x : RootPower D.a d 1} (hx : x ∈ coreTensorPower D d w h 1) :
    ∃ y ∈ coreTensorPower D d w h 1, rootAntipode h y = x := by
  set g : ℤ → RootPower D.a d 1 := fun e ↦
    rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d (balancedSeries D d w e))
  have hg : ∀ e, g e ∈ coreTensorPower D d w h 1 := h.rootLeg_balancedSeries_mem hmul 0
  have hgg : g 1 * g (-1) = 1 := by
    have he : ∀ e, FormalQuantumGroup.mk D.a d (balancedSeries D d w e) =
        FormalQuantumGroup.K D.a d ((-e) • ∑ r : Fin w.length, D.wordRoot w r) := fun e ↦ by
      rw [FormalQuantumGroup.K, balancedSeries]
      refine congrArg (FormalQuantumGroup.mk D.a d) (congrArg (expSeries (k := k)) ?_)
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Finset.mul_sum, neg_mul]
    simp only [g]
    rw [← map_mul, he, he, K_mul_K, ← add_smul]
    simp [K_zero_eq_one]
  refine ⟨rootAntipode h (g (-1) * x * g 1), hS _ (hmul _ (hmul _ (hg _) _ hx) _ (hg _)), ?_⟩
  rw [rootAntipode_rootAntipode]
  change g 1 * (g (-1) * x * g 1) * g (-1) = x
  simp only [mul_assoc, hgg, mul_one]
  rw [← mul_assoc, hgg, one_mul]

include hmul hS in
/-- The square of the core is stable under the antipode in both legs. -/
theorem rootAntipodeBoth_mem {x : RootPower D.a d 2} (hx : x ∈ coreTensorPower D d w h 2) :
    rootAntipodeBoth h x ∈ coreTensorPower D d w h 2 := by
  refine h.map_mem_coreTensorPower (rootAntipodeBoth h) (fun J ↦ ?_) hx
  rw [h.coreTensorBasis_two, rootAntipodeBoth_pair]
  exact h.mul_mem_coreTensorPower hmul
    (h.singleLeg_mem h.one_mem_coreSubalgebra _ (hS _ (h.coreTensorBasis_mem_coreTensorPower _)))
    (h.singleLeg_mem h.one_mem_coreSubalgebra _ (hS _ (h.coreTensorBasis_mem_coreTensorPower _)))

variable (hfirst : ∀ b, ∀ x ∈ coreTensorPower D d w h 1,
    (bead₁ h (0 : Fin 2) 1 b : RootPower D.a d 2) * rootPlace D.a d (singleLeg 0) x *
      (↑(bead₁ h (0 : Fin 2) 1 b)⁻¹ : RootPower D.a d 2) ∈ coreTensorPower D d w h 2)

include hmul hS hfirst in
/-- Conjugation by a bead seen from a leg or by its inverse takes that leg of the core into the
core. -/
theorem conj_bead₁_singleLeg_mem {N : ℕ} {p q : Fin N} (hpq : p ≠ q) (b : Bool)
    {x : RootPower D.a d 1} (hx : x ∈ coreTensorPower D d w h 1) :
    (bead₁ h p q b : RootPower D.a d N) * rootPlace D.a d (singleLeg p) x *
          (↑(bead₁ h p q b)⁻¹ : RootPower D.a d N) ∈ coreTensorPower D d w h N ∧
      (↑(bead₁ h p q b)⁻¹ : RootPower D.a d N) * rootPlace D.a d (singleLeg p) x *
          (bead₁ h p q b : RootPower D.a d N) ∈ coreTensorPower D d w h N := by
  obtain ⟨y, hy, rfl⟩ := h.exists_rootAntipode_eq hmul hS hx
  have h2 := h.rootAntipodeBoth_mem hmul hS (hfirst b y hy)
  rw [rootAntipodeBoth_mul, rootAntipodeBoth_mul,
    rootAntipodeBoth_inv h (rootAntipodeBoth_bead₁ h b), rootAntipodeBoth_bead₁,
    rootAntipodeBoth_singleLeg, ← mul_assoc] at h2
  have h1 := hfirst b _ (hS y hy)
  have e : ∀ v : (RootPower D.a d 2)ˣ,
      rootPlace D.a d (pairLeg hpq) (v : RootPower D.a d 2) =
        (Units.map (rootPlace D.a d (pairLeg hpq)).toMonoidHom v : (RootPower D.a d N)ˣ) :=
    fun _ ↦ rfl
  constructor
  · have := h.rootPlace_mem h.one_mem_coreSubalgebra hmul (pairLeg hpq) h1
    rwa [map_mul, map_mul, e, e, map_inv, map_rootPlace_bead₁, pairLeg_zero, pairLeg_one,
      rootPlace_rootPlace, show (singleLeg (0 : Fin 2)).trans (pairLeg hpq) = singleLeg p from
        Function.Embedding.ext fun _ ↦ rfl] at this
  · have := h.rootPlace_mem h.one_mem_coreSubalgebra hmul (pairLeg hpq) h2
    rwa [map_mul, map_mul, e, e, map_inv, map_rootPlace_bead₁, pairLeg_zero, pairLeg_one,
      rootPlace_rootPlace, show (singleLeg (0 : Fin 2)).trans (pairLeg hpq) = singleLeg p from
        Function.Embedding.ext fun _ ↦ rfl] at this

include hmul hS hfirst in
/-- The beads normalise the tensor powers of the core subalgebra, when the ribbon element is
central. -/
theorem conj_legBead_mem
    (hcentral : ∀ (n : ℕ) (a : Fin n) (x : RootPower D.a d n),
      Commute (legBead h a a : RootPower D.a d n) x)
    (n : ℕ) (a b : Fin n) {x : RootPower D.a d n} (hx : x ∈ coreTensorPower D d w h n) :
    (legBead h a b : RootPower D.a d n) * x * (↑(legBead h a b)⁻¹ : RootPower D.a d n) ∈
        coreTensorPower D d w h n ∧
      (↑(legBead h a b)⁻¹ : RootPower D.a d n) * x * (legBead h a b : RootPower D.a d n) ∈
        coreTensorPower D d w h n := by
  by_cases hab : a = b
  · subst hab
    have hc := hcentral n a x
    rw [hc.eq, mul_assoc, Units.mul_inv, mul_one, mul_assoc, ← hc.eq, ← mul_assoc, Units.inv_mul,
      one_mul]
    exact ⟨hx, hx⟩
  set U := legBead h a b
  have hleg : ∀ (i : Fin n) (y : RootPower D.a d 1), y ∈ coreTensorPower D d w h 1 →
      (U : RootPower D.a d n) * rootPlace D.a d (singleLeg i) y * (↑U⁻¹ : RootPower D.a d n) ∈
          coreTensorPower D d w h n ∧
        (↑U⁻¹ : RootPower D.a d n) * rootPlace D.a d (singleLeg i) y * (U : RootPower D.a d n) ∈
          coreTensorPower D d w h n := fun i y hy ↦ by
    rcases eq_or_ne i a with rfl | hia
    · exact h.conj_bead₁_singleLeg_mem hmul hS hfirst hab true hy
    rcases eq_or_ne i b with rfl | hib
    · have := h.conj_bead₁_singleLeg_mem hmul hS hfirst (Ne.symm hab) false hy
      simp only [bead₁, Bool.false_eq_true, if_false, inv_inv] at this
      exact this.symm
    · have hdisj : Disjoint ({a, b} : Finset (Fin n)) {i} := by simp [hia, hib]
      have hy' : rootPlace D.a d (singleLeg i) y ∈ legSupp D.a d {i} :=
        legSupp_mono (fun j hj ↦ by simpa [eq_comm] using hj) (rootPlace_mem_legSupp _ y)
      have hm := h.singleLeg_mem h.one_mem_coreSubalgebra i hy
      rw [(commute_of_mem_legSupp hdisj (legBead_mem h a b).1 hy').eq, mul_assoc, Units.mul_inv,
        mul_one, (commute_of_mem_legSupp hdisj (legBead_mem h a b).2 hy').eq, mul_assoc,
        Units.inv_mul, mul_one]
      exact ⟨hm, hm⟩
  have conjprod : ∀ (V : (RootPower D.a d n)ˣ),
      (∀ (i : Fin n) (y : RootPower D.a d 1), y ∈ coreTensorPower D d w h 1 →
        (V : RootPower D.a d n) * rootPlace D.a d (singleLeg i) y *
          (↑V⁻¹ : RootPower D.a d n) ∈ coreTensorPower D d w h n) →
      (V : RootPower D.a d n) * x * (↑V⁻¹ : RootPower D.a d n) ∈ coreTensorPower D d w h n := by
    intro V hV
    refine h.map_mem_coreTensorPower (LinearMap.mulRight (PowerSeries k)
      (↑V⁻¹ : RootPower D.a d n) ∘ₗ LinearMap.mulLeft (PowerSeries k) (V : RootPower D.a d n))
      (fun J ↦ ?_) hx
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      h.coreTensorBasis_eq_prod, List.ofFn_eq_map]
    induction List.finRange n with
    | nil => simpa using h.one_mem_coreTensorPower h.one_mem_coreSubalgebra
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons]
      have := h.mul_mem_coreTensorPower hmul
        (hV i _ (h.coreTensorBasis_mem_coreTensorPower fun _ : Fin 1 ↦ J i)) ih
      simpa [mul_assoc] using this
  refine ⟨conjprod U fun i y hy ↦ (hleg i y hy).1, ?_⟩
  have := conjprod U⁻¹ fun i y hy ↦ by simpa using (hleg i y hy).2
  simpa using this

include hmul in
/-- An expansion of conjugation by the adjoint action, decaying in the other leg, takes the core
in the first leg into the square of the core, when the core is stable under the adjoint action. -/
theorem conj_singleLeg_mem_of_expansion
    (had : ∀ u, ∀ x ∈ coreTensorPower D d w h 1,
      sandwichLeg h (0 : Fin 1) (h.rootComul u) x ∈ coreTensorPower D d w h 1)
    {ι : Type*} {e : ι → ℕ} {u v : ι → RootPower D.a d 1} (he : ∀ N, {i | e i < N}.Finite)
    (hv : ∀ i, (X : PowerSeries k) ^ e i • v i ∈ coreTensorPower D d w h 1)
    {x : RootPower D.a d 1} (hx : x ∈ coreTensorPower D d w h 1) {z : RootPower D.a d 2}
    (hz : HasAdicSum (X : PowerSeries k)
      (fun i ↦ (X : PowerSeries k) ^ (2 * e i) •
        (rootPlace D.a d (singleLeg 0) (sandwichLeg h (0 : Fin 1) (h.rootComul (u i)) x) *
          rootPlace D.a d (singleLeg 1) (v i))) z) :
    z ∈ coreTensorPower D d w h 2 := by
  refine h.mem_coreTensorPower_of_hasAdicSum (c := fun i ↦ (X : PowerSeries k) ^ e i)
    (g := fun i ↦ rootPlace D.a d (singleLeg 0) (sandwichLeg h (0 : Fin 1) (h.rootComul (u i)) x) *
      rootPlace D.a d (singleLeg 1) ((X : PowerSeries k) ^ e i • v i))
    (fun N ↦ (he N).subset fun i hi ↦ not_le.1 fun hle ↦ hi
      ⟨X ^ (e i - N), by rw [smul_eq_mul, ← pow_add, Nat.add_sub_cancel' hle]⟩) (fun i ↦ ?_) ?_
  · exact h.mul_mem_coreTensorPower hmul
      (h.singleLeg_mem h.one_mem_coreSubalgebra _ (had _ x hx))
      (h.singleLeg_mem h.one_mem_coreSubalgebra _ (hv i))
  · simpa only [map_smul, mul_smul_comm, smul_smul, ← pow_add, ← two_mul] using hz

end IsStandardData

end Canon.FormalQuantumGroup

end
