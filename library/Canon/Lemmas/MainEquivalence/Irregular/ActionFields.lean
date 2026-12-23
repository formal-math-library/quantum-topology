/-
The vector fields of an action of a group on an affine scheme and their lifts.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBracket
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.ComoduleAction
import Canon.Lemmas.MainEquivalence.Scaling.SmoothScaling
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.SmoothPowers

/-!
# The fields of an action

Let a group `G = Spec H` act on `Z = Spec R`. Each vector of the Lie algebra of `G` gives a field on
`Z`, which the action `G × Z → Z` lifts to a field on `G`. The action makes `G × Z` isomorphic to
`G × Z` over `G`, so each field on `Z` has a lift to `G × Z` that is tangent to `Z`. Near each point
of `Z` this lift is a combination of the coordinate fields.

## Main definitions

* `Derivation.toOperator`: derivations as differential operators.
* `HopfAlgebra.PointDerivation.translationOperator`: right translations of functions on `G × U`.
* `RightComodule.IsAlgebraCoaction.field`: the field of a vector of the Lie algebra.
* `RightComodule.IsAlgebraCoaction.pull`, `chartPull`: functions on `Z` as functions on `G × Z`, and
  on `G × U` for an open set `U` of `Z`.

## Main results

* `RightComodule.IsAlgebraCoaction.exists_equiv`: `G × Z` over `Z` through the action.
* `RightComodule.IsAlgebraCoaction.exists_sum_chartPull`: lifts of fields.
-/

noncomputable section

open scoped TensorProduct
open HopfAlgebra DerivedGeometry
open HopfAlgebra.PointDerivation (leftInvariant toForm toForm_mul)

universe u

/-- A derivation as a differential operator. -/
def Derivation.toOperator {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) : differentialOperators k R :=
  ⟨(D : R →ₗ[k] R), 1, Derivation.isDifferentialOperatorLE_one D⟩

namespace HopfAlgebra.PointDerivation

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] (B : Type*) [CommRing B]
  [Algebra k B]

/-- The right translations of functions on a product with a group. -/
def translationOperator : PointDerivation k H →ₗ[k] differentialOperators k (H ⊗[k] B) where
  toFun ξ := ((leftInvariant ξ).onFirstFactor (B := B)).toOperator
  map_add' ξ ζ := Subtype.ext (TensorProduct.ext' fun h b => by
    have h1 := leftInvariant_smul_add 1 ξ ζ h
    rw [one_smul, one_smul] at h1
    exact (congrArg (· ⊗ₜ[k] b) h1).trans (TensorProduct.add_tmul _ _ _))
  map_smul' c ξ := Subtype.ext (TensorProduct.ext' fun h b => by
    have h0 : leftInvariant (0 : PointDerivation k H) h = 0 := by
      simp [PointDerivation.leftInvariant_apply]
    have h1 := leftInvariant_smul_add c ξ 0 h
    rw [add_zero, h0, add_zero] at h1
    exact (congrArg (· ⊗ₜ[k] b) h1).trans (TensorProduct.smul_tmul' _ _ _).symm)

/-- Commutators of right translations. -/
theorem translationOperator_lie (ξ ζ : PointDerivation k H) : translationOperator B ⁅ξ, ζ⁆ =
    translationOperator B ξ * translationOperator B ζ -
      translationOperator B ζ * translationOperator B ξ :=
  Subtype.ext (TensorProduct.ext' fun h b =>
    (congrArg (· ⊗ₜ[k] b) (leftInvariant_lie ξ ζ h)).trans (TensorProduct.sub_tmul _ _ _))

end HopfAlgebra.PointDerivation

/-- A derivation of a product of two schemes over the first one, in coordinates of the second. -/
theorem DerivedGeometry.CoordinateSystem.derivation_tensor_eq_sum {k H B : Type*} [CommRing k]
    [CommRing H] [Algebra k H] [CommRing B] [Algebra k B] {n : ℕ} (c : CoordinateSystem k B (Fin n))
    {w : Derivation k (H ⊗[k] B) (H ⊗[k] B)} (hw : ∀ h, w (h ⊗ₜ 1) = 0) (z : H ⊗[k] B) :
    w z = ∑ j, w (1 ⊗ₜ c.coord j) * (c.deriv j).onSecondFactor z := by
  let _ : Algebra B (H ⊗[k] B) := Algebra.TensorProduct.rightAlgebra
  have h1 (b : B) : w (1 ⊗ₜ b) = ∑ j, w (1 ⊗ₜ c.coord j) * (1 ⊗ₜ c.deriv j b) := by
    let d : Derivation k B (H ⊗[k] B) := w.compAlgebraMap B
    have h := congrArg d.liftKaehlerDifferential (c.basis.sum_repr (KaehlerDifferential.D k B b))
    rw [map_sum, d.liftKaehlerDifferential_comp_D] at h
    refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_smul, c.basis_apply, d.liftKaehlerDifferential_comp_D, mul_comm]
    exact Algebra.smul_def _ _
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy]
  | tmul h b =>
    have h2 : h ⊗ₜ[k] b = (h ⊗ₜ 1) * (1 ⊗ₜ b) := by simp
    rw [h2, w.leibniz, hw, smul_zero, add_zero, h1, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h2, mul_left_comm]
    exact congrArg (w (1 ⊗ₜ c.coord j) * ·) ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
      (by rw [mul_one, one_mul]; rfl))

namespace RightComodule.IsAlgebraCoaction

variable {k H R : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {P : RightComodule k H R} (hP : P.IsAlgebraCoaction)

/-- The field of a vector of the Lie algebra: `r ↦ (id ⊗ ξ) (coact r)`. -/
def field (ξ : PointDerivation k H) : Derivation k R R :=
  Derivation.mk' (P.infinitesimal (toForm k H ξ)) fun a b => by
    rw [hP.infinitesimal_mul (toForm_mul ξ), smul_eq_mul, smul_eq_mul]
    ring

theorem field_apply (ξ : PointDerivation k H) (r : R) :
    hP.field ξ r = TensorProduct.rid k R ((toForm k H ξ).lTensor R (P.coact r)) :=
  rfl

/-- The pullback of functions along the action, as functions of a group element and a point. -/
def pull : R →ₐ[k] H ⊗[k] R :=
  (Algebra.TensorProduct.comm k R H).toAlgHom.comp hP.algHom

theorem pull_apply (r : R) : hP.pull r = TensorProduct.comm k R H (P.coact r) :=
  rfl

/-- Fields and right translations. -/
theorem pull_field (ξ : PointDerivation k H) (r : R) :
    hP.pull (hP.field ξ r) = (leftInvariant ξ).toLinearMap.rTensor R (hP.pull r) := by
  have h := P.coact_convAction (WithConv.toConv (toForm k H ξ)) r
  have h1 : P.convAction (WithConv.toConv (toForm k H ξ)) r = hP.field ξ r := rfl
  have h2 : formTranslate k H (WithConv.toConv (toForm k H ξ)) =
      (leftInvariant ξ).toLinearMap := rfl
  rw [h1, h2] at h
  rw [pull_apply, h, pull_apply]
  induction P.coact r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The unit of the group acts trivially. -/
theorem counit_pull (r : R) :
    TensorProduct.lid k R ((Coalgebra.counit (R := k) (A := H)).rTensor R (hP.pull r)) = r := by
  refine Eq.trans ?_ (P.rid_lTensor_counit_coact r)
  rw [pull_apply]
  induction P.coact r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

omit hP in
/-- Iterated pullbacks, contracted by a map that inverts the comultiplication. -/
theorem comm_lTensor_coact {m : H ⊗[k] H →ₗ[k] H}
    (hm : m ∘ₗ Coalgebra.comul (R := k) = Algebra.linearMap k H ∘ₗ Coalgebra.counit) (r : R) :
    TensorProduct.comm k R H (m.lTensor R (TensorProduct.assoc k R H H
      (P.coact.rTensor H (P.coact r)))) = 1 ⊗ₜ r := by
  rw [P.assoc_rTensor_coact, ← LinearMap.lTensor_comp_apply, hm, LinearMap.lTensor_comp_apply]
  have h : ∀ z : R ⊗[k] k, TensorProduct.comm k R H ((Algebra.linearMap k H).lTensor R z) =
      1 ⊗ₜ TensorProduct.rid k R z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Algebra.algebraMap_eq_smul_one]
    | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.tmul_add]
  rw [h, P.rid_lTensor_counit_coact]

/-- **The functions on the product of the group and the space** are generated freely by the
functions on the group and the pullbacks along the action. -/
theorem exists_equiv : ∃ e : H ⊗[k] R ≃ₐ[H] H ⊗[k] R, ∀ r, e (1 ⊗ₜ r) = hP.pull r := by
  let S : H →ₐ[k] H := antipodeAlgHom k H
  let q : R →ₐ[k] H ⊗[k] R := (Algebra.TensorProduct.map S (AlgHom.id k R)).comp hP.pull
  let f : H ⊗[k] R →ₐ[H] H ⊗[k] R :=
    Algebra.TensorProduct.lift (Algebra.ofId H _) hP.pull fun _ _ => Commute.all _ _
  let g : H ⊗[k] R →ₐ[H] H ⊗[k] R :=
    Algebra.TensorProduct.lift (Algebra.ofId H _) q fun _ _ => Commute.all _ _
  have hf (h : H) (r : R) : f (h ⊗ₜ r) = (h ⊗ₜ 1) * hP.pull r := by simp [f, Algebra.ofId_apply]
  have hg (h : H) (r : R) : g (h ⊗ₜ r) = (h ⊗ₜ 1) * q r := by simp [g, Algebra.ofId_apply]
  have h1 (r : R) : g (hP.pull r) = 1 ⊗ₜ r := by
    refine Eq.trans ?_ (comm_lTensor_coact (P := P) (m := LinearMap.mul' k H ∘ₗ
      S.toLinearMap.rTensor H) HopfAlgebra.mul_antipode_rTensor_comul r)
    rw [pull_apply]
    induction P.coact r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a h =>
      rw [TensorProduct.comm_tmul, hg]
      change (h ⊗ₜ 1) * Algebra.TensorProduct.map S (AlgHom.id k R)
        (TensorProduct.comm k R H (P.coact a)) = _
      rw [LinearMap.rTensor_tmul]
      induction P.coact a using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, hx, hy, TensorProduct.add_tmul]
      | tmul b c => simp [mul_comm h]
  have h2 (r : R) : f (q r) = 1 ⊗ₜ r := by
    refine Eq.trans ?_ (comm_lTensor_coact (P := P) (m := LinearMap.mul' k H ∘ₗ
      S.toLinearMap.lTensor H) HopfAlgebra.mul_antipode_lTensor_comul r)
    change f (Algebra.TensorProduct.map S (AlgHom.id k R)
      (TensorProduct.comm k R H (P.coact r))) = _
    induction P.coact r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a h =>
      rw [TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul, hf]
      change (S h ⊗ₜ 1) * TensorProduct.comm k R H (P.coact a) = _
      rw [LinearMap.rTensor_tmul]
      induction P.coact a using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, hx, hy, TensorProduct.add_tmul]
      | tmul b c => simp [mul_comm (S h)]
  have hf1 (r : R) : f (1 ⊗ₜ r) = hP.pull r := by rw [hf, ← Algebra.TensorProduct.one_def, one_mul]
  have hg1 (r : R) : g (1 ⊗ₜ r) = q r := by rw [hg, ← Algebra.TensorProduct.one_def, one_mul]
  exact ⟨AlgEquiv.ofAlgHom f g
    (Algebra.TensorProduct.ext (by ext) (AlgHom.ext fun r => (congrArg f (hg1 r)).trans (h2 r)))
    (Algebra.TensorProduct.ext (by ext) (AlgHom.ext fun r => (congrArg g (hf1 r)).trans (h1 r))),
    hf1⟩

section Chart

variable (B : Type*) [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]

/-- The pullback of functions along the action on an open set of the space. -/
def chartPull : R →ₐ[k] H ⊗[k] B :=
  (Algebra.TensorProduct.map (AlgHom.id k H) (IsScalarTower.toAlgHom k R B)).comp hP.pull

/-- Fields and right translations on an open set. -/
theorem onFirstFactor_chartPull (ξ : PointDerivation k H) (r : R) :
    (leftInvariant ξ).onFirstFactor (hP.chartPull B r) = hP.chartPull B (hP.field ξ r) := by
  refine Eq.trans ?_ (congrArg (Algebra.TensorProduct.map (AlgHom.id k H)
    (IsScalarTower.toAlgHom k R B)) (hP.pull_field ξ r)).symm
  change (leftInvariant ξ).toLinearMap.rTensor B (Algebra.TensorProduct.map (AlgHom.id k H)
    (IsScalarTower.toAlgHom k R B) (hP.pull r)) = _
  induction hP.pull r using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul h b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The unit of the group acts trivially on an open set. -/
theorem counit_chartPull (r : R) : Algebra.TensorProduct.lid k B (Algebra.TensorProduct.map
    (Bialgebra.counitAlgHom k H) (AlgHom.id k B) (hP.chartPull B r)) = algebraMap R B r := by
  refine Eq.trans ?_ (congrArg (algebraMap R B) (hP.counit_pull r))
  change Algebra.TensorProduct.lid k B (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H)
    (AlgHom.id k B) (Algebra.TensorProduct.map (AlgHom.id k H) (IsScalarTower.toAlgHom k R B)
      (hP.pull r))) = _
  induction hP.pull r using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul h b => simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

end Chart

end RightComodule.IsAlgebraCoaction

namespace RightComodule.IsAlgebraCoaction

variable {k H R B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {P : RightComodule k H R} (hP : P.IsAlgebraCoaction) [CommRing B] [Algebra k B] [Algebra R B]
  [IsScalarTower k R B]

/-- **Lifts of fields** along the action, in coordinates on an open set of the space. -/
theorem exists_sum_chartPull (g : R) [IsLocalization.Away g B] {n : ℕ}
    (c : CoordinateSystem k B (Fin n)) (D : Derivation k R R) : ∃ s : Fin n → H ⊗[k] B, ∀ r,
      ∑ j, s j * (c.deriv j).onSecondFactor (hP.chartPull B r) = hP.chartPull B (D r) := by
  obtain ⟨e, he⟩ := hP.exists_equiv
  let ι := Algebra.TensorProduct.map (AlgHom.id k H) (IsScalarTower.toAlgHom k R B)
  let _ : Algebra (H ⊗[k] R) (H ⊗[k] B) := ι.toRingHom.toAlgebra
  have : IsScalarTower k (H ⊗[k] R) (H ⊗[k] B) := .of_algebraMap_eq fun x => (ι.commutes x).symm
  have : IsScalarTower H (H ⊗[k] R) (H ⊗[k] B) := .of_algebraMap_eq fun x => by
    change x ⊗ₜ 1 = ι (x ⊗ₜ 1)
    simp [ι]
  have := IsLocalization.tensorProduct_tensorProduct_right k H (Submonoid.powers g) B (by
    ext r
    change ι (1 ⊗ₜ r) = 1 ⊗ₜ algebraMap R B r
    simp [ι])
  have : Algebra.FormallySmooth (H ⊗[k] R) (H ⊗[k] B) :=
    Algebra.FormallySmooth.of_isLocalization
      ((Submonoid.powers g).map (Algebra.TensorProduct.includeRight (R := k) (A := H)))
  obtain ⟨w, hw⟩ := SatakeTheory.exists_derivation_algebraMap (B := H ⊗[k] B)
    (D.onSecondFactor.conj (e.restrictScalars k))
  have hw' (t : H ⊗[k] R) : w (ι t) = ι (e (D.onSecondFactor (e.symm t))) := hw t
  refine ⟨fun j => w (1 ⊗ₜ c.coord j), fun r => ?_⟩
  rw [← c.derivation_tensor_eq_sum fun h => ?_]
  · refine (hw' (hP.pull r)).trans ?_
    rw [← he, e.symm_apply_apply]
    exact (congrArg (fun x => ι (e x)) (LinearMap.lTensor_tmul _ _ _ _)).trans
      (congrArg ι (he _))
  · have h1 : e.symm (h ⊗ₜ 1) = h ⊗ₜ 1 := e.symm.commutes h
    have h2 : w (ι (h ⊗ₜ 1)) = 0 := by
      rw [hw', h1]
      exact (congrArg (fun x => ι (e (h ⊗ₜ x))) D.map_one_eq_zero).trans (by simp)
    simpa [ι] using h2

end RightComodule.IsAlgebraCoaction
