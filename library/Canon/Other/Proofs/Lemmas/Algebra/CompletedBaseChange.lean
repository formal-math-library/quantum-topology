import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtend

/-!
# Change of coefficients in completed tensor powers

A ring map `g : A → A'` over a map `f : k → k'` of coefficients induces ring maps of the tensor
powers, the left one over `k` and the right one over `k'`, and, in each degree, of the series over
them. They commute with continuous extensions and with the maps of tensor powers.

## Main definitions

* `Canon.tensorPowerChange`: the map of tensor powers over a map of coefficients.

## Main results

* `Canon.tensorPower_ringHom_ext`: maps out of a tensor power are determined by the legs.
* `Canon.HAdic.map_extend`: changes of coefficients commute with continuous extensions.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon

variable {k k' : Type*} [CommRing k] [CommRing k'] {f : k →+* k'} {A A' : Type*} [Ring A]
  [Algebra k A] [Ring A'] [Algebra k' A'] {n : ℕ}

/-- Two ring maps out of a tensor power agree if they agree on the scalars and on every leg. -/
theorem tensorPower_ringHom_ext {B : Type*} [Ring B] [Algebra k' B]
    {F G : (⨂[k] _ : Fin n, A) →+* B}
    (hF : ∀ r, F (algebraMap k _ r) = algebraMap k' B (f r))
    (hG : ∀ r, G (algebraMap k _ r) = algebraMap k' B (f r))
    (h : ∀ i x, F (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ A) i x) =
      G (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ A) i x)) : F = G := by
  let _ : Algebra k B :=
    ((algebraMap k' B).comp f).toAlgebra' fun r x ↦ Algebra.commutes (f r) x
  let F' : (⨂[k] _ : Fin n, A) →ₐ[k] B := { F with commutes' := hF }
  let G' : (⨂[k] _ : Fin n, A) →ₐ[k] B := { G with commutes' := hG }
  have e : F' = G' := PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext (h i)
  exact RingHom.ext fun x ↦ DFunLike.congr_fun e x

omit [CommRing k'] [Ring A'] [Algebra k' A'] in
/-- A pure tensor is the ordered product of its factors in their legs. -/
theorem tprod_eq_prod_single (z : Fin n → A) : PiTensorProduct.tprod k z =
    (List.ofFn fun i ↦ PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ A) i
      (z i)).prod := by
  have e : tensorPowerLift
      (fun i ↦ PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ A) i)
      (fun _ _ h _ _ ↦ commute_singleAlgHom h _ _) = AlgHom.id k _ :=
    PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ tensorPowerLift_single _
      (fun _ _ h _ _ ↦ commute_singleAlgHom h _ _) i x
  simpa [tensorPowerLift, -PiTensorProduct.singleAlgHom_apply] using
    (DFunLike.congr_fun e (PiTensorProduct.tprod k z)).symm

variable (g : A →+* A') (hg : ∀ r, g (algebraMap k A r) = algebraMap k' A' (f r))

/-- The map of tensor powers induced by a map `g` over a map `f` of coefficients. -/
def tensorPowerChange (n : ℕ) : (⨂[k] _ : Fin n, A) →+* ⨂[k'] _ : Fin n, A' :=
  letI : Algebra k (⨂[k'] _ : Fin n, A') :=
    ((algebraMap k' (⨂[k'] _ : Fin n, A')).comp f).toAlgebra' fun r x ↦
      Algebra.commutes (f r) x
  (tensorPowerLift (k := k)
    (fun i ↦
      { toRingHom :=
          (PiTensorProduct.singleAlgHom (R := k') (A := fun _ : Fin n ↦ A') i).toRingHom.comp g
        commutes' := fun r ↦
          (congrArg (PiTensorProduct.singleAlgHom (R := k') (A := fun _ : Fin n ↦ A') i)
            (hg r)).trans (AlgHom.commutes _ _) })
    fun _ _ hij _ _ ↦ commute_singleAlgHom hij _ _).toRingHom

@[simp]
theorem tensorPowerChange_single (i : Fin n) (x : A) :
    tensorPowerChange g hg n (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ A) i x) =
      PiTensorProduct.singleAlgHom (R := k') (A := fun _ : Fin n ↦ A') i (g x) :=
  let _ : Algebra k (⨂[k'] _ : Fin n, A') :=
    ((algebraMap k' (⨂[k'] _ : Fin n, A')).comp f).toAlgebra' fun r x ↦
      Algebra.commutes (f r) x
  tensorPowerLift_single (k := k) _ _ i x

theorem tensorPowerChange_algebraMap (r : k) :
    tensorPowerChange g hg n (algebraMap k _ r) = algebraMap k' _ (f r) := by
  let _ : Algebra k (⨂[k'] _ : Fin n, A') :=
    ((algebraMap k' (⨂[k'] _ : Fin n, A')).comp f).toAlgebra' fun r x ↦
      Algebra.commutes (f r) x
  exact AlgHom.commutes (tensorPowerLift (k := k) _ _) r

theorem tensorPowerChange_smul (r : k) (x : ⨂[k] _ : Fin n, A) :
    tensorPowerChange g hg n (r • x) = f r • tensorPowerChange g hg n x := by
  rw [Algebra.smul_def, map_mul, tensorPowerChange_algebraMap, Algebra.smul_def]

/-- Changes of coefficients commute with placing legs. -/
theorem tensorPowerChange_placeLegs {m : ℕ} (σ : Fin m ↪ Fin n) (x : ⨂[k] _ : Fin m, A) :
    tensorPowerChange g hg n (placeLegs σ x) = placeLegs σ (tensorPowerChange g hg m x) := by
  refine DFunLike.congr_fun (tensorPower_ringHom_ext (f := f)
    (F := (tensorPowerChange g hg n).comp (placeLegs σ).toRingHom)
    (G := (placeLegs (k := k') σ).toRingHom.comp (tensorPowerChange g hg m))
    (fun r ↦ ?_) (fun r ↦ ?_) fun i y ↦ ?_) x
  · exact (congrArg _ (AlgHom.commutes (placeLegs σ) r)).trans (tensorPowerChange_algebraMap g hg r)
  · exact (congrArg _ (tensorPowerChange_algebraMap g hg r)).trans (AlgHom.commutes (placeLegs σ) _)
  · simp [-PiTensorProduct.singleAlgHom_apply, placeLegs]

/-- Changes of coefficients commute with the inclusions of the legs in series. -/
theorem map_tensorPowerChange_legSeries (i : Fin n) (u : PowerSeries A) :
    PowerSeries.map (tensorPowerChange g hg n) (legSeries (k := k) i u) =
      legSeries (k := k') i (PowerSeries.map g u) := by
  refine PowerSeries.ext fun N ↦ ?_
  simp [-PiTensorProduct.singleAlgHom_apply, legSeries, mapAlgHom_apply]

namespace HAdic

/-- Changes of coefficients commute with continuous extensions. -/
theorem map_extend {B B' : Type*} [Ring B] [Algebra k B] [Ring B'] [Algebra k' B'] (gA : A →+* A')
    (gB : B →+* B') {φ : A →ₐ[k] PowerSeries B} {φ' : A' →ₐ[k'] PowerSeries B'}
    (h : ∀ x, PowerSeries.map gB (φ x) = φ' (gA x)) (u : PowerSeries A) :
    PowerSeries.map gB (extend φ u) = extend φ' (PowerSeries.map gA u) := by
  refine PowerSeries.ext fun N ↦ ?_
  simp only [coeff_map, coeff_extend, map_sum, ← h]

variable {B B' : Type*} [Ring B] [Ring B'] {S : Set (PowerSeries B)} {T : Set (PowerSeries B')}

/-- A map in each degree which sends generators into a closed span sends the closed span into
it. -/
theorem map_mem_closedSpan_of_forall (G : B →+* B')
    (hS : ∀ x ∈ S, PowerSeries.map G x ∈ closedSpan T) {x : PowerSeries B}
    (hx : x ∈ closedSpan S) : PowerSeries.map G x ∈ closedSpan T := by
  refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_
  have h : TwoSidedIdeal.span (S ∪ {PowerSeries.X ^ N}) ≤
      TwoSidedIdeal.comap (PowerSeries.map G) (TwoSidedIdeal.span (T ∪ {PowerSeries.X ^ N})) := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro y (hy | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
    · exact (TwoSidedIdeal.mem_iInf _).1 (hS y hy) N
    · rw [map_pow, PowerSeries.map_X]
      exact TwoSidedIdeal.subset_span (Or.inr rfl)
  exact (TwoSidedIdeal.mem_comap _).1 (h ((TwoSidedIdeal.mem_iInf _).1 hx N))

end HAdic

end Canon

end
