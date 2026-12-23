/-
The trace of the R-matrix word is the trace of the weight of the braid representation.
-/
import Canon.Lemmas.Lie.Cabling.TwistGroupLike
import Canon.Lemmas.PowerSeries.Contraction
import Canon.Lemmas.StrandChord.LieWeight.Braid
import Canon.Lemmas.StrandChord.LieWeight.TwistedBraidRep

/-!
# The trace along a braid

A representation turns the twisted braid representation into series of operators on the tensor
power of the module; a generator goes to the move of two factors following the R-matrix
(`StrandChord.operatorHom_twistedBraidRep_σ`).  For a group-like `x` the trace of the copies of
`x` times these operators is the trace of the iterated coproduct of `x` times the weight of the
braid times the move of its permutation (`StrandChord.trace_copiesProd_twistedBraidRep`).
-/

open scoped TensorProduct
open SemidirectProduct Braid Braid.BraidGroup UniversalEnvelopingAlgebra

noncomputable section

namespace StrandChord

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g] {V : Type*}
  [AddCommGroup V] [Module k V] (η : UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k V)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operators of the invertible series over the tensor power, coefficient by coefficient. -/
def seriesEndU : (PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g))ˣ →*
    (PowerSeries (Module.End k (⨂[k] (_ : ι), V)))ˣ :=
  Units.map (PowerSeries.map (tensorEnd (ι := ι) η).toRingHom).toMonoidHom

/-- The moves of the factors as invertible constant series of operators. -/
def seriesPermU : Equiv.Perm ι →* (PowerSeries (Module.End k (⨂[k] (_ : ι), V)))ˣ :=
  ((PowerSeries.C (R := Module.End k (⨂[k] (_ : ι), V))).toMonoidHom.comp permEnd).toHomUnits

/-- The operators and the moves give a representation of the series with the permutations. -/
def operatorHom :
    (PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g))ˣ
        ⋊[seriesPermAut k g ι] Equiv.Perm ι →*
      (PowerSeries (Module.End k (⨂[k] (_ : ι), V)))ˣ :=
  SemidirectProduct.lift (seriesEndU η) seriesPermU fun σ => MonoidHom.ext fun x => by
    show seriesEndU η (seriesPermAut k g ι σ x) =
      seriesPermU σ * seriesEndU η x * (seriesPermU σ)⁻¹
    rw [eq_mul_inv_iff_mul_eq]
    apply Units.ext
    show PowerSeries.map (tensorEnd η).toRingHom
        (PowerSeries.map (pull k g fun c => some (σ.symm c)).toRingHom x.val) *
        PowerSeries.C (permEnd σ) =
      PowerSeries.C (permEnd σ) * PowerSeries.map (tensorEnd η).toRingHom x.val
    ext1 d
    rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
      PowerSeries.coeff_map, PowerSeries.coeff_map]
    show tensorEnd η (pull k g (fun c => some (σ.symm c)) (PowerSeries.coeff d x.val)) *
      permEnd σ = _
    rw [pull_perm_apply]
    exact (permEnd_mul_tensorEnd η σ _).symm

/-- The representation on a series is the series of its operators. -/
theorem operatorHom_inl
    (x : (PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g))ˣ) :
    operatorHom η (inl x) = seriesEndU η x :=
  SemidirectProduct.lift_inl _ _ _ _

/-- The representation on a permutation is the move of the factors. -/
theorem operatorHom_inr (σ : Equiv.Perm ι) :
    operatorHom η (inr σ : (PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g))ˣ
      ⋊[seriesPermAut k g ι] Equiv.Perm ι) = seriesPermU σ :=
  SemidirectProduct.lift_inr _ _ _ _

/-- Traces of series of operators do not see conjugation. -/
theorem trace_series_mul_comm (x y : PowerSeries (Module.End k V)) :
    PowerSeries.mapCoeffs (LinearMap.trace k V) (x * y) =
      PowerSeries.mapCoeffs (LinearMap.trace k V) (y * x) := by
  ext d
  simp only [PowerSeries.mapCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_mul, map_sum]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ => LinearMap.trace_mul_comm k _ _

omit [Fintype ι] [DecidableEq ι] in
/-- A constant that commutes with the operators of the tensor power commutes with the series of
such operators. -/
theorem commute_C_map_tensorEnd {Q : Module.End k (⨂[k] (_ : ι), V)}
    (hQ : ∀ y, Commute Q (tensorEnd η y))
    (z : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)) :
    Commute (PowerSeries.C Q) (PowerSeries.map (tensorEnd η).toRingHom z) :=
  PowerSeries.ext fun d => by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_map]
    exact (hQ _).eq

variable {d : ℕ} {b : Fin d → g}
  (hx : Raw.IsInvariantFamily k fun a => UniversalEnvelopingAlgebra.ι k (b a))
  [Algebra ℚ k] {Φ : CompletedChordAlgebra k (Fin 3)}

/-- The operator of a generator is the move of two factors following the R-matrix. -/
theorem operatorHom_twistedBraidRep_σ (h : IsAssociator k Φ)
    {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    (hΦ : ∀ m, PowerSeries.coeff m (CompletedChordAlgebra.lieWeightSeries k hx Φ) ∈
      invariants k g 3)
    (ht : ∀ z : g, ⁅z, ∑ a, b a ⊗ₜ[k] b a⁆ = 0)
    (hJ : twistedAssociator k g F⁻¹ (CompletedChordAlgebra.lieWeightSeries k hx Φ) = 1)
    (R : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hR : R.val = PowerSeries.map
        (pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom F.val *
      expHalf k g (∑ a, b a ⊗ₜ[k] b a) * (F⁻¹).val)
    (n : ℕ) (i : Fin (n - 1)) :
    operatorHom η (twistedBraidRep hx h F n (σ i)) =
      seriesPermU (adjSwap n i) * seriesEndU η (seriesPullU k g (BraidRep.pair n i.val) R) := by
  rw [twistedBraidRep_σ hx h hΦ ht hJ R hR n i, map_mul]
  exact congrArg₂ (· * ·) (SemidirectProduct.lift_inr _ _ _ _)
    (SemidirectProduct.lift_inl _ _ _ _)

/-- **The trace along a braid.**  For a group-like `x` the trace of the copies of `x` times the
twisted representation of a braid is the trace of the coproduct of `x` times the weight of the
braid times the move of its permutation, also against an operator
`Q` that commutes with the operators of the tensor power. -/
theorem trace_mul_copiesProd_twistedBraidRep (h : IsAssociator k Φ)
    {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    {x : (PowerSeries (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g))ˣ}
    (hε : seriesPullU k g (fun a : Fin 0 => a.elim0) x = 1)
    (hΔ : F * seriesPullU k g (fun _ : Fin 2 => some (0 : Fin 1)) x * F⁻¹ =
      seriesPullU k g (![some 0, none] : Fin 2 → Option (Fin 1)) x *
        seriesPullU k g (![none, some 0] : Fin 2 → Option (Fin 1)) x)
    (n : ℕ) (β : BraidGroup n) (Q : Module.End k (⨂[k] (_ : Fin n), V))
    (hQ : ∀ y, Commute Q (tensorEnd η y)) :
    PowerSeries.mapCoeffs (LinearMap.trace k (⨂[k] (_ : Fin n), V))
        (PowerSeries.C Q * (PowerSeries.map (tensorEnd η).toRingHom (copiesProd k g x n n).val *
          (operatorHom η (twistedBraidRep hx h F n β)).val)) =
      PowerSeries.mapCoeffs (LinearMap.trace k (⨂[k] (_ : Fin n), V))
        (PowerSeries.C Q * (PowerSeries.map (tensorEnd η).toRingHom
            (PowerSeries.map (pull k g (fun _ : Fin n => some (0 : Fin 1))).toRingHom x.val) *
          CompletedChordAlgebra.weightOperator hx η (braidRep h n β))) := by
  set G := twistPower k g F n n
  set X := seriesPullU k g (fun _ : Fin n => some (0 : Fin 1)) x
  have hbelow : below n n = fun _ : Fin n => some (0 : Fin 1) := funext fun c => if_pos c.isLt
  have hK : copiesProd k g x n n = G * X * G⁻¹ := by
    rw [← conj_twistPower_groupLike hε hΔ n n, hbelow]
  have hop : seriesEndU η (copiesProd k g x n n) *
      operatorHom η (twistedBraidRep hx h F n β) =
      seriesEndU η G * (seriesEndU η (X * lieWeightU hx (braidRep h n β).left) *
        seriesPermU (toPerm n β)) * (seriesEndU η G)⁻¹ := by
    have key : ∀ {H : Type _} [Group H] (a y w p : H),
        a * y * a⁻¹ * (a * (w * p) * a⁻¹) = a * (y * w * p) * a⁻¹ := fun a y w p => by group
    rw [twistedBraidRep_apply, hK, map_mul (operatorHom η), map_mul (operatorHom η),
      map_mul (operatorHom η), map_inv (operatorHom η), operatorHom_inl, operatorHom_inl,
      operatorHom_inr, map_mul (seriesEndU η), map_mul (seriesEndU η), map_inv (seriesEndU η),
      map_mul (seriesEndU η)]
    exact key _ _ _ _
  have hv := congrArg (fun z => PowerSeries.mapCoeffs
    (LinearMap.trace k (⨂[k] (_ : Fin n), V)) (PowerSeries.C Q * Units.val z)) hop
  simp only [Units.val_mul] at hv
  have hQG : Commute (PowerSeries.C Q) (seriesEndU η G).val := commute_C_map_tensorEnd η hQ G.val
  rw [← mul_assoc (PowerSeries.C Q) _ (seriesEndU η G)⁻¹.val,
    ← mul_assoc (PowerSeries.C Q) (seriesEndU η G).val, hQG.eq, mul_assoc (seriesEndU η G).val,
    trace_series_mul_comm _ (seriesEndU η G)⁻¹.val, Units.inv_mul_cancel_left] at hv
  rw [CompletedChordAlgebra.weightOperator_apply,
    show (braidRep h n β).right = toPerm n β from right_braidRepOfPair _ n β]
  refine hv.trans ?_
  simp only [map_mul, Units.val_mul, ← mul_assoc]
  rfl

/-- **The trace along a braid.**  For a group-like `x` the trace of the copies of `x` times the
twisted representation of a braid is the trace of the coproduct of `x` times the weight of the
braid times the move of its permutation. -/
theorem trace_copiesProd_twistedBraidRep (h : IsAssociator k Φ)
    {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    {x : (PowerSeries (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g))ˣ}
    (hε : seriesPullU k g (fun a : Fin 0 => a.elim0) x = 1)
    (hΔ : F * seriesPullU k g (fun _ : Fin 2 => some (0 : Fin 1)) x * F⁻¹ =
      seriesPullU k g (![some 0, none] : Fin 2 → Option (Fin 1)) x *
        seriesPullU k g (![none, some 0] : Fin 2 → Option (Fin 1)) x)
    (n : ℕ) (β : BraidGroup n) :
    PowerSeries.mapCoeffs (LinearMap.trace k (⨂[k] (_ : Fin n), V))
        (PowerSeries.map (tensorEnd η).toRingHom (copiesProd k g x n n).val *
          (operatorHom η (twistedBraidRep hx h F n β)).val) =
      PowerSeries.mapCoeffs (LinearMap.trace k (⨂[k] (_ : Fin n), V))
        (PowerSeries.map (tensorEnd η).toRingHom
            (PowerSeries.map (pull k g (fun _ : Fin n => some (0 : Fin 1))).toRingHom x.val) *
          CompletedChordAlgebra.weightOperator hx η (braidRep h n β)) := by
  simpa using trace_mul_copiesProd_twistedBraidRep η hx h hε hΔ n β 1 fun _ => Commute.one_left _

end StrandChord

end
