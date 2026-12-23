import Canon.Algebra.Lie.Bialgebra.Quantization.RMatrix
import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.Lemmas.Quantization.SeriesAntipode
import Canon.Lemmas.Quantization.TensorPair
import Canon.Lemmas.Quantization.TwistAxioms
import Canon.Lemmas.Lie.LegPair
import Canon.Lemmas.Lie.QuasiHopfTwist

/-!
# The quasitriangular QUE algebra of a twist

Let `t` be a symmetric invariant tensor of `g`, `Φ` an associator of `(g, t)` and `G` an
invertible series of `U ⊗ U`, `U = U(g)`, with constant term `1`, sent to `1` by the counits,
whose twist sends `Φ` to `1`.  Then `U⟦h⟧` with its multiplication, the coproduct
`a ↦ G Δ(a) G⁻¹` and the series `R = G₂₁ exp(h t / 2) G⁻¹` is a quasitriangular QUE algebra in
coefficients.  When the term of index `1` of `R` is `r`, it quantises the cobracket `x ↦ ⁅x, r⁆`.

## Main definitions

* `UniversalEnvelopingAlgebra.twistComulSeries`: the coefficients of `a ↦ G Δ(a) G⁻¹`.

## Main results

* `UniversalEnvelopingAlgebra.exists_queAlgebra_of_twist`: the quasitriangular QUE algebra.
-/

open scoped TensorProduct
open TensorProduct (assoc lid rid tensorTensorTensorComm)
open FormalLinearMap (seriesComp seriesTensor seriesConst)
open PowerSeries (coeff)

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace FormalLinearMap

variable {k : Type*} [CommRing k] {V W X : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [AddCommGroup X] [Module k X]

/-- The sequence of maps out of `k` of a sequence of elements. -/
def seriesElement (x : ℕ → V) : ℕ → k →ₗ[k] V :=
  fun n => LinearMap.toSpanSingleton k V (x n)

/-- A single linear map applied to a sequence of elements. -/
theorem seriesConst_seriesComp_seriesElement (f : V →ₗ[k] W) (x : ℕ → V) :
    seriesComp (seriesConst f) (seriesElement x) = seriesElement fun n => f (x n) := by
  rw [seriesConst_seriesComp]
  funext n
  exact LinearMap.ext_ring (by simp [seriesElement])

/-- A sequence of linear maps applied to a sequence of elements. -/
theorem seriesComp_seriesElement (f : ℕ → V →ₗ[k] W) (x : ℕ → V) :
    seriesComp f (seriesElement x) =
      seriesElement fun n => ∑ p ∈ Finset.antidiagonal n, f p.1 (x p.2) := by
  funext n
  exact LinearMap.ext_ring (by simp [seriesComp, seriesElement, LinearMap.sum_apply])

/-- The tensor product of two sequences of elements. -/
theorem seriesTensor_seriesElement (x : ℕ → V) (y : ℕ → W) :
    seriesComp (seriesTensor (seriesElement x) (seriesElement y))
        (seriesConst (TensorProduct.lid k k).symm.toLinearMap) =
      seriesElement fun n => ∑ p ∈ Finset.antidiagonal n, x p.1 ⊗ₜ[k] y p.2 := by
  rw [seriesComp_seriesConst]
  funext n
  exact LinearMap.ext_ring (by simp [seriesTensor, seriesElement])

/-- A multiplication of series by coefficients, on two sequences of elements. -/
theorem seriesConst_seriesComp_tensor_seriesElement {A : Type*} [Ring A] [Algebra k A]
    (M : A ⊗[k] A →ₗ[k] A) (hM : ∀ a b, M (a ⊗ₜ b) = a * b) (X Y : PowerSeries A) :
    seriesComp (seriesConst M) (seriesComp
        (seriesTensor (seriesElement fun n => coeff n X) (seriesElement fun n => coeff n Y))
        (seriesConst (TensorProduct.lid k k).symm.toLinearMap)) =
      seriesElement fun n => coeff n (X * Y) := by
  rw [seriesTensor_seriesElement, seriesConst_seriesComp_seriesElement]
  exact congrArg seriesElement (funext fun n => by simp [PowerSeries.coeff_mul, hM])

/-- A sequence of elements times a sequence of maps. -/
theorem seriesElement_seriesTensor_apply {A : Type*} [Ring A] [Algebra k A]
    (M : A ⊗[k] A →ₗ[k] A) (hM : ∀ a b, M (a ⊗ₜ b) = a * b) (x : ℕ → A) (f : ℕ → V →ₗ[k] A)
    (n : ℕ) (v : V) :
    seriesComp (seriesConst M) (seriesComp (seriesTensor (seriesElement x) f)
        (seriesConst (TensorProduct.lid k V).symm.toLinearMap)) n v =
      ∑ p ∈ Finset.antidiagonal n, x p.1 * f p.2 v := by
  rw [seriesComp_seriesConst, seriesConst_seriesComp]
  simp [seriesTensor, seriesElement, hM]

/-- A sequence of maps times a sequence of elements. -/
theorem seriesTensor_seriesElement_apply {A : Type*} [Ring A] [Algebra k A]
    (M : A ⊗[k] A →ₗ[k] A) (hM : ∀ a b, M (a ⊗ₜ b) = a * b) (x : ℕ → A) (f : ℕ → V →ₗ[k] A)
    (n : ℕ) (v : V) :
    seriesComp (seriesConst M) (seriesComp (seriesTensor f (seriesElement x))
        (seriesConst (TensorProduct.rid k V).symm.toLinearMap)) n v =
      ∑ p ∈ Finset.antidiagonal n, f p.1 v * x p.2 := by
  rw [seriesComp_seriesConst, seriesConst_seriesComp]
  simp [seriesTensor, seriesElement, hM]

end FormalLinearMap

namespace PowerSeries

/-- The coefficients of a series conjugated after a change of coefficients. -/
theorem coeff_mul_map_mul {A B : Type*} [Semiring A] [Semiring B] (φ : A →+* B)
    (P Q : PowerSeries B) (X : PowerSeries A) (n : ℕ) :
    coeff n (P * map φ X * Q) =
      ∑ p ∈ Finset.antidiagonal n, coeff p.1 (P * C (φ (coeff p.2 X)) * Q) := by
  have e : ∀ m y, coeff m (P * C y * Q) =
      ∑ q ∈ Finset.antidiagonal m, coeff q.1 P * y * coeff q.2 Q := fun m y => by
    rw [coeff_mul]
    simp only [coeff_mul_C]
  simp only [e]
  simp only [coeff_mul, coeff_map, Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨(x.2.1 + x.1.2, x.2.2), (x.2.1, x.1.2)⟩)
    (fun x => ⟨(x.2.1 + x.1.2, x.2.2), (x.2.1, x.1.2)⟩) ?_ ?_ ?_ ?_ ?_
  all_goals rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
  all_goals simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
  · exact ⟨by omega, trivial⟩
  · exact ⟨by omega, trivial⟩
  · obtain ⟨h1, h2⟩ := h
    subst h2
    rfl
  · obtain ⟨h1, h2⟩ := h
    subst h2
    rfl

/-- The term of index `1` of a product. -/
theorem coeff_one_mul' {A : Type*} [Semiring A] (P Q : PowerSeries A) :
    coeff 1 (P * Q) = coeff 1 P * constantCoeff Q + constantCoeff P * coeff 1 Q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [add_comm]

end PowerSeries

namespace UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

section Twist

variable (G : (PowerSeries
  (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g))ˣ)

/-- The algebra map `a ↦ G Δ(a) G⁻¹` from `U` to the series over `U ⊗ U`. -/
def twistComulHom : (UniversalEnvelopingAlgebra k g) →ₐ[k] PowerSeries (UniversalEnvelopingAlgebra
      k g ⊗[k] UniversalEnvelopingAlgebra k g) where
  toFun a := (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k
      g)) * PowerSeries.C (comulAlgHom k g a) *
    ((G⁻¹ : (PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g))
  map_one' := by rw [map_one, map_one, mul_one, Units.mul_inv]
  map_mul' a b := by simp only [map_mul, mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by rw [map_zero, map_zero, mul_zero, zero_mul]
  map_add' a b := by rw [map_add, map_add, mul_add, add_mul]
  commutes' r := by
    rw [AlgHom.commutes, ← PowerSeries.algebraMap_apply (R := k) (A := (UniversalEnvelopingAlgebra
        k g ⊗[k] UniversalEnvelopingAlgebra k g)),
      ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

/-- The value of `twistComulHom`. -/
theorem twistComulHom_apply (a : UniversalEnvelopingAlgebra k g) :
    twistComulHom G a = (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
        UniversalEnvelopingAlgebra k g)) * PowerSeries.C (comulAlgHom k g a) *
      ((G⁻¹ : (PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g))ˣ)
          : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) := rfl

/-- The coefficients of the coproduct `a ↦ G Δ(a) G⁻¹`. -/
def twistComulSeries (n : ℕ) : (UniversalEnvelopingAlgebra k g) →ₗ[k] (UniversalEnvelopingAlgebra
      k g ⊗[k] UniversalEnvelopingAlgebra k g) :=
  ((coeff n).restrictScalars k) ∘ₗ (twistComulHom G).toLinearMap

/-- The value of `twistComulSeries`. -/
theorem twistComulSeries_apply (n : ℕ) (a : UniversalEnvelopingAlgebra k g) :
    twistComulSeries G n a = coeff n (twistComulHom G a) := rfl

/-- The term of index `0` is the coproduct when `G` has constant term `1`. -/
theorem twistComulSeries_zero (hG : coeff 0 (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
      UniversalEnvelopingAlgebra k g)) = 1) :
    twistComulSeries G 0 = (comulAlgHom k g).toLinearMap := by
  refine LinearMap.ext fun a => ?_
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hG
  rw [twistComulSeries_apply, twistComulHom_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul, map_mul, hG, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one G hG, one_mul, mul_one]
  rfl

/-- An element of the third factor commutes with the first two factors. -/
theorem commute_leg12_assoc_one_tmul (u : (UniversalEnvelopingAlgebra k g ⊗[k]
      UniversalEnvelopingAlgebra k g)) (b : UniversalEnvelopingAlgebra k g) :
    Commute (leg12 k g u) (assoc k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k
        g) (UniversalEnvelopingAlgebra k g) ((1 : (UniversalEnvelopingAlgebra k g ⊗[k]
            UniversalEnvelopingAlgebra k g)) ⊗ₜ b)) := by
  have h : Commute (u ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g)) ((1 :
        (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) ⊗ₜ[k] b) := by
    simp [Commute, SemiconjBy]
  exact h.map (Algebra.TensorProduct.assoc k k k (UniversalEnvelopingAlgebra k g)
      (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).toAlgHom

/-- An element of the first factor commutes with the last two factors. -/
theorem commute_leg23_tmul_one (u : (UniversalEnvelopingAlgebra k g ⊗[k]
      UniversalEnvelopingAlgebra k g)) (a : UniversalEnvelopingAlgebra k g) :
    Commute (leg23 k g u) (a ⊗ₜ (1 : (UniversalEnvelopingAlgebra k g ⊗[k]
        UniversalEnvelopingAlgebra k g))) := by
  simp [leg23, Commute, SemiconjBy]

/-- Conjugation by `G₁₂` of `(Δ ⊗ id)(u)` is the twisted coproduct in the first factor. -/
theorem coeff_leg12_conj (u : (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k
      g)) (i : ℕ) :
    coeff i (PowerSeries.map (leg12 k g).toRingHom (G : PowerSeries (UniversalEnvelopingAlgebra k
        g ⊗[k] UniversalEnvelopingAlgebra k g)) *
        PowerSeries.C (comulLeft k g u) *
        PowerSeries.map (leg12 k g).toRingHom ((G⁻¹ : (PowerSeries (UniversalEnvelopingAlgebra k g
            ⊗[k] UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries (UniversalEnvelopingAlgebra k g
                ⊗[k] UniversalEnvelopingAlgebra k g))) =
      assoc k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g) (TensorProduct.map (twistComulSeries G i) LinearMap.id
              u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero, zero_mul]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | tmul a b =>
    have hmul : ∀ w : (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g), assoc
          k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
              (UniversalEnvelopingAlgebra k g) (w ⊗ₜ b) =
        leg12 k g w * assoc k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
            (UniversalEnvelopingAlgebra k g) ((1 : (UniversalEnvelopingAlgebra k g ⊗[k]
                UniversalEnvelopingAlgebra k g)) ⊗ₜ b) := fun w => by
      change (Algebra.TensorProduct.assoc k k k (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)) (w ⊗ₜ b) =
        (Algebra.TensorProduct.assoc k k k (UniversalEnvelopingAlgebra k g)
            (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)) (w ⊗ₜ 1) *
          (Algebra.TensorProduct.assoc k k k (UniversalEnvelopingAlgebra k g)
              (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)) ((1 :
                  (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) ⊗ₜ b)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hc : Commute (PowerSeries.C (assoc k (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g) ((1 :
              (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) ⊗ₜ b)))
        (PowerSeries.map (leg12 k g).toRingHom ((G⁻¹ : (PowerSeries (UniversalEnvelopingAlgebra k
            g ⊗[k] UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries (UniversalEnvelopingAlgebra k
                g ⊗[k] UniversalEnvelopingAlgebra k g))) :=
      PowerSeries.commute_C_iff_forall_coeff.mpr fun n => by
        rw [PowerSeries.coeff_map]
        exact (commute_leg12_assoc_one_tmul _ b).symm
    have hl : comulLeft k g (a ⊗ₜ b) =
        leg12 k g (comulAlgHom k g a) * assoc k (UniversalEnvelopingAlgebra k g)
            (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g) ((1 :
                (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) ⊗ₜ b) :=
                    hmul _
    rw [TensorProduct.map_tmul, LinearMap.id_apply, hmul, twistComulSeries_apply, hl,
      map_mul (PowerSeries.C (R := (UniversalEnvelopingAlgebra k g ⊗[k]
          (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)))),
      mul_assoc, mul_assoc, hc.eq, ← mul_assoc, ← mul_assoc, PowerSeries.coeff_mul_C]
    refine congrArg (· * _) ?_
    change _ = (leg12 k g).toRingHom (coeff i (twistComulHom G _))
    rw [← PowerSeries.coeff_map, twistComulHom_apply, map_mul (PowerSeries.map _),
      map_mul (PowerSeries.map _), PowerSeries.map_C]
    rfl

/-- Conjugation by `G₂₃` of `(id ⊗ Δ)(u)` is the twisted coproduct in the second factor. -/
theorem coeff_leg23_conj (u : (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k
      g)) (i : ℕ) :
    coeff i (PowerSeries.map (leg23 k g).toRingHom (G : PowerSeries (UniversalEnvelopingAlgebra k
        g ⊗[k] UniversalEnvelopingAlgebra k g)) *
        PowerSeries.C (comulRight k g u) *
        PowerSeries.map (leg23 k g).toRingHom ((G⁻¹ : (PowerSeries (UniversalEnvelopingAlgebra k g
            ⊗[k] UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries (UniversalEnvelopingAlgebra k g
                ⊗[k] UniversalEnvelopingAlgebra k g))) =
      TensorProduct.map LinearMap.id (twistComulSeries G i) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero, zero_mul]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | tmul a b =>
    have hmul : ∀ w : (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g), a
          ⊗ₜ[k] w = leg23 k g w * a ⊗ₜ (1 : (UniversalEnvelopingAlgebra k g ⊗[k]
              UniversalEnvelopingAlgebra k g)) := fun w => by
      simp [leg23]
    have hc : Commute (PowerSeries.C (a ⊗ₜ[k] (1 : (UniversalEnvelopingAlgebra k g ⊗[k]
          UniversalEnvelopingAlgebra k g))))
        (PowerSeries.map (leg23 k g).toRingHom ((G⁻¹ : (PowerSeries (UniversalEnvelopingAlgebra k
            g ⊗[k] UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries (UniversalEnvelopingAlgebra k
                g ⊗[k] UniversalEnvelopingAlgebra k g))) :=
      PowerSeries.commute_C_iff_forall_coeff.mpr fun n => by
        rw [PowerSeries.coeff_map]
        exact (commute_leg23_tmul_one _ a).symm
    have hl : comulRight k g (a ⊗ₜ b) = leg23 k g (comulAlgHom k g b) * a ⊗ₜ (1 :
          (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) :=
      hmul _
    rw [TensorProduct.map_tmul, LinearMap.id_apply, hmul, twistComulSeries_apply, hl,
      map_mul (PowerSeries.C (R := (UniversalEnvelopingAlgebra k g ⊗[k]
          (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)))),
      mul_assoc, mul_assoc, hc.eq, ← mul_assoc, ← mul_assoc, PowerSeries.coeff_mul_C]
    refine congrArg (· * _) ?_
    change _ = (leg23 k g).toRingHom (coeff i (twistComulHom G _))
    rw [← PowerSeries.coeff_map, twistComulHom_apply, map_mul (PowerSeries.map _),
      map_mul (PowerSeries.map _), PowerSeries.map_C]
    rfl

/-- The twisted coproduct applied in the first factor of every coefficient of a series. -/
theorem sum_assoc_map_twistComulSeries (X : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
      UniversalEnvelopingAlgebra k g)) (n : ℕ) :
    (∑ p ∈ Finset.antidiagonal n,
        assoc k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
            (UniversalEnvelopingAlgebra k g) (TensorProduct.map (twistComulSeries G p.1)
                LinearMap.id (coeff p.2 X))) =
      coeff n (PowerSeries.map (leg12 k g).toRingHom (G : PowerSeries (UniversalEnvelopingAlgebra
          k g ⊗[k] UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comulLeft k g).toRingHom X *
        PowerSeries.map (leg12 k g).toRingHom
          ((G⁻¹ : (PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k
              g))ˣ) : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra
                  k g))) := by
  rw [PowerSeries.coeff_mul_map_mul]
  exact Finset.sum_congr rfl fun p _ => (coeff_leg12_conj G _ _).symm

/-- The twisted coproduct applied in the second factor of every coefficient of a series. -/
theorem sum_map_twistComulSeries (X : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
      UniversalEnvelopingAlgebra k g)) (n : ℕ) :
    (∑ p ∈ Finset.antidiagonal n,
        TensorProduct.map LinearMap.id (twistComulSeries G p.1) (coeff p.2 X)) =
      coeff n (PowerSeries.map (leg23 k g).toRingHom (G : PowerSeries (UniversalEnvelopingAlgebra
          k g ⊗[k] UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comulRight k g).toRingHom X *
        PowerSeries.map (leg23 k g).toRingHom
          ((G⁻¹ : (PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k
              g))ˣ) : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra
                  k g))) := by
  rw [PowerSeries.coeff_mul_map_mul]
  exact Finset.sum_congr rfl fun p _ => (coeff_leg23_conj G _ _).symm

/-- Series over `U ⊗ (U ⊗ U)` are equal when their images in the tensor cube are. -/
theorem eq_of_map_tensorTriple {A B : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
      (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g))}
    (h : PowerSeries.map (tensorTriple k g).toRingHom A =
      PowerSeries.map (tensorTriple k g).toRingHom B) : A = B := by
  ext n
  have e := congrArg (coeff n) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at e
  exact (tensorTriple_bijective k g).1 e

/-- Changes of coefficients commute when the maps of coefficients do. -/
private theorem map_map_comm {A B B' C : Type*} [Semiring A] [Semiring B] [Semiring B']
    [Semiring C] (f : A →+* B) (f' : B →+* C) (e : A →+* B') (e' : B' →+* C)
    (h : ∀ u, f' (f u) = e' (e u)) (X : PowerSeries A) :
    PowerSeries.map f' (PowerSeries.map f X) = PowerSeries.map e' (PowerSeries.map e X) := by
  ext n
  simp only [PowerSeries.coeff_map, h]

/-- `G` as a series over the tensor square indexed by `Fin 2`. -/
def twistPair : (PowerSeries (⨂[k] (_ : Fin 2), (UniversalEnvelopingAlgebra k g)))ˣ :=
  Units.map (PowerSeries.map (tensorPair k g).toRingHom).toMonoidHom G

/-- The five maps into `U ⊗ (U ⊗ U)` seen in the tensor cube. -/
theorem map_tensorTriple_legs (X : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
      UniversalEnvelopingAlgebra k g)) :
    (PowerSeries.map (tensorTriple k g).toRingHom (PowerSeries.map (leg12 k g).toRingHom X) =
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
          (PowerSeries.map (tensorPair k g).toRingHom X)) ∧
      (PowerSeries.map (tensorTriple k g).toRingHom (PowerSeries.map (leg13 k g).toRingHom X) =
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom
          (PowerSeries.map (tensorPair k g).toRingHom X)) ∧
      (PowerSeries.map (tensorTriple k g).toRingHom (PowerSeries.map (leg23 k g).toRingHom X) =
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
          (PowerSeries.map (tensorPair k g).toRingHom X)) ∧
      (PowerSeries.map (tensorTriple k g).toRingHom (PowerSeries.map (comulLeft k g).toRingHom X) =
        PowerSeries.map (comulAt k g 0).toRingHom
          (PowerSeries.map (tensorPair k g).toRingHom X)) ∧
      PowerSeries.map (tensorTriple k g).toRingHom (PowerSeries.map (comulRight k g).toRingHom X) =
        PowerSeries.map (comulAt k g 1).toRingHom
          (PowerSeries.map (tensorPair k g).toRingHom X) :=
  ⟨map_map_comm _ _ _ _ (tensorTriple_leg12 k g) X, map_map_comm _ _ _ _ (tensorTriple_leg13 k g) X,
    map_map_comm _ _ _ _ (tensorTriple_leg23 k g) X,
    map_map_comm _ _ _ _ (tensorTriple_comulLeft k g) X,
    map_map_comm _ _ _ _ (tensorTriple_comulRight k g) X⟩

/-- The twisted coproduct seen in the tensor square indexed by `Fin 2`. -/
theorem map_tensorPair_twistComulHom (a : UniversalEnvelopingAlgebra k g) :
    PowerSeries.map (tensorPair k g).toRingHom (twistComulHom G a) =
      (twistPair G : PowerSeries (⨂[k] (_ : Fin 2), (UniversalEnvelopingAlgebra k g))) *
          PowerSeries.C (comul k g a) *
        (((twistPair G)⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), (UniversalEnvelopingAlgebra k g)))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), (UniversalEnvelopingAlgebra k g))) := by
  rw [twistComulHom_apply, map_mul, map_mul, PowerSeries.map_C]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tensorPair_comulAlgHom]
  rfl

/-- **Coassociativity in coefficients.** -/
theorem twistComulSeries_coassoc {Φ : PowerSeries (⨂[k] (_ : Fin 3), (UniversalEnvelopingAlgebra k
      g))}
    (hΦ : ∀ d, coeff d Φ ∈ invariants k g 3)
    (htw : twistedAssociator k g (twistPair G)⁻¹ Φ = 1) :
    (seriesComp (seriesConst (LinearEquiv.toLinearMap (assoc k (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)))) (seriesComp
            (seriesTensor (twistComulSeries G) (seriesConst LinearMap.id)) (twistComulSeries
                G))) =
      (seriesComp (seriesTensor (seriesConst LinearMap.id) (twistComulSeries G))
          (twistComulSeries G)) := by
  have key : ∀ a : (UniversalEnvelopingAlgebra k g), PowerSeries.map (leg12 k g).toRingHom (G :
        PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comulLeft k g).toRingHom (twistComulHom G a) *
        PowerSeries.map (leg12 k g).toRingHom ((G⁻¹ : (PowerSeries (UniversalEnvelopingAlgebra k g
            ⊗[k] UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries (UniversalEnvelopingAlgebra k g
                ⊗[k] UniversalEnvelopingAlgebra k g)) =
      PowerSeries.map (leg23 k g).toRingHom (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
          UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comulRight k g).toRingHom (twistComulHom G a) *
        PowerSeries.map (leg23 k g).toRingHom ((G⁻¹ : (PowerSeries (UniversalEnvelopingAlgebra k g
            ⊗[k] UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries (UniversalEnvelopingAlgebra k g
                ⊗[k] UniversalEnvelopingAlgebra k g)) := by
    intro a
    refine eq_of_map_tensorTriple ?_
    simp only [map_mul, (map_tensorTriple_legs _).1, (map_tensorTriple_legs _).2.2.1,
      (map_tensorTriple_legs _).2.2.2.1, (map_tensorTriple_legs _).2.2.2.2,
      map_tensorPair_twistComulHom]
    have h := map_comulAt_twist_comul (twistPair G) htw hΦ a
    simp only [map_mul] at h
    exact h
  rw [FormalLinearMap.seriesConst_seriesComp, FormalLinearMap.seriesTensor_id,
    FormalLinearMap.id_seriesTensor]
  funext n
  refine LinearMap.ext fun a => ?_
  simp only [seriesComp, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearEquiv.coe_coe]
  exact ((sum_assoc_map_twistComulSeries G (twistComulHom G a) n).trans
    (congrArg (coeff n) (key a))).trans (sum_map_twistComulSeries G (twistComulHom G a) n).symm

/-- The counit applied in the first factor, with values in `U`. -/
def counitTensorLeft : (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) →ₐ[k]
      (UniversalEnvelopingAlgebra k g) :=
  (Algebra.TensorProduct.lid k (UniversalEnvelopingAlgebra k g)).toAlgHom.comp
    (Algebra.TensorProduct.map (counitAlgHom k g) (AlgHom.id k (UniversalEnvelopingAlgebra k g)))

/-- The counit applied in the second factor, with values in `U`. -/
def counitTensorRight : (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) →ₐ[k]
      (UniversalEnvelopingAlgebra k g) :=
  (Algebra.TensorProduct.rid k k (UniversalEnvelopingAlgebra k g)).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k (UniversalEnvelopingAlgebra k g)) (counitAlgHom k g))

/-- The counit in the first factor undoes the coproduct. -/
theorem counitLeft_comulAlgHom (a : UniversalEnvelopingAlgebra k g) :
    counitTensorLeft (k := k) (g := g) (comulAlgHom k g a) = a := by
  have h : (counitTensorLeft (k := k) (g := g)).comp (comulAlgHom k g) = AlgHom.id k
        (UniversalEnvelopingAlgebra k g) := by
    refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
    change counitTensorLeft (lift k (primitiveLieHom k g) (ι k x)) = ι k x
    rw [lift_ι_apply]
    change counitTensorLeft (ι k x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] ι k x) = ι k x
    simp [counitTensorLeft, counitAlgHom]
  exact AlgHom.congr_fun h a

/-- The counit in the second factor undoes the coproduct. -/
theorem counitRight_comulAlgHom (a : UniversalEnvelopingAlgebra k g) :
    counitTensorRight (k := k) (g := g) (comulAlgHom k g a) = a := by
  have h : (counitTensorRight (k := k) (g := g)).comp (comulAlgHom k g) = AlgHom.id k
        (UniversalEnvelopingAlgebra k g) := by
    refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
    change counitTensorRight (lift k (primitiveLieHom k g) (ι k x)) = ι k x
    rw [lift_ι_apply]
    change counitTensorRight (ι k x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] ι k x) = ι k x
    simp [counitTensorRight, counitAlgHom]
  exact AlgHom.congr_fun h a

/-- An algebra map killing `G` and undoing the coproduct undoes the twisted coproduct. -/
theorem algHom_twistComulSeries (φ : (UniversalEnvelopingAlgebra k g ⊗[k]
      UniversalEnvelopingAlgebra k g) →ₐ[k] (UniversalEnvelopingAlgebra k g))
    (hG : PowerSeries.map φ.toRingHom (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
        UniversalEnvelopingAlgebra k g)) = 1)
    (hφ : ∀ a, φ (comulAlgHom k g a) = a) (n : ℕ) (a : UniversalEnvelopingAlgebra k g) :
    φ (twistComulSeries G n a) = if n = 0 then a else 0 := by
  have hG' : PowerSeries.map φ.toRingHom ((G⁻¹ : (PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
        UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
            UniversalEnvelopingAlgebra k g)) = 1 := by
    have h := PowerSeries.map_mul_map_inv φ.toRingHom G
    rwa [hG, one_mul] at h
  change φ.toRingHom (coeff n (twistComulHom G a)) = _
  rw [← PowerSeries.coeff_map, twistComulHom_apply, map_mul (PowerSeries.map φ.toRingHom),
    map_mul (PowerSeries.map φ.toRingHom), hG, hG', one_mul, mul_one,
    PowerSeries.map_C, PowerSeries.coeff_C]
  exact if_congr Iff.rfl (hφ a) rfl

/-- The twisted coproduct is multiplicative. -/
theorem twistComulSeries_mul (n : ℕ) (a b : (UniversalEnvelopingAlgebra k g)) :
    twistComulSeries G n (a * b) =
      ∑ p ∈ Finset.antidiagonal n, twistComulSeries G p.1 a * twistComulSeries G p.2 b := by
  simp only [twistComulSeries_apply, map_mul, PowerSeries.coeff_mul]

/-- The twisted coproduct in the Hopf algebra `U(g)⟦h⟧` of series. -/
theorem exists_queAlgebra_comul (hG : coeff 0 (G : PowerSeries (UniversalEnvelopingAlgebra k g
      ⊗[k] UniversalEnvelopingAlgebra k g)) = 1)
    (hl : PowerSeries.map (counitTensorLeft (k := k) (g := g)).toRingHom (G : PowerSeries
        (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) = 1)
    (hr : PowerSeries.map (counitTensorRight (k := k) (g := g)).toRingHom (G : PowerSeries
        (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) = 1)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), (UniversalEnvelopingAlgebra k g))} (hΦ : ∀ d, coeff d Φ ∈
        invariants k g 3)
    (htw : twistedAssociator k g (twistPair G)⁻¹ Φ = 1) :
    ∃ A : QUEAlgebra k g, A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) ∧
      A.unit = seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)) ∧ A.comul =
          twistComulSeries G := by
  have h0 := twistComulSeries_zero G hG
  have hassoc : (seriesComp (seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
        (seriesTensor (seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
            (seriesConst LinearMap.id))) =
      (seriesComp (seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))) (seriesComp
          (seriesTensor (seriesConst LinearMap.id) (seriesConst (LinearMap.mul' k
              (UniversalEnvelopingAlgebra k g)))) (seriesConst (LinearEquiv.toLinearMap (assoc k
                  (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
                      (UniversalEnvelopingAlgebra k g)))))) := by
    simp only [FormalLinearMap.seriesTensor_seriesConst,
      FormalLinearMap.seriesConst_seriesComp_seriesConst]
    exact congrArg seriesConst (TensorProduct.ext_threefold fun x y z => by simp [mul_assoc])
  have hul : (seriesComp (seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
        (seriesTensor (seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)))
            (seriesConst LinearMap.id))) =
      (seriesConst (LinearEquiv.toLinearMap (lid k (UniversalEnvelopingAlgebra k g)))) := by
    simp only [FormalLinearMap.seriesTensor_seriesConst,
      FormalLinearMap.seriesConst_seriesComp_seriesConst]
    exact congrArg seriesConst (TensorProduct.ext' fun r x => by simp [Algebra.smul_def])
  have hur : (seriesComp (seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
        (seriesTensor (seriesConst LinearMap.id) (seriesConst (Algebra.linearMap k
            (UniversalEnvelopingAlgebra k g))))) =
      (seriesConst (LinearEquiv.toLinearMap (rid k (UniversalEnvelopingAlgebra k g)))) := by
    simp only [FormalLinearMap.seriesTensor_seriesConst,
      FormalLinearMap.seriesConst_seriesComp_seriesConst]
    exact congrArg seriesConst
      (TensorProduct.ext' fun x r => by simp [Algebra.smul_def, Algebra.commutes])
  have hcl : (seriesComp (seriesTensor (seriesConst (counitAlgHom k g).toLinearMap) (seriesConst
        LinearMap.id)) (twistComulSeries G)) =
      (seriesConst (LinearEquiv.toLinearMap ((lid k (UniversalEnvelopingAlgebra k g)).symm))) := by
    rw [FormalLinearMap.seriesTensor_seriesConst, FormalLinearMap.seriesConst_seriesComp]
    funext n
    refine LinearMap.ext fun a => (lid k (UniversalEnvelopingAlgebra k g)).injective ?_
    refine (algHom_twistComulSeries G _ hl counitLeft_comulAlgHom n a).trans ?_
    rcases n with _ | n <;> simp [seriesConst]
  have hcr : (seriesComp (seriesTensor (seriesConst LinearMap.id) (seriesConst (counitAlgHom k
        g).toLinearMap)) (twistComulSeries G)) =
      (seriesConst (LinearEquiv.toLinearMap ((rid k (UniversalEnvelopingAlgebra k g)).symm))) := by
    rw [FormalLinearMap.seriesTensor_seriesConst, FormalLinearMap.seriesConst_seriesComp]
    funext n
    refine LinearMap.ext fun a => (rid k (UniversalEnvelopingAlgebra k g)).injective ?_
    refine (algHom_twistComulSeries G _ hr counitRight_comulAlgHom n a).trans ?_
    rcases n with _ | n <;> simp [seriesConst]
  obtain ⟨S, hS1, hS2⟩ := FormalLinearMap.exists_seriesAntipode
    (mul := seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))) (unit := seriesConst
        (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)))
    (comul := twistComulSeries G) (counit := seriesConst (counitAlgHom k g).toLinearMap)
    hassoc (twistComulSeries_coassoc G hΦ htw) hul hur hcl hcr (HopfAlgebra.antipode k)
    (by
      rw [h0]
      simp only [seriesConst, Pi.single_eq_same]
      exact HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := (UniversalEnvelopingAlgebra k g)))
    (by
      rw [h0]
      simp only [seriesConst, Pi.single_eq_same]
      exact HopfAlgebra.mul_antipode_lTensor_comul (R := k) (A := (UniversalEnvelopingAlgebra k g)))
  refine ⟨{ mul := seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
            unit := seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g))
            comul := twistComulSeries G
            counit := seriesConst (counitAlgHom k g).toLinearMap
            mul_zero := Pi.single_eq_same _ _
            unit_zero := Pi.single_eq_same _ _
            comul_zero := h0
            counit_zero := Pi.single_eq_same _ _
            mul_assoc := hassoc
            unit_mul := hul
            mul_unit := hur
            comul_mul := ?_
            comul_unit := ?_
            counit_mul := ?_
            counit_unit := ?_
            counit_comul := hcl
            comul_counit := hcr
            antipode := S
            coassoc := twistComulSeries_coassoc G hΦ htw
            antipode_left := hS1
            antipode_right := hS2 }, rfl, rfl, rfl⟩
  · rw [FormalLinearMap.seriesComp_seriesConst, FormalLinearMap.seriesTensor_seriesConst,
      ← FormalLinearMap.seriesComp_assoc, FormalLinearMap.seriesConst_seriesComp_seriesConst,
      FormalLinearMap.seriesConst_seriesComp]
    funext n
    refine TensorProduct.ext' fun a b => ?_
    simp only [LinearMap.comp_apply, LinearMap.mul'_apply, seriesTensor, LinearMap.sum_apply,
      TensorProduct.map_tmul, map_sum, LinearEquiv.coe_coe, QuasiHopfQUEAlgebra.m₂_tmul]
    exact twistComulSeries_mul G n a b
  · simp only [FormalLinearMap.seriesTensor_seriesConst, FormalLinearMap.seriesComp_seriesConst]
    funext n
    refine LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, map_one, twistComulSeries_apply,
      PowerSeries.coeff_one, LinearEquiv.coe_coe]
    rcases n with _ | n <;> simp [seriesConst, Algebra.TensorProduct.one_def]
  · simp only [FormalLinearMap.seriesTensor_seriesConst,
      FormalLinearMap.seriesConst_seriesComp_seriesConst]
    exact congrArg seriesConst (TensorProduct.ext' fun x y => by simp)
  · simp only [FormalLinearMap.seriesConst_seriesComp_seriesConst]
    exact congrArg seriesConst (LinearMap.ext_ring (by simp))

end Twist

section RMatrix

variable [Algebra ℚ k] (G : (PowerSeries
  (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g))ˣ)

/-- The series `G₂₁ exp(h t / 2) G⁻¹` over `U ⊗ U`. -/
def twistRSeries (t : g ⊗[k] g) : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
      UniversalEnvelopingAlgebra k g) :=
  PowerSeries.map (Algebra.TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
      (UniversalEnvelopingAlgebra k g)).toAlgHom.toRingHom (G : PowerSeries
          (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) *
    PowerSeries.halfExp k ((TensorProduct.map (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k
        : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g)) (LieHom.toLinearMap
            (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g))) t) * ((G⁻¹
                : (PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k
                    g))ˣ) : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
                        UniversalEnvelopingAlgebra k g))

omit [Algebra ℚ k] in
/-- `tensorPair` carries `a ⊗ b` in `g ⊗ g` to `a₁ b₂`. -/
theorem tensorPair_map_ι (t : g ⊗[k] g) : tensorPair k g ((TensorProduct.map (LieHom.toLinearMap
      (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g))
          (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra
              k g))) t) = legPair k g 2 0 1 t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [TensorProduct.map_tmul, legPair_tmul, tensorPair_tmul]
    rfl

omit [Algebra ℚ k] in
/-- `tensorPair` carries the flip to the cabling map of the exchange. -/
theorem map_tensorPair_comm (X : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
      UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (tensorPair k g).toRingHom
        (PowerSeries.map (Algebra.TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
            (UniversalEnvelopingAlgebra k g)).toAlgHom.toRingHom X) =
      PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        (PowerSeries.map (tensorPair k g).toRingHom X) := by
  ext n
  simp only [PowerSeries.coeff_map]
  refine (tensorPair_comm k g _).trans ?_
  rw [legs_eq_pull k g _ (![some 1, some 0] : Fin 2 → Option (Fin 2)) (by decide), pull_fin]
  rfl

/-- The R-matrix seen in the tensor square indexed by `Fin 2`. -/
theorem map_tensorPair_twistRSeries (t : g ⊗[k] g) :
    PowerSeries.map (tensorPair k g).toRingHom (twistRSeries G t) =
      twistRMatrix k g (twistPair G) t := by
  rw [twistRSeries, twistRMatrix, map_mul, map_mul, map_tensorPair_comm, PowerSeries.map_halfExp,
    tensorPair_map_ι, ← expHalf_eq_halfExp]
  rfl

omit [Algebra ℚ k] in
/-- Series over `U ⊗ U` are equal when their images in the tensor square are. -/
theorem eq_of_map_tensorPair {A B : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
      UniversalEnvelopingAlgebra k g)}
    (h : PowerSeries.map (tensorPair k g).toRingHom A =
      PowerSeries.map (tensorPair k g).toRingHom B) : A = B := by
  ext n
  have e := congrArg (coeff n) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at e
  exact (tensorPair_bijective k g).1 e

/-- The term of index `0` of the R-matrix is `1`. -/
theorem coeff_zero_twistRSeries (hG : coeff 0 (G : PowerSeries (UniversalEnvelopingAlgebra k g
      ⊗[k] UniversalEnvelopingAlgebra k g)) = 1) (t : g ⊗[k] g) :
    coeff 0 (twistRSeries G t) = 1 := by
  have hc := congrArg (Algebra.TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g)).toAlgHom.toRingHom hG
  rw [map_one, ← PowerSeries.coeff_map] at hc
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hG hc ⊢
  rw [twistRSeries, map_mul, map_mul, hc,
    PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one G hG, one_mul, mul_one,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_halfExp]
  simp

/-- The term of index `1` of the R-matrix is `G₂₁ - G + t / 2` in order one. -/
theorem coeff_one_twistRSeries (hG : coeff 0 (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
      UniversalEnvelopingAlgebra k g)) = 1) (t : g ⊗[k] g) :
    coeff 1 (twistRSeries G t) = TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g) (coeff 1 (G : PowerSeries (UniversalEnvelopingAlgebra k g
            ⊗[k] UniversalEnvelopingAlgebra k g))) -
      coeff 1 (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k
          g)) + algebraMap ℚ k (1 / 2) • (TensorProduct.map (LieHom.toLinearMap
              (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g))
                  (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
                      UniversalEnvelopingAlgebra k g))) t := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hG
  have hG' := PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one G hG
  have hinv := congrArg (coeff 1) (Units.mul_inv G)
  rw [PowerSeries.coeff_one_mul', hG, hG', PowerSeries.coeff_one, if_neg one_ne_zero, one_mul,
    mul_one] at hinv
  have hc : PowerSeries.constantCoeff (PowerSeries.map
      (Algebra.TensorProduct.comm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k
          g)).toAlgHom.toRingHom (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
              UniversalEnvelopingAlgebra k g))) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hG, map_one]
  rw [twistRSeries, PowerSeries.coeff_one_mul', PowerSeries.coeff_one_mul', map_mul,
    hc, hG', eq_neg_of_add_eq_zero_right hinv,
    PowerSeries.coeff_map, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_halfExp, PowerSeries.coeff_halfExp]
  simp only [pow_zero, pow_one, Nat.factorial, Nat.cast_one, mul_one, one_mul, inv_one, map_one,
    one_smul, one_div]
  change TensorProduct.comm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g) _
      + _ + _ = _
  abel

/-- For an invariant `t`, the cobracket of the twisted coproduct is given by the term of index
`1` of the R-matrix. -/
theorem twistComulSeries_one_sub (hG : coeff 0 (G : PowerSeries (UniversalEnvelopingAlgebra k g
      ⊗[k] UniversalEnvelopingAlgebra k g)) = 1) {t r : g ⊗[k] g}
    (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (hR : coeff 1 (twistRSeries G t) = (TensorProduct.map (LieHom.toLinearMap
        (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g))
            (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
                UniversalEnvelopingAlgebra k g))) r) (x : g) :
    twistComulSeries G 1 (ι k x) -
        TensorProduct.comm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
            (twistComulSeries G 1 (ι k x)) = (TensorProduct.map (LieHom.toLinearMap
                (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g))
                    (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
                        UniversalEnvelopingAlgebra k g))) ⁅x, r⁆ := by
  have hd : ∀ s : g ⊗[k] g,
      comulAlgHom k g (ι k x) * (TensorProduct.map (LieHom.toLinearMap
          (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g))
              (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
                  UniversalEnvelopingAlgebra k g))) s - (TensorProduct.map (LieHom.toLinearMap
                      (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g))
                          (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
                              UniversalEnvelopingAlgebra k g))) s * comulAlgHom k g (ι k x) =
                                  (TensorProduct.map (LieHom.toLinearMap
                                      (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
                                          UniversalEnvelopingAlgebra k g)) (LieHom.toLinearMap
                                              (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
                                                  UniversalEnvelopingAlgebra k g))) ⁅x, s⁆ := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, mul_add, add_mul, lie_add, map_add, ← ha, ← hb]; abel
    | tmul a b =>
      rw [comulAlgHom, lift_ι_apply]
      change (ι k x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] ι k x) * (ι k a ⊗ₜ[k] ι k b) -
        (ι k a ⊗ₜ[k] ι k b) * (ι k x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] ι k x) = _
      rw [TensorProduct.LieModule.lie_tmul_right, map_add, TensorProduct.map_tmul,
        TensorProduct.map_tmul]
      simp only [LieHom.coe_toLinearMap, LieHom.map_lie, LieRing.of_associative_ring_bracket,
        add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
  have hone : twistComulSeries G 1 (ι k x) =
      coeff 1 (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k
          g)) * comulAlgHom k g (ι k x) -
        comulAlgHom k g (ι k x) * coeff 1 (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
            UniversalEnvelopingAlgebra k g)) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hG
    have hG' := PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one G hG
    have hinv := congrArg (coeff 1) (Units.mul_inv G)
    rw [PowerSeries.coeff_one_mul', hG, hG', PowerSeries.coeff_one, if_neg one_ne_zero, one_mul,
      mul_one] at hinv
    rw [twistComulSeries_apply, twistComulHom_apply, PowerSeries.coeff_one_mul',
      PowerSeries.coeff_mul_C, map_mul, PowerSeries.constantCoeff_C, hG, hG', one_mul, mul_one,
      eq_neg_of_add_eq_zero_right hinv, mul_neg, sub_eq_add_neg]
  have hcomm : TensorProduct.comm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k
        g) (twistComulSeries G 1 (ι k x)) =
      TensorProduct.comm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
          (coeff 1 (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
              UniversalEnvelopingAlgebra k g))) * comulAlgHom k g (ι k x) -
        comulAlgHom k g (ι k x) * TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
            (UniversalEnvelopingAlgebra k g) (coeff 1 (G : PowerSeries (UniversalEnvelopingAlgebra
                k g ⊗[k] UniversalEnvelopingAlgebra k g))) := by
    have hs : Algebra.TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g) (comulAlgHom k g (ι k x)) =
        comulAlgHom k g (ι k x) := by
      rw [comulAlgHom, lift_ι_apply]
      change Algebra.TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g) (ι k x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] ι k x) =
        ι k x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] ι k x
      rw [map_add, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul, add_comm]
    rw [hone]
    change Algebra.TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g) (_ - _) = Algebra.TensorProduct.comm k
            (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g) _ * _ -
      _ * Algebra.TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g) _
    rw [map_sub, map_mul, map_mul, hs]
  have key : coeff 1 (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
        UniversalEnvelopingAlgebra k g)) -
      TensorProduct.comm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
          (coeff 1 (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
              UniversalEnvelopingAlgebra k g))) =
        algebraMap ℚ k (1 / 2) • (TensorProduct.map (LieHom.toLinearMap
            (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g))
                (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
                    UniversalEnvelopingAlgebra k g))) t - (TensorProduct.map (LieHom.toLinearMap
                        (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g))
                            (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
                                UniversalEnvelopingAlgebra k g))) r := by
    rw [← hR, coeff_one_twistRSeries G hG]
    abel
  rw [hcomm, hone]
  calc coeff 1 (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k
      g)) * comulAlgHom k g (ι k x) -
        comulAlgHom k g (ι k x) * coeff 1 (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
            UniversalEnvelopingAlgebra k g)) -
        (TensorProduct.comm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
            (coeff 1 (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
                UniversalEnvelopingAlgebra k g))) * comulAlgHom k g (ι k x) -
          comulAlgHom k g (ι k x) * TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
              (UniversalEnvelopingAlgebra k g) (coeff 1 (G : PowerSeries
                  (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g))))
      = (algebraMap ℚ k (1 / 2) • (TensorProduct.map (LieHom.toLinearMap
          (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g))
              (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
                  UniversalEnvelopingAlgebra k g))) t - (TensorProduct.map (LieHom.toLinearMap
                      (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g))
                          (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
                              UniversalEnvelopingAlgebra k g))) r) * comulAlgHom k g (ι k x) -
          comulAlgHom k g (ι k x) * (algebraMap ℚ k (1 / 2) • (TensorProduct.map
              (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
                  UniversalEnvelopingAlgebra k g)) (LieHom.toLinearMap
                      (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g)))
                          t - (TensorProduct.map (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι
                              k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g)) (LieHom.toLinearMap
                                  (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
                                      UniversalEnvelopingAlgebra k g))) r) := by
        rw [← key, sub_mul, mul_sub]
        abel
    _ = (TensorProduct.map (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
        UniversalEnvelopingAlgebra k g)) (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g
            →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g))) ⁅x, r⁆ - algebraMap ℚ k (1 / 2) •
          (comulAlgHom k g (ι k x) * (TensorProduct.map (LieHom.toLinearMap
              (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g))
                  (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
                      UniversalEnvelopingAlgebra k g))) t - (TensorProduct.map (LieHom.toLinearMap
                          (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k
                              g)) (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
                                  UniversalEnvelopingAlgebra k g))) t * comulAlgHom k g (ι k x))
                                      := by
        rw [← hd r, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
        abel
    _ = (TensorProduct.map (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
        UniversalEnvelopingAlgebra k g)) (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g
            →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g))) ⁅x, r⁆ := by rw [hd t, ht x, map_zero,
                smul_zero, sub_zero]

omit [Algebra ℚ k] in
/-- The first and the second embedding of `U ⊗ U` into `(U ⊗ U) ⊗ U`, carried to
`U ⊗ (U ⊗ U)`, are the leg embeddings. -/
theorem assoc_map_include_id (u : (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra
      k g)) :
    Algebra.TensorProduct.assoc k k k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra
        k g) (UniversalEnvelopingAlgebra k g)
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft :
            (UniversalEnvelopingAlgebra k g) →ₐ[k] (UniversalEnvelopingAlgebra k g ⊗[k]
                UniversalEnvelopingAlgebra k g))
          (AlgHom.id k (UniversalEnvelopingAlgebra k g)) u) =
      leg13 k g u ∧
    Algebra.TensorProduct.assoc k k k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra
        k g) (UniversalEnvelopingAlgebra k g)
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight :
            (UniversalEnvelopingAlgebra k g) →ₐ[k] (UniversalEnvelopingAlgebra k g ⊗[k]
                UniversalEnvelopingAlgebra k g))
          (AlgHom.id k (UniversalEnvelopingAlgebra k g)) u) =
      leg23 k g u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx.1, hx.2, hy.1, hy.2, and_self]
  | tmul a b => exact ⟨rfl, rfl⟩

/-- **The R-matrix of a twist is universal.** -/
theorem isQuasitriangular_twistRSeries {t : g ⊗[k] g}
    (ht : LieAlgebra.IsSymmInvariantTensor k t) {Φ : PowerSeries (⨂[k] (_ : Fin 3),
        (UniversalEnvelopingAlgebra k g))}
    (hΦ : LieAlgebra.IsAlgAssociator k g t Φ)
    (htw : twistedAssociator k g (twistPair G)⁻¹ Φ = 1)
    (hG : coeff 0 (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra
        k g)) = 1) (A : QUEAlgebra k g)
    (hA1 : A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
    (hA2 : A.unit = seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)))
    (hA3 : A.comul = twistComulSeries G) :
    A.IsQuasitriangular fun n => coeff n (twistRSeries G t) := by
  set R := twistRSeries G t with hRdef
  have hm₂ : (seriesComp (seriesTensor (seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra
        k g))) (seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))) (seriesConst
            (LinearEquiv.toLinearMap (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g)
                (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
                    (UniversalEnvelopingAlgebra k g))))) =
      seriesConst (TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
          (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) ∘ₗ
        (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k
            g) (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).toLinearMap) := by
    rw [FormalLinearMap.seriesTensor_seriesConst,
      FormalLinearMap.seriesConst_seriesComp_seriesConst]
  have hM₂ : ∀ x y : (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g),
        (TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) (LinearMap.mul' k
            (UniversalEnvelopingAlgebra k g)) ∘ₗ
      (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).toLinearMap) (x ⊗ₜ y)
              = x * y :=
    QuasiHopfQUEAlgebra.m₂_tmul
  have hinl : (seriesComp (seriesTensor (seriesConst LinearMap.id) (seriesConst
        (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)))) (seriesConst
            (LinearEquiv.toLinearMap ((rid k (UniversalEnvelopingAlgebra k g)).symm)))) =
      seriesConst (Algebra.TensorProduct.includeLeft : (UniversalEnvelopingAlgebra k g) →ₐ[k]
          (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)).toLinearMap := by
    rw [FormalLinearMap.seriesTensor_seriesConst,
      FormalLinearMap.seriesConst_seriesComp_seriesConst]
    exact congrArg seriesConst (LinearMap.ext fun a => by simp)
  have hinr : (seriesComp (seriesTensor (seriesConst (Algebra.linearMap k
        (UniversalEnvelopingAlgebra k g))) (seriesConst LinearMap.id)) (seriesConst
            (LinearEquiv.toLinearMap ((lid k (UniversalEnvelopingAlgebra k g)).symm)))) =
      seriesConst (Algebra.TensorProduct.includeRight : (UniversalEnvelopingAlgebra k g) →ₐ[k]
          (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)).toLinearMap := by
    rw [FormalLinearMap.seriesTensor_seriesConst,
      FormalLinearMap.seriesConst_seriesComp_seriesConst]
    exact congrArg seriesConst (LinearMap.ext fun a => by simp)
  have hlegs := fun X : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
        UniversalEnvelopingAlgebra k g) => map_tensorTriple_legs (k := k) (g := g) X
  refine ⟨?_, ?_, ?_, ?_, coeff_zero_twistRSeries G hG t⟩
  all_goals simp -zeta only [hA1, hA2, hA3]
  · -- invertibility
    have hu : IsUnit R := by
      refine ((G.isUnit.map _).mul ?_).mul (G⁻¹).isUnit
      refine PowerSeries.isUnit_iff_constantCoeff.mpr ?_
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_halfExp]
      simp
    obtain ⟨Ru, hRu⟩ := hu
    have hone : seriesConst (TensorProduct.map (Algebra.linearMap k (UniversalEnvelopingAlgebra k
          g)) (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)) ∘ₗ
        (lid k k).symm.toLinearMap) =
        FormalLinearMap.seriesElement fun n => coeff n (1 : PowerSeries
            (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) := by
      funext n
      refine LinearMap.ext_ring ?_
      simp only [FormalLinearMap.seriesElement, LinearMap.toSpanSingleton_apply, one_smul,
        PowerSeries.coeff_one]
      rcases n with _ | n <;> simp [seriesConst, Algebra.TensorProduct.one_def]
    refine ⟨fun n => coeff n ((Ru⁻¹ : (PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
        UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
            UniversalEnvelopingAlgebra k g)), ?_, ?_⟩
    · simp only [FormalLinearMap.seriesProd, FormalLinearMap.seriesPairMul]
      rw [hm₂, FormalLinearMap.seriesTensor_seriesConst,
        FormalLinearMap.seriesConst_seriesComp_seriesConst, hone]
      refine (FormalLinearMap.seriesConst_seriesComp_tensor_seriesElement _ hM₂ R _).trans ?_
      rw [← hRu, Units.mul_inv]
    · simp only [FormalLinearMap.seriesProd, FormalLinearMap.seriesPairMul]
      rw [hm₂, FormalLinearMap.seriesTensor_seriesConst,
        FormalLinearMap.seriesConst_seriesComp_seriesConst, hone]
      refine (FormalLinearMap.seriesConst_seriesComp_tensor_seriesElement _ hM₂ _ R).trans ?_
      rw [← hRu, Units.inv_mul]
  · -- `R Δ(x) = Δᵒᵖ(x) R`
    intro r comulOp
    simp only [comulOp, FormalLinearMap.seriesPairMul]
    rw [hm₂, FormalLinearMap.seriesConst_seriesComp (TensorProduct.comm k
        (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
      : (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) →ₗ[k]
          (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g))]
    funext n
    refine LinearMap.ext fun a => ?_
    refine (FormalLinearMap.seriesElement_seriesTensor_apply _ hM₂ _ _ n a).trans ?_
    refine Eq.trans ?_ (FormalLinearMap.seriesTensor_seriesElement_apply _ hM₂ _ _ n a).symm
    have key : R * twistComulHom G a =
        PowerSeries.map (Algebra.TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
            (UniversalEnvelopingAlgebra k g)).toAlgHom.toRingHom
          (twistComulHom G a) * R := by
      refine eq_of_map_tensorPair ?_
      rw [map_mul, map_mul, map_tensorPair_comm, map_tensorPair_twistRSeries,
        map_tensorPair_twistComulHom]
      exact twistRMatrix_mul_comul (twistPair G) ht.2 a
    have h := congrArg (coeff n) key
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at h
    simp only [PowerSeries.coeff_map] at h
    exact h
  · -- `(Δ ⊗ id) R = R₁₃ R₂₃`
    intro r idₛ inl inr
    have hm₃ : FormalLinearMap.seriesPairMul (FormalLinearMap.seriesPairMul
        (seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
        (seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))))
        (seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))) =
      seriesConst (TensorProduct.map
        (TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) (LinearMap.mul' k
            (UniversalEnvelopingAlgebra k g)) ∘ₗ
          (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k
              g) (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).toLinearMap)
                  (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) ∘ₗ
        (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra
            k g) (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g ⊗[k]
                UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).toLinearMap) := by
      simp only [FormalLinearMap.seriesPairMul]
      rw [hm₂, FormalLinearMap.seriesTensor_seriesConst]
      funext n
      rcases n with _ | n <;> simp [seriesComp, seriesConst, Finset.Nat.sum_antidiagonal_succ]
    have hM₃ : ∀ X Y : (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) ⊗[k]
          (UniversalEnvelopingAlgebra k g), (TensorProduct.map
        (TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) (LinearMap.mul' k
            (UniversalEnvelopingAlgebra k g)) ∘ₗ
          (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k
              g) (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).toLinearMap)
                  (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) ∘ₗ
        (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra
            k g) (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g ⊗[k]
                UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).toLinearMap) (X
                    ⊗ₜ Y) = X * Y := by
      intro X Y
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, add_mul, ha, hb]
      | tmul a b =>
        induction Y using TensorProduct.induction_on with
        | zero => simp
        | add c d hc hd => simp only [TensorProduct.tmul_add, map_add, mul_add, hc, hd]
        | tmul c d =>
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
            TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
            LinearMap.mul'_apply, QuasiHopfQUEAlgebra.m₂_tmul,
            Algebra.TensorProduct.tmul_mul_tmul]
    have hleg : ∀ φ : (UniversalEnvelopingAlgebra k g) →ₐ[k] (UniversalEnvelopingAlgebra k g ⊗[k]
          UniversalEnvelopingAlgebra k g), (seriesComp (seriesTensor (seriesConst φ.toLinearMap)
              (seriesConst LinearMap.id)) r) =
        FormalLinearMap.seriesElement fun n => coeff n
          (PowerSeries.map (Algebra.TensorProduct.map φ (AlgHom.id k (UniversalEnvelopingAlgebra k
              g))).toRingHom R) := by
      intro φ
      rw [FormalLinearMap.seriesTensor_seriesConst]
      refine (FormalLinearMap.seriesConst_seriesComp_seriesElement _ _).trans ?_
      refine congrArg FormalLinearMap.seriesElement (funext fun n => ?_)
      rw [PowerSeries.coeff_map]
      rfl
    simp only [idₛ, inl, inr, FormalLinearMap.seriesProd]
    rw [hm₃, hinl, hinr, hleg, hleg,
      FormalLinearMap.seriesConst_seriesComp_tensor_seriesElement _ hM₃,
      FormalLinearMap.seriesTensor_id]
    refine (FormalLinearMap.seriesComp_seriesElement _ _).trans ?_
    refine congrArg FormalLinearMap.seriesElement (funext fun n => ?_)
    refine (Algebra.TensorProduct.assoc k k k (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).injective ?_
    rw [map_sum]
    refine (sum_assoc_map_twistComulSeries G R n).trans ?_
    have key : PowerSeries.map (leg12 k g).toRingHom (G : PowerSeries (UniversalEnvelopingAlgebra
          k g ⊗[k] UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (comulLeft k g).toRingHom R *
          PowerSeries.map (leg12 k g).toRingHom
            ((G⁻¹ : (PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k
                g))ˣ) : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k]
                    UniversalEnvelopingAlgebra k g)) =
        PowerSeries.map (leg13 k g).toRingHom R * PowerSeries.map (leg23 k g).toRingHom R := by
      refine eq_of_map_tensorTriple ?_
      simp only [map_mul, (hlegs _).1, (hlegs _).2.1, (hlegs _).2.2.1, (hlegs _).2.2.2.1,
        hRdef, map_tensorPair_twistRSeries]
      exact comul_fst_twistRMatrix (twistPair G) ht hΦ htw
    rw [key, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [map_mul, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      (assoc_map_include_id _).1, (assoc_map_include_id _).2]
  · -- `(id ⊗ Δ) R = R₁₃ R₁₂`
    intro r idₛ inl inr
    have hm₃ : FormalLinearMap.seriesPairMul
        (seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
        (FormalLinearMap.seriesPairMul
          (seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
          (seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))) =
      seriesConst (TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
        (TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) (LinearMap.mul' k
            (UniversalEnvelopingAlgebra k g)) ∘ₗ
          (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k
              g) (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).toLinearMap) ∘ₗ
        (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g
            ⊗[k] UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
                (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)).toLinearMap)
                    := by
      simp only [FormalLinearMap.seriesPairMul]
      rw [hm₂, FormalLinearMap.seriesTensor_seriesConst]
      exact FormalLinearMap.seriesConst_seriesComp_seriesConst _ _
    have hM₃ : ∀ X Y : (UniversalEnvelopingAlgebra k g ⊗[k] (UniversalEnvelopingAlgebra k g ⊗[k]
          UniversalEnvelopingAlgebra k g)), (TensorProduct.map (LinearMap.mul' k
              (UniversalEnvelopingAlgebra k g))
        (TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) (LinearMap.mul' k
            (UniversalEnvelopingAlgebra k g)) ∘ₗ
          (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k
              g) (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).toLinearMap) ∘ₗ
        (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g
            ⊗[k] UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
                (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)).toLinearMap)
                    (X ⊗ₜ Y) = X * Y :=
      QuasiHopfQUEAlgebra.m₃_tmul
    have hleg : ∀ φ : (UniversalEnvelopingAlgebra k g) →ₐ[k] (UniversalEnvelopingAlgebra k g ⊗[k]
          UniversalEnvelopingAlgebra k g), (seriesComp (seriesTensor (seriesConst LinearMap.id)
              (seriesConst φ.toLinearMap)) r) =
        FormalLinearMap.seriesElement fun n => coeff n
          (PowerSeries.map (Algebra.TensorProduct.map (AlgHom.id k (UniversalEnvelopingAlgebra k
              g)) φ).toRingHom R) := by
      intro φ
      rw [FormalLinearMap.seriesTensor_seriesConst]
      refine (FormalLinearMap.seriesConst_seriesComp_seriesElement _ _).trans ?_
      refine congrArg FormalLinearMap.seriesElement (funext fun n => ?_)
      rw [PowerSeries.coeff_map]
      rfl
    simp only [idₛ, inl, inr, FormalLinearMap.seriesProd]
    rw [hm₃, hinl, hinr, hleg, hleg,
      FormalLinearMap.seriesConst_seriesComp_tensor_seriesElement _ hM₃,
      FormalLinearMap.id_seriesTensor]
    refine (FormalLinearMap.seriesComp_seriesElement _ _).trans ?_
    refine congrArg FormalLinearMap.seriesElement (funext fun n => ?_)
    refine (sum_map_twistComulSeries G R n).trans (congrArg (coeff n) ?_)
    have h12 : Algebra.TensorProduct.map (AlgHom.id k (UniversalEnvelopingAlgebra k g))
        (Algebra.TensorProduct.includeLeft : (UniversalEnvelopingAlgebra k g) →ₐ[k]
            (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) = leg12 k g :=
      Algebra.TensorProduct.ext' fun a b => rfl
    rw [h12]
    refine eq_of_map_tensorTriple ?_
    have h13 : Algebra.TensorProduct.map (AlgHom.id k (UniversalEnvelopingAlgebra k g))
        (Algebra.TensorProduct.includeRight : (UniversalEnvelopingAlgebra k g) →ₐ[k]
            (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) = leg13 k g := rfl
    simp only [h13, map_mul, (hlegs _).1, (hlegs _).2.1, (hlegs _).2.2.1, (hlegs _).2.2.2.2,
      hRdef, map_tensorPair_twistRSeries]
    exact comul_snd_twistRMatrix (twistPair G) ht hΦ htw

/-- **The quasitriangular QUE algebra of a twist.**  Let `Φ` be an associator of `(g, t)`, `G` a
series over `U ⊗ U` with constant term `1`, sent to `1` by the counits, whose twist sends `Φ` to
`1`, and let the term of index `1` of `G₂₁ exp(h t / 2) G⁻¹` be `r`.  Then a QUE algebra with a
universal R-matrix `1 + h r` modulo `h²` quantises `x ↦ ⁅x, r⁆`. -/
theorem exists_queAlgebra_of_twist {t r : g ⊗[k] g}
    (ht : LieAlgebra.IsSymmInvariantTensor k t) {Φ : PowerSeries (⨂[k] (_ : Fin 3),
        (UniversalEnvelopingAlgebra k g))}
    (hΦ : LieAlgebra.IsAlgAssociator k g t Φ)
    (htw : twistedAssociator k g (twistPair G)⁻¹ Φ = 1)
    (hG : coeff 0 (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra
        k g)) = 1)
    (hl : PowerSeries.map (counitTensorLeft (k := k) (g := g)).toRingHom (G : PowerSeries
        (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) = 1)
    (hr : PowerSeries.map (counitTensorRight (k := k) (g := g)).toRingHom (G : PowerSeries
        (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) = 1)
    (hR : coeff 1 (twistRSeries G t) = (TensorProduct.map (LieHom.toLinearMap
        (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g))
            (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
                UniversalEnvelopingAlgebra k g))) r)
    (δ : g →ₗ[k] g ⊗[k] g) (hδ : ∀ x, δ x = ⁅x, r⁆) :
    ∃ (A : QUEAlgebra k g) (R : ℕ → (UniversalEnvelopingAlgebra k g ⊗[k]
        UniversalEnvelopingAlgebra k g)),
      A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) ∧
      A.unit = seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)) ∧
      A.IsQuantization δ ∧ A.IsQuasitriangular R ∧
        R 1 = (TensorProduct.map (LieHom.toLinearMap (UniversalEnvelopingAlgebra.ι k : g
            →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g)) (LieHom.toLinearMap
                (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g))) r := by
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_queAlgebra_comul G hG hl hr hΦ.invariant htw
  refine ⟨A, fun n => coeff n (twistRSeries G t), hA1, hA2, ?_,
    isQuasitriangular_twistRSeries G ht hΦ htw hG A hA1 hA2 hA3, hR⟩
  refine LinearMap.ext fun x => ?_
  simp only [QUEAlgebra.cobracket, hA3, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearEquiv.coe_coe, LieHom.coe_toLinearMap, hδ]
  exact twistComulSeries_one_sub G hG ht.2 hR x

end RMatrix

end UniversalEnvelopingAlgebra

end
