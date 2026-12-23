/-
The contraction of the image of the universal R-matrix with the balancing element.
-/
import Canon.Lemmas.DrinfeldCategory.TwistPackageOp
import Canon.Lemmas.Lie.Cabling.Contraction
import Canon.Lemmas.Lie.Cabling.GroupLikeSeries
import Canon.Lemmas.Lie.TensorPower
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.UhKillingRibbon

/-!
# The contraction of the twisted R-matrix with `K_{-2ρ}`

For a twist package `(F, ψ)` of `U_h(g)` that is the identity on the generators modulo `h` let
`κ = ψ(K_{-2ρ})`, a series over `U(g)`.  It is group-like for the twisted coproduct
(`QuantumGroup.UhB.IsTwistPackageOp.groupLike_twistBalance`), and the coefficients of
`∑ β κ α`, for `R = ∑ α ⊗ β` the image of the R-matrix, are central
(`QuantumGroup.UhB.IsTwistPackageOp.coeff_contraction_mem_center`).
-/

open PowerSeries UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace QuantumGroup

namespace UhB

universe u v

variable {I : Type*} {k : Type u} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}
  {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The series of the image of an element of `U_h(g)`. -/
def seriesImage (ψ : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    UhB k C t →+* PowerSeries (UniversalEnvelopingAlgebra k g) :=
  (Hadic.FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra k g)).toRingHom.comp
    ψ.toAlgHom.toRingHom

variable [Fintype I]

/-- The series `ψ(K_{-2ρ})` as a unit. -/
def twistBalance (ψ : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    (PowerSeries (UniversalEnvelopingAlgebra k g))ˣ :=
  Units.map (seriesImage ψ).toMonoidHom (rootK k C t (-C.twoRho))

variable [DecidableEq I]

omit [DecidableEq I] in
/-- The pairing of `-2ρ` with `α_j` is `-2 d_j`. -/
theorem neg_twoRho_pairing (hC : C.IsFiniteType) (j : I) :
    ((-C.twoRho).sum fun i n => n * C.pairing i j) = -((C.d j : ℤ) * 2) := by
  classical
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Finsupp.coe_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rw [mul_comm (C.d j : ℤ)]
  exact congrArg Neg.neg (hC.form_twoRho_simpleRoot j)

omit [DecidableEq I] in
/-- `K_j K_{-2ρ} E_j = E_j K_{-2ρ} K_j`. -/
theorem K_mul_rootK_neg_twoRho_mul_E (hC : C.IsFiniteType) (j : I) :
    (K k C t j : UhB k C t) * rootK k C t (-C.twoRho) * E k C t j =
      E k C t j * rootK k C t (-C.twoRho) * K k C t j := by
  classical
  have hsum := neg_twoRho_pairing hC j
  have hcomm : Commute (K k C t j : UhB k C t) (rootK k C t (-C.twoRho) : UhB k C t) := by
    rw [K_eq_cartanEval, rootK_eq_cartanEval]
    exact cartanEval_commute (cartanEval_commute
      (KillingRibbon.rootH_commute_H k C t _ j).symm _).symm _ |>.symm
  rw [mul_assoc _ _ (E k C t j), KillingRibbon.rootK_mul_E, hsum, mul_smul_comm, ← mul_assoc,
    K_mul_E, smul_mul_assoc, smul_smul, mul_assoc (E k C t j), hcomm.eq, ← mul_assoc,
    ← Units.val_mul, C.cartan_diag, ← zpow_natCast (q k t), ← zpow_mul, ← zpow_add,
    neg_add_cancel, zpow_zero, Units.val_one, one_smul]

omit [DecidableEq I] in
/-- `K_j K_{-2ρ} F_j = F_j K_j K_{-2ρ}`. -/
theorem K_mul_rootK_neg_twoRho_mul_F (hC : C.IsFiniteType) (j : I) :
    (K k C t j : UhB k C t) * rootK k C t (-C.twoRho) * F k C t j =
      F k C t j * K k C t j * rootK k C t (-C.twoRho) := by
  classical
  have hsum := neg_twoRho_pairing hC j
  rw [mul_assoc _ _ (F k C t j), KillingRibbon.rootK_mul_F, hsum, mul_smul_comm, ← mul_assoc,
    K_mul_F, smul_mul_assoc, smul_smul, ← Units.val_mul, C.cartan_diag, ← zpow_natCast (q k t),
    ← zpow_mul, ← zpow_add, neg_neg, mul_neg, add_neg_cancel, zpow_zero, Units.val_one, one_smul]

namespace IsTwistPackageOp

variable {hC : C.IsFiniteType} {τ : g ⊗[k] g} {w : List I}
  {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
  {ψ : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)}
  (hp : IsTwistPackageOp k C t g hC τ w F ψ)

include hp

/-- The twisted coproduct of an image is the image of the coproduct. -/
theorem twist_comul_seriesImage (x : UhB k C t) :
    F.val * PowerSeries.map (pull k g fun _ : Fin 2 => some (0 : Fin 1)).toRingHom
        (PowerSeries.map (factor k g (0 : Fin 1)).toRingHom (seriesImage ψ x)) * (F⁻¹).val =
      Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
        (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (UhB.comul k C t x))) := by
  rw [hp.comul]
  congr 2
  ext d
  simp only [PowerSeries.coeff_map]
  exact pull_two_single _

omit hp [Fintype I] [DecidableEq I] in
/-- A tensor of two elements in the two factors. -/
theorem tensorSquare_tmul_seriesImage (x y : UhB k C t) :
    Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
        (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Hadic.tmul k x y))) =
      PowerSeries.map (factor k g (0 : Fin 2)).toRingHom (seriesImage ψ x) *
        PowerSeries.map (factor k g (1 : Fin 2)).toRingHom (seriesImage ψ y) := by
  rw [Hadic.completedTensorMap_tmul, Hadic.FormalSeries.tensorSquare,
    Hadic.FormalSeries.tensorLift_tmul, map_mul, Hadic.FormalSeries.toPowerSeries_map,
    Hadic.FormalSeries.toPowerSeries_map]
  rfl

/-- **`ψ(K_{-2ρ})` is group-like.** -/
theorem groupLike_twistBalance :
    seriesPullU k g (fun b : Fin 0 => b.elim0)
        (Units.map (PowerSeries.map (factor k g (0 : Fin 1)).toRingHom).toMonoidHom
          (twistBalance ψ)) = 1 ∧
      F * seriesPullU k g (fun _ : Fin 2 => some (0 : Fin 1))
          (Units.map (PowerSeries.map (factor k g (0 : Fin 1)).toRingHom).toMonoidHom
            (twistBalance ψ)) * F⁻¹ =
        seriesPullU k g (![some 0, none] : Fin 2 → Option (Fin 1))
            (Units.map (PowerSeries.map (factor k g (0 : Fin 1)).toRingHom).toMonoidHom
              (twistBalance ψ)) *
          seriesPullU k g (![none, some 0] : Fin 2 → Option (Fin 1))
            (Units.map (PowerSeries.map (factor k g (0 : Fin 1)).toRingHom).toMonoidHom
              (twistBalance ψ)) := by
  set x := Units.map (PowerSeries.map (factor k g (0 : Fin 1)).toRingHom).toMonoidHom
    (twistBalance ψ) with hx
  have h2 : F * seriesPullU k g (fun _ : Fin 2 => some (0 : Fin 1)) x * F⁻¹ =
      seriesPullU k g (![some 0, none] : Fin 2 → Option (Fin 1)) x *
        seriesPullU k g (![none, some 0] : Fin 2 → Option (Fin 1)) x := by
    apply Units.ext
    refine (hp.twist_comul_seriesImage (rootK k C t (-C.twoRho) : UhB k C t)).trans ?_
    rw [comul_rootK, tensorSquare_tmul_seriesImage]
    exact congrArg₂ (· * ·) (map_pull_factor _ 0 0 (by decide) _).symm
      (map_pull_factor _ 0 1 (by decide) _).symm
  exact ⟨seriesPullU_eq_one_of_groupLike F (hp.counit_twist 0) x h2, h2⟩

/-- The series `F₂₁ exp (ℏ τ / 2) F⁻¹` is the image of the R-matrix. -/
theorem rMatrix_eq_map_pull :
    Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
        (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (rMatrixOp k C t hC w))) =
      PowerSeries.map (pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom F.val *
        expHalf k g τ * (F⁻¹).val := by
  rw [hp.rMatrix]
  congr 3
  rw [legs_eq_pull]
  decide

variable {H : LieSubalgebra k g} (b : LieAlgebra.Basis I H)
  (hE : ∀ j, constantCoeff (seriesImage ψ (UhB.E k C t j)) = UniversalEnvelopingAlgebra.ι k (b.e j))
  (hF : ∀ j, constantCoeff (seriesImage ψ (UhB.F k C t j)) = UniversalEnvelopingAlgebra.ι k (b.f j))
  (hτ : ∀ z : g, ⁅z, τ⁆ = 0)
  (R : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
  (hR : R.val = PowerSeries.map
      (pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom F.val *
    expHalf k g τ * (F⁻¹).val)

include hE hF hτ hR in
/-- **The contraction is central.**  The coefficients of `∑ β ψ(K_{-2ρ}) α`, for
`R = ∑ α ⊗ β` the image of the R-matrix, are in the centre of `U(g)`. -/
theorem coeff_contraction_mem_center (d : ℕ) :
    PowerSeries.coeff d (seriesContraction k g (twistBalance ψ).val R) ∈
      Subalgebra.center k (UniversalEnvelopingAlgebra k g) := by
  set L₀ := PowerSeries.map (factor k g (0 : Fin 2)).toRingHom
  set L₁ := PowerSeries.map (factor k g (1 : Fin 2)).toRingHom
  set κ := (twistBalance ψ).val
  set M := seriesContraction k g κ R
  let a : I → (PowerSeries (UniversalEnvelopingAlgebra k g))ˣ :=
    fun j => Units.map (seriesImage ψ).toMonoidHom (K k C t j)
  have ha : ∀ j, F.val * PowerSeries.map (pull k g fun _ : Fin 2 => some (0 : Fin 1)).toRingHom
      (PowerSeries.map (factor k g (0 : Fin 1)).toRingHom (a j).val) * (F⁻¹).val =
      L₀ (a j).val * L₁ (a j).val := fun j =>
    (hp.twist_comul_seriesImage _).trans (by rw [comul_K, tensorSquare_tmul_seriesImage]; rfl)
  have he : ∀ j, F.val * PowerSeries.map (pull k g fun _ : Fin 2 => some (0 : Fin 1)).toRingHom
      (PowerSeries.map (factor k g (0 : Fin 1)).toRingHom (seriesImage ψ (UhB.E k C t j))) *
        (F⁻¹).val =
      L₀ (seriesImage ψ (UhB.E k C t j)) + L₀ (a j).val * L₁ (seriesImage ψ (UhB.E k C t j)) :=
    fun j => (hp.twist_comul_seriesImage _).trans (by
      rw [comul_E, map_add, map_add, map_add, tensorSquare_tmul_seriesImage,
        tensorSquare_tmul_seriesImage, map_one, map_one, mul_one]
      rfl)
  have hf : ∀ j, F.val * PowerSeries.map (pull k g fun _ : Fin 2 => some (0 : Fin 1)).toRingHom
      (PowerSeries.map (factor k g (0 : Fin 1)).toRingHom
        (seriesImage ψ (UhB.F k C t j * K k C t j))) * (F⁻¹).val =
      L₀ (seriesImage ψ (UhB.F k C t j * K k C t j)) +
        L₀ (a j).val * L₁ (seriesImage ψ (UhB.F k C t j * K k C t j)) :=
    fun j => (hp.twist_comul_seriesImage _).trans (by
      rw [map_mul (UhB.comul k C t), comul_F, comul_K, add_mul, Hadic.tmul_mul_tmul,
        Hadic.tmul_mul_tmul, Units.inv_mul, one_mul, map_add, map_add, map_add,
        tensorSquare_tmul_seriesImage, tensorSquare_tmul_seriesImage, map_one, map_one, mul_one]
      rfl)
  have hcE : ∀ j, Commute M (seriesImage ψ (UhB.E k C t j)) := fun j =>
    commute_contraction_of_twist hτ hR (a j) (ha j) (he j) (by
      simpa only [κ, a, twistBalance, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        map_mul] using
        congrArg (seriesImage ψ) (K_mul_rootK_neg_twoRho_mul_E hC j))
  have hcF : ∀ j, Commute M (seriesImage ψ (UhB.F k C t j * K k C t j)) := fun j =>
    commute_contraction_of_twist hτ hR (a j) (ha j) (hf j) (by
      have h := congrArg (fun z => seriesImage ψ (z * (K k C t j : UhB k C t)))
        (K_mul_rootK_neg_twoRho_mul_F hC j)
      simpa only [κ, a, twistBalance, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        map_mul, mul_assoc] using h)
  have hK : ∀ j, constantCoeff (a j).val = 1 := fun j => by
    obtain ⟨y, hy⟩ := (toModH_eq_iff (k := k) (C := C) (t := t)).mp
      (show toModH k C t (K k C t j : UhB k C t) = toModH k C t 1 by rw [toModH_K, map_one])
    show constantCoeff (seriesImage ψ (K k C t j : UhB k C t)) = 1
    rw [sub_eq_iff_eq_add.mp hy, map_add, map_one, map_add, map_one, add_eq_right]
    simp [seriesImage, Algebra.smul_def, Hadic.FormalSeries.algebraMap_apply]
  refine PowerSeries.coeff_mem_center_of_commute
    (Set.range (fun j => seriesImage ψ (UhB.E k C t j)) ∪
      Set.range fun j => seriesImage ψ (UhB.F k C t j * K k C t j)) (fun m hm => ?_) M ?_ d
  · have hgen : ∀ x : g, Commute m (UniversalEnvelopingAlgebra.ι k x) := by
      let S : LieSubalgebra k g :=
        { carrier := {x | Commute m (UniversalEnvelopingAlgebra.ι k x)}
          add_mem' := fun {x y} hx hy => by
            show Commute _ _
            rw [map_add]
            exact hx.add_right hy
          zero_mem' := by
            show Commute _ _
            rw [map_zero]
            exact Commute.zero_right _
          smul_mem' := fun c x hx => by
            show Commute _ _
            rw [map_smul]
            exact hx.smul_right c
          lie_mem' := fun {x y} hx hy => by
            show Commute _ _
            rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
            exact (hx.mul_right hy).sub_right (hy.mul_right hx) }
      have hS : ⊤ ≤ S := by
        rw [← b.span_ef, LieSubalgebra.lieSpan_le]
        rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
        · show Commute _ _
          rw [← hE j]
          exact hm _ (Or.inl ⟨j, rfl⟩)
        · show Commute _ _
          have h : Commute m (constantCoeff (seriesImage ψ (UhB.F k C t j * K k C t j))) :=
            hm _ (Or.inr ⟨j, rfl⟩)
          rw [map_mul, map_mul, hF j] at h
          rwa [show constantCoeff (seriesImage ψ (K k C t j : UhB k C t)) = 1 from hK j,
            mul_one] at h
      exact fun x => hS (show x ∈ (⊤ : LieSubalgebra k g) from trivial)
    refine Subalgebra.mem_center_iff.mpr fun a => ?_
    exact ((Subalgebra.mem_centralizer_iff k).mp (algHom_mem_of_forall_ι (AlgHom.id k _)
      (Subalgebra.centralizer k {m}) (fun x => (Subalgebra.mem_centralizer_iff k).mpr
        fun n hn => by rw [hn]; exact (hgen x).eq) a) m rfl).symm
  · rintro s (⟨j, rfl⟩ | ⟨j, rfl⟩)
    exacts [hcE j, hcF j]

end IsTwistPackageOp

end UhB

end QuantumGroup

end
