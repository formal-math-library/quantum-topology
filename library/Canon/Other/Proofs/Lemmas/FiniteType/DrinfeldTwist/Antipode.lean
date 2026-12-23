import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtendLinear
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Contraction

/-!
# Antipodes of a trivialised Hopf algebra

Let `F` be a twist of `Δ₀` on `U(g)[[ℏ]]` with coassociative coproduct. With `v = F₁ S(F₂)` and
`w = S(F̄₁) F̄₂` for `F̄ = F⁻¹`, the element `c = v w` is the contraction of the gauged associator,
    so
it is central, and equals `w v`. Hence `(S, c⁻¹, 1)` is an antipode of the quasi-Hopf algebra and
`u ↦ v S(u) v⁻¹` one of the twisted Hopf algebra.

## Main statements

* `IsTrivialisedHopf.isQuasitriangularQuasiHopf`
* `IsTrivialisedHopf.isQuasitriangularHopf`
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower PowerSeries HAdic

universe u

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g] {m n : ℕ}

/-- A linear map that cannot tell two maps apart after multiplication on the left cannot do so on
series. -/
theorem mapCoeff_mul_congr {M : EnvelopingPower k g n →ₗ[k] UniversalEnvelopingAlgebra k g}
    {f r : Fin n → Option (Fin m)}
    (h : ∀ z u, M (z * legMap f u) = M (z * legMap r u))
    (w : PowerSeries (EnvelopingPower k g n)) (u : PowerSeries (EnvelopingPower k g m)) :
    mapCoeff M (w * legMapSeries f u) = mapCoeff M (w * legMapSeries r u) := by
  ext N
  simp [legMapSeries, PowerSeries.coeff_mul, h]

/-- The same with multiplication on the right. -/
theorem mapCoeff_congr_mul {M : EnvelopingPower k g n →ₗ[k] UniversalEnvelopingAlgebra k g}
    {f r : Fin n → Option (Fin m)}
    (h : ∀ z u, M (legMap f u * z) = M (legMap r u * z))
    (w : PowerSeries (EnvelopingPower k g n)) (u : PowerSeries (EnvelopingPower k g m)) :
    mapCoeff M (legMapSeries f u * w) = mapCoeff M (legMapSeries r u * w) := by
  ext N
  simp [legMapSeries, PowerSeries.coeff_mul, h]

/-- A series commuting with `g` commutes with every series. -/
theorem commute_of_ι {c : PowerSeries (UniversalEnvelopingAlgebra k g)}
    (h : ∀ x, Commute c (C (UniversalEnvelopingAlgebra.ι k x)))
    (u : PowerSeries (UniversalEnvelopingAlgebra k g)) : Commute c u := by
  have hall : ∀ a : UniversalEnvelopingAlgebra k g, Commute c (C a) := fun a ↦ by
    refine enveloping_induction (P := fun a ↦ Commute c (C a)) (fun r ↦ ?_) h
      (fun a b ha hb ↦ ?_) (fun a b ha hb ↦ ?_) a
    · rw [← algebraMap_apply (r := r)]; exact Algebra.commute_algebraMap_right r c
    · rw [map_add]; exact ha.add_right hb
    · rw [map_mul]; exact ha.mul_right hb
  refine commute_of_coeff fun i j ↦ ?_
  simpa [commute_iff_eq, coeff_mul_C, coeff_C_mul] using
    congrArg (coeff i) (hall (coeff j u)).eq

variable (k g) in
/-- The antipode of `U(g)` on every coefficient. -/
def seriesAntipode : PowerSeries (UniversalEnvelopingAlgebra k g) ≃ₗ[k]
    PowerSeries (UniversalEnvelopingAlgebra k g) :=
  LinearEquiv.ofInvolutive (mapCoeff (envelopingAntipode k g)) fun u ↦ by
    ext N
    simp [envelopingAntipode_antipode]

theorem coeff_seriesAntipode (u : PowerSeries (UniversalEnvelopingAlgebra k g)) (N : ℕ) :
    coeff N (seriesAntipode k g u) = envelopingAntipode k g (coeff N u) :=
  coeff_mapCoeff _ _ _

theorem seriesAntipode_C (a : UniversalEnvelopingAlgebra k g) :
    seriesAntipode k g (C a) = C (envelopingAntipode k g a) := mapCoeff_C _ _

theorem isAntiAutomorphism_seriesAntipode : IsAntiAutomorphism (seriesAntipode k g) := by
  refine ⟨?_, fun x y ↦ ?_, ?_⟩
  · rw [← map_one C, seriesAntipode_C, envelopingAntipode_one]
  · ext N
    rw [coeff_seriesAntipode, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum,
      ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp [coeff_seriesAntipode, envelopingAntipode_mul]
  · ext N
    rw [coeff_seriesAntipode, coeff_X]
    split_ifs <;> simp [envelopingAntipode_one]

theorem envelopingComul_apply (a : UniversalEnvelopingAlgebra k g) :
    envelopingComul k g a =
      C (UniversalEnvelopingAlgebra.lift k (ComulTrivialisation.diag k g 2) a) := by
  refine AlgHom.congr_fun (φ₂ := (constSeries k _).comp
    (UniversalEnvelopingAlgebra.lift k (ComulTrivialisation.diag k g 2)))
    (UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x ↦ ?_)) a
  change envelopingComul k g (UniversalEnvelopingAlgebra.ι k x) =
    C (UniversalEnvelopingAlgebra.lift k (ComulTrivialisation.diag k g 2)
      (UniversalEnvelopingAlgebra.ι k x))
  rw [envelopingComul_ι_sum, UniversalEnvelopingAlgebra.lift_ι_apply,
    ComulTrivialisation.diag_apply]

theorem mapCoeff_mul_comul (w : PowerSeries (EnvelopingPower k g 2)) (a :
    UniversalEnvelopingAlgebra k g) :
    mapCoeff (contractRight k g) (w * envelopingComul k g a) =
      envelopingCounit k g a • mapCoeff (contractRight k g) w := by
  ext N
  simp [envelopingComul_apply, coeff_mul_C, contractRight_mul_comul]

theorem mapCoeff_comul_mul (w : PowerSeries (EnvelopingPower k g 2)) (a :
    UniversalEnvelopingAlgebra k g) :
    mapCoeff (contractLeft k g) (envelopingComul k g a * w) =
      envelopingCounit k g a • mapCoeff (contractLeft k g) w := by
  ext N
  simp [envelopingComul_apply, coeff_C_mul, contractLeft_comul_mul]

theorem mapCoeff_legProduct_one {f : Fin n → (UniversalEnvelopingAlgebra k g) →ₗ[k]
    UniversalEnvelopingAlgebra k g} (h : ∀ i, f i 1 = 1) :
    mapCoeff (legProduct f) 1 = 1 := by
  rw [← map_one C, mapCoeff_C, legProduct_one h, map_one]

/-- The contraction `a S(b) c` of two series placed in the legs `1, 2` and `0, 1`. -/
theorem mapCoeff_contractMiddle_pairs (p q : PowerSeries (EnvelopingPower k g 2)) :
    mapCoeff (contractMiddle k g)
        (legMapSeries ![none, some 0, some 1] p * legMapSeries ![some 0, some 1, none] q) =
      mapCoeff (contractRight k g) q * mapCoeff (contractLeft k g) p := by
  ext N
  rw [coeff_mapCoeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum,
    ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [legMapSeries, contractMiddle_pairs]

/-- The contraction `S(a) b S(c)` of two series placed in the legs `0, 1` and `1, 2`. -/
theorem mapCoeff_contractOuter_pairs (p q : PowerSeries (EnvelopingPower k g 2)) :
    mapCoeff (contractOuter k g)
        (legMapSeries ![some 0, some 1, none] p * legMapSeries ![none, some 0, some 1] q) =
      mapCoeff (contractLeft k g) p * mapCoeff (contractRight k g) q := by
  ext N
  rw [coeff_mapCoeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [legMapSeries, contractOuter_pairs]

/-- A series beginning with one is invertible. -/
theorem isUnit_of_coeff_zero {u : PowerSeries (UniversalEnvelopingAlgebra k g)}
    (h : coeff 0 u = 1) : IsUnit u :=
  isUnit_iff_constantCoeff.2 (by rw [← coeff_zero_eq_constantCoeff_apply, h]; exact isUnit_one)

/-- The first counit leaves the cocommutative coproduct. -/
theorem counit_envelopingComul (j : Fin 2) (x : UniversalEnvelopingAlgebra k g) :
    mapAlgHom (counitLeg (envelopingCounit k g) j) (envelopingComul k g x) =
      legSeries 0 (C x) := by
  refine AlgHom.congr_fun
    (φ₁ := (mapAlgHom (counitLeg (envelopingCounit k g) j)).comp (envelopingComul k g))
    (φ₂ := (legSeries (k := k) (A := UniversalEnvelopingAlgebra k g) (0 : Fin 1)).comp
      (constSeries k (UniversalEnvelopingAlgebra k g)))
    (UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun y ↦ ?_)) x
  change mapAlgHom (counitLeg (envelopingCounit k g) j)
      (envelopingComul k g (UniversalEnvelopingAlgebra.ι k y)) =
    legSeries (k := k) (0 : Fin 1) (C (UniversalEnvelopingAlgebra.ι k y))
  rw [envelopingComul_ι_sum, counitLeg_eq_legMap]
  change legMapSeries _ _ = _
  rw [legMapSeries_C_sum_leg _ (by simp)]
  simp [legSeries, mapAlgHom_apply, leg]

namespace IsTrivialisedHopf

variable {F R : (PowerSeries (EnvelopingPower k g 2))ˣ} (h : IsTrivialisedHopf F R)
include h

/-- The normalised twist is invisible in an empty leg. -/
theorem legMapSeries_counit_left (f : Fin 3 → Option (Fin 1)) (f' : Fin 3 → Option (Fin 2))
    (e : ∀ j, (f j).bind ![some (1 : Fin 2)] = f' j) (F' : (PowerSeries (EnvelopingPower k g 2))ˣ)
    (hF : F' = F ∨ F' = F⁻¹) : legMapSeries f' F'.val = 1 := by
  rw [← coe_legUnit, ← legUnit_legUnit e]
  rcases hF with rfl | rfl <;> simp [h.counit_left]

/-- The same on the other side. -/
theorem legMapSeries_counit_right (f : Fin 3 → Option (Fin 1)) (f' : Fin 3 → Option (Fin 2))
    (e : ∀ j, (f j).bind ![some (0 : Fin 2)] = f' j) (F' : (PowerSeries (EnvelopingPower k g 2))ˣ)
    (hF : F' = F ∨ F' = F⁻¹) : legMapSeries f' F'.val = 1 := by
  rw [← coe_legUnit, ← legUnit_legUnit e]
  rcases hF with rfl | rfl <;> simp [h.counit_right]

/-- The contraction of the gauged associator. -/
theorem contractMiddle_associator :
    mapCoeff (contractMiddle k g) (gaugedAssociator F).val =
      mapCoeff (contractRight k g) F.val * mapCoeff (contractLeft k g) F⁻¹.val := by
  simp only [gaugedAssociator, ← map_inv, Units.val_mul, coe_legUnit]
  rw [mapCoeff_mul_congr contractMiddle_mul_legMap,
    h.legMapSeries_counit_left ![none, none, some 0]
      ![none, none, some 1] (by decide) F (Or.inl rfl), mul_one,
    mul_assoc, mapCoeff_congr_mul contractMiddle_legMap_mul,
    h.legMapSeries_counit_right ![some 0, none, none]
      ![some 0, none, none] (by decide) F⁻¹ (Or.inr rfl), one_mul,
    mapCoeff_contractMiddle_pairs]

/-- The contraction of the inverse of the gauged associator. -/
theorem contractOuter_associator_inv :
    mapCoeff (contractOuter k g) (gaugedAssociator F)⁻¹.val =
      mapCoeff (contractLeft k g) F⁻¹.val * mapCoeff (contractRight k g) F.val := by
  have e : (gaugedAssociator F)⁻¹ = legUnit ![some 0, some 0, some 1] F⁻¹ *
      (legUnit ![some 0, some 1, none] F⁻¹ * legUnit ![none, some 0, some 1] F *
        legUnit ![some 0, some 1, some 1] F) := by
    simp only [gaugedAssociator, map_inv]; group
  simp only [e, Units.val_mul, coe_legUnit]
  rw [mapCoeff_congr_mul contractOuter_legMap_mul,
    h.legMapSeries_counit_left ![none, none, some 0]
      ![none, none, some 1] (by decide) F⁻¹ (Or.inr rfl), one_mul,
    mapCoeff_mul_congr contractOuter_mul_legMap,
    h.legMapSeries_counit_right ![some 0, none, none]
      ![some 0, none, none] (by decide) F (Or.inl rfl), mul_one,
    mapCoeff_contractOuter_pairs]

/-- The contraction of the invariant gauged associator is central. -/
theorem commute_contractMiddle (u : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    Commute (mapCoeff (contractMiddle k g) (gaugedAssociator F).val) u := by
  refine commute_of_ι (fun x ↦ ?_) u
  ext N
  rw [coeff_mul_C, coeff_C_mul, coeff_mapCoeff, ← contractMiddle_mul_diag,
    ← contractMiddle_diag_mul, (h.invariant_associator N x).eq]

/-- The elements `v`, `w` and the central `c = v w = w v` of the antipodes. -/
theorem exists_contractions :
    ∃ v c : (PowerSeries (UniversalEnvelopingAlgebra k g))ˣ,
      v.val = mapCoeff (contractRight k g) F.val ∧
      v.val * mapCoeff (contractLeft k g) F⁻¹.val = c.val ∧
      mapCoeff (contractLeft k g) F⁻¹.val * v.val = c.val ∧
      mapCoeff (contractMiddle k g) (gaugedAssociator F).val = c.val ∧
      ∀ u, Commute c.val u := by
  let fR : Fin 2 → (UniversalEnvelopingAlgebra k g) →ₗ[k] UniversalEnvelopingAlgebra k g :=
      ![LinearMap.id, envelopingAntipode k g]
  have hv : coeff 0 (mapCoeff (contractRight k g) F.val) = 1 := by
    rw [coeff_mapCoeff, h.coeff_zero]
    exact legProduct_one (f := fR) fun i ↦ by
      fin_cases i <;> simp [fR, envelopingAntipode_one]
  have hc : coeff 0 (mapCoeff (contractMiddle k g) (gaugedAssociator F).val) = 1 := by
    rw [coeff_mapCoeff, h.coeff_zero_associator]
    exact legProduct_one fun i ↦ by fin_cases i <;> simp [envelopingAntipode_one]
  let v := (isUnit_of_coeff_zero hv).unit
  let c := (isUnit_of_coeff_zero hc).unit
  have e : v.val * mapCoeff (contractLeft k g) F⁻¹.val = c.val :=
    h.contractMiddle_associator.symm
  have hcc : ∀ u, Commute c.val u := h.commute_contractMiddle
  refine ⟨v, c, rfl, e, ?_, rfl, hcc⟩
  have e' : mapCoeff (contractLeft k g) F⁻¹.val = v⁻¹.val * c.val := by
    rw [← e, Units.inv_mul_cancel_left]
  rw [e', mul_assoc, (hcc v.val).eq, Units.inv_mul_cancel_left]

/-- The cocommutative coproduct, the gauged associator and the gauged R-matrix form a
quasitriangular quasi-Hopf algebra. -/
theorem isQuasitriangularQuasiHopf :
    IsQuasitriangularQuasiHopf (envelopingComul k g) (envelopingCounit k g) (gaugedAssociator F)
      (gaugedRMatrix F R).val := by
  have hp := h.isHexagonPair
  have hval : ∀ {a b : ℕ} (f : Fin b → Option (Fin a))
      (u : (PowerSeries (EnvelopingPower k g a))ˣ),
      legMapSeries f u⁻¹.val = ((legUnit f u)⁻¹).val := fun f u ↦ by rw [← map_inv]; rfl
  refine ⟨fun x ↦ ?_, ?_, counit_envelopingComul 0, counit_envelopingComul 1, ?_, ?_,
    Units.isUnit _, fun x ↦ ?_, ?_, ?_⟩
  · have hd : ∀ y : g,
        extend (comulSecond (envelopingComul k g))
            (envelopingComul k g (UniversalEnvelopingAlgebra.ι k y)) =
          C (∑ i, leg (k := k) i y) ∧
        extend (comulFirst (envelopingComul k g))
            (envelopingComul k g (UniversalEnvelopingAlgebra.ι k y)) =
          C (∑ i, leg (k := k) i y) := fun y ↦ by
      rw [envelopingComul_ι_sum, extend_comulSecond_eq, extend_comulFirst_eq,
        legMapSeries_C_sum_leg _ (by decide), legMapSeries_C_sum_leg _ (by decide)]
      exact ⟨rfl, rfl⟩
    refine enveloping_induction (P := fun x ↦
      extend (comulSecond (envelopingComul k g)) (envelopingComul k g x) * (gaugedAssociator F).val
        =
        (gaugedAssociator F).val * extend (comulFirst (envelopingComul k g)) (envelopingComul k g
          x))
      (fun r ↦ ?_) (fun y ↦ ?_) (fun a b ha hb ↦ ?_)
      (fun a b ha hb ↦ ?_) x
    · simp only [AlgHom.commutes, Algebra.commutes]
    · rw [(hd y).1, (hd y).2]
      exact (isInvariantSeries_iff_commute.1 h.invariant_associator y).eq
    · simp only [map_add, add_mul, mul_add, ha, hb]
    · simp only [map_mul]
      rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  · rw [(extend_comulLeg_eq _).1, (extend_comulLeg_eq _).2.1, (extend_comulLeg_eq _).2.2,
      mapAlgHom_placeLegs_eq _ ![none, some 0, some 1, some 2] (by decide),
      mapAlgHom_placeLegs_eq _ ![some 0, some 1, some 2, none] (by decide)]
    exact hp.pentagon.symm
  · rw [counitLeg_eq_legMap]
    exact hp.counit 1
  · obtain ⟨v, c, hv, -, hwv, hΦ, hcc⟩ := h.exists_contractions
    have hci : ∀ u, Commute c⁻¹.val u := fun u ↦ (hcc u).units_inv_left
    refine ⟨seriesAntipode k g, c⁻¹.val, 1, isAntiAutomorphism_seriesAntipode,
      fun x ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
    · rw [contract_eq _ (LinearMap.mulRight k c⁻¹.val ∘ₗ mapCoeff (contractLeft k g))
        (fun u ↦ by simp [mapCoeff_X_mul, mul_assoc]) fun a ↦ ?_]
      · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
        rw [← mul_one (envelopingComul k g x), mapCoeff_comul_mul,
          mapCoeff_legProduct_one (fun i ↦ by fin_cases i <;> simp [envelopingAntipode_one]),
          smul_mul_assoc, one_mul]
      · simp [mapCoeff_C, legProduct_tprod, List.ofFn_succ, seriesAntipode_C, constSeries,
          mul_assoc, (hci (C (a 1))).eq]
    · rw [contract_eq _ (mapCoeff (contractRight k g)) (fun u ↦ mapCoeff_X_mul _ u) fun a ↦ ?_]
      · rw [← one_mul (envelopingComul k g x), mapCoeff_mul_comul,
          mapCoeff_legProduct_one (fun i ↦ by fin_cases i <;> simp [envelopingAntipode_one])]
      · simp [mapCoeff_C, legProduct_tprod, List.ofFn_succ, seriesAntipode_C, constSeries]
    · rw [contract_eq _ (LinearMap.mulRight k c⁻¹.val ∘ₗ mapCoeff (contractMiddle k g))
        (fun u ↦ by simp [mapCoeff_X_mul, mul_assoc]) fun a ↦ ?_]
      · simp [hΦ]
      · simp [mapCoeff_C, legProduct_tprod, List.ofFn_succ, seriesAntipode_C, constSeries,
          mul_assoc, (hci (C (a 2))).eq]
    · rw [contract_eq _ (LinearMap.mulRight k c⁻¹.val ∘ₗ mapCoeff (contractOuter k g))
        (fun u ↦ by simp [mapCoeff_X_mul, mul_assoc]) fun a ↦ ?_]
      · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
        rw [h.contractOuter_associator_inv, ← hv, hwv, Units.mul_inv]
      · simp [mapCoeff_C, legProduct_tprod, List.ofFn_succ, seriesAntipode_C, constSeries,
          mul_assoc, (hci (C (a 1) * C (envelopingAntipode k g (a 2)))).eq]
  · have e₁ : flip (envelopingComul k g x) = envelopingComul k g x := by
      refine AlgHom.congr_fun (φ₁ := flip.comp (envelopingComul k g))
        (UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun y ↦ ?_)) x
      change flip (envelopingComul k g (UniversalEnvelopingAlgebra.ι k y)) =
        envelopingComul k g (UniversalEnvelopingAlgebra.ι k y)
      rw [envelopingComul_ι_sum, flip_eq_legMapSeries, legMapSeries_C_sum_leg _ (by decide)]
    have e₂ := AlgHom.congr_fun (twistComul_mul_invariant (F := 1) hp.invariant_rMatrix) x
    rw [one_mul] at e₂
    have e₃ : (gaugedRMatrix F R).val * envelopingComul k g x * (gaugedRMatrix F R)⁻¹.val =
        envelopingComul k g x := e₂.trans (by simp [twistComul])
    rw [e₁]
    exact ((Units.mul_inv_eq_iff_eq_mul _).1 e₃).symm
  · rw [extend_comulFirst_eq, leg13_eq_legMapSeries, leg23_eq_legMapSeries,
      mapAlgHom_placeLegs_eq _ ![some 1, some 2, some 0] (by decide),
      mapAlgHom_placeLegs_eq _ ![some 0, some 2, some 1] (by decide), hval]
    exact congrArg Units.val hp.hexagon_first
  · have e : legUnit ![some 0, some 1, some 1] (gaugedRMatrix F R) =
        (legUnit ![some 2, some 0, some 1] (gaugedAssociator F))⁻¹ *
          legUnit ![some 0, none, some 1] (gaugedRMatrix F R) *
          legUnit ![some 1, some 0, some 2] (gaugedAssociator F) *
          legUnit ![some 0, some 1, none] (gaugedRMatrix F R) * (gaugedAssociator F)⁻¹ := by
      rw [mul_assoc (legUnit ![some 2, some 0, some 1] (gaugedAssociator F))⁻¹,
        mul_assoc (legUnit ![some 2, some 0, some 1] (gaugedAssociator F))⁻¹,
        ← h.hexagonSecond]
      group
    rw [extend_comulSecond_eq, leg13_eq_legMapSeries, leg12_eq_legMapSeries,
      mapAlgHom_placeLegs_eq _ ![some 2, some 0, some 1] (by decide),
      mapAlgHom_placeLegs_eq _ ![some 1, some 0, some 2] (by decide), hval]
    exact congrArg Units.val e

/-- The twisted coproduct and R-matrix form a quasitriangular Hopf algebra. -/
theorem isQuasitriangularHopf :
    IsQuasitriangularHopf (twistComul (envelopingComul k g) F) (envelopingCounit k g) R.val := by
  refine ⟨h.coassoc, fun x ↦ h.counit_comul x 0, fun x ↦ h.counit_comul x 1, ?_, R.isUnit,
    h.flip_comul_mul, h.extend_comulFirst_rMatrix, h.extend_comulSecond_rMatrix⟩
  obtain ⟨v, c, hv, hvw, -, -, hcc⟩ := h.exists_contractions
  have hci : ∀ u, Commute c⁻¹.val u := fun u ↦ (hcc u).units_inv_left
  let w := mapCoeff (contractLeft k g) F⁻¹.val
  have hvi : v⁻¹.val = w * c⁻¹.val := by
    rw [← mul_one v⁻¹.val, ← c.mul_inv, ← hvw, mul_assoc, Units.inv_mul_cancel_left]
  let S : PowerSeries (UniversalEnvelopingAlgebra k g) ≃ₗ[k]
      PowerSeries (UniversalEnvelopingAlgebra k g) := (seriesAntipode k g).trans
    { LinearMap.mulRight k v⁻¹.val ∘ₗ LinearMap.mulLeft k v.val with
      invFun := fun u ↦ v⁻¹.val * u * v.val
      left_inv := fun u ↦ by simp [mul_assoc]
      right_inv := fun u ↦ by simp [mul_assoc] }
  have hS : ∀ u, S u = v.val * seriesAntipode k g u * v⁻¹.val := fun u ↦ rfl
  have hA := isAntiAutomorphism_seriesAntipode (k := k) (g := g)
  refine ⟨S, ⟨?_, fun x y ↦ ?_, ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hS, hA.1, mul_one, Units.mul_inv]
  · simp only [hS, hA.2.1, mul_assoc, Units.inv_mul_cancel_left]
  · rw [hS, hA.2.2, (commute_X v.val).eq, mul_assoc, Units.mul_inv, mul_one]
  · rw [contract_eq _ (LinearMap.mulRight k c⁻¹.val ∘ₗ LinearMap.mulLeft k v.val ∘ₗ
      mapCoeff (contractLeft k g) ∘ₗ LinearMap.mulLeft k F⁻¹.val)
      (fun u ↦ ?_) fun a ↦ ?_]
    · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
      rw [show twistComul (envelopingComul k g) F x = F.val * envelopingComul k g x * F⁻¹.val
          from rfl, mul_assoc F.val, Units.inv_mul_cancel_left, mapCoeff_comul_mul, mul_smul_comm,
        smul_mul_assoc, hvw, Units.mul_inv, Algebra.algebraMap_eq_smul_one]
    · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
      rw [← mul_assoc F⁻¹.val, (commute_X F⁻¹.val).eq, mul_assoc X, mapCoeff_X_mul,
        ← mul_assoc v.val, (commute_X v.val).eq]
      simp only [mul_assoc]
    · have e : mapCoeff (contractLeft k g) (F⁻¹.val * C (PiTensorProduct.tprod k a)) =
          C (envelopingAntipode k g (a 0)) * w * C (a 1) := by
        ext N
        simp [w, coeff_mul_C, coeff_C_mul, contractLeft_mul_tprod, mul_assoc]
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, e]
      simp [List.ofFn_succ, hS, seriesAntipode_C, constSeries, hvi, w, mul_assoc,
        (hci (C (a 1))).eq]
  · rw [contract_eq _ (LinearMap.mulRight k v⁻¹.val ∘ₗ mapCoeff (contractRight k g) ∘ₗ
      LinearMap.mulRight k F.val) (fun u ↦ by simp [mapCoeff_X_mul, mul_assoc]) fun a ↦ ?_]
    · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
      rw [show twistComul (envelopingComul k g) F x = F.val * envelopingComul k g x * F⁻¹.val
          from rfl, mul_assoc _ F⁻¹.val, Units.inv_mul, mul_one, mapCoeff_mul_comul, ← hv,
        smul_mul_assoc,
        Units.mul_inv, Algebra.algebraMap_eq_smul_one]
    · have e : mapCoeff (contractRight k g) (C (PiTensorProduct.tprod k a) * F.val) =
          C (a 0) * v.val * C (envelopingAntipode k g (a 1)) := by
        ext N
        simp [hv, coeff_mul_C, coeff_C_mul, contractRight_tprod_mul, mul_assoc]
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, e]
      simp [List.ofFn_succ, hS, seriesAntipode_C, constSeries, mul_assoc]

end IsTrivialisedHopf

end Canon.FiniteType

end
