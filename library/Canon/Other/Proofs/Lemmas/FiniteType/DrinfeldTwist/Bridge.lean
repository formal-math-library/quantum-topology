import Canon.Other.Proofs.Algebra.CompletedQuasiHopf
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.QuasiHopf
import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtend
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.ComulTrivialisation
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Linearised
import Canon.Other.Proofs.Lemmas.FiniteType.TwistEquivalence.Braiding

/-!
# The completed Hopf structures of `U(g)[[ℏ]]` through maps of legs

The maps between completed tensor powers of `U(g)` built from the coproduct `Δ₀`, from its twists,
from the counit and from placings of factors are maps of legs, conjugated by the twist. So a
twist `F` of `Δ₀` with coassociative coproduct and universal R-matrix `R` is a trivialised Hopf
algebra, and conversely.

## Main statements

* `Canon.FiniteType.extend_comulFirst_twistComul`, `Canon.FiniteType.extend_comulSecond_twistComul`
* `Canon.FiniteType.isTrivialisedHopf_of_twistComul`
* `IsTrivialisedHopf.coassoc`, `IsTrivialisedHopf.flip_comul_mul`,
  `IsTrivialisedHopf.twistSeries_inv`, `IsTrivialisedHopf.twistRMatrix_eq`
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower PowerSeries

universe u

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g] {n : ℕ}

/-- The coproduct of an element of `g` is the sum of its legs. -/
theorem envelopingComul_ι_sum (x : g) :
    envelopingComul k g (UniversalEnvelopingAlgebra.ι k x) = C (∑ i, leg (k := k) i x) := by
  rw [envelopingComul_ι, Fin.sum_univ_two]

/-- An algebra map out of a tensor power that is a conjugated map of algebras on the legs is so on
every series. -/
theorem extend_eq_conj_of_leg {B : Type*} [Ring B] [Algebra k B]
    (φ : EnvelopingPower k g n →ₐ[k] PowerSeries B) (L : EnvelopingPower k g n →ₐ[k] B)
    (P : (PowerSeries B)ˣ) (h : ∀ i x, φ (leg i x) = P.val * C (L (leg i x)) * P⁻¹.val)
    (u : PowerSeries (EnvelopingPower k g n)) :
    HAdic.extend φ u = P.val * mapAlgHom L u * P⁻¹.val := by
  rw [← HAdic.extend_constSeries_comp L u]
  refine HAdic.extend_conj _ _ _ _ (fun a ↦ ?_) u
  have ha : a ∈ Algebra.adjoin k (Set.range fun p : Fin n × g ↦ leg (k := k) p.1 p.2) := by
    rw [BraidedPair.adjoin_leg]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ hp => obtain ⟨⟨i, x⟩, rfl⟩ := hp; exact h i x
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, mul_add, add_mul]
  | mul a b _ _ ha hb => simp only [map_mul, ha, hb, mul_assoc, Units.inv_mul_cancel_left]

theorem flip_eq_legMapSeries (u : PowerSeries (EnvelopingPower k g 2)) :
    HAdic.flip u = legMapSeries ![some 1, some 0] u :=
  mapAlgHom_placeLegs_eq _ _ (by decide) u

theorem leg12_eq_legMapSeries (u : PowerSeries (EnvelopingPower k g 2)) :
    HAdic.leg12 u = legMapSeries ![some 0, some 1, none] u :=
  mapAlgHom_placeLegs_eq _ _ (by decide) u

theorem leg13_eq_legMapSeries (u : PowerSeries (EnvelopingPower k g 2)) :
    HAdic.leg13 u = legMapSeries ![some 0, none, some 1] u :=
  mapAlgHom_placeLegs_eq _ _ (by decide) u

theorem leg23_eq_legMapSeries (u : PowerSeries (EnvelopingPower k g 2)) :
    HAdic.leg23 u = legMapSeries ![none, some 0, some 1] u :=
  mapAlgHom_placeLegs_eq _ _ (by decide) u

/-- Applying the counit to a factor drops its leg. -/
theorem counitLeg_eq_legMap (j : Fin (n + 1)) :
    HAdic.counitLeg (envelopingCounit k g) j =
      legMap (k := k) (g := g) fun i ↦ some (j.succAbove i) := by
  refine algHom_ext_leg fun i x ↦ (tensorPowerLift_single _ _ i _).trans ?_
  rw [legMap_apply_leg]
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
  · simp [envelopingCounit, Fin.succAbove_ne]
  · simp [Finset.sum_filter, leg]

variable {F R : (PowerSeries (EnvelopingPower k g 2))ˣ}

/-- The twisted coproduct in the first leg is the conjugated coproduct in that leg. -/
theorem extend_comulFirst_twistComul (u : PowerSeries (EnvelopingPower k g 2)) :
    HAdic.extend (comulFirst (HAdic.twistComul (envelopingComul k g) F)) u =
      (legUnit ![some 0, some 1, none] F).val * legMapSeries ![some 0, some 0, some 1] u *
        (legUnit ![some 0, some 1, none] F)⁻¹.val := by
  refine extend_eq_conj_of_leg (comulFirst (HAdic.twistComul (envelopingComul k g) F))
    (legMap ![some (0 : Fin 2), some 0, some 1]) _ (fun i x ↦ ?_) u
  refine (tensorPowerLift_single _ _ i _).trans ?_
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [Matrix.cons_val_zero, AlgHom.comp_apply]
    rw [mapAlgHom_placeLegs_eq _ ![some 0, some 1, none] (by decide)]
    change legMapSeries _ (F.val * envelopingComul k g (UniversalEnvelopingAlgebra.ι k x) *
      F⁻¹.val) = _
    rw [envelopingComul_ι_sum, map_mul, map_mul, ← map_inv]
    congr 2
    simp [legMapSeries, legMap_apply_leg, Fin.sum_univ_two, Fin.sum_univ_three, Finset.sum_filter]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, AlgHom.comp_apply]
    have hc : Commute (legUnit ![some 0, some 1, none] F).val
        (C (leg (k := k) (2 : Fin 3) x)) :=
      ComulTrivialisation.commute_legMapSeries_C_leg _ (by decide) _ x
    rw [legMap_apply_leg, show Finset.univ.filter (fun j : Fin 3 ↦
      (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) j = some 1) = {2} by decide,
      Finset.sum_singleton, hc.eq, mul_assoc, Units.mul_inv, mul_one]
    simp [legSeries, constSeries, mapAlgHom_apply, leg]

/-- The twisted coproduct in the second leg is the conjugated coproduct in that leg. -/
theorem extend_comulSecond_twistComul (u : PowerSeries (EnvelopingPower k g 2)) :
    HAdic.extend (comulSecond (HAdic.twistComul (envelopingComul k g) F)) u =
      (legUnit ![none, some 0, some 1] F).val * legMapSeries ![some 0, some 1, some 1] u *
        (legUnit ![none, some 0, some 1] F)⁻¹.val := by
  refine extend_eq_conj_of_leg (comulSecond (HAdic.twistComul (envelopingComul k g) F))
    (legMap ![some (0 : Fin 2), some 1, some 1]) _ (fun i x ↦ ?_) u
  refine (tensorPowerLift_single _ _ i _).trans ?_
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [Matrix.cons_val_zero, AlgHom.comp_apply]
    have hc : Commute (legUnit ![none, some 0, some 1] F).val
        (C (leg (k := k) (0 : Fin 3) x)) :=
      ComulTrivialisation.commute_legMapSeries_C_leg _ (by decide) _ x
    rw [legMap_apply_leg, show Finset.univ.filter (fun j : Fin 3 ↦
      (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) j = some 0) = {0} by decide,
      Finset.sum_singleton, hc.eq, mul_assoc, Units.mul_inv, mul_one]
    simp [legSeries, constSeries, mapAlgHom_apply, leg]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, AlgHom.comp_apply]
    rw [mapAlgHom_placeLegs_eq _ ![none, some 0, some 1] (by decide)]
    change legMapSeries _ (F.val * envelopingComul k g (UniversalEnvelopingAlgebra.ι k x) *
      F⁻¹.val) = _
    rw [envelopingComul_ι_sum, map_mul, map_mul, ← map_inv]
    congr 2
    simp [legMapSeries, legMap_apply_leg, Fin.sum_univ_two, Fin.sum_univ_three, Finset.sum_filter]

/-- A series that commutes with the diagonal of `g` is invariant, and conversely. -/
theorem isInvariantSeries_iff_commute {u : PowerSeries (EnvelopingPower k g n)} :
    IsInvariantSeries u ↔ ∀ x, Commute (C (∑ i, leg (k := k) i x)) u :=
  ⟨fun h x ↦ PowerSeries.ext fun N ↦ by rw [coeff_C_mul, coeff_mul_C]; exact (h N x).eq,
    fun h N x ↦ by
      have e := congrArg (coeff N) (h x).eq
      rwa [coeff_C_mul, coeff_mul_C] at e⟩

/-- The diagonal of `g` is kept by the maps of legs that occupy every leg. -/
theorem legMapSeries_C_sum_leg {m : ℕ} (f : Fin m → Option (Fin n)) (hf : ∀ j, f j ≠ none) (x : g) :
    legMapSeries f (C (∑ i, leg (k := k) i x)) = C (∑ j, leg j x) := by
  rw [legMapSeries, PowerSeries.map_C]
  refine congrArg C ((map_sum (legMap (k := k) (g := g) f) _ _).trans ?_)
  simp only [legMap_apply_leg, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (hf j)
  simp [hi]

/-- The iterated twisted coproducts of an element of `g`. -/
theorem extend_comulFirst_twistComul_ι (x : g) :
    HAdic.extend (comulFirst (HAdic.twistComul (envelopingComul k g) F))
        (HAdic.twistComul (envelopingComul k g) F (UniversalEnvelopingAlgebra.ι k x)) =
      (legUnit ![some 0, some 1, none] F * legUnit ![some 0, some 0, some 1] F).val *
        C (∑ i, leg (k := k) i x) *
        (legUnit ![some 0, some 1, none] F * legUnit ![some 0, some 0, some 1] F)⁻¹.val := by
  rw [extend_comulFirst_twistComul]
  change _ * legMapSeries _ (F.val * envelopingComul k g _ * F⁻¹.val) * _ = _
  rw [envelopingComul_ι_sum, map_mul, map_mul, legMapSeries_C_sum_leg _ (by decide), mul_inv_rev,
    ← map_inv, ← map_inv]
  simp [mul_assoc]

/-- The iterated twisted coproducts of an element of `g`, in the second leg. -/
theorem extend_comulSecond_twistComul_ι (x : g) :
    HAdic.extend (comulSecond (HAdic.twistComul (envelopingComul k g) F))
        (HAdic.twistComul (envelopingComul k g) F (UniversalEnvelopingAlgebra.ι k x)) =
      (legUnit ![none, some 0, some 1] F * legUnit ![some 0, some 1, some 1] F).val *
        C (∑ i, leg (k := k) i x) *
        (legUnit ![none, some 0, some 1] F * legUnit ![some 0, some 1, some 1] F)⁻¹.val := by
  rw [extend_comulSecond_twistComul]
  change _ * legMapSeries _ (F.val * envelopingComul k g _ * F⁻¹.val) * _ = _
  rw [envelopingComul_ι_sum, map_mul, map_mul, legMapSeries_C_sum_leg _ (by decide), mul_inv_rev,
    ← map_inv, ← map_inv]
  simp [mul_assoc]

/-- Two conjugates of one element agree exactly when the quotient commutes with it. -/
theorem conj_eq_conj_iff {M : Type*} [Monoid M] (u v : Mˣ) (d : M) :
    u.val * d * u⁻¹.val = v.val * d * v⁻¹.val ↔ Commute d (v⁻¹ * u).val := by
  rw [Units.mul_inv_eq_iff_eq_mul, commute_iff_eq, Units.val_mul]
  constructor
  · intro h
    rw [mul_assoc, h]
    simp [mul_assoc]
  · intro h
    rw [mul_assoc, mul_assoc, ← mul_assoc v⁻¹.val] at *
    rw [h]
    simp [mul_assoc]

/-- A twist with coassociative coproduct and universal R-matrix is a trivialised Hopf algebra. -/
theorem isTrivialisedHopf_of_twistComul (hF : HAdic.IsTwist (envelopingCounit k g) F)
    (hF₀ : coeff 0 F.val = 1) (hR₀ : coeff 0 R.val = 1)
    (hl : legMapSeries ![some (1 : Fin 2)] R.val = 1)
    (hr : legMapSeries ![some (0 : Fin 2)] R.val = 1)
    {Δ : UniversalEnvelopingAlgebra k g →ₐ[k] PowerSeries (EnvelopingPower k g 2)}
    (hΔ : HAdic.twistComul (envelopingComul k g) F = Δ)
    (hco : ∀ x, HAdic.extend (comulFirst Δ) (Δ x) = HAdic.extend (comulSecond Δ) (Δ x))
    (hflip : ∀ x, HAdic.flip (Δ x) * R.val = R.val * Δ x)
    (h₁ : HAdic.extend (comulFirst Δ) R.val = HAdic.leg13 R.val * HAdic.leg23 R.val)
    (h₂ : HAdic.extend (comulSecond Δ) R.val = HAdic.leg13 R.val * HAdic.leg12 R.val) :
    IsTrivialisedHopf F R where
  invariant_associator := isInvariantSeries_iff_commute.2 fun x ↦ by
    have e := hco (UniversalEnvelopingAlgebra.ι k x)
    rw [← hΔ, extend_comulFirst_twistComul_ι, extend_comulSecond_twistComul_ι,
      conj_eq_conj_iff] at e
    simpa [gaugedAssociator, mul_inv_rev, mul_assoc] using e
  invariant_rMatrix := isInvariantSeries_iff_commute.2 fun x ↦ by
    have e := hflip (UniversalEnvelopingAlgebra.ι k x)
    rw [← hΔ] at e
    change HAdic.flip (F.val * envelopingComul k g _ * F⁻¹.val) * _ =
      _ * (F.val * envelopingComul k g _ * F⁻¹.val) at e
    rw [envelopingComul_ι_sum, flip_eq_legMapSeries, map_mul, map_mul,
      legMapSeries_C_sum_leg _ (by decide)] at e
    have key : (legUnit ![some 1, some 0] F).val * C (∑ i, leg (k := k) i x) *
        (legUnit ![some 1, some 0] F)⁻¹.val =
          (R * F).val * C (∑ i, leg (k := k) i x) * (R * F)⁻¹.val := by
      rw [← map_inv, mul_inv_rev, Units.val_mul, Units.val_mul]
      rw [← mul_assoc, Units.eq_mul_inv_iff_mul_eq]
      simpa [mul_assoc] using e
    rw [eq_comm, conj_eq_conj_iff] at key
    simpa [gaugedRMatrix, mul_assoc] using key
  comul_first := Units.ext <| by
    rw [← hΔ, extend_comulFirst_twistComul, leg13_eq_legMapSeries, leg23_eq_legMapSeries] at h₁
    exact h₁
  comul_second := Units.ext <| by
    rw [← hΔ, extend_comulSecond_twistComul, leg13_eq_legMapSeries, leg12_eq_legMapSeries] at h₂
    exact h₂
  coeff_zero := hF₀
  coeff_zero_rMatrix := hR₀
  counit_left := Units.ext <| by
    have e := hF.counit_left
    rwa [ComulTrivialisation.counitLeg_eq.1] at e
  counit_right := Units.ext <| by
    have e := hF.counit_right
    rwa [ComulTrivialisation.counitLeg_eq.2] at e
  counit_left_rMatrix := Units.ext hl
  counit_right_rMatrix := Units.ext hr

/-- Twisting by an invariant series keeps the coproduct. -/
theorem twistComul_mul_invariant {f : (PowerSeries (EnvelopingPower k g 2))ˣ}
    (hf : IsInvariantSeries f.val) :
    HAdic.twistComul (envelopingComul k g) (F * f) =
      HAdic.twistComul (envelopingComul k g) F := by
  refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x ↦ ?_)
  change (F * f).val * envelopingComul k g (UniversalEnvelopingAlgebra.ι k x) * (F * f)⁻¹.val =
    F.val * envelopingComul k g (UniversalEnvelopingAlgebra.ι k x) * F⁻¹.val
  rw [envelopingComul_ι_sum, mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [mul_assoc]
  rw [← mul_assoc f.val, ((isInvariantSeries_iff_commute.1 hf x).symm).eq, mul_assoc,
    Units.mul_inv_cancel_left]

namespace IsTrivialisedHopf

variable (h : IsTrivialisedHopf F R)
include h

/-- The twist of a trivialised Hopf algebra is one. -/
theorem isTwist : HAdic.IsTwist (envelopingCounit k g) F where
  counit_left := by
    rw [ComulTrivialisation.counitLeg_eq.1]
    exact congrArg Units.val h.counit_left
  counit_right := by
    rw [ComulTrivialisation.counitLeg_eq.2]
    exact congrArg Units.val h.counit_right

/-- The twisted coproduct of a trivialised Hopf algebra is coassociative. -/
theorem coassoc (x : UniversalEnvelopingAlgebra k g) :
    HAdic.extend (comulFirst (HAdic.twistComul (envelopingComul k g) F))
        (HAdic.twistComul (envelopingComul k g) F x) =
      HAdic.extend (comulSecond (HAdic.twistComul (envelopingComul k g) F))
        (HAdic.twistComul (envelopingComul k g) F x) := by
  let Δ := HAdic.twistComul (envelopingComul k g) F
  refine AlgHom.congr_fun (φ₁ := (HAdic.extend (comulFirst Δ)).comp Δ)
    (φ₂ := (HAdic.extend (comulSecond Δ)).comp Δ)
    (UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun y ↦ ?_)) x
  change HAdic.extend (comulFirst Δ) (Δ (UniversalEnvelopingAlgebra.ι k y)) =
    HAdic.extend (comulSecond Δ) (Δ (UniversalEnvelopingAlgebra.ι k y))
  simp only [Δ]
  rw [extend_comulFirst_twistComul_ι, extend_comulSecond_twistComul_ι, conj_eq_conj_iff]
  simpa [gaugedAssociator, mul_inv_rev, mul_assoc] using
    isInvariantSeries_iff_commute.1 h.invariant_associator y

/-- The two counits are neutral for the twisted coproduct. -/
theorem counit_comul (x : UniversalEnvelopingAlgebra k g) (j : Fin 2) :
    mapAlgHom (HAdic.counitLeg (envelopingCounit k g) j)
      (HAdic.twistComul (envelopingComul k g) F x) = legSeries 0 (C x) := by
  refine AlgHom.congr_fun (φ₁ := (mapAlgHom (HAdic.counitLeg (envelopingCounit k g) j)).comp
      (HAdic.twistComul (envelopingComul k g) F))
    (φ₂ := (legSeries (k := k) (A := UniversalEnvelopingAlgebra k g) (0 : Fin 1)).comp
      (constSeries k (UniversalEnvelopingAlgebra k g)))
    (UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun y ↦ ?_)) x
  change mapAlgHom (HAdic.counitLeg (envelopingCounit k g) j)
      (F.val * envelopingComul k g (UniversalEnvelopingAlgebra.ι k y) * F⁻¹.val) =
    legSeries (k := k) (0 : Fin 1) (C (UniversalEnvelopingAlgebra.ι k y))
  have e : ∀ u, mapAlgHom (HAdic.counitLeg (envelopingCounit k g) j) u =
      legMapSeries (fun i ↦ some (j.succAbove i)) u := fun u ↦ by
    rw [counitLeg_eq_legMap]; rfl
  have hu : legUnit (fun i : Fin 1 ↦ some (j.succAbove i)) F = 1 := by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [show (fun i : Fin 1 ↦ some ((0 : Fin 2).succAbove i)) = ![some 1] by decide]
      exact h.counit_left
    · rw [show (fun i : Fin 1 ↦ some ((1 : Fin 2).succAbove i)) = ![some 0] by decide]
      exact h.counit_right
  rw [e, envelopingComul_ι_sum, map_mul, map_mul, legMapSeries_C_sum_leg _ (by simp),
    ← coe_legUnit, ← coe_legUnit, map_inv, hu]
  simp [legSeries, mapAlgHom_apply, leg]

/-- The R-matrix intertwines the twisted coproduct with its opposite. -/
theorem flip_comul_mul (x : UniversalEnvelopingAlgebra k g) :
    HAdic.flip (HAdic.twistComul (envelopingComul k g) F x) * R.val =
      R.val * HAdic.twistComul (envelopingComul k g) F x := by
  let G := (legUnit ![some 1, some 0] F)⁻¹ * R * F
  suffices h' : HAdic.flip.comp (HAdic.twistComul (envelopingComul k g) F) =
      HAdic.twistComul (envelopingComul k g) (R * F) by
    have e := AlgHom.congr_fun h' x
    rw [AlgHom.comp_apply] at e
    rw [e]
    simp [HAdic.twistComul, mul_assoc]
  refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun y ↦ ?_)
  change HAdic.flip (F.val * envelopingComul k g (UniversalEnvelopingAlgebra.ι k y) * F⁻¹.val) =
    (R * F).val * envelopingComul k g (UniversalEnvelopingAlgebra.ι k y) * (R * F)⁻¹.val
  rw [envelopingComul_ι_sum, flip_eq_legMapSeries, map_mul, map_mul,
    legMapSeries_C_sum_leg _ (by decide), ← coe_legUnit, ← coe_legUnit, map_inv, eq_comm,
    conj_eq_conj_iff]
  simpa [gaugedRMatrix, mul_assoc] using isInvariantSeries_iff_commute.1 h.invariant_rMatrix y

/-- The Hopf hexagon in the first factor. -/
theorem extend_comulFirst_rMatrix :
    HAdic.extend (comulFirst (HAdic.twistComul (envelopingComul k g) F)) R.val =
      HAdic.leg13 R.val * HAdic.leg23 R.val := by
  rw [extend_comulFirst_twistComul, leg13_eq_legMapSeries, leg23_eq_legMapSeries]
  exact congrArg Units.val h.comul_first

/-- The Hopf hexagon in the second factor. -/
theorem extend_comulSecond_rMatrix :
    HAdic.extend (comulSecond (HAdic.twistComul (envelopingComul k g) F)) R.val =
      HAdic.leg13 R.val * HAdic.leg12 R.val := by
  rw [extend_comulSecond_twistComul, leg13_eq_legMapSeries, leg12_eq_legMapSeries]
  exact congrArg Units.val h.comul_second

omit h in
/-- The twist back trivialises the gauged associator. -/
theorem twistSeries_inv : twistSeries F⁻¹ (gaugedAssociator F).val = 1 := by
  have e : legUnit ![none, some 0, some 1] F * legUnit ![some 0, some 1, some 1] F *
      gaugedAssociator F * (legUnit ![some 0, some 0, some 1] F)⁻¹ *
      (legUnit ![some 0, some 1, none] F)⁻¹ = 1 := by
    simp only [gaugedAssociator]; group
  simpa [twistSeries, coe_legUnit, ← map_inv] using congrArg Units.val e

omit h in
/-- The R-matrix is the twist of the gauged one. -/
theorem twistRMatrix_eq : HAdic.twistRMatrix F (gaugedRMatrix F R).val = R.val := by
  have e : legUnit ![some 1, some 0] F * gaugedRMatrix F R * F⁻¹ = R := by
    simp only [gaugedRMatrix]; group
  simpa [HAdic.twistRMatrix, flip_eq_legMapSeries, coe_legUnit] using congrArg Units.val e

end IsTrivialisedHopf

end Canon.FiniteType

end
