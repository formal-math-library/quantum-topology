/-
The filling of the puncture and the product rules of the torus.
-/
import Canon.Lemmas.Skein.Punctured.Fill
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Skein.TorusDoubleCrossing

/-!
# The filling of the puncture and the product rules of the torus

Filling the puncture gives a homomorphism from the skein algebra of the once-punctured torus to
the skein algebra of the torus with its standard orientation: the homomorphism induced by the
inclusion when the inclusion preserves the orientations, and its composite with the exchange of
the two factors of the torus when it reverses them.  The images `y_u` of the classes of the
curves of the various slopes then satisfy the product rules of the torus, up to a sign `ε` fixed
by the orientation: for `det (u, v) = 1`,
`y_u y_v = A y_(u + ε v) + A⁻¹ y_(u - ε v)` and
`y_(u - ε v) y_(u + ε v) = A² y_u² + A⁻² y_v² - 2 A² - 2 A⁻²`.

## Main results

* `Skein.Punctured.exists_algHom_torus_relations`: the homomorphism, with the images of the unit
  and of the powers of the classes of the curves linearly independent, the class of the loop
  round the puncture sent to the scalar `-(A² + A⁻²)`, and the two product rules.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The product of the classes of the curves of slopes `u - v` and `u + v` of the torus, for
`det (u, v) = 1`: the rule for two curves crossing twice, in this order of the factors. -/
theorem curveClass_torusCurve_sub_mul_add {u v : ℤ × ℤ} (h : u.1 * v.2 - u.2 * v.1 = 1) :
    curveClass Surface.torusOrientation R A (torusCurve (u - v).1 (u - v).2) *
        curveClass Surface.torusOrientation R A (torusCurve (u + v).1 (u + v).2) =
      (A : R) ^ 2 • curveClass Surface.torusOrientation R A (torusCurve u.1 u.2) ^ 2 +
          ((A⁻¹ : Rˣ) : R) ^ 2 •
            curveClass Surface.torusOrientation R A (torusCurve v.1 v.2) ^ 2 -
        algebraMap R (SkeinAlgebra Surface.torusOrientation R A)
          (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2) := by
  have h' : v.1 * (-u.2) - v.2 * (-u.1) = 1 := by linarith
  have key := curveClass_torusCurve_add_mul_sub_of_det_eq_one R A h'
  have e1 : torusCurve (v.1 + -u.1) (v.2 + -u.2) = torusCurve (u - v).1 (u - v).2 := by
    rw [← torusCurve_neg_neg (u - v).1 (u - v).2, Prod.fst_sub, Prod.snd_sub, neg_sub, neg_sub,
      sub_eq_add_neg, sub_eq_add_neg]
  have e2 : torusCurve (v.1 - -u.1) (v.2 - -u.2) = torusCurve (u + v).1 (u + v).2 := by
    rw [sub_neg_eq_add, sub_neg_eq_add, Prod.fst_add, Prod.snd_add, add_comm v.1, add_comm v.2]
  have e3 : ((A ^ (2 : ℤ) : Rˣ) : R) = (A : R) ^ 2 := by
    rw [zpow_ofNat, Units.val_pow_eq_pow_val]
  have e4 : ((A ^ (-2 : ℤ) : Rˣ) : R) = ((A⁻¹ : Rˣ) : R) ^ 2 := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  have e5 : (2 : SkeinAlgebra Surface.torusOrientation R A) =
      (2 : R) • (1 : SkeinAlgebra Surface.torusOrientation R A) := by
    rw [two_smul, one_add_one_eq_two]
  rw [e1, e2, torusCurve_neg_neg, e3, e4] at key
  rw [key, Algebra.algebraMap_eq_smul_one, e5]
  module

/-- A homomorphism to the skein algebra of the torus which sends the class of the curve of
every slope `u` to the class of the curve of slope `κ u` of the torus, for an automorphism `κ`
of the lattice of pairs of integers which multiplies determinants by the sign `ε`, carries the
product rules of the torus to the classes of the curves, with the sign `ε`. -/
theorem relations_of_map_slopeClass
    (φ : SkeinAlgebra o' R A →ₐ[R] SkeinAlgebra Surface.torusOrientation R A)
    (κ : ℤ × ℤ ≃+ ℤ × ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hκ : ∀ u v : ℤ × ℤ,
      (κ u).1 * (κ v).2 - (κ u).2 * (κ v).1 = ε * (u.1 * v.2 - u.2 * v.1))
    (hφ : ∀ u : ℤ × ℤ, IsCoprime u.1 u.2 → φ (slopeClass o' R A u) =
      curveClass Surface.torusOrientation R A (torusCurve (κ u).1 (κ u).2)) :
    (∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
      φ (slopeClass o' R A u) * φ (slopeClass o' R A v) =
        (A : R) • φ (slopeClass o' R A (u + ε • v)) +
          ((A⁻¹ : Rˣ) : R) • φ (slopeClass o' R A (u - ε • v))) ∧
    ∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
      φ (slopeClass o' R A (u - ε • v)) * φ (slopeClass o' R A (u + ε • v)) =
        (A : R) ^ 2 • φ (slopeClass o' R A u) ^ 2 +
          ((A⁻¹ : Rˣ) : R) ^ 2 • φ (slopeClass o' R A v) ^ 2 -
          algebraMap R (SkeinAlgebra Surface.torusOrientation R A)
            (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2) := by
  have hεε : ε * ε = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  -- the images of the classes of the four slopes `u`, `v`, `u + ε v`, `u - ε v`
  have hfacts : ∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
      (κ u).1 * (κ (ε • v)).2 - (κ u).2 * (κ (ε • v)).1 = 1 ∧
      φ (slopeClass o' R A u) =
        curveClass Surface.torusOrientation R A (torusCurve (κ u).1 (κ u).2) ∧
      φ (slopeClass o' R A v) =
        curveClass Surface.torusOrientation R A (torusCurve (κ (ε • v)).1 (κ (ε • v)).2) ∧
      φ (slopeClass o' R A (u + ε • v)) = curveClass Surface.torusOrientation R A
        (torusCurve (κ u + κ (ε • v)).1 (κ u + κ (ε • v)).2) ∧
      φ (slopeClass o' R A (u - ε • v)) = curveClass Surface.torusOrientation R A
        (torusCurve (κ u - κ (ε • v)).1 (κ u - κ (ε • v)).2) := by
    intro u v h
    have hu : IsCoprime u.1 u.2 := ⟨v.2, -v.1, by linarith⟩
    have hv : IsCoprime v.1 v.2 := ⟨-u.2, u.1, by linarith⟩
    have hp : IsCoprime (u + ε • v).1 (u + ε • v).2 := by
      refine ⟨v.2, -v.1, ?_⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination h
    have hm : IsCoprime (u - ε • v).1 (u - ε • v).2 := by
      refine ⟨v.2, -v.1, ?_⟩
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination h
    refine ⟨?_, hφ u hu, ?_, ?_, ?_⟩
    · rw [hκ u (ε • v)]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination ε * ε * h + hεε
    · rw [hφ v hv]
      rcases hε with rfl | rfl
      · rw [one_smul]
      · rw [neg_one_zsmul, map_neg, Prod.fst_neg, Prod.snd_neg, torusCurve_neg_neg]
    · rw [hφ _ hp, map_add]
    · rw [hφ _ hm, map_sub]
  refine ⟨fun u v h => ?_, fun u v h => ?_⟩
  · obtain ⟨hd, e1, e2, e3, e4⟩ := hfacts u v h
    rw [e1, e2, e3, e4]
    exact curveClass_torusCurve_mul_of_det_eq_one R A hd
  · obtain ⟨hd, e1, e2, e3, e4⟩ := hfacts u v h
    rw [e1, e2, e3, e4]
    exact curveClass_torusCurve_sub_mul_add R A hd

/-- **Filling the puncture, with the product rules of the torus.**  There are a sign `ε` and a
homomorphism from the skein algebra of the once-punctured torus to the skein algebra of the
torus with its standard orientation under which the unit and the powers of the classes of the
curves of the various slopes stay linearly independent, the class of the loop round the puncture
becomes the scalar `-(A² + A⁻²)`, and the images `y_u` of the classes of the curves satisfy, for
`det (u, v) = 1`, the rules `y_u y_v = A y_(u + ε v) + A⁻¹ y_(u - ε v)` and
`y_(u - ε v) y_(u + ε v) = A² y_u² + A⁻² y_v² - 2 A² - 2 A⁻²`. -/
theorem exists_algHom_torus_relations :
    ∃ (ε : ℤ) (φ : SkeinAlgebra o' R A →ₐ[R] SkeinAlgebra Surface.torusOrientation R A),
      (ε = 1 ∨ ε = -1) ∧
      LinearIndependent R (fun i => φ (slopeBasis o' R A i)) ∧
      φ (punctureClass o' R A) =
        -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
          (1 : SkeinAlgebra Surface.torusOrientation R A)) ∧
      (∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        φ (slopeClass o' R A u) * φ (slopeClass o' R A v) =
          (A : R) • φ (slopeClass o' R A (u + ε • v)) +
            ((A⁻¹ : Rˣ) : R) • φ (slopeClass o' R A (u - ε • v))) ∧
      ∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        φ (slopeClass o' R A (u - ε • v)) * φ (slopeClass o' R A (u + ε • v)) =
          (A : R) ^ 2 • φ (slopeClass o' R A u) ^ 2 +
            ((A⁻¹ : Rˣ) : R) ^ 2 • φ (slopeClass o' R A v) ^ 2 -
            algebraMap R (SkeinAlgebra Surface.torusOrientation R A)
              (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2) := by
  obtain ⟨o, ho | ho, hp⟩ := exists_orientation_preserves_val o'
  · subst ho
    have hφ : ∀ u : ℤ × ℤ, IsCoprime u.1 u.2 →
        SkeinAlgebra.mapAlgHom (R := R) (A := A) contMDiff_subtype_val Subtype.val_injective hp
            (slopeClass o' R A u) =
          curveClass Surface.torusOrientation R A
            (torusCurve (AddEquiv.refl (ℤ × ℤ) u).1 (AddEquiv.refl (ℤ × ℤ) u).2) :=
      fun u hu => mapAlgHom_val_slopeClass o' R A hp hu
    refine ⟨1, SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective hp, Or.inl rfl,
      (surjective_and_linearIndependent_of_map_slopeClass o' R A _ (AddEquiv.refl _) hφ).2, ?_,
      relations_of_map_slopeClass o' R A _ (AddEquiv.refl _) (Or.inl rfl)
        (fun u v => by rw [one_mul]; rfl) hφ⟩
    rw [mapAlgHom_val_punctureClass, pow_two, pow_two]
  · subst ho
    obtain ⟨σ, hσ⟩ := exists_algEquiv_swap R A
    have hφ : ∀ u : ℤ × ℤ, IsCoprime u.1 u.2 →
        ((σ : SkeinAlgebra (-Surface.torusOrientation) R A →ₐ[R]
            SkeinAlgebra Surface.torusOrientation R A).comp
          (SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective hp))
            (slopeClass o' R A u) =
          curveClass Surface.torusOrientation R A
            (torusCurve ((AddEquiv.prodComm : ℤ × ℤ ≃+ ℤ × ℤ) u).1
              ((AddEquiv.prodComm : ℤ × ℤ ≃+ ℤ × ℤ) u).2) := by
      intro u hu
      show σ (SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective hp
        (slopeClass o' R A u)) = _
      rw [mapAlgHom_val_slopeClass o' R A hp hu, hσ u hu]
      rfl
    refine ⟨-1, _, Or.inr rfl,
      (surjective_and_linearIndependent_of_map_slopeClass o' R A _ AddEquiv.prodComm hφ).2, ?_,
      relations_of_map_slopeClass o' R A _ AddEquiv.prodComm (Or.inr rfl)
        (fun u v => ?_) hφ⟩
    · show σ (SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective hp
        (punctureClass o' R A)) = _
      rw [mapAlgHom_val_punctureClass, map_neg, map_smul, map_one, pow_two, pow_two]
    · show u.2 * v.1 - u.1 * v.2 = -1 * (u.1 * v.2 - u.2 * v.1)
      ring

end Skein.Punctured
