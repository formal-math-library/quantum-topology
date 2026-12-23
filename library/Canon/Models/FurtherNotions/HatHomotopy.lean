/-
Homotopy equivalent bigraded complexes have isomorphic hat homologies.
-/
import Canon.Lemmas.FurtherNotions.BigradedHomotopy
import Canon.Models.FurtherNotions.BigradedBaseChange

/-!
# Homotopy equivalences and the hat homology

Setting `v` to zero in a bigraded complex over `F[v]` gives the associated graded complex over `F`.
Its homology in each bidegree is the same for homotopy equivalent complexes.

## Main results

* `FurtherNotions.HatHomotopy.nonempty_hatHomology_equiv`.
-/

namespace FurtherNotions

namespace HatHomotopy

open BigradedBaseChange BorderedKnot BigradedVComplex Polynomial

set_option maxSynthPendingDepth 3

attribute [local instance] Classical.propDecidable

variable {C C' : BigradedVComplex 1}

/-- Setting `U` and `V` to zero in a polynomial in `V` gives its constant term. -/
theorem augmentation_ofV (p : (ZMod 2)[X]) : UVRing.augmentation (UVRing.ofV p) = p.coeff 0 := by
  have h : UVRing.augmentation.comp UVRing.ofV = constantCoeff := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · exact RingHom.congr_fun (RingHom.ext_zmod ((UVRing.augmentation.comp UVRing.ofV).comp C)
        (constantCoeff.comp C)) a
    · simp [UVRing.ofV, UVRing.V, UVRing.augmentation]
  exact RingHom.congr_fun h p

/-- The hat differential is the constant term of the differential. -/
theorem hatDifferential_eq (C : BigradedVComplex 1) :
    C.extendScalars.hatDifferential = baseMap constantCoeff C.matrix := by
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring (Finsupp.ext fun h => ?_)
  change C.extendScalars.hatDifferential (Finsupp.single g 1) h =
    baseMap constantCoeff C.matrix (Finsupp.single g 1) h
  rw [baseMap_single, BigradedUVComplex.hatDifferential, Finsupp.linearCombination_single, one_smul,
    Finsupp.mapRange_apply, Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply,
    Finset.sum_eq_single h (fun k _ hk => Finsupp.single_eq_of_ne hk.symm) (by simp),
    Finsupp.single_eq_same, augmentation_ofV]
  rfl

/-- The map of a graded matrix at `v = 0` moves the bidegrees by its degree. -/
theorem baseMap_mem_hatPiece {e : ℤ} {P : Matrix C.Gen C'.Gen (ZMod 2)[X]}
    (hP : IsGradedMatrix C C' e P) {d : ℤ} {s : ℚ} {z : C.Gen →₀ ZMod 2}
    (hz : z ∈ C.extendScalars.hatPiece d s) :
    baseMap constantCoeff P z ∈ C'.extendScalars.hatPiece (d + e) s := by
  refine (Finsupp.mem_supported' (R := ZMod 2) _).2 fun h hh => by_contra fun h0 => hh ?_
  rw [baseMap_apply] at h0
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  obtain ⟨h1, h2⟩ := hP g h 0 (right_ne_zero_of_mul hg)
  obtain ⟨h3, h4⟩ : C.maslov g = d ∧ C.alexander g = s := by_contra fun h3 =>
    left_ne_zero_of_mul hg ((Finsupp.mem_supported' (R := ZMod 2) _).1 hz g h3)
  exact ⟨h1.trans (by rw [h3]), by simpa [h4] using h2⟩

/-- A chain map given by a matrix commutes with the hat differentials. -/
theorem hatDifferential_baseMap {P : Matrix C.Gen C'.Gen (ZMod 2)[X]}
    (hP : C.matrix * P = P * C'.matrix) (z : C.Gen →₀ ZMod 2) :
    C'.extendScalars.hatDifferential (baseMap constantCoeff P z) =
      baseMap constantCoeff P (C.extendScalars.hatDifferential z) := by
  rw [hatDifferential_eq, hatDifferential_eq, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← baseMap_mul, ← baseMap_mul, hP]

/-- The map on the hat homology in one bidegree of a graded chain map given by a matrix. -/
noncomputable def hatMap {P : Matrix C.Gen C'.Gen (ZMod 2)[X]} (hP : C.matrix * P = P * C'.matrix)
    (gP : IsGradedMatrix C C' 0 P) (d : ℤ) (s : ℚ) :
    C.extendScalars.hatHomology d s →ₗ[ZMod 2] C'.extendScalars.hatHomology d s :=
  Submodule.mapQ _ _
    ((baseMap constantCoeff P).restrict
      (p := LinearMap.ker C.extendScalars.hatDifferential ⊓ C.extendScalars.hatPiece d s)
      (q := LinearMap.ker C'.extendScalars.hatDifferential ⊓ C'.extendScalars.hatPiece d s)
      fun z hz => ⟨(hatDifferential_baseMap hP z).trans
        ((congrArg _ (LinearMap.mem_ker.1 hz.1)).trans (map_zero _)),
        add_zero d ▸ baseMap_mem_hatPiece gP hz.2⟩)
    (by
      rintro ⟨z, hz⟩ ⟨y, hy, hyz⟩
      exact ⟨baseMap constantCoeff P y, add_zero (d + 1) ▸ baseMap_mem_hatPiece gP hy,
        (hatDifferential_baseMap hP y).trans (congrArg _ hyz)⟩)

/-- Homotopic to the identity is the identity on the hat homology. -/
theorem hatMap_hatMap {P : Matrix C.Gen C'.Gen (ZMod 2)[X]} {Q : Matrix C'.Gen C.Gen (ZMod 2)[X]}
    {A : Matrix C.Gen C.Gen (ZMod 2)[X]} (hP : C.matrix * P = P * C'.matrix)
    (gP : IsGradedMatrix C C' 0 P) (hQ : C'.matrix * Q = Q * C.matrix)
    (gQ : IsGradedMatrix C' C 0 Q) (hA : P * Q + 1 = C.matrix * A + A * C.matrix)
    (gA : IsGradedMatrix C C 1 A) (d : ℤ) (s : ℚ) :
    hatMap hQ gQ d s ∘ₗ hatMap hP gP d s = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
  refine (Submodule.Quotient.eq _).2 ⟨baseMap constantCoeff A z, baseMap_mem_hatPiece gA z.2.2, ?_⟩
  have h : baseMap constantCoeff (P * Q + 1) z.1 =
      baseMap constantCoeff (C.matrix * A + A * C.matrix) z.1 := by rw [hA]
  have hneg : ∀ v : C.Gen →₀ ZMod 2, -v = v := fun v =>
    Finsupp.ext fun a => (show ∀ r : ZMod 2, -r = r by decide) _
  have hz : baseMap constantCoeff C.matrix z.1 = 0 := by
    rw [← hatDifferential_eq]
    exact LinearMap.mem_ker.1 z.2.1
  rw [baseMap_add, baseMap_add, baseMap_mul, baseMap_mul, baseMap_mul, baseMap_one,
    LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, hz, map_zero, zero_add] at h
  refine (LinearMap.congr_fun (hatDifferential_eq C) _).trans (h.symm.trans ?_)
  exact (congrArg (HAdd.hAdd _) (hneg z.1).symm).trans (sub_eq_add_neg _ _).symm

/-- **The hat homology is invariant** under bigraded homotopy equivalences. -/
theorem nonempty_hatHomology_equiv (h : BigradedHomotopyEquivalent C C') (d : ℤ) (s : ℚ) :
    Nonempty (C.extendScalars.hatHomology d s ≃ₗ[ZMod 2] C'.extendScalars.hatHomology d s) := by
  obtain ⟨-, -, P, Q, A, B, ⟨hP, hQ⟩, ⟨hA, hB⟩, ⟨gP, gQ⟩, gA, gB⟩ :=
    bigradedHomotopyEquivalent_iff.1 h
  exact ⟨LinearEquiv.ofLinearMap (hatMap hP gP d s) (hatMap hQ gQ d s)
    (hatMap_hatMap hQ gQ hP gP hB gB d s) (hatMap_hatMap hP gP hQ gQ hA gA d s)⟩

end HatHomotopy

end FurtherNotions
