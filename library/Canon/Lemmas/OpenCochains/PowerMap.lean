/-
The class of the origin of the plane under powers and conjugation.
-/
import Canon.Lemmas.OpenCochains.SectionClass
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.SphereFactor

/-!
# Powers and conjugation of the plane

A map of the plane that has its only zero at the origin and is the power `n`, positive or negative,
on the unit circle multiplies the classes of the plane relative to the punctured plane by `n`.

## Main results

* `OpenCochains.map_eq_zsmul_of_circle`.
* `OpenCochains.map_pow_complexClass`, `OpenCochains.map_conj_complexClass`.
-/

open AlgebraicTopology Set

noncomputable section

namespace OpenCochains

variable (R : Type) [CommRing R]

/-- The unit circle in the punctured plane. -/
def circleInclusion : C(Circle, ↥({0}ᶜ : Set ℂ)) :=
  ⟨fun z => ⟨z, z.coe_ne_zero⟩, by fun_prop⟩

/-- Classes of the punctured plane are determined by the circle. -/
theorem injective_map_circleInclusion (n : ℕ) :
    Function.Injective (singularCohomologyB.map R R n circleInclusion) := by
  have h0 : ∀ z : ↥({0}ᶜ : Set ℂ), (‖z.1‖ : ℂ) ≠ 0 := fun z =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2)
  let r : C(↥({0}ᶜ : Set ℂ), Circle) :=
    ⟨fun z => ⟨z.1 / ‖z.1‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 z.2)])⟩,
      Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) h0) _⟩
  have hr : (circleInclusion.comp r).Homotopic (ContinuousMap.id _) := by
    have hc : ∀ (t : unitInterval) (z : ↥({0}ᶜ : Set ℂ)),
        ((1 - (t : ℝ)) / ‖z.1‖ + t : ℝ) • z.1 ∈ ({0}ᶜ : Set ℂ) := fun t z => by
      refine smul_ne_zero (ne_of_gt ?_) z.2
      have hz := norm_pos_iff.2 z.2
      rcases eq_or_lt_of_le (unitInterval.nonneg t) with ht | ht
      · rw [← ht]
        positivity
      · have := sub_nonneg.2 (unitInterval.le_one t)
        positivity
    refine ⟨⟨⟨fun p => ⟨_, hc p.1 p.2⟩, Continuous.subtype_mk ?_ _⟩, fun z => ?_, fun z => ?_⟩⟩
    · refine Continuous.smul (Continuous.add (Continuous.div (by fun_prop) (by fun_prop) fun p =>
        norm_ne_zero_iff.2 p.2.2) (by fun_prop)) (by fun_prop)
    · refine Subtype.ext ?_
      change ((1 - (0 : ℝ)) / ‖z.1‖ + 0 : ℝ) • z.1 = z.1 / ‖z.1‖
      rw [sub_zero, add_zero, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
      ring
    · refine Subtype.ext ?_
      change ((1 - (1 : ℝ)) / ‖z.1‖ + 1 : ℝ) • z.1 = z.1
      rw [sub_self, zero_div, zero_add, one_smul]
  refine Function.LeftInverse.injective (g := singularCohomologyB.map R R n r) fun a => ?_
  rw [singularCohomologyB.map_map, singularCohomologyB.map_apply_eq_of_homotopic n hr,
    singularCohomologyB.map_id]
  rfl

variable {R}

/-- **A map of the plane which is a power on the circle.** -/
theorem map_eq_zsmul_of_circle {f : C(ℂ, ℂ)} (hf : MapsTo f ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ)) {n : ℤ}
    (h : ∀ z : Circle, f z = (z ^ n : Circle)) (c : relativeCohomology R ℂ R ({0}ᶜ : Set ℂ) 2) :
    relativeCohomology.map R R 2 f hf c = n • c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  let i := (ContinuousMap.id ℂ).restrict ({0}ᶜ : Set ℂ)
  let f' : C(↥({0}ᶜ : Set ℂ), ↥({0}ᶜ : Set ℂ)) := ⟨fun z => ⟨f z.1, hf z.2⟩, by fun_prop⟩
  -- a primitive of the cocycle on the plane, closed on the punctured plane
  obtain ⟨β, hβ⟩ : ∃ β, singularCoboundary R ℂ R 1 β = φ.1 := by
    have := subsingleton_singularCohomology_of_contractibleSpace R ℂ R two_ne_zero
    have h0 : (Submodule.Quotient.mk (⟨φ.1, φ.2.2⟩ : singularCocyclesB R ℂ R 2) :
      singularCohomologyB R ℂ R 2) = 0 :=
        Subsingleton.elim (α := singularCohomologyB R ℂ R 2) _ _
    exact mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 h0)
  let θ : singularCocyclesB R ↥({0}ᶜ : Set ℂ) R 1 := ⟨singularCochainMap R R 1 i β, by
    rw [singularCocyclesB, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary, hβ]
    exact mem_relativeCochains_iff_restrict_eq_zero.1 φ.2.1⟩
  have key : ∀ x : singularCohomologyB R ↥({0}ᶜ : Set ℂ) R 1,
      singularCohomologyB.map R R 1 f' x = n • x := fun x => by
    refine injective_map_circleInclusion R 1 ((singularCohomologyOneCircle R R).injective ?_)
    have hz : f'.comp circleInclusion = circleInclusion.comp (Circle.zpowMap n) :=
      ContinuousMap.ext fun z => Subtype.ext (h z)
    rw [singularCohomologyB.map_map, hz, ← singularCohomologyB.map_map,
      singularCohomologyOneCircle_map_zpow, map_zsmul, map_zsmul]
  obtain ⟨γ, hγ⟩ := mem_singularCoboundaries_succ_iff.1
    (singularCohomologyB.mk_eq_mk_iff.1 ((singularCohomologyB.map_mk R R 1 f' θ).symm.trans
      ((key (Submodule.Quotient.mk θ)).trans rfl : _ = Submodule.Quotient.mk (n • θ))))
  refine (Submodule.Quotient.eq _).2 (mem_relativeCoboundaries_succ_iff.2
    ⟨singularCochainMap R R 1 f β - n • β -
      singularCoboundary R ℂ R 0 (singularCochainExtend R R 0 i γ), ?_, ?_⟩)
  · rw [mem_relativeCochains_iff_restrict_eq_zero, map_sub, map_sub,
      singularCochainMap_singularCoboundary, singularCochainMap_singularCochainExtend 0 _
        (restrict_id_injective _), hγ, map_zsmul]
    exact sub_self _
  · rw [map_sub, map_sub, singularCoboundary_sq_apply, sub_zero, map_zsmul, hβ,
      ← singularCochainMap_singularCoboundary, hβ]
    rfl


/-- The power `k` of a complex number. -/
def powMap (k : ℕ) : C(ℂ, ℂ) :=
  ⟨fun z => z ^ k, by fun_prop⟩

/-- The powers respect the punctured plane. -/
theorem mapsTo_powMap (k : ℕ) : MapsTo (powMap k) ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) :=
  fun _ hz => pow_ne_zero k hz

variable (R) in
/-- **The class of the origin and the powers.** -/
theorem map_pow_complexClass (k : ℕ) :
    relativeCohomology.map R R 2 (powMap k) (mapsTo_powMap k) (complexClass R) =
      k • complexClass R := by
  rw [map_eq_zsmul_of_circle (mapsTo_powMap k) (n := k) (fun z => by simp [powMap]), natCast_zsmul]

/-- The complex conjugation. -/
def conjMap : C(ℂ, ℂ) :=
  ⟨starRingEnd ℂ, Complex.continuous_conj⟩

/-- The conjugation respects the punctured plane. -/
theorem mapsTo_conjMap : MapsTo conjMap ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) :=
  fun _ hz => (map_ne_zero (starRingEnd ℂ)).2 hz

variable (R) in
/-- **The class of the origin and the conjugation.** -/
theorem map_conj_complexClass :
    relativeCohomology.map R R 2 conjMap mapsTo_conjMap (complexClass R) = -complexClass R := by
  rw [map_eq_zsmul_of_circle mapsTo_conjMap (n := -1) (fun z => by
    rw [zpow_neg_one, Circle.coe_inv_eq_conj]
    rfl), neg_one_smul]

end OpenCochains
