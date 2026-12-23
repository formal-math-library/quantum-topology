import Canon.Lemmas.MainEquivalence.MovingDivisors.FunctionValues

/-!
# The part of an affine scheme where a function is invertible

The functions on an affine scheme are its maps to the affine line. A function `a` is invertible on
the spectrum of the localisation away from `a`, an open part of the scheme; the points with
invertible values of `a` are the points of this part.

## Main definitions

* `MainEquivalence.awayMap`: the inclusion of this part.

## Main results

* `MainEquivalence.exists_comp_awayMap`
* `MainEquivalence.mem_basicOpen_lineFunction`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open ClassicalLanglands
open scoped MonObj

namespace MainEquivalence

variable {k : Type u} [CommRing k]

/-- Invertible functions are maps to the multiplicative group. -/
theorem exists_comp_eq_lineFunction {A : CommAlgCat.{u} k} {a : A} (ha : IsUnit a) :
    ∃ u, u ≫ lineUnitsInclusion k = lineFunction a := by
  obtain ⟨v, rfl⟩ := ha
  let φ : AddMonoidAlgebra k ℤ →ₐ[k] A :=
    AddMonoidAlgebra.lift k A ℤ ((Units.coeHom _).comp (zpowersHom _ v))
  refine ⟨algHomEquivSpec φ, (algHomEquivSpec_comp φ _).symm.trans (congrArg algHomEquivSpec ?_)⟩
  ext
  simp [φ, -LaurentPolynomial.single_eq_C_mul_T]

variable {R : CommAlgCat.{u} k}

/-- The points where a function on an affine scheme is invertible. -/
theorem mem_basicOpen_lineFunction (a : R) (z : ((algSpec (.of k)).obj (op R)).left) :
    z ∈ ((algSpec (.of k)).obj (op R)).left.basicOpen (coordinateOfMap (lineFunction a)) ↔
      a ∉ PrimeSpectrum.asIdeal (R := R) z := by
  let ψ : AddMonoidAlgebra k ℕ →ₐ[k] R := AddMonoidAlgebra.lift k R ℕ (powersHom R a)
  have e : coordinateOfMap (lineFunction a) = (Scheme.ΓSpecIso (.of R)).inv a := by
    have h := congrArg (fun f => f.hom (AddMonoidAlgebra.single (1 : ℕ) (1 : k)))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ.toRingHom))
    have ha : ψ (.single 1 1) = a := by simp [ψ]
    exact h.symm.trans (congrArg (Scheme.ΓSpecIso (.of R)).inv ha)
  rw [e]
  exact (congrArg (z ∈ ·) (basicOpen_eq_of_affine (R := .of R) a)).to_iff

/-- The inclusion of the part where a function is invertible. -/
abbrev awayMap (a : R) : (algSpec (.of k)).obj (op (.of k (Localization.Away a))) ⟶
    (algSpec (.of k)).obj (op R) :=
  (algSpec (.of k)).map (CommAlgCat.ofHom (Algebra.algHom k R _)).op

/-- The part is open. -/
theorem isOpenImmersion_awayMap (a : R) : IsOpenImmersion (awayMap a).left :=
  inferInstanceAs
    (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a)))))

/-- The part contains the points where the function does not vanish. -/
theorem mem_range_awayMap {a : R} {z : ((algSpec (.of k)).obj (op R)).left}
    (hz : a ∉ PrimeSpectrum.asIdeal (R := R) z) : z ∈ Set.range (awayMap a).left :=
  (PrimeSpectrum.localization_away_comap_range (Localization.Away a) a).ge hz

/-- Points with invertible values of the function lie on the part. -/
theorem exists_comp_awayMap (a : R) {V : Over (Spec (CommRingCat.of k))}
    (x : V ⟶ (algSpec (.of k)).obj (op R)) {u : V ⟶ lineUnits k}
    (h : x ≫ lineFunction a = u ≫ lineUnitsInclusion k) : ∃ y, y ≫ awayMap a = x := by
  obtain ⟨φ, rfl⟩ := exists_toSpecFunctions_comp (A := R) x
  have ha : IsUnit (φ a) := by
    have e : lineFunction a = (lineMonoidEquiv (k := k)).symm a :=
      (lineMonoidEquiv.symm_apply_apply (lineFunction a)).symm.trans
        (congrArg _ (lineMonoidEquiv_lineFunction a))
    have h' : coordinateOfMap (u ≫ lineUnitsInclusion k) = φ a :=
      (congrArg coordinateOfMap (h.symm.trans (congrArg (_ ≫ ·) e))).trans
        (coordinateOfMap_comp_symm φ a)
    rw [← h', coordinateOfMap_lineUnitsInclusion]
    exact MultiplicativePoint.isUnit_coordinate u
  let ψ : Localization.Away a →ₐ[k] globalFunctions V :=
    IsLocalization.liftAlgHom (M := Submonoid.powers a) (f := φ) (by
      rintro ⟨_, n, rfl⟩
      exact (map_pow φ a n).symm ▸ ha.pow n)
  refine ⟨toSpecFunctions V ≫ algHomEquivSpec ψ, (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)⟩
  refine (algHomEquivSpec_comp ψ (Algebra.algHom k R (Localization.Away a))).symm.trans
    (congrArg algHomEquivSpec (AlgHom.ext fun r => ?_))
  exact IsLocalization.lift_eq _ r

end MainEquivalence
