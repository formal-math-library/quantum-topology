import Canon.Bridge.Proofs.CharacterVariety.CurveOfIdeal

/-!
# Lifts of ideal points of curves of characters

The library has two notions of a lift of an ideal point of a curve of characters to a curve of
representations: `CharacterVariety.IsLift`, for curves as sets of characters and representations,
and `Canon.CharacterVariety.IsLift`, for prime ideals of the character ring and of the universal
representation algebra. A curve of characters `C` has the ideal `CharacterVariety.curveIdeal C`, a
curve of representations `D` the ideal `CharacterVariety.liftIdeal D`, and a point `y` of the smooth
model of `D` the valuation ring `CharacterVariety.liftPlace D y`.

## Main results

* `SharedLemmasB.isLift_iff`: on curves the two notions agree.
* `SharedLemmasB.isLift_iff_exists`: for a finitely generated group every lift in terms of ideals is
  that of curves and points.
-/

open AlgebraicSet CharacterVariety

namespace SharedLemmasB

variable {G : Type*} [Group G]

/-- **Lifts of ideal points.** A point of a curve of representations is a lift of a point of a curve
of characters exactly when this holds for the ideals of the curves and the local rings of the
points. -/
theorem isLift_iff {C : Curve (characterCoordinateRing G)} {x : Place ℂ C.functionField}
    {D : Curve (coordinateRing G)} {y : Place ℂ D.functionField} :
    IsLift D y C x ↔
      Canon.CharacterVariety.IsLift (curveIdeal C) x.ring (liftIdeal D) (liftPlace D y) := by
  refine ⟨IsLift.isLift_liftPlace, fun h => ?_⟩
  have hsurj : Function.Surjective (Canon.CharacterVariety.characterPolynomialMap G) :=
    (AlgHom.range_eq_top _).1 Canon.CharacterVariety.characterPolynomialMap_range
  have hI : vanishingIdeal (characterCoordinateRing G) (characterMapSL '' D.carrier) =
      vanishingIdeal (characterCoordinateRing G) C.carrier := by
    ext f
    obtain ⟨p, rfl⟩ := hsurj f
    have h1 : Canon.CharacterVariety.characterPolynomialMap G p ∈ curveIdeal C ↔
        toCoordinateRing G (Canon.CharacterVariety.representationPolynomialMap G p) ∈
          vanishingIdeal (coordinateRing G) D.carrier := SetLike.ext_iff.1 h.dominant p
    rw [← pullBack_characterPolynomialMap] at h1
    refine Iff.trans ?_ h1.symm
    change (∀ χ ∈ characterMapSL '' D.carrier, _) ↔ ∀ ρ ∈ D.carrier, _
    rw [Set.forall_mem_image]
    rfl
  have hcl : @closure _ (zariskiTopology (characterCoordinateRingSL 2 G))
      (characterMapSL '' D.carrier) = C.carrier :=
    (closure_eq_zeroLocus_vanishingIdeal (characterCoordinateRing G) _).trans
      ((congrArg (fun I : Ideal _ => zeroLocus (characterCoordinateRing G) (I : Set _)) hI).trans
        (zeroLocus_vanishingIdeal_of_isClosed _ C.isClosed))
  refine ⟨h.isIdealPoint.exists_pole, ?_, hcl, ?_⟩
  · obtain ⟨f, hf⟩ := h.isIdealPoint_lift.exists_pole
    refine ⟨toCoordinateRing G f, fun h' => hf ?_⟩
    rw [Canon.CharacterVariety.IsRegularAt, mem_liftPlace, toFunctionField_algebraMap]
    exact h'
  · let i : (curveIdeal C).ResidueField →+* D.functionField := functionFieldMap D C hcl
    have hi : ∀ p, i (algebraMap _ _ (Canon.CharacterVariety.characterPolynomialMap G p)) =
        toFunctionField D
          (algebraMap _ _ (Canon.CharacterVariety.representationPolynomialMap G p)) := fun p =>
      (functionFieldMap_restrict D C hcl _).trans <|
        (congrArg (algebraMap (coordinateRing G) D.functionField)
          (pullBack_characterPolynomialMap p)).trans (toFunctionField_algebraMap D _).symm
    refine SetLike.ext fun z : (curveIdeal C).ResidueField => ?_
    obtain ⟨f, d, hd, rfl⟩ := IsFractionRing.div_surjective
      (A := Canon.CharacterVariety.coordinateRing G ⧸ curveIdeal C) z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
    obtain ⟨f, rfl⟩ := hsurj f
    obtain ⟨d, rfl⟩ := hsurj d
    have hd' : Canon.CharacterVariety.characterPolynomialMap G d ∉ curveIdeal C := fun h' =>
      nonZeroDivisors.ne_zero hd (Ideal.Quotient.eq_zero_iff_mem.2 h')
    have h1 := h.lies_over f d hd'
    rw [mem_liftPlace, map_div₀, ← hi, ← hi, ← map_div₀ i] at h1
    exact h1

/-- In an algebraic set whose points are the `ℂ`-points of its finitely generated algebra of regular
functions, a prime ideal whose quotient has dimension one is the vanishing ideal of a curve. -/
theorem exists_curve_vanishingIdeal_eq {V : Type*} (A : Subalgebra ℂ (V → ℂ))
    [Algebra.FiniteType ℂ A] (hsurj : ∀ φ : A →ₐ[ℂ] ℂ, ∃ x : V, ∀ f : A, φ f = (f : V → ℂ) x)
    (hsep : ∀ x y : V, (∀ f : A, (f : V → ℂ) x = (f : V → ℂ) y) → x = y) {P : Ideal A}
    [hP : P.IsPrime] (hdim : ringKrullDim (A ⧸ P) = 1) :
    ∃ C : Curve A, vanishingIdeal A C.carrier = P := by
  have : Ring.KrullDimLE 1 (A ⧸ P) := Ring.krullDimLE_iff.2 hdim.le
  have hnot : ¬ P.IsMaximal := fun h => zero_ne_one ((ringKrullDim_eq_zero_of_isField (F := A ⧸ P)
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient P).1 h)).symm.trans hdim)
  obtain ⟨C, -, hC⟩ := exists_curve_of_isPrime A hsurj hsep P hnot fun Q hQ hlt => by
    have hle : RingHom.ker (Ideal.Quotient.mk P) ≤ Q := Ideal.mk_ker.trans_le hlt.le
    have : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hle
    have := Ideal.isMaximal_of_isPrime_of_ne_bot (Q.map (Ideal.Quotient.mk P)) fun h =>
      hlt.not_ge (Ideal.mk_ker (I := P) ▸ (Ideal.map_eq_bot_iff_le_ker _).1 h)
    have h := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective (K := Q.map (Ideal.Quotient.mk P))
    rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.2 hle] at h
  exact ⟨C, hC⟩

/-- The value at a representation of the function of an element of the universal algebra. -/
theorem toCoordinateRing_apply (f : Canon.CharacterVariety.representationRing G)
    (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (toCoordinateRing G f : (G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ =
      Canon.CharacterVariety.evalRepresentation ρ f :=
  DFunLike.congr_fun (Canon.CharacterVariety.representationRing_algHom_ext
    (f := ((Pi.evalAlgHom ℂ _ ρ).comp (coordinateRing G).val).comp (toCoordinateRing G))
    fun g i j => by
      rw [Canon.CharacterVariety.evalRepresentation_universalMatrix]
      exact congrArg (fun f : coordinateRing G => (f : _ → ℂ) ρ)
        (toCoordinateRing_universalMatrix g i j)) f

/-- For a finitely generated group, a prime ideal of the universal representation algebra whose
quotient has dimension one is the ideal of a curve of representations. -/
theorem exists_liftIdeal_eq [Group.FG G] {Q : Ideal (Canon.CharacterVariety.representationRing G)}
    [hQ : Q.IsPrime]
    (hdim : ringKrullDim (Canon.CharacterVariety.representationRing G ⧸ Q) = 1) :
    ∃ D : Curve (coordinateRing G), liftIdeal D = Q := by
  have hker : RingHom.ker (toCoordinateRing G).toRingHom ≤ Q := fun f hf => by
    obtain ⟨n, hn⟩ := Canon.CharacterVariety.isNilpotent_of_forall_evalRepresentation_eq_zero
      (f := f) fun ρ => by
        rw [← toCoordinateRing_apply]
        exact congrArg (fun f : coordinateRing G => (f : _ → ℂ) ρ) hf
    exact hQ.mem_of_pow_mem n (hn ▸ Q.zero_mem)
  set J := Q.map (toCoordinateRing G).toRingHom
  have hcomap : J.comap (toCoordinateRing G).toRingHom = Q :=
    (Ideal.comap_map_of_surjective' (toCoordinateRing G).toRingHom toCoordinateRing_surjective
      Q).trans (sup_eq_left.2 hker)
  have : J.IsPrime := Ideal.map_isPrime_of_surjective toCoordinateRing_surjective hker
  let φ : Canon.CharacterVariety.representationRing G →+* coordinateRing G ⧸ J :=
    (Ideal.Quotient.mk J).comp (toCoordinateRing G).toRingHom
  have hφ : Function.Surjective φ := Ideal.Quotient.mk_surjective.comp toCoordinateRing_surjective
  have hkerφ : RingHom.ker φ = Q := by
    rw [← hcomap]
    exact Ideal.ext fun f => Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨D, hD⟩ := exists_curve_vanishingIdeal_eq (coordinateRing G)
    coordinateRing.exists_forall_eq_apply coordinateRing.eq_of_forall_apply_eq
    ((ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq hkerφ.symm).trans
      (RingHom.quotientKerEquivOfSurjective hφ))).symm.trans hdim)
  exact ⟨D, (congrArg (Ideal.comap _) hD).trans hcomap⟩

/-- **Lifts in terms of ideals.** For a finitely generated group, the lifts of ideal points in terms
of prime ideals and valuation rings are exactly those of points of curves: the ideals are the ideals
of the curves and the valuation rings are the local rings of the points. -/
theorem isLift_iff_exists [Group.FG G] {P : Ideal (Canon.CharacterVariety.coordinateRing G)}
    [P.IsPrime] {x : ValuationSubring P.ResidueField}
    {Q : Ideal (Canon.CharacterVariety.representationRing G)} [Q.IsPrime]
    {y : ValuationSubring Q.ResidueField} :
    Canon.CharacterVariety.IsLift P x Q y ↔
      ∃ (C : Curve (characterCoordinateRing G)) (x' : Place ℂ C.functionField)
        (D : Curve (coordinateRing G)) (y' : Place ℂ D.functionField), IsLift D y' C x' ∧
          (curveIdeal C = P ∧ HEq x'.ring x) ∧ liftIdeal D = Q ∧ HEq (liftPlace D y') y := by
  constructor
  · intro h
    have hft : Algebra.FiniteType ℂ (characterCoordinateRing G) :=
      Canon.CharacterVariety.finiteType_coordinateRing_of_fg (G := G)
    obtain ⟨C, rfl⟩ : ∃ C, curveIdeal C = P :=
      exists_curve_vanishingIdeal_eq (characterCoordinateRing G)
        characterCoordinateRing.exists_forall_eq_apply characterCoordinateRing.eq_of_forall_apply_eq
        (hP := ‹P.IsPrime›) h.isIdealPoint.isCurve.dim_eq_one
    obtain ⟨D, rfl⟩ := exists_liftIdeal_eq h.isIdealPoint_lift.isCurve.dim_eq_one
    let e : (liftIdeal D).ResidueField ≃+* D.functionField :=
      RingEquiv.ofBijective (toFunctionField D) ⟨(toFunctionField D).injective,
        toFunctionField_surjective D⟩
    have hy := h.isIdealPoint_lift.toIsSmoothModelPoint.isDiscreteValuationRing
    let x' : Place ℂ C.functionField := ⟨x, h.isIdealPoint.algebraMap_mem,
      h.isIdealPoint.toIsSmoothModelPoint.isDiscreteValuationRing⟩
    let y' : Place ℂ D.functionField :=
      { ring := y.comap (e.symm : D.functionField →+* (liftIdeal D).ResidueField)
        algebraMap_mem := fun c => by
          have hc : toFunctionField D (algebraMap ℂ (liftIdeal D).ResidueField c) =
              algebraMap ℂ D.functionField c := by
            rw [IsScalarTower.algebraMap_apply ℂ (Canon.CharacterVariety.representationRing G),
              toFunctionField_algebraMap, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
          rw [ValuationSubring.mem_comap, ← hc]
          exact (e.symm_apply_apply (algebraMap ℂ (liftIdeal D).ResidueField c)).symm ▸
            h.isIdealPoint_lift.algebraMap_mem c
        isDiscreteValuationRing := y.isDiscreteValuationRing_comap e.symm }
    have hyy : liftPlace D y' = y := by
      ext z
      rw [mem_liftPlace]
      change e.symm (e z) ∈ y ↔ _
      rw [RingEquiv.symm_apply_apply]
    exact ⟨C, x', D, y', isLift_iff.2 (by rw [hyy]; exact h), ⟨rfl, HEq.rfl⟩, rfl, heq_of_eq hyy⟩
  · rintro ⟨C, x', D, y', h, ⟨rfl, hx⟩, rfl, hy⟩
    obtain rfl := eq_of_heq hx
    obtain rfl := eq_of_heq hy
    exact h.isLift_liftPlace

end SharedLemmasB
