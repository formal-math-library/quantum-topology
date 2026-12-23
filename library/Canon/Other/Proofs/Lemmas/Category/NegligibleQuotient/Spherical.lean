import Canon.Other.Proofs.Category.NegligibleQuotient.Pivotal
import Canon.Other.Proofs.Category.Spherical
import Canon.Other.Proofs.Lemmas.Category.Pivotal.UnitTrace

/-!
# The quotient by negligible morphisms is spherical and non-degenerate

For an additive spherical category it is additive spherical as well.
-/

open CategoryTheory MonoidalCategory

namespace Canon.NegligibleQuotient

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C] [IsSpherical C]

/-- The two traces of the quotient agree. -/
theorem isSpherical : IsSpherical (NegligibleQuotient C) where
  trace_eq := by
    rintro ⟨X⟩ ⟨f⟩
    exact congrArg (functor C).map (IsSpherical.trace_eq f)

/-- Only the zero morphism of the quotient is negligible. -/
theorem isNondegenerateSpherical : IsNondegenerateSpherical (NegligibleQuotient C) := by
  rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩ h
  show (functor C).map f = (functor C).map 0
  rw [map_eq_map_iff, sub_zero]
  intro g
  apply eq_zero_of_isNegligible_unit
  have := (map_eq_map_iff (catTrace (g ≫ f) : 𝟙_ C ⟶ 𝟙_ C) 0).1 (h ((functor C).map g))
  rwa [sub_zero] at this

/-- The quotient of an additive spherical category is additive spherical. -/
theorem isAdditiveSpherical {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategory C] [IsAdditiveSpherical k C] :
    IsAdditiveSpherical k (NegligibleQuotient C) where
  trace_eq :=
    have := IsAdditiveSpherical.toIsSpherical (k := k) (C := C)
    (isSpherical C).trace_eq
  finiteDimensional X Y := by
    have := IsAdditiveSpherical.finiteDimensional (k := k) X.as Y.as
    exact Module.Finite.of_surjective ((functor C).mapLinearMap k (X := X.as) (Y := Y.as))
      (functor C).map_surjective
  unit_bijective := by
    refine ⟨(injective_iff_map_eq_zero
      (LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ (NegligibleQuotient C))))).2 fun c hc => ?_, ?_⟩
    · have h : (functor C).map (c • 𝟙 (𝟙_ C)) = (functor C).map 0 := hc
      rw [map_eq_map_iff, sub_zero] at h
      have := IsAdditiveSpherical.toIsSpherical (k := k) (C := C)
      exact (IsAdditiveSpherical.unit_bijective (k := k) (C := C)).1
        (show c • 𝟙 (𝟙_ C) = (0 : k) • 𝟙 (𝟙_ C) by
          rw [zero_smul]; exact eq_zero_of_isNegligible_unit h)
    · rintro ⟨s⟩
      obtain ⟨c, hc⟩ := (IsAdditiveSpherical.unit_bijective (k := k) (C := C)).2 s
      exact ⟨c, congrArg (functor C).map hc⟩

end Canon.NegligibleQuotient
