/-
The sesquilinear form of a Heegaard splitting of the 3-sphere: existence and uniqueness.
-/
import Canon.Lemmas.WRT.HeegaardPairing
import Canon.Lemmas.Skein.ModuleCoefficientHom
import Canon.Lemmas.Skein.Mirror
import Canon.Lemmas.Skein.Bracket.Free

/-!
# The sesquilinear form of a Heegaard splitting

Let `s` be a Heegaard splitting of the 3-sphere and `A` a complex unit of absolute value one, so
that the complex conjugate of `A` is `A⁻¹`.  Give the interior of the second handlebody the
orientation opposite to that of the sphere.  Its skein module at `A` is the skein module at
`A⁻¹` for the orientation of the sphere (`Skein.SkeinModule.negEquiv`), and conjugating every
coefficient carries that one to the skein module at `A` (`Skein.SkeinModule.coeffHom`).  The
composite is a conjugate-linear map which fixes the classes of framed links.  Composing the
pairing of the two handlebodies with it, and reading the result in the complex numbers through
the class of the empty link of the sphere, gives a form which is linear in the skeins of the
first handlebody and conjugate-linear in the skeins of the second one.

## Main definitions and statements

* `WRT.HeegaardSplitting.upperMirror`: the conjugate-linear map from the skein module of the
  second handlebody with the reversed orientation to its skein module with the orientation of
  the sphere; `upperMirror_mk`, `upperMirror_surjective`.
* `WRT.HeegaardSplitting.exists_framedLink_union`: framed links of the two handlebodies form a
  framed link of the sphere.
* `WRT.HeegaardSplitting.smul_mk_empty_injective`: the class of the empty link of the sphere
  spans a free module.
* `WRT.HeegaardSplitting.exists_sesquilinear_union`: the form exists.
* `WRT.HeegaardSplitting.sesquilinear_union_unique`: it is unique.
* `WRT.HeegaardSplitting.unionPairing_upperMirror`: its relation to the pairing of the two
  handlebodies.
-/

open scoped Manifold ContDiff
open Skein

noncomputable section

namespace WRT

namespace HeegaardSplitting

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)

/-- A framed link of the first handlebody and a framed link of the second handlebody together
form a framed link of the sphere. -/
theorem exists_framedLink_union (L₁ : FramedLink (𝓡 3) s.lower)
    (L₂ : FramedLink (𝓡 3) s.upper) :
    ∃ L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
        Subtype.val '' (L₁ : Set s.lower) ∪ Subtype.val '' (L₂ : Set s.upper) :=
  FramedLink.exists_coe_eq_image_union_image contMDiff_subtype_val Subtype.val_injective
    s.preserves_lower contMDiff_subtype_val Subtype.val_injective s.preserves_upper
    (by rw [Subtype.range_coe, Subtype.range_coe]; exact s.isSplittingCollar.disjoint) L₁ L₂

/-- In the skein module of the 3-sphere the multiples of the class of the empty link are
distinct: the module is free on this class. -/
theorem smul_mk_empty_injective {R : Type*} [CommRing R] (A : Rˣ) :
    Function.Injective fun r : R => r • SkeinModule.mk s.orientation R A ∅ := by
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := R) s.orientation A
  intro r r' h
  have h' := congrArg e h
  simpa [he] using h'

/-- A complex unit whose conjugate is its inverse is the conjugate of its inverse. -/
theorem conj_inv_eq {A : ℂˣ} (hA : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ)) :
    starRingEnd ℂ ((A⁻¹ : ℂˣ) : ℂ) = (A : ℂ) := by
  rw [← hA, starRingEnd_self_apply]

/-- The mirror map of the second handlebody of a Heegaard splitting, for a complex unit `A`
whose conjugate is `A⁻¹`: the conjugate-linear map from the skein module at `A` of the interior
of the second handlebody with the orientation opposite to that of the sphere to its skein module
at `A` with the orientation of the sphere, which keeps the framed links and conjugates the
coefficients. -/
def upperMirror (A : ℂˣ) (hA : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ)) :
    SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] SkeinModule s.upperOrientation ℂ A :=
  (SkeinModule.coeffHom s.upperOrientation (starRingEnd ℂ) (conj_inv_eq hA)).comp
    (SkeinModule.negEquiv s.upperOrientation ℂ A).toLinearMap

/-- The mirror map sends the class of a framed link to the class of the same framed link. -/
theorem upperMirror_mk (A : ℂˣ) (hA : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ))
    (L : FramedLink (𝓡 3) s.upper) :
    s.upperMirror A hA (SkeinModule.mk (-s.upperOrientation) ℂ A L) =
      SkeinModule.mk s.upperOrientation ℂ A L := by
  rw [upperMirror, LinearMap.comp_apply, LinearEquiv.coe_coe, SkeinModule.negEquiv_mk,
    SkeinModule.coeffHom_mk]

/-- The mirror map is onto: a combination of framed links is the image of the combination of
the same links with the conjugate coefficients. -/
theorem upperMirror_surjective (A : ℂˣ) (hA : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ)) :
    Function.Surjective (s.upperMirror A hA) := by
  intro y
  refine SkeinModule.induction_on (p := fun y => ∃ x, s.upperMirror A hA x = y)
    s.upperOrientation ℂ A y ?_ ?_ ?_
  · intro L
    exact ⟨_, s.upperMirror_mk A hA L⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
    exact ⟨x + x', map_add _ _ _⟩
  · rintro c _ ⟨x, rfl⟩
    exact ⟨starRingEnd ℂ c • x, by rw [map_smulₛₗ, starRingEnd_self_apply]⟩

/-- **The sesquilinear form of a Heegaard splitting exists.**  For a complex unit `A` whose
conjugate is `A⁻¹` there is a form, linear in the skeins of the first handlebody and
conjugate-linear in the skeins of the second handlebody with the orientation opposite to that of
the sphere, such that the class of a framed link of the sphere which is the union of a framed
link `L₁` of the first handlebody and a framed link `L₂` of the second is the value of the form
on the classes of `L₁` and `L₂` times the class of the empty link. -/
theorem exists_sesquilinear_union (A : ℂˣ) (hA : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ)) :
    ∃ β : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
        SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ,
      ∀ (L₁ : FramedLink (𝓡 3) s.lower) (L₂ : FramedLink (𝓡 3) s.upper)
        (L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
            Subtype.val '' (L₁ : Set s.lower) ∪ Subtype.val '' (L₂ : Set s.upper) →
          SkeinModule.mk s.orientation ℂ A L =
            β (SkeinModule.mk s.lowerOrientation ℂ A L₁)
                (SkeinModule.mk (-s.upperOrientation) ℂ A L₂) •
              SkeinModule.mk s.orientation ℂ A ∅ := by
  obtain ⟨P, hP, -⟩ := s.existsUnique_unionPairing ℂ A
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := ℂ) s.orientation A
  refine ⟨(P.compr₂ e.toLinearMap).compl₂ (s.upperMirror A hA), fun L₁ L₂ L hL => ?_⟩
  rw [LinearMap.compl₂_apply, LinearMap.compr₂_apply, s.upperMirror_mk A hA, hP L₁ L₂ L hL,
    LinearEquiv.coe_coe]
  refine e.injective ?_
  rw [map_smul, he, smul_eq_mul, mul_one]

/-- **The sesquilinear form of a Heegaard splitting is unique**: two forms, linear in the first
variable and conjugate-linear in the second, with the values of the form on the classes of
framed links are equal. -/
theorem sesquilinear_union_unique {A : ℂˣ}
    {β β' : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
      SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (h : ∀ (L₁ : FramedLink (𝓡 3) s.lower) (L₂ : FramedLink (𝓡 3) s.upper)
      (L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
          Subtype.val '' (L₁ : Set s.lower) ∪ Subtype.val '' (L₂ : Set s.upper) →
        SkeinModule.mk s.orientation ℂ A L =
          β (SkeinModule.mk s.lowerOrientation ℂ A L₁)
              (SkeinModule.mk (-s.upperOrientation) ℂ A L₂) •
            SkeinModule.mk s.orientation ℂ A ∅)
    (h' : ∀ (L₁ : FramedLink (𝓡 3) s.lower) (L₂ : FramedLink (𝓡 3) s.upper)
      (L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
          Subtype.val '' (L₁ : Set s.lower) ∪ Subtype.val '' (L₂ : Set s.upper) →
        SkeinModule.mk s.orientation ℂ A L =
          β' (SkeinModule.mk s.lowerOrientation ℂ A L₁)
              (SkeinModule.mk (-s.upperOrientation) ℂ A L₂) •
            SkeinModule.mk s.orientation ℂ A ∅) :
    β = β' := by
  refine LinearMap.ext_on_range (SkeinModule.span_range_mk s.lowerOrientation ℂ A) fun L₁ => ?_
  refine LinearMap.ext_on_range (SkeinModule.span_range_mk (-s.upperOrientation) ℂ A)
    fun L₂ => ?_
  obtain ⟨L, hL⟩ := s.exists_framedLink_union L₁ L₂
  exact s.smul_mk_empty_injective A ((h L₁ L₂ L hL).symm.trans (h' L₁ L₂ L hL))

/-- **The form and the pairing of the two handlebodies**: if `P` is the pairing of the two
handlebodies, with values in the skein module of the sphere, and `β` has the values of the
sesquilinear form on framed links, then `P x (y*) = β x y · [∅]`, where `y*` is the mirror
image of the skein `y` of the second handlebody with the reversed orientation. -/
theorem unionPairing_upperMirror {A : ℂˣ} (hA : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ))
    {P : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ] SkeinModule s.upperOrientation ℂ A →ₗ[ℂ]
      SkeinModule s.orientation ℂ A}
    (hP : ∀ (L₁ : FramedLink (𝓡 3) s.lower) (L₂ : FramedLink (𝓡 3) s.upper)
      (L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
          Subtype.val '' (L₁ : Set s.lower) ∪ Subtype.val '' (L₂ : Set s.upper) →
        P (SkeinModule.mk s.lowerOrientation ℂ A L₁)
          (SkeinModule.mk s.upperOrientation ℂ A L₂) = SkeinModule.mk s.orientation ℂ A L)
    {β : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
      SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (h : ∀ (L₁ : FramedLink (𝓡 3) s.lower) (L₂ : FramedLink (𝓡 3) s.upper)
      (L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
          Subtype.val '' (L₁ : Set s.lower) ∪ Subtype.val '' (L₂ : Set s.upper) →
        SkeinModule.mk s.orientation ℂ A L =
          β (SkeinModule.mk s.lowerOrientation ℂ A L₁)
              (SkeinModule.mk (-s.upperOrientation) ℂ A L₂) •
            SkeinModule.mk s.orientation ℂ A ∅)
    (x : SkeinModule s.lowerOrientation ℂ A) (y : SkeinModule (-s.upperOrientation) ℂ A) :
    P x (s.upperMirror A hA y) = β x y • SkeinModule.mk s.orientation ℂ A ∅ := by
  have key : P.compl₂ (s.upperMirror A hA) =
      β.compr₂ₛₗ (LinearMap.toSpanSingleton ℂ _ (SkeinModule.mk s.orientation ℂ A ∅)) := by
    refine LinearMap.ext_on_range (SkeinModule.span_range_mk s.lowerOrientation ℂ A)
      fun L₁ => ?_
    refine LinearMap.ext_on_range (SkeinModule.span_range_mk (-s.upperOrientation) ℂ A)
      fun L₂ => ?_
    obtain ⟨L, hL⟩ := s.exists_framedLink_union L₁ L₂
    rw [LinearMap.compl₂_apply, s.upperMirror_mk A hA, hP L₁ L₂ L hL, LinearMap.compr₂ₛₗ_apply,
      LinearMap.toSpanSingleton_apply]
    exact h L₁ L₂ L hL
  have h2 := congrArg (fun B => B x y) key
  rwa [LinearMap.compl₂_apply, LinearMap.compr₂ₛₗ_apply, LinearMap.toSpanSingleton_apply] at h2

end HeegaardSplitting

end WRT
