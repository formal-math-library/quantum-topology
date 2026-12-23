/-
The union pairing and the collar action of a Heegaard splitting of the 3-sphere: existence,
uniqueness, and invariance of the kernel of the pairing under the action.
-/
import Canon.WRT.HeegaardSplitting
import Canon.Lemmas.WRT.HeegaardSplitting
import Canon.Lemmas.WRT.PairingQuotient

/-!
# The pairing and the collar action of a Heegaard splitting

Let `s` be a Heegaard splitting of the 3-sphere along a surface `F`, with its two-sided collar.
The two-sided collar separates the interiors of the two handlebodies
(`WRT.HeegaardSplitting.isSplittingCollar`), so the general results on separating collars apply.

* `WRT.HeegaardSplitting.existsUnique_unionPairing`: exactly one bilinear map of skein modules
  sends the classes of a framed link of the first handlebody and of a framed link of the second
  to the class of their union in the sphere.
* `WRT.HeegaardSplitting.existsUnique_collarAction`: exactly one bilinear map sends the classes
  of a framed link `L` of the thickened surface and of a framed link `L'` of the first handlebody
  off the collar to the class of the union of `L'` with the copy of `L` in the collar.
* `WRT.HeegaardSplitting.ker_le_comap_of_forall`: the action of a skein of the thickened surface
  maps the kernel of the pairing into itself.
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

/-- The two-sided collar of a Heegaard splitting separates the interiors of the two
handlebodies: a point of the collar lies in the first exactly at negative heights and in the
second exactly at positive heights. -/
theorem isSplittingCollar :
    IsSplittingCollar oF ((Module.Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (Module.finrank_self ℝ).symm)).orientation s.orientation s.bicollar s.lower
      s.upper :=
  IsSplittingCollar.of_isHeegaardSplitting s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.preserves s.image_zero s.mem_lower s.mem_upper

/-- The inclusion of the interior of the first handlebody in the sphere preserves
orientation. -/
theorem preserves_lower :
    s.lowerOrientation.Preserves s.orientation (Subtype.val : s.lower → _) :=
  Manifold.Orientation.restrictOpens_preserves _ _

/-- The inclusion of the interior of the second handlebody in the sphere preserves
orientation. -/
theorem preserves_upper :
    s.upperOrientation.Preserves s.orientation (Subtype.val : s.upper → _) :=
  Manifold.Orientation.restrictOpens_preserves _ _

/-- The collar of the first handlebody is the two-sided collar at the heights of the lower
collar coordinate. -/
theorem coe_collar (q : F × ℝ) :
    (s.collar q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      s.bicollar (q.1, lowerCollar q.2) :=
  rfl

include s in
/-- The surface of a Heegaard splitting is compact. -/
theorem compactSpace : CompactSpace F :=
  (compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph s.injective
    s.image_zero).1

/-- **The pairing of the two handlebodies exists and is unique.**  Exactly one bilinear map
from the skein modules of the interiors of the two handlebodies of a Heegaard splitting to the
skein module of the sphere sends the classes of framed links `L₁` and `L₂` to the class of
every framed link of the sphere whose set of points is the union of `L₁` and `L₂`. -/
theorem existsUnique_unionPairing (R : Type*) [CommRing R] (A : Rˣ) :
    ∃! P : SkeinModule s.lowerOrientation R A →ₗ[R] SkeinModule s.upperOrientation R A →ₗ[R]
        SkeinModule s.orientation R A,
      ∀ (L₁ : FramedLink (𝓡 3) s.lower) (L₂ : FramedLink (𝓡 3) s.upper)
        (L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
            Subtype.val '' (L₁ : Set s.lower) ∪ Subtype.val '' (L₂ : Set s.upper) →
          P (SkeinModule.mk s.lowerOrientation R A L₁)
            (SkeinModule.mk s.upperOrientation R A L₂) = SkeinModule.mk s.orientation R A L := by
  obtain ⟨P, hP⟩ := s.isSplittingCollar.exists_isUnionPairing (R := R) (A := A)
    s.preserves_lower s.preserves_upper
  exact ⟨P, hP, fun P' hP' =>
    s.isSplittingCollar.isUnionPairing_unique s.preserves_lower s.preserves_upper hP' hP⟩

/-- **The action through the collar exists and is unique.**  Exactly one bilinear map sends
the classes of a framed link `L` of the thickened surface and of a framed link `L'` of the
interior of the first handlebody that does not meet the collar to the class of every framed
link whose set of points is the union of `L'` with the image of `L` under the collar. -/
theorem existsUnique_collarAction (R : Type*) [CommRing R] (A : Rˣ) :
    ∃! act : SkeinModule (thickenedOrientation oF) R A →ₗ[R] SkeinModule s.lowerOrientation R A →ₗ[R]
        SkeinModule s.lowerOrientation R A,
      ∀ (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L' K : FramedLink (𝓡 3) s.lower),
        Disjoint (Set.range s.collar) (L' : Set s.lower) →
        (K : Set s.lower) = s.collar '' (L : Set (F × ℝ)) ∪ (L' : Set s.lower) →
          act (SkeinModule.mk (thickenedOrientation oF) R A L)
            (SkeinModule.mk s.lowerOrientation R A L') = SkeinModule.mk s.lowerOrientation R A K := by
  have := s.compactSpace
  obtain ⟨act, hact⟩ := s.isSplittingCollar.exists_isCollarAction (R := R) (A := A)
    s.preserves_lower s.coe_collar
  exact ⟨act, hact, fun act' hact' =>
    s.isSplittingCollar.isCollarAction_unique s.preserves_lower s.coe_collar hact' hact⟩

/-- **The action through the collar preserves the kernel of the pairing.**  If `P` has the
values of the pairing of the two handlebodies and `act` the values of the action through the
collar, then every `act x` maps the kernel of `P`, the skeins of the first handlebody whose
pairing with every skein of the second vanishes, into itself: a link of the collar of the first
handlebody can be moved across the Heegaard surface into the second. -/
theorem ker_le_comap_of_forall {R : Type*} [CommRing R] {A : Rˣ}
    {P : SkeinModule s.lowerOrientation R A →ₗ[R] SkeinModule s.upperOrientation R A →ₗ[R]
      SkeinModule s.orientation R A}
    (hP : ∀ (L₁ : FramedLink (𝓡 3) s.lower) (L₂ : FramedLink (𝓡 3) s.upper)
      (L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
          Subtype.val '' (L₁ : Set s.lower) ∪ Subtype.val '' (L₂ : Set s.upper) →
        P (SkeinModule.mk s.lowerOrientation R A L₁)
          (SkeinModule.mk s.upperOrientation R A L₂) = SkeinModule.mk s.orientation R A L)
    {act : SkeinModule (thickenedOrientation oF) R A →ₗ[R] SkeinModule s.lowerOrientation R A →ₗ[R]
      SkeinModule s.lowerOrientation R A}
    (hact : ∀ (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L' K : FramedLink (𝓡 3) s.lower),
      Disjoint (Set.range s.collar) (L' : Set s.lower) →
      (K : Set s.lower) = s.collar '' (L : Set (F × ℝ)) ∪ (L' : Set s.lower) →
        act (SkeinModule.mk (thickenedOrientation oF) R A L)
          (SkeinModule.mk s.lowerOrientation R A L') = SkeinModule.mk s.lowerOrientation R A K)
    (x : SkeinAlgebra oF R A) : LinearMap.ker P ≤ (LinearMap.ker P).comap (act x) := by
  have := s.compactSpace
  obtain ⟨g', hg'⟩ := s.isSplittingCollar.isCollarAction_adjoint s.preserves_lower
    s.preserves_upper s.coe_collar hact hP x
  exact ker_le_comap_of_adjoint P (act x) g' hg'

end HeegaardSplitting

end WRT
