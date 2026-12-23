/-
The families of circles of a multi-diagram along a curve of marked surfaces.
-/
import Canon.Lemmas.FloerApplications.Sutured.OrientationPullback
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.ImageDiscs
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.MovingDiagrams
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.NearbyTriangles

/-!
# Families of circles on nearby marked surfaces

Along a smooth curve of marked surfaces the families of circles of a multi-diagram move with the
identifications of the symmetric products.  So the classes of discs correspond, with their indices
and their multiplicities.

## Main definitions

* `FurtherProofs.FloerNaturality.NearbyMulti.imageClass`: the image of a class of discs.

## Main results

* `FurtherProofs.FloerNaturality.NearbyMulti.areMovingFamilies`: the families move.
* `FurtherProofs.FloerNaturality.NearbyMulti.isMaslovIndex_imageClass_iff`,
  `FurtherProofs.FloerNaturality.NearbyMulti.isClassMultiplicity_imageClass_iff`: the indices and
  the multiplicities.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis RefinedNotions
open RefinedNotions.SignedNaturality FurtherTheory.FloerNaturality
open FarFloer.Sutured (classImage unparametrizedModuli_classImage)
open FloerAnalysis.Degeneration (Cls Orbits)

noncomputable section

namespace FurtherProofs.FloerNaturality.NearbyMulti

variable {N : ℕ} {M : MultiDiagram N} {Δ : MultiAnalyticData M} {c : ℝ → MarkedSurface M.Surface}
  (T : NearbyMulti Δ c)

/-- **The families of circles move** with the surfaces. -/
theorem areMovingFamilies {n : ℕ} {e : Fin n → Fin N} (he : Injective e) :
    AreMovingFamilies (fun a => (c 0).map.symm.trans (c (T.time a)).map) T.map
      (fun k => (markedMulti M (c 0)).curve (e k))
      (fun a k => (markedMulti M (c (T.time a))).curve (e k)) 0 := by
  obtain ⟨σ, hσ⟩ := T.exists_holomorphic
  have h : (fun a k => (diagramAt (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily
        (mem_univ a)).curve (e k) : ∀ a, Fin n → Fin M.d → Circle → (c (T.time a)).Carrier) =
      fun a k => (markedMulti M (c (T.time a))).curve (e k) :=
    funext₂ fun a k => funext₂ fun m s =>
      congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply (M.curve (e k) m s))
  have key := areMovingFamilies_curve (D := markedMulti M (c 0)) (Δ := markedMultiData (c 0) Δ)
    T.isTrivialisedFamily hσ T.support_subset he
  exact h ▸ key

/-- The tori correspond. -/
theorem image_torus (a : ℝ) (i : Fin N) :
    T.map a '' torus (range ∘ (markedMulti M (c 0)).curve i) =
      torus (range ∘ (markedMulti M (c (T.time a))).curve i) :=
  (T.areMovingFamilies injective_id).image_torus a i

variable (a : ℝ) {i j : Fin N} {x y : M.Generator i j}

/-- The circles correspond. -/
theorem curve_eq (i : Fin N) : (markedMulti M (c (T.time a))).curve i =
    fun k => (c 0).map.symm.trans (c (T.time a)).map ∘ (markedMulti M (c 0)).curve i k :=
  funext ((T.areMovingFamilies injective_id).curve_eq a i)

/-- The image of a class of discs on a nearby surface. -/
def imageClass : Cls ((markedMulti M (c 0)).curve i) ((markedMulti M (c 0)).curve j)
      (markedPoint M (c 0) i j x) (markedPoint M (c 0) i j y) ≃
    Cls ((markedMulti M (c (T.time a))).curve i) ((markedMulti M (c (T.time a))).curve j)
      (markedPoint M (c (T.time a)) i j x) (markedPoint M (c (T.time a)) i j y) :=
  classImage (T.image_torus a i) (T.image_torus a j) (T.map_markedPoint a i j x)
    (T.map_markedPoint a i j y)

variable (φ : Cls ((markedMulti M (c 0)).curve i) ((markedMulti M (c 0)).curve j)
  (markedPoint M (c 0) i j x) (markedPoint M (c 0) i j y)) (hij : i ≠ j)

/-- The discs of the image of a class are the images of the discs for the path carried back. -/
theorem orbits_imageClass (P : MarkedPath (c (T.time a))) :
    Orbits ((markedMulti M (c (T.time a))).curve i) ((markedMulti M (c (T.time a))).curve j) P
        (T.imageClass a φ) =
      (fun O => compEquiv (T.map a) '' O) '' Orbits ((markedMulti M (c 0)).curve i)
        ((markedMulti M (c 0)).curve j) (pullbackPath (T.map a) P) φ := by
  have key : ∀ {x' y' : SymmetricProductSpace (c (T.time a)).Carrier M.d}
      (hx : T.map a (markedPoint M (c 0) i j x).1 = x')
      (hy : T.map a (markedPoint M (c 0) i j y).1 = y'),
      unparametrizedModuli 𝓘(ℝ, Fin M.d → ℂ) P
          (torus (range ∘ (markedMulti M (c (T.time a))).curve i))
          (torus (range ∘ (markedMulti M (c (T.time a))).curve j)) x' y'
          (classImage (T.image_torus a i) (T.image_torus a j) hx hy φ) =
        (fun O => compEquiv (T.map a) '' O) '' Orbits ((markedMulti M (c 0)).curve i)
          ((markedMulti M (c 0)).curve j) (pullbackPath (T.map a) P) φ := by
    rintro _ _ rfl rfl
    exact unparametrizedModuli_classImage _ _ (intertwines_pullbackPath _ P) φ
  exact key _ _

include hij

/-- The image of a class has the same index. -/
theorem isMaslovIndex_imageClass_iff (μ : ℤ) :
    IsMaslovIndex (range ∘ (markedMulti M (c (T.time a))).curve i)
        (range ∘ (markedMulti M (c (T.time a))).curve j) (T.imageClass a φ) μ ↔
      IsMaslovIndex (range ∘ (markedMulti M (c 0)).curve i)
        (range ∘ (markedMulti M (c 0)).curve j) φ μ :=
  isMaslovIndex_classImage_iff (A := (markedMultiData (c 0) Δ).pairData i j hij)
    T.isTrivialisedFamily T.support_subset (subset_univ _)
    (mem_ball_zero_iff.2 (lt_add_one ‖a‖)) (T.curve_eq a i) (T.curve_eq a j) (T.image_torus a i)
    (T.image_torus a j) (T.map_markedPoint a i j x) (T.map_markedPoint a i j y) φ μ

/-- The image of a class has the same multiplicity at the basepoint. -/
theorem isClassMultiplicity_imageClass_iff (m : Fin M.k) (n : ℤ) :
    IsClassMultiplicity (range ∘ (markedMulti M (c (T.time a))).curve i)
        (range ∘ (markedMulti M (c (T.time a))).curve j) ((markedMulti M (c (T.time a))).w m)
        (T.imageClass a φ) n ↔
      IsClassMultiplicity (range ∘ (markedMulti M (c 0)).curve i)
        (range ∘ (markedMulti M (c 0)).curve j) ((markedMulti M (c 0)).w m) φ n := by
  have h := isClassMultiplicity_classImage_iff (A := (markedMultiData (c 0) Δ).pairData i j hij)
    T.isTrivialisedFamily T.support_subset (subset_univ _)
    (mem_ball_zero_iff.2 (lt_add_one ‖a‖)) (T.curve_eq a i) (T.curve_eq a j) (T.image_torus a i)
    (T.image_torus a j) (T.map_markedPoint a i j x) (T.map_markedPoint a i j y) φ
    ((markedMulti M (c 0)).w m) n
  rwa [show (c 0).map.symm.trans (c (T.time a)).map ((markedMulti M (c 0)).w m) =
    (markedMulti M (c (T.time a))).w m from
      congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply (M.w m))] at h

end FurtherProofs.FloerNaturality.NearbyMulti
