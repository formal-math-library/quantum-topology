/-
Integral classes of manifolds with boundary on the simplices smooth on the closed simplex.
-/
import Canon.Geometry.Manifold.SmoothSingularChains.IntegralCohomology
import Canon.Lemmas.Manifold.CornerSimplices.Characters
import Canon.Lemmas.Manifold.CornerSimplices.Homology

/-!
# Cohomology of manifolds with boundary from two kinds of smooth simplices

The integral classes of a manifold with boundary are the same for cochains on the simplices that
extend to smooth maps of open sets and for cochains on the larger set of the simplices that are
smooth on the closed standard simplex.  So are the forms whose classes are their real images, and
the characteristic pairs of the differential characters.

## Main definitions

* `Manifold.DeRhamPeriods.closedSmoothCohomology I M k`: the classes of the larger cochains.
* `Manifold.DeRhamPeriods.restrictClass I M k`: their restriction to smooth simplices.

## Main results

* `Manifold.DeRhamPeriods.bijective_restrictClass`: the restriction is bijective.
* `Manifold.DeRhamPeriods.hasRealImage_restrictClass_iff`: real images.
* `Manifold.DeRhamPeriods.hasCharacteristicPair_restrictClass_iff`: characteristic pairs.
-/

open Finsupp SingularSubdivision
open scoped ContDiff Manifold

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M] (k : ℕ)

/-- The integral cocycles of degree `k + 1` on the simplices that are smooth on the closed standard
simplex. -/
def closedSmoothCocycles : Submodule ℤ (closedSmoothChains I M (k + 1) →ₗ[ℤ] ℤ) :=
  LinearMap.ker (LinearMap.lcomp ℤ ℤ (closedSmoothBoundary I M (k + 1)))

/-- The integral coboundaries of degree `k + 1` on the simplices that are smooth on the closed
standard simplex. -/
def closedSmoothCoboundaries : Submodule ℤ (closedSmoothChains I M (k + 1) →ₗ[ℤ] ℤ) :=
  LinearMap.range (LinearMap.lcomp ℤ ℤ (closedSmoothBoundary I M k))

/-- The integral cohomology of degree `k + 1` of the simplices that are smooth on the closed
standard simplex. -/
abbrev closedSmoothCohomology : Type u :=
  closedSmoothCocycles I M k ⧸
    (closedSmoothCoboundaries I M k).submoduleOf (closedSmoothCocycles I M k)

variable [IsManifold I ∞ M]

/-- The restriction of cocycles to smooth simplices. -/
def restrictCocycle : closedSmoothCocycles I M k →ₗ[ℤ] smoothCocycles I M k :=
  (LinearMap.lcomp ℤ ℤ (smoothToClosed I M (k + 1))).restrict fun c hc => by
    refine LinearMap.mem_ker.2 (LinearMap.ext fun B => ?_)
    show c (smoothToClosed I M (k + 1) (chainBoundary (k + 1) B)) = 0
    rw [← closedSmoothBoundary_smoothToClosed]
    exact LinearMap.congr_fun (LinearMap.mem_ker.1 hc) _

/-- The restriction of integral classes to smooth simplices. -/
def restrictClass : closedSmoothCohomology I M k →ₗ[ℤ] smoothCohomology I M k :=
  Submodule.mapQ _ _ (restrictCocycle I M k) fun _ ⟨ψ, hψ⟩ =>
    ⟨ψ ∘ₗ smoothToClosed I M k, LinearMap.ext fun B =>
      (congrArg ψ (closedSmoothBoundary_smoothToClosed B).symm).trans (LinearMap.congr_fun hψ _)⟩

variable {I M k}

/-- The cocycle on the simplices that are smooth on the closed simplex with the values of a smooth
cocycle on their flattenings. -/
def extendCocycle (c : smoothCocycles I M k) : closedSmoothCocycles I M k :=
  ⟨c.1 ∘ₗ closedToSmooth I M (k + 1), LinearMap.mem_ker.2 (LinearMap.ext fun B =>
    (congrArg c.1 (chainBoundary_closedToSmooth B).symm).trans
      (LinearMap.congr_fun (LinearMap.mem_ker.1 c.2) _))⟩

/-- The extension of a cocycle restricts to its class. -/
theorem restrictClass_mk_extendCocycle (c : smoothCocycles I M k) :
    restrictClass I M k (Submodule.Quotient.mk (extendCocycle c)) = smoothCohomology.mk c := by
  refine (Submodule.Quotient.eq _).2 ⟨c.1 ∘ₗ smoothFlattenHomotopy I M k, LinearMap.ext fun B => ?_⟩
  have h := congrArg c.1 (chainBoundary_smoothFlattenHomotopy B)
  rw [map_add, map_sub, show c.1 (chainBoundary (k + 1) _) = 0 from
    LinearMap.congr_fun (LinearMap.mem_ker.1 c.2) _, zero_add] at h
  exact h

/-- **Integral cohomology of manifolds with boundary**: the restriction of integral classes from the
simplices that are smooth on the closed standard simplex to those that extend to smooth maps of open
sets is bijective. -/
theorem bijective_restrictClass : Function.Bijective (restrictClass I M k) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun φ hφ => ?_, fun φ => ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ φ
    obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).1 hφ
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨ψ ∘ₗ closedToSmooth I M k -
      c.1 ∘ₗ closedFlattenHomotopy I M k, LinearMap.ext fun B => ?_⟩
    have h := congrArg c.1 (closedSmoothBoundary_closedFlattenHomotopy B)
    rw [map_add, map_sub, show c.1 (closedSmoothBoundary I M (k + 1) _) = 0 from
      LinearMap.congr_fun (LinearMap.mem_ker.1 c.2) _, zero_add] at h
    have h' : ψ (chainBoundary k (closedToSmooth I M (k + 1) B)) =
        c.1 (smoothToClosed I M (k + 1) (closedToSmooth I M (k + 1) B)) :=
      LinearMap.congr_fun hψ _
    rw [chainBoundary_closedToSmooth] at h'
    show ψ (closedToSmooth I M k (closedSmoothBoundary I M k B)) -
      c.1 (closedFlattenHomotopy I M k (closedSmoothBoundary I M k B)) = c.1 B
    rw [h, h', sub_sub_cancel]
  · obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ φ
    exact ⟨_, restrictClass_mk_extendCocycle c⟩

omit [IsManifold I ∞ M] in
/-- The integral of a form over a smooth chain. -/
theorem formIntegral_smoothToClosed (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    (c : SmoothSimplex I M k →₀ ℤ) :
    formIntegral I η (smoothToClosed I M k c).1 = chainIntegral I η c :=
  (formIntegral_eq_schainIntegral η (toSChain_mem c)).trans (schainIntegral_toSChain η c)

omit [IsManifold I ∞ M] in
/-- The integral of a form over the flattening of a chain. -/
theorem chainIntegral_closedToSmooth (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    (c : closedSmoothChains I M k) :
    chainIntegral I η (closedToSmooth I M k c) = formIntegral I η c.1 := by
  rw [← formIntegral_smoothToClosed, ← formIntegral_flattenChain c.2]
  exact congrArg (formIntegral I η) (toSChain_closedToSmooth c)

/-- **Real images of integral classes**: a form has the class of the real image of an integral class
for the simplices that are smooth on the closed standard simplex exactly when it does for those that
extend to smooth maps of open sets. -/
theorem hasRealImage_restrictClass_iff {φ : closedSmoothCohomology I M k}
    {Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ} :
    HasRealImage (restrictClass I M k φ) Ω ↔
      ∃ c : closedSmoothCocycles I M k, Submodule.Quotient.mk c = φ ∧
        ∀ z, closedSmoothBoundary I M k z = 0 → formIntegral I Ω z.1 = (c.1 z : ℝ) := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨extendCocycle c, bijective_restrictClass.1
      ((restrictClass_mk_extendCocycle c).trans hc), fun z hz => ?_⟩
    rw [← chainIntegral_closedToSmooth]
    exact h _ (by rw [chainBoundary_closedToSmooth, hz, map_zero])
  · rintro ⟨c, rfl, h⟩
    refine ⟨restrictCocycle I M k c, rfl, fun z hz => ?_⟩
    rw [← formIntegral_smoothToClosed]
    exact h _ (by rw [closedSmoothBoundary_smoothToClosed, hz, map_zero])

/-- **Characteristic pairs of differential characters**: a character on the cycles of simplices that
are smooth on the closed standard simplex has a form and an integral class for its pair exactly when
its restriction to the cycles of simplices that extend to smooth maps of open sets has. -/
theorem hasCharacteristicPair_restrictClass_iff
    {β : closedSmoothCycles I M (k + 1) →+ AddCircle (1 : ℝ)} (hβ : IsClosedSmoothCharacter β)
    {φ : closedSmoothCohomology I M (k + 1)}
    {Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 2)]→L[ℝ] ℝ} :
    HasCharacteristicPair ⟨β.comp (inclCycles I M (k + 1)).toAddMonoidHom,
        bijOn_comp_inclCycles.mapsTo hβ⟩ Ω (restrictClass I M (k + 1) φ) ↔
      ∃ (T : closedSmoothChains I M (k + 1) →ₗ[ℤ] ℝ) (c : closedSmoothCocycles I M (k + 1)),
        Submodule.Quotient.mk c = φ ∧
        (∀ z : closedSmoothCycles I M (k + 1),
          β z = (T ⟨z.1, closedSmoothCycles_le z.2⟩ : AddCircle (1 : ℝ))) ∧
        ∀ B, formIntegral I Ω B.1 = (c.1 B : ℝ) + T (closedSmoothBoundary I M (k + 1) B) := by
  have hi : ∀ z hz, cyclesToSChain I M (k + 1) (cycleOfChain z hz) = toSChain (k + 1) z :=
    fun z hz => congrArg (toSChain (k + 1)) (iCycles_cycleOfChain z hz)
  constructor
  · rintro ⟨T, c, hc, hT, h⟩
    refine ⟨T ∘ₗ closedToSmooth I M (k + 1), extendCocycle c, bijective_restrictClass.1
      ((restrictClass_mk_extendCocycle c).trans hc), fun z => ?_, fun B => ?_⟩
    · have hz :
          chainBoundary k (closedToSmooth I M (k + 1) ⟨z.1, closedSmoothCycles_le z.2⟩) = 0 := by
        rw [chainBoundary_closedToSmooth]
        refine (congrArg (closedToSmooth I M k) (Subtype.ext ?_)).trans (map_zero _)
        exact LinearMap.mem_ker.1 z.2.2
      exact (hβ.apply_eq ((hi _ hz).trans (toSChain_closedToSmooth _))).trans (hT _ hz)
    · rw [← chainIntegral_closedToSmooth, h, chainBoundary_closedToSmooth]
      rfl
  · rintro ⟨T, c, rfl, hT, h⟩
    refine ⟨T ∘ₗ smoothToClosed I M (k + 1), restrictCocycle I M (k + 1) c, rfl, fun z hz => ?_,
      fun B => ?_⟩
    · refine (hT _).trans (congrArg (fun x => (T x : AddCircle (1 : ℝ))) (Subtype.ext ?_))
      exact hi z hz
    · rw [← formIntegral_smoothToClosed, h, closedSmoothBoundary_smoothToClosed]
      rfl

end Manifold.DeRhamPeriods
