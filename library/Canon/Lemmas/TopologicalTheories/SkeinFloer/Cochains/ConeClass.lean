/-
Classes of the local cone of odd cochains given by classes of the logarithms.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Cochains.SheetCovers
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.MappingConeHomology
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.ConeClasses

/-!
# Classes of the local cone

Over an open `W` with a square root `r` of `φ` a class of `logLocus f W` gives a class of the
local cone of `W`.  When `W` has only classes of a point, every class of the cone arises, exactly
the classes of a point die, and so a reduced generator of `logLocus f W` gives a free generator.

## Main results

* `FarTopology.SkeinFloer.coneClass`: the class of the local cone given by a class.
* `FarTopology.SkeinFloer.surjective_coneClass`, `FarTopology.SkeinFloer.coneClass_eq_zero_iff`,
  `FarTopology.SkeinFloer.bijective_smul_coneClass`.
* `FarTopology.SkeinFloer.baseChange_coneClass`, `FarTopology.SkeinFloer.coneClass_neg`.
* `FarTopology.SkeinFloer.isZero_homology_localCone_of_lt`: the negative degrees.
-/

open CategoryTheory Limits Opposite AlgebraicTopology TopologicalSpace CochainComplex

noncomputable section

namespace FarTopology.SkeinFloer

variable {k : Type} [Field k] {U : TopCat.{0}} {f φ : U → ℂ}

variable [T2Space U] {W : Opens U} (r : C(W, ℂ)) (hr : ∀ u, r u ^ 2 = φ u.1)
  (h0 : ∀ u, r u ≠ 0)

variable (k f) in
/-- The class of the cone given by a class of the logarithms, by the sheet of `r`. -/
def coneClass (n : ℕ) : singularCohomologyB k (logLocus f (W : Set U)) k n →ₗ[k]
    ↥((localCone k f φ W).homology (n : ℤ)) :=
  (HomologicalComplex.homologyMap (mappingCone.inr (localComparison k f φ W)) (n : ℤ)).hom.comp
    (logSheet k f r hr h0 n).toLinearMap

/-- When `W` has only classes of a point one degree up, every class of the cone arises. -/
theorem surjective_coneClass [Nonempty (logLocus f (W : Set U))] {n : ℕ}
    (h : pointClasses k W (n + 1) = ⊤) : Function.Surjective (coneClass k f r hr h0 n) := by
  intro x
  have hinj : Function.Injective (HomologicalComplex.homologyMap
      (localComparison k f φ W) ((n + 1 : ℕ) : ℤ)) := by
    intro a b hab
    obtain ⟨a, rfl⟩ := (sqrtSheet k r hr h0 (n + 1)).surjective a
    obtain ⟨b, rfl⟩ := (sqrtSheet k r hr h0 (n + 1)).surjective b
    rw [homologyMap_sqrtSheet, homologyMap_sqrtSheet] at hab
    exact congrArg _ (injective_map_of_pointClasses_eq_top _ h
      ((logSheet k f r hr h0 _).injective hab))
  obtain ⟨y, hy⟩ := surjective_homologyMap_coneInr _ (n : ℤ) hinj x
  obtain ⟨c, rfl⟩ := (logSheet k f r hr h0 n).surjective y
  exact ⟨c, hy⟩

/-- **The classes that die are the classes of a point.** -/
theorem coneClass_eq_zero_iff {n : ℕ} (h : pointClasses k W n = ⊤)
    (c : singularCohomologyB k (logLocus f (W : Set U)) k n) :
    coneClass k f r hr h0 n c = 0 ↔ c ∈ pointClasses k (logLocus f (W : Set U)) n := by
  rw [coneClass, LinearMap.comp_apply, LinearEquiv.coe_coe]
  refine (homologyMap_coneInr_eq_zero_iff _ _ _).trans ?_
  rw [← range_map_eq_pointClasses (logLocusFst f W) h]
  refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨a, ha⟩ => ⟨sqrtSheet k r hr h0 n a, ?_⟩⟩
  · obtain ⟨a, rfl⟩ := (sqrtSheet k r hr h0 n).surjective a
    rw [homologyMap_sqrtSheet] at ha
    exact ⟨a, (logSheet k f r hr h0 n).injective ha⟩
  · rw [homologyMap_sqrtSheet, ha]

/-- **A reduced generator gives a free generator of the cone.** -/
theorem bijective_smul_coneClass [Nonempty (logLocus f (W : Set U))] {n : ℕ}
    (h : pointClasses k W n = ⊤) (h' : pointClasses k W (n + 1) = ⊤)
    {γ : singularCohomologyB k (logLocus f (W : Set U)) k n} (hγ : IsReducedGenerator k γ) :
    Function.Bijective fun a : k => a • coneClass k f r hr h0 n γ :=
  hγ.bijective_smul_quotient _ (surjective_coneClass r hr h0 h')
    (Submodule.ext fun c => coneClass_eq_zero_iff r hr h0 h c)

include r hr h0 in
/-- Where the logarithms have only classes of a point the cone has none. -/
theorem subsingleton_homology_localCone [Nonempty (logLocus f (W : Set U))] {n : ℕ}
    (h : pointClasses k W n = ⊤) (h' : pointClasses k W (n + 1) = ⊤)
    (htop : pointClasses k (logLocus f (W : Set U)) n = ⊤) :
    Subsingleton ↥((localCone k f φ W).homology (n : ℤ)) :=
  subsingleton_quotient_of_pointClasses_eq_top _ (surjective_coneClass r hr h0 h')
    (Submodule.ext fun c => coneClass_eq_zero_iff r hr h0 h c) htop

include r hr h0 in
/-- The cone has no classes in negative degrees, when some logarithm lies over `W` and `W` has
only classes of a point in degree zero. -/
theorem isZero_homology_localCone_of_lt [Nonempty (logLocus f (W : Set U))]
    (h : pointClasses k W 0 = ⊤) {i : ℤ} (hi : i < 0) :
    IsZero ((localCone k f φ W).homology i) := by
  let g := localComparison k f φ W
  have hmono : Mono (HomologicalComplex.homologyMap g (i + 1)) := by
    rcases lt_or_eq_of_le (Int.add_one_le_iff.2 hi) with h1 | h1
    · have hz :
          IsZero ((oddPart (cochainsOver k W) (sqrtCover φ) (sqrtDeck φ)).homology (i + 1)) :=
        (isSheet_sqrtSection r hr h0).isZero_homology_of_neg
          (isOddPartInclusion_oddInclusion _ _ W) h1
      exact ⟨fun _ _ _ => hz.eq_of_tgt _ _⟩
    · rw [h1]
      refine (ModuleCat.mono_iff_injective _).2 fun a b hab => ?_
      obtain ⟨a, rfl⟩ := (sqrtSheet k r hr h0 0).surjective a
      obtain ⟨b, rfl⟩ := (sqrtSheet k r hr h0 0).surjective b
      refine congrArg _ (injective_map_of_pointClasses_eq_top (logLocusFst f W) h ?_)
      exact (logSheet k f r hr h0 0).injective
        (((homologyMap_sqrtSheet r hr h0 0 a).symm.trans hab).trans
          (homologyMap_sqrtSheet r hr h0 0 b))
  have hepi := epi_homologyMap_coneInr g i
  exact IsZero.of_epi (HomologicalComplex.homologyMap (mappingCone.inr g) i)
    ((isSheet_logSection r hr h0).isZero_homology_of_neg
      (isOddPartInclusion_oddInclusion _ _ W) hi)

/-- The opposite square root gives the opposite classes. -/
theorem coneClass_neg (hr' : ∀ u, (-r) u ^ 2 = φ u.1) (h0' : ∀ u, (-r) u ≠ 0) (n : ℕ)
    (c : singularCohomologyB k (logLocus f (W : Set U)) k n) :
    coneClass k f (-r) hr' h0' n c = -coneClass k f r hr h0 n c := by
  simp only [coneClass, LinearMap.comp_apply, LinearEquiv.coe_coe,
    logSheet_neg r hr h0 hr' h0', map_neg]

/-- **Classes of the cone pull back along maps of bases**: for a map of cones that extends a map
of odd parts induced by the map of covers over `G`. -/
theorem baseChange_coneClass {U' : TopCat.{0}} [T2Space U'] (G : U' ⟶ U) {W' : Opens U'}
    (hW : Set.MapsTo G W' W) {f' φ' : U' → ℂ} (hf : ∀ u, f' u = f (G u))
    (hφ : ∀ u, φ' u = φ (G u)) (r' : C(W', ℂ)) (hr' : ∀ u, r' u ^ 2 = φ' u.1)
    (h0' : ∀ u, r' u ≠ 0) (hrr : ∀ u : W', r' u = r ⟨G u.1, hW u.2⟩)
    (m : oddPart (cochainsOver k W) (logSqrtCover f φ) (logSqrtDeck f φ) ⟶
      oddPart (cochainsOver k W') (logSqrtCover f' φ') (logSqrtDeck f' φ'))
    (hm : m ≫ oddInclusion k _ _ W' = oddInclusion k _ _ W ≫
      (cochainFunctor k).map (spaceOverMap G hW (logSqrtCoverMap G hf hφ)).op)
    (M : localCone k f φ W ⟶ localCone k f' φ' W')
    (hM : mappingCone.inr (localComparison k f φ W) ≫ M =
      m ≫ mappingCone.inr (localComparison k f' φ' W'))
    (n : ℕ) (c : singularCohomologyB k (logLocus f (W : Set U)) k n) :
    HomologicalComplex.homologyMap M (n : ℤ) (coneClass k f r hr h0 n c) =
      coneClass k f' r' hr' h0' n (singularCohomologyB.map k k n
        (logLocusMap G.hom hW fun u _ => hf u) c) := by
  have e := congrArg (HomologicalComplex.homologyMap · (n : ℤ)) hM
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at e
  refine (ConcreteCategory.congr_hom e (logSheet k f r hr h0 n c)).trans ?_
  exact congrArg (HomologicalComplex.homologyMap
    (mappingCone.inr (localComparison k f' φ' W')) (n : ℤ))
    (baseChange_logSheet G hW hf hφ r hr h0 r' hr' h0' hrr m hm n c)

end FarTopology.SkeinFloer
