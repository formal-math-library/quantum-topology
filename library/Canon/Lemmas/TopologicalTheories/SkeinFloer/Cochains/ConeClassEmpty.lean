/-
Classes of the local cone where the function vanishes.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Cochains.ConeClass
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.ConeConnecting

/-!
# The local cone over an open set without logarithms

When `f` has no logarithm over `W` (it vanishes there: the case of a critical manifold of full
dimension) the odd cochains of the pulled back cover are zero, so the classes of the cone in
degree `n - 1` are those of `W` in degree `n`, naturally.

## Main results

* `FarTopology.SkeinFloer.emptyConeClass`.
* `FarTopology.SkeinFloer.map_emptyConeClass`.
-/

open CategoryTheory Limits Opposite AlgebraicTopology TopologicalSpace CochainComplex

noncomputable section

namespace FarTopology.SkeinFloer

variable {k : Type} [Field k] {U : TopCat.{0}} [T2Space U] {f φ : U → ℂ} {W : Opens U}
  [IsEmpty (logLocus f (W : Set U))] (r : C(W, ℂ)) (hr : ∀ u, r u ^ 2 = φ u.1)
  (h0 : ∀ u, r u ≠ 0)

include r hr h0 in
/-- The odd cochains of the pulled back cover are acyclic. -/
theorem isZero_homology_oddLog (i : ℤ) :
    IsZero ((oddPart (cochainsOver k W) (logSqrtCover f φ) (logSqrtDeck f φ)).homology i) := by
  have := isIso_sheetHom (k := k) (isSheet_logSection (f := f) r hr h0)
    (isOddPartInclusion_oddInclusion _ _ W)
  have hX : IsZero (((cochainFunctor k).obj (op (TopCat.of (logLocus f (W : Set U))))).X i) := by
    rcases lt_or_ge i 0 with hi | hi
    · exact isZero_cochainFunctor_X k _ hi
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      have : IsEmpty ((TopCat.toSSet.obj (TopCat.of (logLocus f (W : Set U)))).obj
          (op (SimplexCategory.mk n))) :=
        ⟨fun σ => IsEmpty.false ((SingularSimplex.toMap σ) (Classical.arbitrary _))⟩
      have : Subsingleton (singularCochain (logLocus f (W : Set U)) k n) := inferInstance
      have := (cochainFunctorXEquiv k (logLocus f (W : Set U)) n).toEquiv.subsingleton
      exact ModuleCat.isZero_of_subsingleton _
  exact IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂ _ hX)
    ((HomologicalComplex.homologyFunctor _ _ i).mapIso (asIso (sheetHom
      (oddInclusion k (logSqrtCover f φ) (logSqrtDeck f φ) W) (logSection f r hr))))

variable (k) in
/-- The connecting map of the local cone. -/
abbrev localConeConnecting (f φ : U → ℂ) (W : Opens U) (n : ℕ) :=
  coneHomologyConnecting (localComparison k f φ W) ((n : ℤ) - 1) (n : ℤ) (sub_add_cancel _ _)

include r hr h0 in
/-- The connecting map is bijective. -/
theorem bijective_localConeConnecting (n : ℕ) :
    Function.Bijective (localConeConnecting k f φ W n) := by
  have := isIso_coneHomologyConnecting (localComparison k f φ W) ((n : ℤ) - 1)
    (n : ℤ) (sub_add_cancel _ _) (isZero_homology_oddLog r hr h0 _)
    (isZero_homology_oddLog r hr h0 _)
  exact (ConcreteCategory.isIso_iff_bijective _).1 inferInstance

variable (k f) in
/-- **The classes of the cone are those of `W` one degree up**, by the sheet of `r`. -/
def emptyConeClass (n : ℕ) : singularCohomologyB k W k n ≃ₗ[k]
    ↥((localCone k f φ W).homology ((n : ℤ) - 1)) :=
  (sqrtSheet k r hr h0 n).trans
    (LinearEquiv.ofBijective (localConeConnecting k f φ W n).hom
      (bijective_localConeConnecting r hr h0 n)).symm

/-- The class is the one whose connecting image is the class of the sheet. -/
theorem localConeConnecting_emptyConeClass (n : ℕ) (c : singularCohomologyB k W k n) :
    localConeConnecting k f φ W n (emptyConeClass k f r hr h0 n c) = sqrtSheet k r hr h0 n c :=
  (LinearEquiv.ofBijective (localConeConnecting k f φ W n).hom
    (bijective_localConeConnecting r hr h0 n)).apply_symm_apply _

/-- The opposite square root gives the opposite classes. -/
theorem emptyConeClass_neg (hr' : ∀ u, (-r) u ^ 2 = φ u.1) (h0' : ∀ u, (-r) u ≠ 0) (n : ℕ)
    (c : singularCohomologyB k W k n) :
    emptyConeClass k f (-r) hr' h0' n c = -emptyConeClass k f r hr h0 n c := by
  apply (bijective_localConeConnecting r hr h0 n).1
  rw [localConeConnecting_emptyConeClass, map_neg, localConeConnecting_emptyConeClass,
    sqrtSheet_neg r hr h0 hr' h0']

/-- **Naturality**: a map of cones made of maps of odd parts carries classes to the classes given
by the first of them. -/
theorem map_emptyConeClass {U' : TopCat.{0}} [T2Space U'] {f' φ' : U' → ℂ} {W' : Opens U'}
    [IsEmpty (logLocus f' (W' : Set U'))] (r' : C(W', ℂ)) (hr' : ∀ u, r' u ^ 2 = φ' u.1)
    (h0' : ∀ u, r' u ≠ 0)
    (a : oddPart (cochainsOver k W) (sqrtCover φ) (sqrtDeck φ) ⟶
      oddPart (cochainsOver k W') (sqrtCover φ') (sqrtDeck φ'))
    (b : oddPart (cochainsOver k W) (logSqrtCover f φ) (logSqrtDeck f φ) ⟶
      oddPart (cochainsOver k W') (logSqrtCover f' φ') (logSqrtDeck f' φ'))
    (w : localComparison k f φ W ≫ b = a ≫ localComparison k f' φ' W')
    (n : ℕ) (c : singularCohomologyB k W k n) (c' : singularCohomologyB k W' k n)
    (hc : HomologicalComplex.homologyMap a (n : ℤ) (sqrtSheet k r hr h0 n c) =
      sqrtSheet k r' hr' h0' n c') :
    HomologicalComplex.homologyMap (mappingCone.map _ _ a b w) ((n : ℤ) - 1)
        (emptyConeClass k f r hr h0 n c) =
      emptyConeClass k f' r' hr' h0' n c' := by
  apply (bijective_localConeConnecting r' hr' h0' n).1
  rw [localConeConnecting_emptyConeClass, ← hc,
    ← localConeConnecting_emptyConeClass (f := f) r hr h0 n c]
  have e := coneHomologyConnecting_naturality (localComparison k f φ W) (localComparison k f' φ' W')
    ((n : ℤ) - 1) (n : ℤ) (sub_add_cancel _ _) a b w
  exact ConcreteCategory.congr_hom e _

end FarTopology.SkeinFloer
