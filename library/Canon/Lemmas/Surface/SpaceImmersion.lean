/-
A smooth oriented surface of type `(g, 0, p)` immerses in `ℝ³` with a transverse vector field.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Lemmas.Surface.StandardSmooth

/-!
# Immersions of punctured surfaces in space

The standard closed surface of genus `g` is a regular level set in `ℝ³`, so its inclusion is an
immersion and the gradient of the function cutting it out is a continuous vector field along it
which is nowhere tangent.  Both restrict to every open subset of the standard surface, and they
are carried to every surface diffeomorphic to such an open subset.  By the smooth classification
(`Surface.exists_diffeomorph_of_isOfType_punctured`) a smooth oriented surface of type
`(g, 0, p)` is diffeomorphic to the standard surface of genus `g` with `p` points removed, so it
has an immersion in `ℝ³` with a continuous transverse vector field.

## Main results

* `Surface.IsOfType.exists_diffeomorph_opens_standard`: a smooth oriented surface of type
  `(g, 0, p)` is diffeomorphic, preserving the orientations, to the open subset of the standard
  surface of genus `g` left by removing `p` points.
* `Surface.exists_immersion_transverse_of_diffeomorph_opens_standard`: a surface diffeomorphic to
  an open subset of a standard surface has an immersion in `ℝ³` with a continuous transverse
  vector field.
* `Surface.IsOfType.exists_immersion_transverse`: so has every smooth oriented surface of type
  `(g, 0, p)`, over any model and in any universe.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {g p : ℕ}

/-- A smooth oriented surface of type `(g, 0, p)`, over any model and in any universe, is
diffeomorphic to an open subset `U` of the standard surface of genus `g`: the complement of a
set `P` of `p` points, by a diffeomorphism which carries its orientation to the restriction of
the standard one. -/
theorem IsOfType.exists_diffeomorph_opens_standard [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    (o : Manifold.Orientation I S) (hS : IsOfType S g 0 p) :
    ∃ (P : Finset (standard g)) (U : Opens (standard g)) (Φ : S ≃ₘ^∞⟮I, 𝓡 2⟯ U),
      P.card = p ∧ (U : Set (standard g)) = (P : Set (standard g))ᶜ ∧
      o.Preserves ((standardOrientation g).restrictOpens U) Φ := by
  obtain ⟨-, P, -, -, -, hcard, -⟩ := id hS
  have hU : IsOfType (⟨(P : Set (standard g))ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩ :
      Opens (standard g)) g 0 p :=
    ⟨Fin.elim0, P, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, hcard,
      ⟨Homeomorph.setCongr (by simp)⟩⟩
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_isOfType_punctured o
    ((standardOrientation g).restrictOpens _) hS hU
  exact ⟨P, _, Φ, hcard, rfl, hΦ⟩

/-- A surface diffeomorphic to an open subset `U` of the standard surface of genus `g` has an
immersion `j` in `ℝ³` and a continuous vector field `N` along `j` which is nowhere tangent to
it: the inclusion of `U` and the gradient of the function cutting out the standard surface,
carried over by the diffeomorphism. -/
theorem exists_immersion_transverse_of_diffeomorph_opens_standard (U : Opens (standard g))
    (Φ : S ≃ₘ^∞⟮I, 𝓡 2⟯ U) :
    ∃ j N : S → EuclideanSpace ℝ (Fin 3),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j ∧ Continuous N ∧
      (∀ x, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x)) ∧
      ∀ x, N x ∉ range (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hval : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : U → standard g) := contMDiff_subtype_val
  -- the differential of the composite is that of the inclusion of the standard surface after
  -- the invertible differential of the diffeomorphism
  have hd : ∀ x, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x => ((Φ x : standard g) : EuclideanSpace ℝ (Fin 3))) x =
      (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : standard g → EuclideanSpace ℝ (Fin 3)) (Φ x : standard g)).comp
        (mfderiv I (𝓡 2) Φ x) := by
    intro x
    have h1 : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((Subtype.val : standard g → EuclideanSpace ℝ (Fin 3)) ∘
          ((Subtype.val : U → standard g) ∘ Φ)) x = _ :=
      mfderiv_comp x ((contMDiff_standard_val g).mdifferentiableAt hn)
        ((hval.comp Φ.contMDiff).mdifferentiableAt hn)
    have h2 : mfderiv I (𝓡 2) ((Subtype.val : U → standard g) ∘ Φ) x = _ :=
      mfderiv_comp x (hval.mdifferentiableAt hn) (Φ.contMDiff.mdifferentiableAt hn)
    rw [Manifold.mfderiv_opens_subtype_val] at h2
    rw [h2] at h1
    exact h1
  have hbij : ∀ x, Bijective (mfderiv I (𝓡 2) Φ x) := fun x =>
    (Φ.mfderivToContinuousLinearEquiv hn x).bijective
  refine ⟨fun x => ((Φ x : standard g) : EuclideanSpace ℝ (Fin 3)),
    fun x => standardNormal g (Φ x : standard g),
    (contMDiff_standard_val g).comp (hval.comp Φ.contMDiff),
    (continuous_standardNormal g).comp (continuous_subtype_val.comp Φ.continuous),
    fun x => ?_, fun x => ?_⟩
  · rw [hd x]
    exact (injective_mfderiv_standard_val g (Φ x : standard g)).comp (hbij x).injective
  · rintro ⟨v, hv⟩
    rw [hd x] at hv
    exact standardNormal_notMem_range g (Φ x : standard g) ⟨mfderiv I (𝓡 2) Φ x v, hv⟩

/-- **A punctured surface immerses in space.**  A smooth oriented surface `S` of type
`(g, 0, p)`: a closed surface of genus `g` with `p` points removed, over any model and in any
universe, has a smooth map `j` to `ℝ³` with injective differentials and a continuous map `N` to
`ℝ³` whose value at each point `x` is not tangent to `j` at `x`. -/
theorem IsOfType.exists_immersion_transverse [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    (o : Manifold.Orientation I S) (hS : IsOfType S g 0 p) :
    ∃ j N : S → EuclideanSpace ℝ (Fin 3),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j ∧ Continuous N ∧
      (∀ x, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x)) ∧
      ∀ x, N x ∉ range (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x) := by
  obtain ⟨-, U, Φ, -⟩ := hS.exists_diffeomorph_opens_standard o
  exact exists_immersion_transverse_of_diffeomorph_opens_standard U Φ

end Surface
