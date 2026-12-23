/-
Knots which are half-solvable by intersection numbers are algebraically slice.
-/
import Canon.Knot.AlgebraicallySlice
import Canon.Lemmas.AlgebraicConcordance.IntegralMetaboliser
import Canon.Lemmas.Knot.Blanchfield.SeifertMatrix
import Canon.Lemmas.Knot.HalfSolvable.Pages
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.Solvable.ZeroSurgeryUnique
import Canon.Lemmas.Knot.SpanType
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverIsotropic
import Canon.Lemmas.MixedLemmas.HalfSolvable.Setup

/-!
# Half-solvable knots are algebraically slice

A half-solution `W` of the zero surgery `M` on a knot `K` gives cycles of the infinite cyclic
covering of `W` with vanishing equivariant intersection numbers.  On the other hand, `M` has a map
to the circle whose levels near `1` are a Seifert surface of `K` with a disc attached, and a Seifert
matrix of `K` can be read on these levels.  By the argument on the covering, the Seifert matrix
vanishes on a direct summand of half the rank.

## Main results

* `MixedLemmas.HalfSolvable.exists_pages_isAlgebraicallySlice`: the Seifert matrix on the levels.
* `MixedLemmas.HalfSolvable.isAlgebraicallySlice`.
-/

open AlgebraicTopology CategoryTheory Knot Matrix Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace MixedLemmas

/-- A half-solution for a space is one for every space homeomorphic to it. -/
theorem IsHalfSolution.comp_homeomorph {M M' W : Type} [TopologicalSpace M] [TopologicalSpace M']
    [TopologicalSpace W] {i : C(M, W)} (h : IsHalfSolution i) (e : M' ≃ₜ M) :
    IsHalfSolution (i.comp (e : C(M', M))) := by
  obtain ⟨hW, hc, hi, hr, hH, hl⟩ := h
  refine ⟨hW, hc, hi.comp e.isEmbedding, (e.surjective.range_comp i).trans hr, ?_, hl⟩
  have : IsIso (TopCat.ofHom (e : C(M', M))) :=
    (TopCat.isoOfHomeo (X := TopCat.of M') (Y := TopCat.of M) e).isIso_hom
  have := (ConcreteCategory.isIso_iff_bijective _).2 hH
  rw [TopCat.ofHom_comp, Functor.map_comp]
  exact ConcreteCategory.bijective_of_isIso _

namespace HalfSolvable

/-- **Pages that decide whether a knot is algebraically slice.**  For every knot there is a
zero-framed tube with a map of the zero surgery to the circle, turning once along the meridian, and
cycles on its levels near `1` with the intersection numbers of a Seifert matrix.  If the matrix
vanishes on a subspace of at least half the dimension, then the knot is algebraically slice. -/
theorem exists_pages_isAlgebraicallySlice
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (T : Tube k.toSphere) (r : ℕ) (S : Matrix (Fin r) (Fin r) ℚ)
      (O : singularChain T.ZeroSurgerySpace 3 → T.ZeroSurgerySpace → Prop)
      (p : C(T.ZeroSurgerySpace, Circle)) (γ : ℝ → Fin r → singularChain T.ZeroSurgerySpace 1)
      (c : ℚ), k.toSphere.mapDiffeo Φ = K ∧ T.IsZeroFramed ∧ IsOrientation O ∧
      PathConnectedSpace T.ZeroSurgerySpace ∧ c ≠ 0 ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, ∀ i, γ s i ∈ singularChainsIn _ (p ⁻¹' {Circle.exp s}) 1 ∧
        singularChainBoundary _ 1 (γ s i) = 0) ∧
      End.IsLevelCylinder p 1 γ ∧
      (∀ a b : ℝ, -1 ≤ a → b ≤ 1 → ∀ s ∈ Ioo a b, ∀ x ∈ cocyclesOn (levelBand p a b) 1,
        (∀ i, Finsupp.linearCombination ℤ x (γ s i) = 0) →
          x ∈ coboundariesOn (levelBand p a b) 1) ∧
      End.IsLevelDual γ O p 1 S c ∧ (S - Sᵀ).det ≠ 0 ∧
      (∃ h : C(T.ZeroSurgerySpace, ℝ),
        ∀ q, p (T.newTorus q) = q.2 * Circle.exp (h (T.newTorus q))) ∧
      ∀ L : Submodule ℚ (Fin r → ℚ), r ≤ 2 * Module.finrank ℚ L →
        (∀ x ∈ L, ∀ y ∈ L, x ⬝ᵥ S *ᵥ y = 0) → IsAlgebraicallySlice K := by
  obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
  obtain ⟨Φ, rfl⟩ := hk.symm.exists_mapDiffeo_sphere
  obtain ⟨F, hFs⟩ := exists_isSeifertSurface k
  obtain ⟨g, hg⟩ := hFs.1
  obtain ⟨ν, S₀, hor, hon⟩ := hFs.exists_isSeifertMatrixOn hg
  obtain ⟨T, S, O, p, γ, c, hS, hT, hO, hconn, hc, hγ, hcyl, hspan, hu, hp⟩ :=
    HalfSolvable.exists_pages hor hon
  refine ⟨k, Φ, T, 2 * g, _, O, p, γ, c, rfl, hT, hO, hconn,
    by rcases hc with rfl | rfl <;> norm_num, hγ, hcyl, hspan ℚ, hu, ?_, hp, fun L hL hL0 => ?_⟩
  · rw [← Matrix.transpose_map, ← Matrix.map_sub _ (map_sub _), ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, ← transpose_sub, det_transpose]
    exact Int.cast_ne_zero.2 hS.isUnit_det_sub_transpose.ne_zero
  · obtain ⟨M, N, hMN, hM, h0⟩ := Matrix.exists_isCompl_of_isotropic_rat S.transpose L hL hL0
    obtain ⟨k', F', ν', hk', hS'⟩ := hS
    refine ⟨g, S, ⟨k', F', ν', hk.trans hk', hS'⟩, M, N, hMN, hM, fun x hx y hy => ?_⟩
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose]
    exact h0 y hy x hx

/-- **Half-solvable knots are algebraically slice.** -/
theorem isAlgebraicallySlice {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsHalfSolvable K) : IsAlgebraicallySlice K := by
  obtain ⟨k, Φ, T, r, S, O, p, γ, c, rfl, hT, hO, hconn, hc, hγ, hcyl, hspan, hu, hdet, -,
    hslice⟩ := exists_pages_isAlgebraicallySlice K
  obtain ⟨T', M, _, W, _, i, hT', hM, hi⟩ := h
  obtain ⟨e⟩ := Tube.nonempty_homeomorph_of_isZeroFramed ((T.isZeroFramed_mapDiffeo_iff Φ).2 hT) hT'
    ((Manifold3.isDehnSurgery_iff_of_homeomorph Φ.toHomeomorph (fun _ _ => rfl) _ _ _).2
      T.isDehnSurgery_zeroSurgerySpace) hM
  obtain ⟨O', β, f, m, α, l, hO', hβ, hclosed, hcpt, hf, hl⟩ :=
    (hi.comp_homeomorph e).exists_isCoverLagrangian p
  have := hi.1.1.t2Space
  obtain ⟨L, hL, hL0⟩ := exists_isotropic_of_isCoverLagrangian hf (ι := ContinuousMap.id _) .id
    (isExactNear_of_surjective Function.surjective_id) hβ hO hO' hclosed hcpt
    (by rwa [hO'.pullbackOrientation_id]) one_pos (by linarith [Real.pi_gt_three]) hγ hcyl hspan hu
    hc hdet
  exact hslice L hL hL0

end HalfSolvable

end MixedLemmas
