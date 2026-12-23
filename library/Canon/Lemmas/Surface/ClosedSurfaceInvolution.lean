/-
Involutions of closed oriented surfaces, carried over from the standard models.
-/
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.Surface.StandardHalfTurnClass
import Canon.Lemmas.Surface.FlatTorusIsotopy
import Canon.Lemmas.Surface.GenusTwoHoleTwist

/-!
# Involutions of closed oriented surfaces

By the smooth classification, a closed oriented surface of genus `g` is diffeomorphic to the
standard surface of genus `g` in `ℝ³`, and in genus one to the flat torus `ℝ² / ℤ²`.  Conjugation
by such a diffeomorphism carries what is known about involutions of the models to every surface.

## Main results

* `Surface.exists_involutive_ncard_fixedPoints_of_isOfType`: every closed oriented surface of
  genus `g` has an orientation-preserving diffeomorphism that is an involution with exactly
  `2 g + 2` fixed points, and that is not homotopic to the identity when `g ≥ 1`.
* `Surface.exists_involutive_commute_of_isOfType_two`: on every closed oriented surface of genus
  two such an involution commutes with an orientation-preserving diffeomorphism whose square is
  not homotopic to the identity, a Dehn twist.
* `Surface.fixedPoints_eq_empty_of_isOfType_one`: on a closed oriented surface of genus one, an
  involution among the orientation-preserving diffeomorphisms that is isotopic to the identity and
  has finitely many fixed points has no fixed point.
-/

open scoped Manifold ContDiff
open Manifold

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- Conjugation by a homeomorphism keeps a self-homeomorphism that is not homotopic to the
identity not homotopic to the identity. -/
theorem not_homotopic_conjHomeo_id {M : Type*} [TopologicalSpace M] {N : Type*}
    [TopologicalSpace N] (e : M ≃ₜ N) {k : N ≃ₜ N}
    (hk : ¬ (k : C(N, N)).Homotopic (ContinuousMap.id N)) :
    ¬ ((conjHomeo e k : M ≃ₜ M) : C(M, M)).Homotopic (ContinuousMap.id M) := by
  intro hhom
  have h1 : ((conjHomeo e (1 : N ≃ₜ N) : M ≃ₜ M) : C(M, M)) = ContinuousMap.id M := by
    rw [map_one]
    rfl
  have h2 : (k : C(N, N)).Homotopic ((1 : N ≃ₜ N) : C(N, N)) :=
    homotopic_of_conjHomeo e (by rw [h1]; exact hhom)
  exact hk h2

/-- Every closed oriented surface of genus `g` has an orientation-preserving diffeomorphism that
is an involution with exactly `2 g + 2` fixed points; for `g ≥ 1` it is not homotopic to the
identity.  It is the half turn `(x, y, z) ↦ (x, -y, -z)` of the standard surface, carried over by
an orientation-preserving diffeomorphism. -/
theorem exists_involutive_ncard_fixedPoints_of_isOfType (o : Manifold.Orientation (𝓡 2) S)
    {g : ℕ} (h : IsOfType S g 0 0) :
    ∃ τ : diffeoGroup o (∅ : Set S), (∀ x, (τ : S ≃ₜ S) ((τ : S ≃ₜ S) x) = x) ∧
      (Function.fixedPoints (τ : S ≃ₜ S)).ncard = 2 * g + 2 ∧
        (1 ≤ g → ¬ ((τ : S ≃ₜ S) : C(S, S)).Homotopic (ContinuousMap.id S)) := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_standard_of_isOfType h o
  refine ⟨⟨conjHomeo Φ.toHomeomorph (Hyperelliptic.standardRot g),
    conjHomeo_mem_diffeoGroup Φ hΦ (Hyperelliptic.standardRot_mem_diffeoGroup g)⟩, ?_, ?_, ?_⟩
  · intro x
    change Φ.toHomeomorph.symm (Hyperelliptic.standardRot g (Φ.toHomeomorph
      (Φ.toHomeomorph.symm (Hyperelliptic.standardRot g (Φ.toHomeomorph x))))) = x
    rw [Homeomorph.apply_symm_apply, Hyperelliptic.standardRot_standardRot,
      Homeomorph.symm_apply_apply]
  · change (Function.fixedPoints (conjHomeo Φ.toHomeomorph (Hyperelliptic.standardRot g))).ncard = _
    rw [ncard_fixedPoints_conjHomeo]
    exact Hyperelliptic.ncard_fixedPoints_standardRot g
  · exact fun hg => not_homotopic_conjHomeo_id Φ.toHomeomorph
      (Hyperelliptic.not_homotopic_standardRot hg)

/-- On every closed oriented surface of genus two there are an orientation-preserving
diffeomorphism `τ` that is an involution with exactly six fixed points and is not homotopic to
the identity, and an orientation-preserving diffeomorphism `f` that commutes with `τ` and whose
square is not homotopic to the identity.  They are the half turn `(x, y, z) ↦ (x, -y, -z)` of
the standard surface and the Dehn twist round one of its holes, carried over by an
orientation-preserving diffeomorphism. -/
theorem exists_involutive_commute_of_isOfType_two (o : Manifold.Orientation (𝓡 2) S)
    (h : IsOfType S 2 0 0) :
    ∃ τ f : diffeoGroup o (∅ : Set S), (∀ x, (τ : S ≃ₜ S) ((τ : S ≃ₜ S) x) = x) ∧
      (Function.fixedPoints (τ : S ≃ₜ S)).ncard = 6 ∧
      ¬ ((τ : S ≃ₜ S) : C(S, S)).Homotopic (ContinuousMap.id S) ∧ τ * f = f * τ ∧
      ¬ (((f * f : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) : C(S, S)).Homotopic
        (ContinuousMap.id S) := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_standard_of_isOfType h o
  have hcomm : conjHomeo Φ.toHomeomorph (Hyperelliptic.standardRot 2) *
      conjHomeo Φ.toHomeomorph (HoleTwist.twist : standard 2 ≃ₜ standard 2) =
      conjHomeo Φ.toHomeomorph (HoleTwist.twist : standard 2 ≃ₜ standard 2) *
        conjHomeo Φ.toHomeomorph (Hyperelliptic.standardRot 2) := by
    rw [← map_mul, ← map_mul]
    exact congrArg (conjHomeo Φ.toHomeomorph)
      (congrArg Subtype.val HoleTwist.twist_mul_standardRotDiffeo).symm
  refine ⟨⟨conjHomeo Φ.toHomeomorph (Hyperelliptic.standardRot 2),
    conjHomeo_mem_diffeoGroup Φ hΦ (Hyperelliptic.standardRot_mem_diffeoGroup 2)⟩,
    ⟨conjHomeo Φ.toHomeomorph (HoleTwist.twist : standard 2 ≃ₜ standard 2),
      conjHomeo_mem_diffeoGroup Φ hΦ HoleTwist.twist.2⟩, ?_, ?_, ?_, Subtype.ext hcomm, ?_⟩
  · intro x
    change Φ.toHomeomorph.symm (Hyperelliptic.standardRot 2 (Φ.toHomeomorph
      (Φ.toHomeomorph.symm (Hyperelliptic.standardRot 2 (Φ.toHomeomorph x))))) = x
    rw [Homeomorph.apply_symm_apply, Hyperelliptic.standardRot_standardRot,
      Homeomorph.symm_apply_apply]
  · change (Function.fixedPoints (conjHomeo Φ.toHomeomorph (Hyperelliptic.standardRot 2))).ncard = _
    rw [ncard_fixedPoints_conjHomeo]
    exact Hyperelliptic.ncard_fixedPoints_standardRot 2
  · exact not_homotopic_conjHomeo_id Φ.toHomeomorph
      (Hyperelliptic.not_homotopic_standardRot (by norm_num))
  · have h1 : conjHomeo Φ.toHomeomorph (HoleTwist.twist : standard 2 ≃ₜ standard 2) *
        conjHomeo Φ.toHomeomorph (HoleTwist.twist : standard 2 ≃ₜ standard 2) =
        conjHomeo Φ.toHomeomorph (((HoleTwist.twist * HoleTwist.twist :
          diffeoGroup (standardOrientation 2) (∅ : Set (standard 2))) :
            standard 2 ≃ₜ standard 2)) := (map_mul _ _ _).symm
    change ¬ ((conjHomeo Φ.toHomeomorph (HoleTwist.twist : standard 2 ≃ₜ standard 2) *
      conjHomeo Φ.toHomeomorph (HoleTwist.twist : standard 2 ≃ₜ standard 2) : S ≃ₜ S) :
        C(S, S)).Homotopic (ContinuousMap.id S)
    rw [h1]
    exact not_homotopic_conjHomeo_id Φ.toHomeomorph HoleTwist.not_homotopic_twist_mul_twist

/-- On a closed oriented surface of genus one, an involution among the orientation-preserving
diffeomorphisms that is smoothly isotopic to the identity and has finitely many fixed points has
no fixed point.  The surface is diffeomorphic to the flat torus, where this is
`Manifold.FlatTorus.fixedPoints_eq_empty_of_involutive`. -/
theorem fixedPoints_eq_empty_of_isOfType_one (o : Manifold.Orientation (𝓡 2) S)
    (h : IsOfType S 1 0 0) {τ : diffeoGroup o (∅ : Set S)}
    (hinv : ∀ x, (τ : S ≃ₜ S) ((τ : S ≃ₜ S) x) = x)
    (hfin : (Function.fixedPoints (τ : S ≃ₜ S)).Finite)
    (h1 : τ ∈ smoothIsotopicToOne o (∅ : Set S)) :
    Function.fixedPoints (τ : S ≃ₜ S) = ∅ := by
  obtain ⟨Φ, -⟩ := exists_diffeomorph_of_isOfType o (FlatTorus.orientation 2) h
    flatTorusClosedOriented.isOfType
  obtain ⟨F, -, hFs, hF0, hF1⟩ := mem_smoothIsotopicToOne.1 h1
  have hfix : Function.fixedPoints (fun q : FlatTorus 2 => Φ ((τ : S ≃ₜ S) (Φ.symm q))) =
      Φ '' Function.fixedPoints (τ : S ≃ₜ S) := by
    ext q
    constructor
    · intro hq
      refine ⟨Φ.symm q, ?_, Φ.apply_symm_apply q⟩
      have h2 : Φ ((τ : S ≃ₜ S) (Φ.symm q)) = q := hq
      exact Φ.injective (h2.trans (Φ.apply_symm_apply q).symm)
    · rintro ⟨x, hx, rfl⟩
      have h2 : (τ : S ≃ₜ S) x = x := hx
      change Φ ((τ : S ≃ₜ S) (Φ.symm (Φ x))) = Φ x
      rw [Φ.symm_apply_apply, h2]
  have key := FlatTorus.fixedPoints_eq_empty_of_involutive
    (τ := fun q : FlatTorus 2 => Φ ((τ : S ≃ₜ S) (Φ.symm q)))
    (fun q => by
      change Φ ((τ : S ≃ₜ S) (Φ.symm (Φ ((τ : S ≃ₜ S) (Φ.symm q))))) = q
      rw [Φ.symm_apply_apply, hinv, Φ.apply_symm_apply])
    (Φ.contMDiff.comp ((contMDiff_of_mem_diffeoGroup τ.2).comp Φ.symm.contMDiff))
    (by rw [hfix]; exact hfin.image _)
    (fun t q => Φ (F t (Φ.symm q)))
    (Φ.continuous.comp (hFs.continuous.comp
      (continuous_fst.prodMk (Φ.symm.continuous.comp continuous_snd))))
    (fun q => by rw [hF0])
    (fun q => by rw [hF1]; exact Φ.apply_symm_apply q)
  rw [hfix, Set.image_eq_empty] at key
  exact key

end Surface
