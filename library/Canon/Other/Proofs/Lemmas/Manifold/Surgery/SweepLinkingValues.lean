import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.PointAtInfinity
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SweepPotentialTubes
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExteriorValues

/-!
# Linking values off a subcomplex as sweeps

On the complement of a subcomplex read as that of a link, minus the linking values of paths in the
simplices become, changed by one potential, the sweeps of spanning chains bounded in thin tubes on
the paths outside these tubes.

## Main results

* `Canon.Hurewicz.exists_path_pathSimplex_eq`
* `Canon.Link.IsOpenTubeFamily.exists_linkingValues_sweep`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon

/-- A one-simplex is the simplex of the path along it. -/
theorem Hurewicz.exists_path_pathSimplex_eq {X : Type} [TopologicalSpace X]
    (γ : C(stdSimplex ℝ (Fin 2), X)) :
    ∃ p : Path (γ (stdSimplexHomeomorphUnitInterval.symm 0))
        (γ (stdSimplexHomeomorphUnitInterval.symm 1)),
      Hurewicz.pathSimplex p = γ ∧
        ∀ l, p l = γ (stdSimplexHomeomorphUnitInterval.symm l) :=
  ⟨⟨γ.comp ⟨_, stdSimplexHomeomorphUnitInterval.symm.continuous⟩, rfl, rfl⟩,
    ContinuousMap.ext fun x => congrArg γ
      (stdSimplexHomeomorphUnitInterval.symm_apply_apply x), fun _ => rfl⟩

namespace Link.IsOpenTubeFamily

open FieldDegree

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))} {M : Type}
    [TopologicalSpace M]
  [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
      {T : SmoothTriangulation 3 M}
  {C : Finset (Fin T.numVertices)}

omit [T2Space M] in
/-- One potential changes minus the linking cocycle into the sweeps of chains bounded by tube
boundaries on paths outside the tubes, and the values of paths in simplices so changed are those
sweeps there. -/
theorem exists_linkingValues_sweep (hτ : L.IsOpenTubeFamily τ) {r : ℝ}
    (hr : 0 < r) {cf : Fin L.numComponents → Fin L.numComponents → ℤ}
    {A : Fin L.numComponents → Set (EuclideanSpace ℝ (Fin 3))}
        {S : Fin L.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hS : ∀ i, S i ∈ chainsWithin (A i) 2)
    (hb : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S i) = tubeBoundary hτ i (cf i) r)
    (e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ) :
    ∃ (θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ)
      (W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ),
      (∀ s ∈ T.complex.faces, ∀ (z w : ↥(T.simplex C)ᶜ) (γ : Path z w),
        (∀ l, (γ l : M) ∈ T.simplex s) → ∀ i, W z w i =
          -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) + θ w i - θ z i) ∧
      (∀ {z w : ↥L.complement} (p : Path z w) (i), (z : (EuclideanSpace ℝ (Fin 3))) ∉ A i →
          (w : (EuclideanSpace ℝ (Fin 3))) ∉ A i →
        (∀ l, (p l : (EuclideanSpace ℝ (Fin 3))) ∉ closedTubes τ r) →
          sweepDegree (S i) (pushChain (subtypeInclusion L.complement) 1
            (SingularSimplex.toChain (Hurewicz.pathSimplex p))) =
            -L.linkingCocycle i (Hurewicz.pathSimplex (p.map L.complementMap.continuous)) +
              (θ (e (L.complementMap w)) i - θ (e (L.complementMap z)) i)) ∧
      ∀ s ∈ T.complex.faces, ∀ {z w : ↥L.complement} (p : Path z w),
        (∀ l, (e (L.complementMap (p l)) : M) ∈ T.simplex s) → ∀ i,
        (z : (EuclideanSpace ℝ (Fin 3))) ∉ A i → (w : (EuclideanSpace ℝ (Fin 3))) ∉ A i →
        (∀ l, (p l : (EuclideanSpace ℝ (Fin 3))) ∉ closedTubes τ r) →
          sweepDegree (S i) (pushChain (subtypeInclusion L.complement) 1
            (SingularSimplex.toChain (Hurewicz.pathSimplex p))) =
            W (e (L.complementMap z)) (e (L.complementMap w)) i := by
  obtain ⟨δ, hδ⟩ := hτ.exists_potential_sweepDegree_tubeBoundary hr hS hb
  have hinj : Injective fun z => e (L.complementMap z) :=
    e.injective.comp L.complementMap_injective
  let θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ := extend (fun z => e (L.complementMap z)) δ 0
  have hθ : ∀ z, θ (e (L.complementMap z)) = δ z := hinj.extend_apply _ _
  obtain ⟨W, hW⟩ := SmoothTriangulation.exists_linkingValues_off (T := T) e θ
  refine ⟨θ, W, hW, fun p i hz hw hp => ?_, fun s hs {z w} p hps i hz hw hp => ?_⟩
  · rw [hθ, hθ]
    exact hδ p i hz hw hp
  · have hγ : Hurewicz.pathSimplex ((p.map (e.continuous.comp L.complementMap.continuous)).map
        e.symm.continuous) = Hurewicz.pathSimplex (p.map L.complementMap.continuous) :=
      ContinuousMap.ext fun x => e.symm_apply_apply (L.complementMap (Hurewicz.pathSimplex p x))
    have h := hW s hs _ _ (p.map (e.continuous.comp L.complementMap.continuous)) hps i
    rw [hγ] at h
    rw [hδ p i hz hw hp]
    refine Eq.trans ?_ h.symm
    rw [← hθ, ← hθ]
    change _ = _ + θ (e (L.complementMap w)) i - θ (e (L.complementMap z)) i
    ring

end Link.IsOpenTubeFamily

end Canon

end
