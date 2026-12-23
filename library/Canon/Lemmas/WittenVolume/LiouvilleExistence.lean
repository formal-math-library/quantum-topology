/-
The Liouville measure on the classes of representations with central centraliser.
-/
import Canon.Lemmas.Goldman.Ergodicity.LiouvilleExistence
import Canon.Lemmas.Goldman.Symplectic.PairingAt
import Canon.Lemmas.WittenVolume.CentralLocus

/-!
# The Liouville measure on the central locus

In a compact connected Lie group with finite centre the representations of a surface group with
central centraliser form an open set with minimal infinitesimal centralisers, so an invariant
inner product and a cycle have exactly one Liouville measure on their classes.

## Main results

* `Goldman.exists_isLiouvilleMeasure_centralLocus`: existence and uniqueness.
-/

open LieGroup.ChartCalculus
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [Finite (Subgroup.center G)]
  {π : Type} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)

include e in
/-- **Existence and uniqueness of the Liouville measure** on the classes of representations with
central centraliser, for a positive multiple of an invariant inner product and a chain on which
coboundaries vanish and which evaluates two-cocycles as a non-zero multiple of the relator chain. -/
theorem exists_isLiouvilleMeasure_centralLocus
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (hsymm : B.IsSymm)
    (hpos : ∀ X, X ≠ 0 → 0 < B X X)
    (hinv : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y)
    {k : ℝ} (hk : 0 < k) (c : π × π →₀ ℤ)
    (hcyc : ∀ h : π → ℝ,
      Finsupp.linearCombination ℤ (fun ab => h ab.1 + h ab.2 - h (ab.1 * ab.2)) c = 0)
    {r : ℝ} (hr : r ≠ 0) (hval : ∀ f : π → π → ℝ,
      (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
      Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) c =
        r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b)) :
    ∃ ν, IsLiouvilleMeasure 𝓘(ℝ, E) (k • B) c (centralLocus π G) ν ∧
      ∀ ν', IsLiouvilleMeasure 𝓘(ℝ, E) (k • B) c (centralLocus π G) ν' → ν' = ν := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let B' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := k • B
  let Bc : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ B')
  have hBc : ∀ X Y, Bc X Y = (k • B) X Y := fun X Y => rfl
  have hBi : ∀ (h : G) (a b : E),
      Bc (chartAd 𝓘(ℝ, E) h a) (chartAd 𝓘(ℝ, E) h b) = Bc a b := fun h a b => by
    rw [hBc, hBc, ← adRepresentation_apply (E := E) h a, ← adRepresentation_apply (E := E) h b]
    exact congrArg (k * ·) (hinv h a b)
  have hsym : ∀ a b : E, Bc a b = Bc b a := fun a b => congrArg (k * ·) (hsymm.eq a b)
  have hnd : ∀ a : E, (∀ b, Bc a b = 0) → a = 0 := fun a ha => by
    by_contra h
    exact (mul_pos hk (hpos a h)).ne' (ha a)
  have hc : ∀ h : π → ℝ,
      ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0 := fun h => by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hcyc h
  exact exists_unique_isLiouvilleMeasure e hBc hBi hsym hnd hc centralLocus_subset_minimal
    (isOpen_centralLocus e (LieGroup.exists_nhds_one_forall_subgroup_eq_bot E G))
    fun φ _ => isSymplecticPairingAt_of_handleSum e hBc hBi hsym hnd hc hr
      (fun f hf hf1 => by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hval f hf hf1) φ

end Goldman
