/-
Numbers of triangles with bounded multiplicity along curves of marked surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.TriangleSplice
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.NearbyTriangles

/-!
# Triangles of bounded multiplicity on nearby marked surfaces

On a weakly admissible triple the classes of triangles of index zero that are nowhere negative have
bounded multiplicities only when their multiplicity at the basepoint is bounded.  The numbers of
these triangles of a regular family are those of regular families over nearby marked surfaces.

## Main result

* `RefinedNotions.OpenBookClass.exists_nhds_triangles_le`: the numbers of triangles.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (triangles)
open FurtherTheory.TriangleLevels (HasTriangleAntichain)

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {Δ : MultiAnalyticData M}
  {c : ℝ → MarkedSurface M.Surface} (T : NearbyMulti Δ c)

/-- **Triangles of bounded multiplicity persist.**  Where the classes of triangles have antichains
of domains, the numbers of triangles of a regular family at the time zero with multiplicity at most
`b` at the basepoint are those of regular families at nearby times, for all paths near those at the
time zero. -/
theorem exists_nhds_triangles_le (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hk : M.k = 1) {L : Fin N → Fin N → MarkedPath (c 0)}
    {G₁ : Set (M.Generator i j)} {G₂ : Set (M.Generator j l)} {G₃ : Set (M.Generator i l)}
    (hL₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData (c 0) Δ).nearDiagonal
      (markedMultiData (c 0) Δ).metric (L i j))
    (hL₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData (c 0) Δ).nearDiagonal
      (markedMultiData (c 0) Δ).metric (L j l))
    (hL₂ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData (c 0) Δ).nearDiagonal
      (markedMultiData (c 0) Δ).metric (L i l))
    (h₀ : HasPositiveIndexOn (markedMulti M (c 0)) (L i j) (markedPoint M (c 0) i j '' G₁))
    (h₁ : HasPositiveIndexOn (markedMulti M (c 0)) (L j l) (markedPoint M (c 0) j l '' G₂))
    (h₂ : HasPositiveIndexOn (markedMulti M (c 0)) (L i l) (markedPoint M (c 0) i l '' G₃))
    (hanti : ∀ x ∈ markedPoint M (c 0) i j '' G₁, ∀ y ∈ markedPoint M (c 0) j l '' G₂,
      ∀ v ∈ markedPoint M (c 0) i l '' G₃, HasTriangleAntichain ∅ x y v) (b : ℕ)
    {K₀ : (markedMulti M (c 0)).FamilyOn}
    (hK₀ : (markedMultiData (c 0) Δ).IsRegularFamily p L i j l K₀) :
    ∃ O₀ ∈ 𝓝 (L i j), ∃ O₁ ∈ 𝓝 (L j l), ∃ O₂ ∈ 𝓝 (L i l), ∀ᶠ a in 𝓝 0,
      ∀ L' : Fin N → Fin N → MarkedPath (c (T.time a)),
        IsNearlySymmetricPathFor SymmetricProductSpace.mk
          (markedMultiData (c (T.time a)) Δ).nearDiagonal
          (markedMultiData (c (T.time a)) Δ).metric (L' i j) →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk
          (markedMultiData (c (T.time a)) Δ).nearDiagonal
          (markedMultiData (c (T.time a)) Δ).metric (L' j l) →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk
          (markedMultiData (c (T.time a)) Δ).nearDiagonal
          (markedMultiData (c (T.time a)) Δ).metric (L' i l) →
        pullbackPath (T.map a) (L' i j) ∈ O₀ → pullbackPath (T.map a) (L' j l) ∈ O₁ →
        pullbackPath (T.map a) (L' i l) ∈ O₂ →
        ∃ K, (markedMultiData (c (T.time a)) Δ).IsRegularFamily p L' i j l K ∧
          ∀ (m : Fin M.k), ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, ∀ n ≤ (b : ℤ),
            triangles (D := markedMulti M (c (T.time a))) m K (markedPoint M _ i j x)
                (markedPoint M _ j l y) (markedPoint M _ i l v) n =
              triangles (D := markedMulti M (c 0)) m K₀ (markedPoint M _ i j x)
                (markedPoint M _ j l y) (markedPoint M _ i l v) n := by
  obtain ⟨σ, hσ⟩ := T.exists_holomorphic
  have hsub : Subsingleton (Fin M.k) := by
    rw [hk]
    infer_instance
  let m₀ : Fin M.k := ⟨0, hk ▸ zero_lt_one⟩
  obtain ⟨B, hB⟩ := exists_bound_of_hasTriangleAntichain (D := markedMulti M (c 0))
    (markedMultiData (c 0) Δ) hk m₀ hij hjl hil hanti b
  obtain ⟨O, hO, O₀, hO₀, O₁, hO₁, O₂, hO₂, h⟩ :=
    exists_nhds_forall_triangleLevelCount_eq_of_isRegularFamily (D := markedMulti M (c 0))
      (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily hσ T.support_subset hij hjl hil hp hp' hk
      hL₀ hL₁ hL₂ hK₀ h₀ h₁ h₂ ((markedMultiData (c 0) Δ).marked_finite_and_off.2 _
        ((markedMultiData (c 0) Δ).w_mem m₀)) hB
  refine ⟨O₀, hO₀, O₁, hO₁, O₂, hO₂, ?_⟩
  filter_upwards [hO] with a ha L' hL₀' hL₁' hL₂' hO₀' hO₁' hO₂'
  have hcurve : ∀ i, range ∘ (diagramAt (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily
      (mem_univ a)).curve i = range ∘ (markedMulti M (c (T.time a))).curve i := fun i =>
    funext fun k => congrArg range
      (funext fun s => congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply (M.curve i k s)))
  have hV : (dataAt (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily (mem_univ a)
      T.support_subset).nearDiagonal = (markedMultiData (c (T.time a)) Δ).nearDiagonal :=
    T.image_nearDiagonal a
  have hmarked : (dataAt (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily (mem_univ a)
      T.support_subset).marked = (markedMultiData (c (T.time a)) Δ).marked := by
    show (c 0).map.symm.trans (c (T.time a)).map '' ((c 0).map '' Δ.marked) =
      (c (T.time a)).map '' Δ.marked
    rw [image_image]
    exact image_congr fun x _ => congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply x)
  have h' := h a ha (mem_univ a) (L' i j) (L' j l) (L' i l)
  rw [hV, hmarked, hcurve i, hcurve j, hcurve l] at h'
  obtain ⟨K, hK, hKc⟩ := h' hL₀' hL₁' hL₂' hO₀' hO₁' hO₂' _
    (holdsForGenericTriangleFamily_isRegularFamily hij hjl hil hp hp' hL₀' hL₁' hL₂')
  refine ⟨K, hK, fun m x hx y hy v hv n hn => ?_⟩
  obtain rfl : m = m₀ := Subsingleton.elim _ _
  have h2 := hKc _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hv) n hn
  have hwa : (c 0).map.symm.trans (c (T.time a)).map ((markedMulti M (c 0)).w m₀) =
      (markedMulti M (c (T.time a))).w m₀ :=
    congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply (M.w m₀))
  rwa [T.map_markedPoint, T.map_markedPoint, T.map_markedPoint, hwa] at h2

end RefinedNotions.OpenBookClass
