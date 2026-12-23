/-
Signed numbers of triangles along curves of marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.ImageCharacters
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.NearbyTriangles
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.NearbyTriangles

/-!
# Signed numbers of triangles on nearby marked surfaces

Along a smooth curve of marked surfaces the signed numbers of triangles that avoid the basepoint are
those at the time zero, for regular families at nearby times.

## Main results

* `RefinedNotions.SignedNaturality.exists_nhds_triangles_eq`: the signed numbers.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FurtherTheory.TriangleLevels (HasTriangleAntichain)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {Δ : MultiAnalyticData M}
  {c : ℝ → MarkedSurface M.Surface} (T : NearbyMulti Δ c)

/-- **Signed numbers of triangles persist.**  Where the classes of triangles have antichains of
domains, the signed numbers of triangles of a regular family at the time zero are those of regular
families at nearby times, for all paths near those at the time zero. -/
theorem exists_nhds_triangles_eq (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞}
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
    {G₂' : Set (M.Generator j l)}
    (hanti : ∀ x ∈ markedPoint M (c 0) i j '' G₁, ∀ y ∈ markedPoint M (c 0) j l '' G₂',
      ∀ v ∈ markedPoint M (c 0) i l '' G₃, HasTriangleAntichain ∅ x y v)
    {K₀ : (markedMulti M (c 0)).FamilyOn}
    (hK₀ : (markedMultiData (c 0) Δ).IsRegularFamily p L i j l K₀)
    (hG₂ : G₂' ⊆ G₂ := by exact subset_rfl) :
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
          ∀ (V : C(M.Surface, Circle)) (A : Set (Fin M.d → Circle → (c 0).Carrier))
            (A' : Set (Fin M.d → Circle → (c (T.time a)).Carrier)),
            (∀ k ∈ ({i, j, l} : Set (Fin N)), (markedMulti M (c 0)).curve k ∈ A ↔
              (markedMulti M (c (T.time a))).curve k ∈ A') →
            ∀ (m : Fin M.k), ∀ x ∈ G₁, ∀ y ∈ G₂', ∀ v ∈ G₃,
            ((absoluteRule _ M.d).twist (classTwist (V.comp
              ((c (T.time a)).map.toHomeomorph.symm : C((c (T.time a)).Carrier, M.Surface)))
                A')).triangles (D := markedMulti M (c (T.time a))) m K (markedPoint M _ i j x)
                (markedPoint M _ j l y) (markedPoint M _ i l v) =
              ((absoluteRule _ M.d).twist (classTwist (V.comp
                ((c 0).map.toHomeomorph.symm : C((c 0).Carrier, M.Surface))) A)).triangles
                (D := markedMulti M (c 0)) m K₀ (markedPoint M _ i j x) (markedPoint M _ j l y)
                (markedPoint M _ i l v) := by
  obtain ⟨σ, hσ⟩ := T.exists_holomorphic
  have hsub : Subsingleton (Fin M.k) := by
    rw [hk]
    infer_instance
  let m₀ : Fin M.k := ⟨0, hk ▸ zero_lt_one⟩
  obtain ⟨O₀, hO₀, O₁, hO₁, O₂, hO₂, h⟩ := exists_nhds_forall_triangles_eq
    (D := markedMulti M (c 0)) (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily hσ
    T.support_subset hij hjl hil hp hp' hk m₀ hL₀ hL₁ hL₂ hK₀ h₀ h₁ h₂ hanti (image_mono hG₂)
  refine ⟨O₀, hO₀, O₁, hO₁, O₂, hO₂, ?_⟩
  filter_upwards [h] with a h L' hL₀' hL₁' hL₂' hO₀' hO₁' hO₂'
  have hcurve : ∀ i, (diagramAt (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily
      (mem_univ a)).curve i = (markedMulti M (c (T.time a))).curve i := fun i =>
    funext fun k => funext fun s =>
      congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply (M.curve i k s))
  have hV : (dataAt (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily (mem_univ a)
      T.support_subset).nearDiagonal = (markedMultiData (c (T.time a)) Δ).nearDiagonal :=
    T.image_nearDiagonal a
  have hmarked : (dataAt (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily (mem_univ a)
      T.support_subset).marked = (markedMultiData (c (T.time a)) Δ).marked := by
    show (c 0).map.symm.trans (c (T.time a)).map '' ((c 0).map '' Δ.marked) =
      (c (T.time a)).map '' Δ.marked
    rw [image_image]
    exact image_congr fun x _ => congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply x)
  obtain ⟨K, hK, hKc⟩ := h L' (hV ▸ hL₀') (hV ▸ hL₁') (hV ▸ hL₂') hO₀' hO₁' hO₂'
  refine ⟨K, ?_, fun V A A' hA m x hx y hy v hv => ?_⟩
  · have e := hK
    unfold MultiAnalyticData.IsRegularFamily at e ⊢
    rw [hcurve i, hcurve j, hcurve l, hV, hmarked] at e
    exact e
  · obtain rfl : m = m₀ := Subsingleton.elim _ _
    have hmem : ∀ k ∈ ({i, j, l} : Set (Fin N)), (markedMulti M (c 0)).curve k ∈ A ↔
        (diagramAt (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily (mem_univ a)).curve k ∈
          A' := fun k hk => (hA k hk).trans (hcurve k ▸ Iff.rfl)
    have hgen : ∀ {i j} (x : M.Generator i j), T.map a (markedPoint M (c 0) i j x).1 ∈
        torus (range ∘ (diagramAt (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily
          (mem_univ a)).curve i) ∩ torus (range ∘ (diagramAt (Δ := markedMultiData (c 0) Δ)
            T.isTrivialisedFamily (mem_univ a)).curve j) := fun {i j} x => by
      rw [hcurve, hcurve, T.map_markedPoint]
      exact (markedPoint M (c (T.time a)) i j x).2
    have key := hKc (classTwist (V.comp
        ((c 0).map.toHomeomorph.symm : C((c 0).Carrier, M.Surface))) A) (classTwist (V.comp
          ((c (T.time a)).map.toHomeomorph.symm : C((c (T.time a)).Carrier, M.Surface))) A')
      _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hv)
      ⟨_, hgen x⟩ ⟨_, hgen y⟩ ⟨_, hgen v⟩ rfl rfl rfl fun ψ => by
        rw [← triangle_classTwist_triangleImage (Δ := markedMultiData (c 0) Δ) (a := a)
          T.isTrivialisedFamily T.support_subset (subset_univ (ball 0 (dist a 0 + 1)))
          (mem_ball.2 (lt_add_one _)) (x' := ⟨_, hgen x⟩) (y' := ⟨_, hgen y⟩) (v' := ⟨_, hgen v⟩)
          rfl rfl rfl _ (hmem i (by simp)) (hmem j (by simp)) (hmem l (by simp)) ψ]
        refine congrArg (fun V => (classTwist V A').triangle _) (ContinuousMap.ext fun z => ?_)
        exact (congrArg V ((c 0).map.symm_apply_apply _)).symm
    refine Eq.trans ?_ key
    have hw : (diagramAt (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily (mem_univ a)).w m₀ =
        (markedMulti M (c (T.time a))).w m₀ :=
      congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply (M.w m₀))
    unfold SignRule.triangles
    rw [hw]
    exact levelCount_triangle_congr _ (hcurve i).symm (hcurve j).symm (hcurve l).symm
      (T.map_markedPoint a i j x).symm (T.map_markedPoint a j l y).symm
      (T.map_markedPoint a i l v).symm

end RefinedNotions.SignedNaturality
