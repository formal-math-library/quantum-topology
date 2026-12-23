/-
Tangles of bands which cross the cuts of a surface vertically are cut into tangles of the pieces.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Links5.Proofs.StatedCut.Sigma
import Canon.Lemmas.Links5.Proofs.StatedCut.Union
import Canon.Lemmas.Skein.Cut.Preimage
import Canon.Lemmas.Skein.Cut.WallCut

/-!
# The pieces of a tangle of bands

## Main definitions

* `Links5.IsCutInto f c a c₁ a₁`: the map `f` cuts the bands `c`, `a` into the bands `c₁`, `a₁`.

## Main results

* `Links5.exists_isCutInto`: bands which cross the cuts of a surface vertically are cut into bands
  of the pieces.
-/

open Set Canon FieldTheoryResults.RTDefect FurtherTheory.Disorientation Skein
open scoped Manifold ContDiff

noncomputable section

namespace Links5

/-- The map `f` *cuts* the bands `c`, `a` into the bands `c₁`, `a₁`: these are the inverse image,
each closed band lies over a closed band, and each band with ends lies over a part of a band, the
two being run through at constant speed. -/
structure IsCutInto {F F₁ : Type*} (f : F₁ → F) {n m n₁ m₁ : ℕ} (c : Fin n → ℝ × ℝ → F × ℝ)
    (a : Fin m → ℝ × ℝ → F × ℝ) (c₁ : Fin n₁ → ℝ × ℝ → F₁ × ℝ) (a₁ : Fin m₁ → ℝ × ℝ → F₁ × ℝ) :
    Prop where
  preimage : bandSystemSet c₁ a₁ = Prod.map f id ⁻¹' bandSystemSet c a
  loop : ∀ i₁, ∃ i, ∀ s t, |t| ≤ 1 → Prod.map f id (c₁ i₁ (s, t)) = c i (s, t)
  arc : ∀ j₁, ∃ (b : ℝ × ℝ → F × ℝ) (u v : ℝ),
    ((∃ i, b = c i) ∨ ∃ j, b = a j ∧ 0 ≤ u ∧ v ≤ 1) ∧ u < v ∧
    ∀ p ∈ bandRect, Prod.map f id (a₁ j₁ p) = b (u + p.1 * (v - u), p.2)

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

attribute [local instance] sigmaChartedSpace

/-- **The pieces of a tangle of bands.**  Bands which cross the cuts vertically, with different
heights over each cut, are cut into bands of the pieces. -/
theorem exists_isCutInto (h : G.IsCompatible T Tp π) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S.punctured × ℝ} {a : Fin m → ℝ × ℝ → S.punctured × ℝ}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured) c a)
    (hc : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (c i p).1 ∈ G.offCutᶜ →
      IsVerticalCrossing (𝓡∂ 2) G.offCutᶜ (c i) p)
    (ha : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ G.offCutᶜ →
      IsVerticalCrossing (𝓡∂ 2) G.offCutᶜ (a j) p)
    (hh : ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a, p.1 ∈ G.offCutᶜ → q.1 ∈ G.offCutᶜ →
      connectedComponentIn G.offCutᶜ p.1 = connectedComponentIn G.offCutᶜ q.1 → p.2 = q.2 → p = q)
    (k : Fin G.numPieces) :
    ∃ (n₁ m₁ : ℕ) (c₁ : Fin n₁ → ℝ × ℝ → (G.piece k).punctured × ℝ)
      (a₁ : Fin m₁ → ℝ × ℝ → (G.piece k).punctured × ℝ),
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (G.piece k).punctured) c₁ a₁ ∧
      IsCutInto (G.proj k) c a c₁ a₁ := by
  cases isEmpty_or_nonempty (G.piece k).punctured with
  | inl hk =>
    obtain ⟨n₁, m₁, c₁, a₁, -, hp₁, -⟩ := (StatedTangle.empty (𝓡∂ 2)
      ((𝓡∂ 2).boundary (G.piece k).punctured) Unit).2
    exact ⟨n₁, m₁, c₁, a₁, hp₁, Set.ext fun x => isEmptyElim x.1,
      fun i => isEmptyElim (c₁ i (0, 0)).1, fun i => isEmptyElim (a₁ i (0, 0)).1⟩
  | inr hk =>
    have hj := isCutMap_proj h
    have := isManifold_sigmaChartedSpace (fun k => (G.piece k).punctured) (𝓡∂ 2) (n := ∞)
    obtain ⟨n₀, m₀, c₀, a₀, hp₀, hset, hc₀, ha₀, -⟩ := hj.exists_isTangleParam_preimage hp hc ha
      (hj.apply_eq_of_component_heights hp hh)
    obtain ⟨r, hr⟩ := exists_isSummand_sigmaMk
      (fun k => Manifold.Orientation.ofOther (G.piece k).puncturedOrientation) k
    obtain ⟨n₁, m₁, e, e', he, he', hmem, hmem', hsurj, hsurj'⟩ :=
      hp₀.1.exists_enumerations hr.isClopen_range_prodMap
    have hproj : ∀ q ∈ range (Prod.map (Sigma.mk k) (id : ℝ → ℝ)),
        Prod.map (G.proj k) id (Prod.map r id q) =
          Prod.map (fun z : Σ k, (G.piece k).punctured => G.proj z.1 z.2) id q := by
      rintro _ ⟨q, rfl⟩
      rw [hr.retraction_prodMap]
      rfl
    refine ⟨n₁, m₁, fun i => Prod.map r id ∘ c₀ (e i), fun i => Prod.map r id ∘ a₀ (e' i),
      ?_, ?_, fun i => ?_, fun i => ?_⟩
    · have hb : Sigma.mk k ⁻¹' (𝓡∂ 2).boundary (Σ k, (G.piece k).punctured) =
          (𝓡∂ 2).boundary (G.piece k).punctured := Set.ext fun x => mk_mem_boundary_iff
      exact hb ▸ hr.isTangleParam_corestrict hp₀ he he' hmem hmem'
    · rw [hr.bandSystemSet_corestrict hmem hmem' hsurj hsurj', hset]
      rfl
    · obtain ⟨i', hi'⟩ := hc₀ (e i)
      exact ⟨i', fun s t ht => (hproj _ (hmem i _)).trans (hi' s t ht)⟩
    · obtain ⟨b, u, v, hb, huv, hbp⟩ := ha₀ (e' i)
      exact ⟨b, u, v, hb, huv, fun p hp => (hproj _ (hmem' i p hp)).trans (hbp p hp)⟩

end Links5
