/-
The spheres and balls of a crushing sphere in flat position.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlatMainSlab
import Canon.NormalSurfaces.BallJoins.Proofs.Cone
import Canon.NormalSurfaces.ZeroEfficient.Proofs.VertexLinks.Sphere
import Canon.TopManifold.Closed

/-!
# The flat position of a crushing sphere

In a closed manifold the main part of the flat surface of a crushing sphere is a sphere, and its
slab is a bicollar of it.  The part round each vertex is a ball, its sphere a copy of the link.

## Main results

* `NormalSurfaces.IsCrushingSphere.exists_mainBicollar`: the bicollar.
* `NormalSurfaces.IsFlatCoordinates.isBallPair_levelBall`: the balls.
-/

open Set Metric Topology NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

/-- **The part round a vertex of a manifold is a ball.** -/
theorem IsFlatCoordinates.isBallPair_levelBall {τ : Type} [Fintype τ]
    {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} (hx : IsFlatCoordinates g x)
    (hM : TopManifold.IsClosedManifold 3 g.space) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (3 / 2)) (t : τ)
    (a : Fin 4) :
    Nonempty (levelSphere g x (g.vertex t a) c ≃ₜ (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1)) ∧
      BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (levelBall g x (g.vertex t a) c)
        (levelSphere g x (g.vertex t a) c) := by
  have := g.t2Space_space
  have hoct : ∀ u, ∑ o : Fin 3, g.linkCoordinates (g.vertex t a) (u, o.natAdd 7) ≤ 1 := fun u => by
    simp [linkCoordinates, show ∀ o : Fin 3, ¬(7 + o.val < 4) from fun o => by omega]
  obtain ⟨e₁⟩ := ((hx.hasPieceCoordinates_flatLink (g.vertex t a)).nonempty_homeomorph_sphere_iff
    (g.hasNoReversedEdge_of_isClosedManifold hM) hoct).2
      ⟨isConnectedCoordinates_linkCoordinates g t a,
        hasEulerCharacteristic_linkCoordinates_of_isClosedManifold g hM t a⟩
  obtain ⟨e₂⟩ := hx.nonempty_homeomorph_levelSphere (v := g.vertex t a) hc
  refine ⟨⟨e₂.symm.trans e₁⟩, ?_⟩
  obtain ⟨Q, hQ, hA, h0, htop, hinj⟩ := hx.isConeOn_levelBall hc ⟨t, a, rfl⟩
  have hR : (range fun a => Q (a, 0)) = levelSphere g x (g.vertex t a) c := by
    simp only [h0]
    exact Subtype.range_coe
  have h1 := isBallPair_of_cone (e₂.symm.trans e₁) Q hQ htop hinj
  rwa [hR, hA] at h1

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {x : Fin n × Fin 10 → ℕ}

/-- The main part of a crushing sphere is a sphere. -/
theorem IsCrushingSphere.nonempty_homeomorph_flatMain (h : IsCrushingSphere g x)
    (hrev : g.HasNoReversedEdge) :
        Nonempty (flatMain g x ≃ₜ (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1)) :=
  (h.isFlatCoordinates.hasPieceCoordinates_flatMain.nonempty_homeomorph_sphere_iff hrev
    fun t => by simp [apply_eq_zero_of_octagonCount h.octagon]).2 ⟨h.connected, h.euler⟩

/-- **The slab of a crushing sphere is a bicollar of it.**  For every half width below one half it
is an open embedding onto the main slab, in which the height `r` is the offset `collarHeight η r`
along the segments across the discs. -/
theorem IsCrushingSphere.exists_mainBicollar (h : IsCrushingSphere g x)
    (hrev : g.HasNoReversedEdge) :
    ∃ (ν : Fin n × Fin 10 × ℕ → ZMod 2)
        (e : (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1) ≃ₜ flatMain g x), IsSideChoice g x ν ∧
      ∀ η : ℝ, 0 < η → η < 1 / 2 →
        let c : (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1) × ℝ → g.space := fun q =>
            mainCollar g x ν η (e q.1, q.2)
        IsOpenEmbedding c ∧ range c = mainSlab g x {r | |r| < η} ∧
          range (fun v => c (v, 0)) = flatMain g x ∧
            ∀ q, flatOffset g (withLinks x) (linksSide ν) (c q) = collarHeight η q.2 := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_flatMain hrev
  obtain ⟨ν, hν⟩ := h.exists_isSideChoice hrev
  refine ⟨ν, e.symm, hν, fun η hη hη' => ?_⟩
  obtain ⟨hc, hr, h0, hoff⟩ := h.isFlatCoordinates.isOpenEmbedding_mainCollar hν hη hη'
  intro c
  have hsurj : Function.Surjective (Prod.map e.symm id : (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1)
      × ℝ → flatMain g x × ℝ) :=
    e.symm.surjective.prodMap Function.surjective_id
  refine ⟨hc.comp (e.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id), ?_, ?_, fun q => hoff _⟩
  · rw [← hr, ← hsurj.range_comp (mainCollar g x ν η)]
    rfl
  · ext z
    constructor
    · rintro ⟨v, rfl⟩
      show mainCollar g x ν η (e.symm v, 0) ∈ _
      rw [h0]
      exact (e.symm v).2
    · intro hz
      refine ⟨e ⟨z, hz⟩, ?_⟩
      show mainCollar g x ν η (e.symm (e ⟨z, hz⟩), 0) = z
      rw [e.symm_apply_apply, h0]

end NormalSurfaces
