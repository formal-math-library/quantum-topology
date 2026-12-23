import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.PolarExclusion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.StageLevels
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start.Levels
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.FirstPiece
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.Taut

/-!
# The first piece of a knotted thin knot has no polar stage with several sutures

The first piece of a knotted thin knot has, for small widths, levels in a window up to a motion,
and so does each of its stages with filled sutures. So a polar stage whose edge off the filled
sutures is planar has connected ordinary sutures.

## Main results

* `Canon.Sutured.HasMovedLevels.isPreconnected_of_isPolar`
* `Canon.Sutured.IsSurfaceExterior.eventually_isPreconnected_of_isPolar`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

open ThinPosition

variable {K : Knot} {W : Window K} {P P₀ : Piece SphereThree}

/-- A polar stage, with planar edge off the filled sutures, of a piece with moved levels in a
window of a knotted thin knot has connected ordinary sutures. -/
theorem HasMovedLevels.isPreconnected_of_isPolar (hlev : HasMovedLevels W P₀) (hK : IsThin K)
    (hunk : ¬ IsUnknotInSphere K.1.sphereImage) (ht : P₀.IsTaut) (hP : IsStage P₀ P)
    (hne : P.filled.Nonempty) (hp : IsPolar P)
    (hplanar : ∃ F : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Nonempty (↥(P.edge \ P.filled) ≃ₜ
        ↥((F : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ))) :
    IsPreconnected (P.sutures \ P.filled) := by
  obtain ⟨F, ⟨f⟩⟩ := hplanar
  obtain ⟨Ψ, Q, -, hPQ, hQ⟩ := hasMovedLevels_of_stage ht hlev hP hne
  have hneQ : Q.filled.Nonempty := hPQ.filled_eq ▸ hne.preimage Ψ.surjective
  have hpre := hQ.isPreconnected_of_isPolar hK hunk (hPQ.isTaut ((hP.isTaut ht).comap Ψ)) hneQ
    ((hp.comap Ψ).of_hasSameSets hPQ)
    ⟨F, ⟨(Ψ.toHomeomorph.subtype fun x => by
      rw [hPQ.edge_eq, hPQ.filled_eq]
      exact Iff.rfl).trans f⟩⟩
  rw [hPQ.sutures_eq, hPQ.filled_eq] at hpre
  exact Ψ.toHomeomorph.isPreconnected_preimage.1 hpre

/-- For small widths every first piece of a knotted thin knot is taut, has connected edge, and
its polar stages with planar edge off the filled sutures have connected ordinary sutures. -/
theorem IsSurfaceExterior.eventually_isPreconnected_of_isPolar {F : SeifertSurface K.1}
    {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
    (hX : IsSurfaceExterior F τ E φ) (hK : IsThin K) (hunk : ¬ IsUnknotInSphere K.1.sphereImage)
    {h : ℕ} (hh : K.1.HasSeifertGenus h) (hF : F.HasGenus h) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P₀ : Piece SphereThree,
      E.IsAdmissibleWidth φ ε → P₀.height = E.cutHeight φ ε →
      (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
        (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) →
      P₀.filled = P₀.sutures →
        P₀.IsTaut ∧ IsConnected P₀.edge ∧
          ∀ P, IsStage P₀ P → P.filled.Nonempty → IsPolar P →
            (∃ F : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
              Nonempty (↥(P.edge \ P.filled) ≃ₜ
                ↥((F : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ))) →
            IsPreconnected (P.sutures \ P.filled) := by
  obtain ⟨W, hW⟩ := hX.exists_hasMovedLevels hK.generic
  filter_upwards [hX.eventually_exists_firstPiece, hW] with ε hwit hlev P₀ hε hH hsign hfilled
  obtain ⟨P₁, -, hH₁, hsign₁, -, ⟨w, -, hw2, hw⟩, hedge, hballs⟩ := hwit
  have heq : P₀.height = P₁.height := hH.trans hH₁.symm
  have hedge' : P₀.edge = P₁.edge := by simp only [Piece.edge, heq]
  have hsut : P₀.sutures = P₁.sutures := Set.ext fun x => by
    refine ⟨fun hx => ⟨hedge'.le hx.1, ?_⟩, fun hx => ⟨hedge'.ge hx.1, ?_⟩⟩
    · exact (hsign₁ x (hedge'.le hx.1)).2.2 ((hsign x hx.1).2.1 hx.2)
    · exact (hsign x (hedge'.ge hx.1)).2.2 ((hsign₁ x hx.1).2.1 hx.2)
  have hE : IsConnected P₀.edge := hedge'.symm ▸ hedge
  have ht := hX.isTaut_firstPiece hh hF hε hH hsign hw2 (hsut.trans hw) (heq.symm ▸ hballs)
  exact ⟨ht, hE, fun P hP hne hp hplanar =>
    (hlev P₀ hε hH hsign hfilled).isPreconnected_of_isPolar hK hunk ht hP hne hp hplanar⟩

end Canon.Sutured

end
