/-
The band tube of a sum at two balls on one component.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.BandCores
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.SamePolar

/-!
# The band of one component

When the two balls are on one component, the band is the circle times an annulus less one point,
and its polar coordinates are those of
`SeibergWitten.TorsionSide.BallCut.BallSum.exists_samePolar`.  Tubes along the two half axes, the
cores at the two rims, give the band the coordinates of the pair of pants times the circle.

## Main results

* `SeibergWitten.TorsionSide.BallCut.BallSum.exists_bandTube_same`: the tube and the matching.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Knot

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

attribute [local instance] finrank_real_complex_fact'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L₀ : Link (𝓡 3) M n} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {m : ℕ}
  {T : Tube L₀} {o : Manifold.Orientation (𝓡 3) M} {L' : Link (𝓡 3) Y m}
  {oY : Manifold.Orientation (𝓡 3) Y}
  [T2Space M] [SecondCountableTopology M] [CompactSpace M] [T2Space Y]
  [SecondCountableTopology Y] [CompactSpace Y]

/-- **The tube of the band of one component.** -/
theorem BallSum.exists_bandTube_same (S : BallSum T o L' oY) (Tn : Tube L')
    (hTn : Tn.PreservesOrientation oY) (kept : {i // ∀ k, S.comp k ≠ i} ↪ Fin m)
    (hkept : ∀ i t, S.toFun (L₀ i.1 t) = L' (kept i) t) (heq : S.comp 0 = S.comp 1) :
    ∃ T₁ : Tube L', T₁.PreservesOrientation oY ∧ (∀ i, range (T₁ i) ⊆ range (Tn i)) ∧
      (∀ i, range (T₁ (kept i)) ⊆ S.toFun '' (S.outside ∩ range (T i.1))) ∧
      (∀ j ∉ range kept, range (T₁ j) ⊆
        (S.toFun '' (⋃ k, T (S.comp k) '' {p | ‖p.2‖ < 1})ᶜ)ᶜ) ∧
      ∀ (T' : Tube L'), T'.PreservesOrientation oY →
        (∀ j, ∃ σ : ℝ → ℝ, ∀ t w, 0 < σ ‖w‖ ∧ T' j (t, w) = T₁ j (t, σ ‖w‖ • w)) →
        ∀ (T₀ : Tube L₀) (B : TorusManifold)
          (G : TorusGluing (linkPiece T₀ o) B (linkPiece T' oY)),
        range G.slot₁ = range S.comp → (∀ k, G.seamMap k = Diffeomorph.refl _ _ _) →
        (∃ f : C(ℝ, ℝ), ContDiff ℝ ∞ f ∧ (∀ s, 0 < deriv f s) ∧ (∀ s, f s < 0) ∧ ∀ k p,
          ((G.incl₁ (punctEnd T₀ (S.comp k) p)).1 : Y) =
            S.toFun (punctMap T (S.comp k) (p.1, f p.2))) →
        (∀ y : L'.complement, y ∈ range G.incl₂ ↔ (y : Y) ∈ S.toFun '' S.band) →
        ∀ c : (linkPiece T' oY).H →+ ℤ, (∀ j, c (linkMeridian T' oY j) = 1) →
          ∃ F : EndMatching B Pants.piece, (∃ R, F.IsLinear R) ∧
            IsUnit ((c.comp G.inclH₂)
              (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) := by
  obtain ⟨Φ, γ, ρ, V, η, hη, hΦ, hinj, himg, hseam, hcore, hcover, hdisj⟩ :=
    S.exists_samePolar heq
  have hnone : ∀ e : Fin 3, (![some (S.comp 1), none, none] : Fin 3 → Option (Fin n)) e = none →
      e = 1 ∨ e = 2 := fun e he => by fin_cases e <;> simp at he ⊢
  refine S.exists_bandTube_of_cores Tn hTn kept hkept hΦ hinj himg
    ![some (S.comp 1), none, none] (fun e e' h h' => ?_) (fun i => ?_) ⟨1, rfl⟩ γ ρ
    (fun e i he a w hw => ?_) V hη (fun e he => ?_) (hcover.trans ?_) fun e e' he he' hne => ?_
  · fin_cases e <;> fin_cases e' <;> simp at h h' ⊢
  · constructor
    · rintro ⟨e, he⟩
      fin_cases e <;> simp at he
      exact ⟨1, he⟩
    · rintro ⟨k, rfl⟩
      exact ⟨0, by fin_cases k <;> simp [heq]⟩
  · fin_cases e <;> simp at he
    subst he
    obtain ⟨h1, h2, h3⟩ := hseam a w hw
    exact ⟨h1, h2, fun _ => h3, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · rcases hnone e he with rfl | rfl
    · obtain ⟨h1, h2, h3, h4⟩ := hcore 1 (by decide)
      refine ⟨h1, h2, h3, fun a w hw hw' => ?_⟩
      obtain ⟨h5, h6, h7, -⟩ := h4 a w hw hw'
      exact ⟨h5, h6, fun h => absurd h (by decide), h7, fun h => absurd h (by decide)⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hcore 2 (by decide)
      refine ⟨h1, h2, h3, fun a w hw hw' => ?_⟩
      obtain ⟨h5, h6, -, h8⟩ := h4 a w hw hw'
      exact ⟨h5, h6, fun h => absurd h (by decide), fun h => absurd h (by decide), h8⟩
  · rintro y (hy | hy)
    · exact mem_iUnion₂.2 ⟨1, rfl, hy⟩
    · exact mem_iUnion₂.2 ⟨2, rfl, hy⟩
  · rcases hnone e he with rfl | rfl <;> rcases hnone e' he' with rfl | rfl
    exacts [absurd rfl hne, hdisj, hdisj.symm, absurd rfl hne]

end SeibergWitten.TorsionSide.BallCut

end
