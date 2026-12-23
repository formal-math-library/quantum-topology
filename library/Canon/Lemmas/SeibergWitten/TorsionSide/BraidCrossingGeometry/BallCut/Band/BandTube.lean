/-
Thin tubes of a sum at two balls for which the band is a pair of pants times a circle.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.BandCores
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.DistinctBand
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.SameBand

/-!
# The band of a sum at two balls is a pair of pants times a circle

For suitable thin tubes of the new link, reparametrised radially at will, the band cut out of a
sum at two balls is matched linearly with the pair of pants times the circle, the fibre going to
a class which is `± 1` on all classes that are `1` on the meridians.

## Main results

* `SeibergWitten.TorsionSide.BallCut.BallSum.exists_bandTube`: these tubes.
-/

open scoped Manifold ContDiff Topology
open Set Filter Knot

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L₀ : Link (𝓡 3) M n} {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {m : ℕ}
  {L' : Link (𝓡 3) Y m} {T : Tube L₀} {o : Manifold.Orientation (𝓡 3) M}
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- **The band of a sum at balls on two components.**  For thin tubes of the new link and any radial
reparametrisation of them, the band is a pair of pants times a circle, matched linearly. -/
theorem BallSum.exists_bandTube_distinct (S : BallSum T o L' oY) (Tn : Tube L')
    (hTn : Tn.PreservesOrientation oY) (kept : {i // ∀ k, S.comp k ≠ i} ↪ Fin m)
    (hkept : ∀ i t, S.toFun (L₀ i.1 t) = L' (kept i) t) (hne : S.comp 0 ≠ S.comp 1) :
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
  obtain ⟨Φ, γ, ρ, V, η, hη, hΦ, hinj, himg, hend₀, hend₁, hVd, hVi, hVcore, hVend, hcover⟩ :=
    S.exists_distinctPolar hne
  let src : Fin 3 → Option (Fin n) := ![some (S.comp 0), some (S.comp 1), none]
  refine S.exists_bandTube_of_cores Tn hTn kept hkept hΦ hinj himg src ?_ (fun i => ?_) ⟨2, rfl⟩
    γ ρ ?_ (fun _ => V) hη ?_ ?_ ?_
  · intro e e' h he
    fin_cases e <;> fin_cases e' <;>
      first
        | rfl
        | exact absurd (Option.some.inj h) hne
        | exact absurd (Option.some.inj h).symm hne
        | exact absurd he Bool.false_ne_true
        | exact absurd h (Option.some_ne_none _)
  · constructor
    · rintro ⟨e, he⟩
      fin_cases e
      · exact ⟨0, Option.some.inj he⟩
      · exact ⟨1, Option.some.inj he⟩
      · exact absurd he.symm (Option.some_ne_none _)
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  · intro e i he a w hw
    fin_cases e
    · obtain rfl : S.comp 0 = i := Option.some.inj he
      obtain ⟨h1, h2, h3⟩ := hend₀ a w hw
      exact ⟨h1, h2, fun _ => h3, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · obtain rfl : S.comp 1 = i := Option.some.inj he
      obtain ⟨h1, h2, h3⟩ := hend₁ a w hw
      exact ⟨h1, h2, fun h => absurd h (by decide), fun _ => h3, fun h => absurd h (by decide)⟩
    · exact absurd he.symm (Option.some_ne_none _)
  · intro e he
    fin_cases e
    · exact absurd he (Option.some_ne_none _)
    · exact absurd he (Option.some_ne_none _)
    · exact ⟨hVd, hVi, hVcore, fun a w hw0 hw => ⟨(hVend a w hw0 hw).1, (hVend a w hw0 hw).2.1,
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => (hVend a w hw0 hw).2.2⟩⟩
  · intro y hy
    exact mem_iUnion₂.2 ⟨2, rfl, hcover hy⟩
  · intro e e' he he' h
    fin_cases e <;> fin_cases e' <;>
      first
        | exact absurd rfl h
        | exact absurd he (Option.some_ne_none _)
        | exact absurd he' (Option.some_ne_none _)

/-- **The band of a sum at two balls.**  For thin tubes of the new link and any radial
reparametrisation of them, the band is a pair of pants times a circle, matched linearly. -/
theorem BallSum.exists_bandTube (S : BallSum T o L' oY) (Tn : Tube L')
    (hTn : Tn.PreservesOrientation oY) (kept : {i // ∀ k, S.comp k ≠ i} ↪ Fin m)
    (hkept : ∀ i t, S.toFun (L₀ i.1 t) = L' (kept i) t) :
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
  by_cases hne : S.comp 0 = S.comp 1
  · exact S.exists_bandTube_same Tn hTn kept hkept hne
  · exact S.exists_bandTube_distinct Tn hTn kept hkept hne

end SeibergWitten.TorsionSide.BallCut

end
