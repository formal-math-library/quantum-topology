/-
Crossing records at the crossings of braids.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BraidRecord
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BraidSmoothing
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.CrossingSurgery
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.SmoothingFacts
import Canon.Lemmas.Braid.ClosedBraid.Closure

/-!
# Crossing records at the crossings of braids

At a box of a link the surgery on the crossing circle and a gluing of the smoothing's exterior
to a band give a crossing of the exteriors of the link, of the twisted link and of the smoothing.
So at every crossing of a braid there are closures of the braid, of the braid with the crossing
changed and of the braid without it, with a crossing of their exteriors.

## Main results

* `SeibergWitten.TorsionSide.TubedLink.exists_crossing_of_gluing`: the crossing of a link at a
  box, from gluings of smoothings at boxes.
* `SeibergWitten.TorsionSide.BraidClosure.exists_crossing_of_box`: that of closures of braids.
* `SeibergWitten.TorsionSide.BraidClosure.exists_crossing_of_gluing`: that at a crossing of a
  braid.
-/

open scoped Manifold ContDiff
open Set Knot Kirby.CrossingCircle Braid Braid.BraidGroup

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

section Gluing

variable
    (Good : ∀ B : TorusManifold, (B.H →+ ℤ) → Prop)
    (hadm : ∀ (B : TorusManifold) c, Good B c → B.IsAdmissible c)
    (hsigns : ∀ {m : ℕ} {L : Link (𝓡 3) R3 m} {a b : Fin m} {Φ : ℝ × ℂ → R3}, IsBox L a b Φ →
      ∀ {LS : Link (𝓡 3) S3 (m + 2)} (T : Tube LS) {q : ℤ} {ε : ℝ},
      (∀ j t, LS j.castSucc.castSucc t = L.toSphere j t) → 0 < ε →
      (∀ t w, T (Fin.last (m + 1)) (t, w) = stereoInv (Φ (tubeCoord
        (t, ε • Clasper.discShrink (if q = 1 then w else (starRingEnd ℂ) w))))) →
      ∀ hF : TubeTurn T o3 q (twistMap (stereoInv ∘ Φ)),
      ∀ κ₀ κ₁, IsMeridional (TubeTurn.id T o3).tube κ₀ → IsMeridional hF.tube κ₁ →
        ∀ hf₀ hf₁, (κ₀.comp (TubeTurn.id T o3).filling hf₀).sign =
          (κ₁.comp hF.filling hf₁).sign)
    (hglue : ∀ {m m₀ : ℕ} {L : Link (𝓡 3) R3 m} {a b : Fin m} {Φ : ℝ × ℂ → R3},
      IsBox L a b Φ → ∀ {L₀ : Link (𝓡 3) R3 m₀}, IsSmoothing L Φ L₀ →
      ∀ {LS : Link (𝓡 3) S3 (m + 2)} {Y : Type} [TopologicalSpace Y] [T2Space Y]
        [SecondCountableTopology Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {G : S3 → Y}
        {K : Link (𝓡 3) Y 1} (τ : Tube K) (s₁ s₂ : ℤˣ),
      (∀ j t, LS j.castSucc.castSucc t = L.toSphere j t) →
      (∀ t : ℝ, LS (Fin.last (m + 1)) t = stereoInv (Φ (0, 3 * Complex.exp (t * Complex.I)))) →
      InjOn G (range (LS (Fin.last (m + 1))))ᶜ →
      (∀ x ∉ range (LS (Fin.last (m + 1))), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x) →
      (∀ x ∉ range (LS (Fin.last (m + 1))), o3.PreservesAt oY G x) →
      G '' (range (LS (Fin.last (m + 1))))ᶜ = (K.complement : Set Y) →
      (∀ (t : ℝ) (w : ℂ), w ≠ 0 → G (stereoInv (Φ (tubeCoord (t, w)))) =
        τ 0 (((s₁ : ℤ) : ℝ) * Complex.arg w,
          ‖w‖ • Complex.exp ((((s₂ : ℤ) : ℝ) * t : ℝ) * Complex.I))) →
      ∃ T₀ : Tube LS, T₀.PreservesOrientation o3 ∧
        ∀ {L' : Link (𝓡 3) Y (m + 1)} (T' : Tube L') {ε : ℝ}, 0 < ε →
        (∀ j t, L' j t = G (LS j.castSucc t)) →
        (∀ j t w, T' j (t, w) = G (T₀ j.castSucc (t, ε • Clasper.discShrink w))) →
        T'.PreservesOrientation oY →
        ∃ (L₀' : Link (𝓡 3) R3 m₀) (T₁ : Tube L₀'.toSphere) (B : TorusManifold)
          (Gl : TorusGluing (linkPiece T₁ o3) B (linkPiece (TubeTurn.id T' oY).tube oY)),
          L₀.IsotopicB L₀' ∧ T₁.PreservesOrientation o3 ∧ ConnectedSpace B.carrier ∧
          Gl.IsLinear ∧ (∀ i, ∃ j, Gl.inclH₁ (linkMeridian T₁ o3 i) =
            linkMeridian (TubeTurn.id T' oY).tube oY j) ∧
          ∀ c : (linkPiece (TubeTurn.id T' oY).tube oY).H →+ ℤ,
            (∀ j, c (linkMeridian (TubeTurn.id T' oY).tube oY j) = 1) →
              Good B (c.comp Gl.inclH₂))
include hadm hsigns hglue

/-- **A crossing of a link has a record.**  The link has a box, its twist is the changed link and
`L₀` is a smoothing at the box.  `hglue` gives the gluing of the exterior of a smoothing at a box
to a band, for tubes in the surgered manifold thinner than a given one; `Good` is any property of
the band with the class it gets from the meridians; `hsigns` compares the signs of meridional
closings on the two sides of a twist. -/
theorem TubedLink.exists_crossing_of_gluing
    {m m₀ : ℕ} {L L₁ : Link (𝓡 3) R3 m} {L₀ : Link (𝓡 3) R3 m₀} {a b : Fin m}
    {Φ : ℝ × ℂ → R3} (hbox : IsBox L a b Φ) (hL₁ : ∀ j t, L₁ j t = twistMap Φ (L j t))
    (hsm : IsSmoothing L Φ L₀) :
    ∃ (L₀' : Link (𝓡 3) R3 m₀) (T : Tube L.toSphere) (T' : Tube L₁.toSphere)
      (T₀ : Tube L₀'.toSphere) (hT : T.PreservesOrientation o3) (hT' : T'.PreservesOrientation o3)
      (hT₀ : T₀.PreservesOrientation o3) (hm : 0 < m) (hm₀ : 0 < m₀)
      (C : Valuation.Crossing TubedLink.piece TubedLink.meridianClass
        ⟨m, L.toSphere, T, hT, hm⟩ ⟨m, L₁.toSphere, T', hT', hm⟩
        ⟨m₀, L₀'.toSphere, T₀, hT₀, hm₀⟩) (k : ℤ) (w : ℤˣ),
      L₀.IsotopicB L₀' ∧ k ≠ 0 ∧
      TubedLink.meridianClass ⟨m, L.toSphere, T, hT, hm⟩ C.fillOld.filling.core = k ∧
      TubedLink.meridianClass ⟨m, L₁.toSphere, T', hT', hm⟩ C.fillNew.filling.core = k ∧
      C.summedCls C.fillSmooth.filling.core = k ∧ C.q = (w : ℤ) ∧
      C.twisted.coreSign = C.meridional.coreSign ∧
      Good C.band.manifold (C.summedCls.comp C.gluing.gluing.inclH₂) ∧
      Nonempty C.summed.manifold.Closing ∧
      ∀ f₀ f f₁ f', (((TorusManifold.Closing.ofTube T o3).comp C.fillOld.filling f₀).comp
          C.meridional.filling.filling f).sign =
        (((TorusManifold.Closing.ofTube T' o3).comp C.fillNew.filling f₁).comp
          C.twisted.filling.filling f').sign := by
  obtain ⟨LS, s, k, Y, _, _, _, _, _, _, oY, G, K, τ, s₁, s₂, hLS, hLS₁, hc, hinj, hloc, hor,
    hGC, hformula, hall⟩ := exists_crossingSurgery hbox hL₁
  obtain ⟨T₀, hT₀, hglue⟩ := hglue hbox hsm τ s₁ s₂ hLS hc hinj hloc hor hGC hformula
  obtain ⟨T, q, ε, u, L', T', f, g, hε, hlink, hq, hturn, htube, hrest, hL', hT', hT'or, hslot,
    hincl, hstd, hg, hgm, hgp⟩ := hall T₀ hT₀
  obtain ⟨L₀', T₁, B, Gl, hiso, hT₁, hB, hlin, hG, hgood⟩ :=
    hglue T' hε hL' (fun j t w => (hT' j (t, w)).trans (congrArg G (hrest j t w))) hT'or
  obtain ⟨c, -⟩ := hsm.exists_component_turn hbox (σ := 1) (Or.inl rfl)
  obtain ⟨T₀', T₁', h₀, h₁, C, w, hk, hd, hd', hs, hw, hcs, hband, hclosing, htransfer⟩ :=
    hlink.exists_crossing hq hturn (L₀ := L.toSphere) (L₁ := L₁.toSphere) hLS hLS₁ f hslot hstd
      (fun j => ContinuousMap.ext fun v => Subtype.ext ((hincl _).trans (hT' j _).symm))
      hg u hgm hgp ⟨m₀, L₀'.toSphere, T₁, hT₁, c.pos⟩ hB Gl hlin
      (fun c => (hG c).imp fun j h => (congrArg Gl.inclH₁ (T₁.pieceMeridian_eq c)).trans h)
      Good hgood hadm
  exact ⟨L₀', T₀', T₁', T₁, h₀, h₁, hT₁, hlink.pos, c.pos, C, k, w, hiso, hk, hd, hd', hs, hw,
    hcs, hband, hclosing, htransfer (hsigns hbox T hLS hε htube hturn)⟩

namespace BraidClosure

/-- **A crossing of closures of braids at a box has a record**: the closures may be any. -/
theorem exists_crossing_of_box {m m₀ : ℕ} {L L₁ : Link (𝓡 3) R3 m} {L₀ : Link (𝓡 3) R3 m₀}
    {a b : Fin m} {Φ : ℝ × ℂ → R3} (hbox : IsBox L a b Φ)
    (hL₁ : ∀ j t, L₁ j t = twistMap Φ (L j t)) (hsm : IsSmoothing L Φ L₀)
    {x x' x₀ : Σ n, BraidGroup n} (hcl : IsClosure (padStrand x).2 L)
    (hcl' : IsClosure (padStrand x').2 L₁) (hcl₀ : IsClosure (padStrand x₀).2 L₀) :
    ∃ (d : BraidClosure x) (d' : BraidClosure x') (d₀ : BraidClosure x₀)
      (C : Valuation.Crossing TubedLink.piece TubedLink.meridianClass (tubedLink ⟨_, d⟩)
        (tubedLink ⟨_, d'⟩) (tubedLink ⟨_, d₀⟩)) (k : ℤ) (w : ℤˣ),
      k ≠ 0 ∧ (tubedLink ⟨_, d⟩).meridianClass C.fillOld.filling.core = k ∧
      (tubedLink ⟨_, d'⟩).meridianClass C.fillNew.filling.core = k ∧
      C.summedCls C.fillSmooth.filling.core = k ∧ C.q = (w : ℤ) ∧
      C.twisted.coreSign = C.meridional.coreSign ∧
      Good C.band.manifold (C.summedCls.comp C.gluing.gluing.inclH₂) ∧
      Nonempty C.summed.manifold.Closing ∧
      ∀ f₀ f f₁ f', (((TorusManifold.Closing.ofTube d.tube o3).comp C.fillOld.filling f₀).comp
          C.meridional.filling.filling f).sign =
        (((TorusManifold.Closing.ofTube d'.tube o3).comp C.fillNew.filling f₁).comp
          C.twisted.filling.filling f').sign := by
  obtain ⟨L₀', T, T', T₀, hT, hT', hT₀, hm, hm₀, C, k, w, hiso, h⟩ :=
    TubedLink.exists_crossing_of_gluing Good hadm hsigns hglue hbox hL₁ hsm
  exact ⟨⟨m, L, hcl, T, hT⟩, ⟨m, L₁, hcl', T', hT'⟩,
    ⟨m₀, L₀', hcl₀.of_isotopic hiso, T₀, hT₀⟩, C, k, w, h⟩

/-- **A crossing of a braid has a record**, under the hypotheses of
`TubedLink.exists_crossing_of_gluing`. -/
theorem exists_crossing_of_gluing {n : ℕ} (α γ : BraidGroup n) (i : Fin (n - 1)) :
    ∃ (d : BraidClosure ⟨n, α * σ i * γ⟩) (d' : BraidClosure ⟨n, α * (σ i)⁻¹ * γ⟩)
      (d₀ : BraidClosure ⟨n, α * γ⟩)
      (C : Valuation.Crossing TubedLink.piece TubedLink.meridianClass (tubedLink ⟨_, d⟩)
        (tubedLink ⟨_, d'⟩) (tubedLink ⟨_, d₀⟩)) (k : ℤ) (w : ℤˣ),
      k ≠ 0 ∧ (tubedLink ⟨_, d⟩).meridianClass C.fillOld.filling.core = k ∧
      (tubedLink ⟨_, d'⟩).meridianClass C.fillNew.filling.core = k ∧
      C.summedCls C.fillSmooth.filling.core = k ∧ C.q = (w : ℤ) ∧
      C.twisted.coreSign = C.meridional.coreSign ∧
      Good C.band.manifold (C.summedCls.comp C.gluing.gluing.inclH₂) ∧
      Nonempty C.summed.manifold.Closing ∧
      ∀ f₀ f f₁ f', (((TorusManifold.Closing.ofTube d.tube o3).comp C.fillOld.filling f₀).comp
          C.meridional.filling.filling f).sign =
        (((TorusManifold.Closing.ofTube d'.tube o3).comp C.fillNew.filling f₁).comp
          C.twisted.filling.filling f').sign := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
  obtain ⟨m, L, a, b, Φ, hbox, hcl, hcl', -, m₀, L₀, hcl₀, hsm⟩ :=
    exists_isBox_crossing_smoothing i α γ
  obtain ⟨L₁, hL₁⟩ := hbox.exists_twistedLink
  exact exists_crossing_of_box Good hadm hsigns hglue hbox hL₁ hsm
    (x := ⟨n + 1, α * σ i * γ⟩) (x' := ⟨n + 1, α * (σ i)⁻¹ * γ⟩) (x₀ := ⟨n + 1, α * γ⟩)
    hcl (hcl' L₁ hL₁) hcl₀

end BraidClosure

end Gluing

end SeibergWitten.TorsionSide

end
