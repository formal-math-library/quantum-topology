/-
The triple of a twist is one of the two-handle along the core of the annulus.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.CoreDual
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.StripsOffPoint
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TwistTriple
import Canon.Lemmas.RefinedNotions.OpenBookClass.SubordinateCircles
import Canon.Lemmas.RefinedNotions.OpenBookClass.TwistDiscs
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Proofs.TwistSurfaceExists

/-!
# The two-handle of a twist

Let the twist of an annulus be removed from an open book.  The given manifold is then a surgery on
the new one, along the core of the annulus.  Both books have contact diagrams on one surface with
the same lower circles.  For small slopes these circles and the two families of upper circles are a
triple of the two-handle of this surgery, read backwards.

## Main results

* `RefinedNotions.OpenBookClass.exists_twistHandle`
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X X' : BasedThreeManifold} {n : ℕ} {L : Knot.Link (𝓡 3) X.carrier n} {T : Knot.Tube L}
  {ρ : X.carrier → ℂ} {H : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
  {L' : Knot.Link (𝓡 3) X'.carrier n} {T' : Knot.Tube L'} {ρ' : X'.carrier → ℂ}
  {H' : ℝ → X'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier} {A : ℂ → X.carrier} {ι : X.carrier → X'.carrier}
  {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {α' : (x : X'.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The triple of a twist is one of the two-handle of the core.** -/
theorem exists_twistHandle (h : IsTurnedBook X.orientation T ρ H)
    (hA : IsTwistAnnulus X.orientation L ρ A) (h' : IsTurnedBook X'.orientation T' ρ' H')
    (hU : IsUntwisted X.orientation T ρ H X'.orientation T' ρ' H' A ι)
    (hα : IsSupportingOpenBook X.orientation α L ρ)
    (hα' : IsSupportingOpenBook X'.orientation α' L' ρ') (hι : ι X.basepoint = X'.basepoint)
    (hL : X.basepoint ∉ L.carrier) (hρ : ρ X.basepoint = -1)
    (hwA : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → A z ≠ X.basepoint) :
    ∃ (K : Knot.Link (𝓡 3) X'.carrier 1) (P : Knot.Tube K) (E : DualTube X' X (backTurn P))
      (V : Knot.Tube E.knot), (∀ p, V 0 p ∈ sweep H A '' (Ioo (-π) 0 ×ˢ ring)) ∧
      (∀ p, E.tube 0 p ∈ V.closedTube) ∧ (∀ q ∉ V.closedTube, E.toBase q = ι q) ∧
      P.PreservesOrientation X'.orientation ∧
      (∀ t, K 0 t = H' (-(π / 2)) (ι (A (3 / 2 * Circle.exp t)))) ∧
      (∀ t w, ρ' (P 0 (t, w)) = Complex.I *
        Complex.exp (Complex.I * (Knot.radialShrink 1 (2 * Knot.radialShrink 1 w)).re)) ∧
      ∃ (d : ℕ) (i₀ : Fin d) (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
        (_ : RiemannSurface S) (_ : Nonempty S) (a : Fin d → Circle → S) (G : Fin d → ℝ × ℝ → S)
        (B : ℝ × ℝ → S) (Q : Set S) (κ : ℝ) (z : S) (θ : S → X.carrier)
        (hS : IsTwistSurface a G B Q i₀ κ z)
        (hb : IsContactPair X.orientation α θ {q | q ∈ ⋃ i, range (L i) ∨ (ρ q).im ≤ 0}
          {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im} a (levelCircles G κ) z
          fun i => G i (crossAngle κ 0 0, κ)), θ z = X.basepoint ∧
        E.toBase '' {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im}ᶜ =
          {q | q ∈ ⋃ i, range (L' i) ∨ 0 ≤ (ρ' q).im}ᶜ ∧
        ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ k ∈ Ioo (-ε₀) ε₀, ∃ (hs : IsSlowTwist G B i₀ κ ε k)
          (hc : IsContactPair X'.orientation α' (E.toBase ∘ θ)
            {q | q ∈ ⋃ i, range (L' i) ∨ (ρ' q).im ≤ 0}
            {q | q ∈ ⋃ i, range (L' i) ∨ 0 ≤ (ρ' q).im} a (slowCircles G B i₀ κ ε k) z
            fun i => G i (crossAngle κ ε k, slowHeight κ ε k (crossAngle κ ε k))),
          ∀ hoff : ∀ i ≠ i₀, G i (-Real.arccos k, κ) ∉ circleSet a,
            IsTurnedTriple E (twistTriple hS hs hoff hb.isDiagram hc.isDiagram)
                {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im}ᶜ θ ∧
              MOV.IsSide (M := (reversed X).toClosed) {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im}ᶜ ∧
              MOV.IsSide (M := (reversed X').toClosed)
                (E.toBase '' {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im}ᶜ) ∧
              HasSubordinatePosition (slowCircles G B i₀ κ ε k) (levelCircles G κ) z 1 ∧
              TurnedTwoHandleTriple.IsDualCore
                (E.toBase '' {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im}ᶜ)ᶜ
                (fun i => E.toBase ∘ θ ∘ slowCircles G B i₀ κ ε k i) (range (K.reverse 0)) := by
  have hsweep : ∀ q ∈ sweep H A '' (Ioo (-π) 0 ×ˢ ring), q ∉ L.carrier ∧ 0 < (ρ q).im := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨hA.sweep_notMem h.isPageTurn hp.2, ?_⟩
    rw [hA.angle_sweep h.isPageTurn hp.2, Complex.neg_im, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im, ← Real.sin_neg]
    exact Real.sin_pos_of_pos_of_lt_pi (neg_pos.2 hp.1.2) (neg_lt.1 hp.1.1)
  obtain ⟨K, C, E, V, hV, hE, hEι, ho, hK, hC⟩ := exists_coreDual h hA h' hU hι fun hq => by
    have h1 := (hsweep _ hq).2
    rw [hρ] at h1
    simp at h1
  obtain ⟨d, F, δ, P, c, i₀, e, hF, hP, ⟨g, hd, hg⟩, hs, hw⟩ := exists_twistArcBasis_notMem hα.1
    h.preservesOrientation
    (fun x hx => ⟨h.contMDiffAt_angle x hx, h.norm_angle x hx, h.mfderiv_angle_ne_zero hx⟩)
    h.angle_tube hA hL hwA
  obtain ⟨S, _, _, _, _, a, G, B, Q, κ, z, θ, hS, hz, hband, hb, ε₀, hε₀, hc⟩ :=
    exists_isTwistSurface h hA h' hU hα hα' hF hP hd hg hs ⟨⟨hρ, hL⟩, hw⟩
  obtain ⟨ε₁, hε₁, hne⟩ := hS.exists_forall_ne
  have hVs : ∀ q ∈ V.closedTube, q ∉ L.carrier ∧ 0 < (ρ q).im := fun q hq => by
    obtain ⟨p, -, rfl⟩ := V.mem_closedTube_iff_one.1 hq
    exact hsweep _ (hV p)
  have hθ : ∀ x, E.toBase (θ x) = ι (θ x) := fun x => hEι _ fun hq => by
    obtain ⟨h1, h2⟩ := hVs _ hq
    have h3 := (hb.isDiagram.complexStructure.range_eq.subset (mem_range_self x)).1
    exact h3.elim h1 fun h3 => h2.not_ge h3
  have hH : E.toBase '' {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im}ᶜ =
      {q | q ∈ ⋃ i, range (L' i) ∨ 0 ≤ (ρ' q).im}ᶜ := by
    have h1 : ∀ q, ι q ∈ {q | q ∈ ⋃ i, range (L' i) ∨ 0 ≤ (ρ' q).im}ᶜ ↔
        q ∈ {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im}ᶜ := fun q =>
      not_congr (or_congr hU.mem_carrier_iff (by rw [hU.angle_apply]))
    have h2 : ∀ q ∈ {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im}ᶜ, E.toBase q = ι q := fun q hq =>
      hEι q fun hq' => hq (Or.inr (hVs q hq').2.le)
    rw [image_congr h2]
    ext y
    obtain ⟨q, rfl⟩ := hU.bijective.2 y
    rw [hU.bijective.1.mem_set_image, h1]
  refine ⟨K, C, E, V, hV, hE, hEι, ho, hK, hC, d, i₀, S, _, _, _, ‹_›, a, G, B, Q, κ, z, θ, hS, hb,
    hz, hH, min (min ε₀ ε₁) (1 / 16), lt_min (lt_min hε₀ hε₁) (by norm_num), fun ε hε k hk => ?_⟩
  have hle : min (min ε₀ ε₁) (1 / 16) ≤ ε₀ ∧ min (min ε₀ ε₁) (1 / 16) ≤ ε₁ ∧
      min (min ε₀ ε₁) (1 / 16) ≤ 1 / 16 := ⟨(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hsub : ∀ {r : ℝ}, min (min ε₀ ε₁) (1 / 16) ≤ r → ε ∈ Ioo 0 r ∧ k ∈ Ioo (-r) r :=
    fun {r} hr => ⟨⟨hε.1, hε.2.trans_le hr⟩, (neg_le_neg hr).trans_lt hk.1, hk.2.trans_le hr⟩
  have hs' : IsSlowTwist G B i₀ κ ε k :=
    ⟨(hsub hle.2.2).1, (hsub hle.2.2).2, hne ε (hsub hle.2.1).1 k (hsub hle.2.1).2⟩
  have hc' := hc ε (hsub hle.1).1 k (hsub hle.1).2
  rw [← show E.toBase ∘ θ = ι ∘ θ from funext hθ] at hc'
  refine ⟨hs', hc', fun hoff => ?_⟩
  obtain ⟨h1, h2, h3⟩ := isTurnedTriple_twistTriple E (fun _ => rfl) hH
    (disjoint_left.2 fun q hq hq' => by
      obtain ⟨p, -, rfl⟩ := E.tube.mem_closedTube_iff_one.1 hq
      exact hq'.elim (hVs _ (hE p)).1 (hVs _ (hE p)).2.not_ge)
    hS hs' hoff hb.isDiagram hc'.isDiagram
  refine ⟨h1, h2, h3, hasSubordinatePosition hS hs', ?_⟩
  rw [hH, compl_compl]
  exact isDualCore_slow h hA h' hU hF hs (κ := κ) (ε := ε) (k := k) (fun i t => by
    rw [comp_apply, comp_apply, hθ, hS.slow_exp, hband]) fun t => hK (-t)

end RefinedNotions.OpenBookClass

end
