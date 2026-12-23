/-
The lines in a slide at rest.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugAtRest
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidePlugLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticPlugStarts
import Canon.Lemmas.SeibergWitten.VortexEnd.StaticNear

/-!
# Lines in a slide at rest

A slide moves the fields of a plug slowly. At each place of the slide there is a surface at rest,
and there are monopoles near it. They belong to a line of the plug that does not move. The bounds of
its strip are chosen before the barriers.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_stillLine_slide`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The lines in a slide at rest**: near a surface which does not move there is a line of the plug
that does not move, with monopoles. The bounds of its strip are chosen before the barriers. -/
theorem exists_holds_stillLine_slide {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
    {E : AnalyticDiagram o} {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
    (hD : IsPlugDiagram E.upper E.lower c T) {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {w : ℝ} (hw : 0 < w) {A : ℕ → Set Y}
    {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀) {ε₁ : ℝ}
    (hfine : (F 0).IsFine ε₁) (x : E.Generator)
    {x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x.1)
    (j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) (S : ℝ → Slide) :
    ∃ δ₂ > 0, ∃ η₂ > 0, ∀ δ₁ ∈ Ioc 0 δ₂, ∀ η₁ ∈ Ioc 0 η₂, ∃ k₀ : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ,
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), k₀ n { s with bound := K } = k₀ n s) ∧
      HoldsWithScale F w A P ν ε δ fun {n d _ μ _} s η N => N.IsFitting m → ∀ G, N.IsStill η x' G →
        -- the slide
        ∀ (Θ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) (K : ℝ → ExactField (-o)), N.IsSlide j (S d) Θ K →
        ∀ μ₁, (∀ t ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (K t) L μ₁) →
        ∀ s₁ ∈ Icc (0 : ℝ) 1, N.IsStillAt j (S d) K x.1 x' G s₁ →
        (∀ t ∈ Icc (0 : ℝ) 1, ∃ c > 0, ∀ y, c ≤ 1 +
          N.exchangeUnit (N.inFrame (K t)).field y ⬝ᵥ N.exchangeUnit (K t).field y) →
        let f (p : ℂ × ℝ) : Y := N.neck j (p.1 + (S d).curve (0, p.2), p.2)
        ∀ (Z : ℝ → Y → Fin 3 → ℝ) (ζ : ℝ) (Γ : ℝ → ℝ → ExactField (-o)), ζ ∈ Ioc 0 (1 / 4) →
          MapsTo f (lineBox (S d).first (S d).last ζ) (N.handle j).target →
          IsSlidingLine K Θ Z f (S d).first (S d).last ζ →
          IsSpeedFamily K Θ Z f (S d).first (S d).last ζ Γ → ∀ t ∈ Icc (0 : ℝ) 1, ∀ {k : ℕ}, k < T →
        -- the surface
        let e := (K 0).isFrame
        let u (y : Y) := (K 0).vector (m y) y
        ∀ R : N.SolvableSurface e u (K t) (K t) k k 0 δ₁ η₁,
          R.IsSliding Γ Θ (fun _ => t) s₁ x.1 x' s.bound → R.HasRoom s →
          (∀ t', R.unit t' = R.unit 0 ∧ R.length t' = R.length 0 ∧ R.σ t' = R.σ 0) →
          ∃ Z : StripSize (E.genus + 1 - 1), N.IsStripSize s Z ∧ (Z.K ≤ k₀ n s ∧ Z.κ ≤ k₀ n s ∧
            Z.A ≤ k₀ n s ∧ Z.inner ≤ k₀ n s ∧ Z.ends ≤ k₀ n s ∧ Z.exchange ≤ k₀ n s) ∧
            -- the line
            ∃ Λ : N.PlugLine s Z vortexProfile e u, Λ.IsStill ∧
              (Λ.surface.field 0).field = (K t).field ∧ IsNearExplicit e u (K t).field
                (Λ.start.A · 0) (Λ.start.φ · 0) (fun ρ => Λ.monopole (ρ ^ 2) 0) ∧
              (∃ C, ∀ᶠ r in atTop, FurtherProofs.MonopoleKnot.IsMonopole e u
                  (fun _ => (r • (K t).field, 0)) (Λ.monopole r 0) ∧
                (F n).HasLabel m ε₁ x.1 k ((Λ.monopole r 0).1, (√r)⁻¹ • (Λ.monopole r 0).2) ∧
                ∫ q, ‖starCurvature e u (Λ.monopole r 0).1 q‖ ∂frameVolume (K 0).frame ≤ C) ∧
              (∀ q ∈ HeegaardFloer.strip,
                Λ.curve.S q = Ω.restPotential (ε n * δ n) (ε n) μ x q.1) ∧
              ∃ ξ h, N.IsStillCurve s (K t) x.1 (Ω.restFrame (ε n * δ n) x) ξ h Λ.curve := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hx : x.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) := ⟨x.2.2, x.2.1⟩
  obtain ⟨η₂, hη₂, b, hb, hC⟩ := exists_holds_isPlugCurve_slide hD hF hwind hw hA Ω hm hm1 x hx' j S
  obtain ⟨δ₃, hδ₃, η₃, hη₃, hS⟩ := AlignedField.SolvableSurface.exists_isStatic_isPlugStart (M := Y)
    (o := -o) (ι := E.inclusion) (L := L) hD
    (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec
  -- the sizes
  let k₀ (n : ℕ) {d : ℝ} (s : FineScale w d) : ℕ :=
    ⌈max (b n s).K (max (b n s).κ (max (b n s).A (max (b n s).inner (max (b n s).ends
      (b n s).exchange))))⌉₊
  have hsize : HoldsWithScale F w A P ν ε δ fun {_ _ H _ _} s _ _ =>
      s.handle.IsRaised H s.left s.right ∧ 156 ≤ s.room ∧ 1 / 4 < s.handle.tubeWidth := by
    exact .of_isFlat ⟨156, 0, 1, one_pos, fun l d H a₀ a₁ b₁ hl _ hH hw _ => .of_forall fun n =>
      .of_forall fun K => .of_forall fun α H' hH' _ => .of_forall fun B => .of_forall fun η =>
        .of_forall fun μ N _ => ⟨hH', hl, by norm_num [hw]⟩⟩
  refine ⟨δ₃, hδ₃, min η₂ η₃, lt_min hη₂ hη₃, fun δ₁ hδ₁ η₁ hη₁ => ⟨k₀, fun n d s K => by
    simp only [k₀, hb n s K], ((hC.and hsize).and
      (hA.holds_sizes hF hD hwind (e := 1 / 4) (by norm_num)).holdsWithScale).mono ?_⟩⟩
  rintro n d H μ B s η N ⟨⟨⟨Z, hZ, hZb, hC⟩, hraised, hroom', hwidth⟩, hd, hB, hμ, -, -, -, -, hAi⟩
    hfit G hG Θ K hK μ₁ hKv s₁ hs₁ hKG hKN f Z₀ ζ Γ hζ hf hZ₀ hΓ t ht k hk e u R hR hroom hst
  have hB0 : H.radius 0 < B := by
    linarith [H.strictMono_radius.monotone (by linarith : 0 ≤ d + 1)]
  have hright : s.right + s.room ≤ B := by
    have h1 := s.hasLongRay.add_le_tubeLength
    rw [← hraised.tubeLength_eq] at h1
    linarith [H.tubeLength_le_core, H.le_radius 0 le_rfl]
  have hdir : direction (K 0).isFrame (fun y => (K 0).vector (m y) y) = m :=
    ExactField.direction_eq hm1
  have hRG : R.field = fun _ => K t := funext fun t' => by
    rw [hR.field_eq, deriv_const, hΓ.eq_static]
  obtain ⟨κ, hκ, hC⟩ := hC G hG Θ K hK s₁ hs₁ hKG hKN Z₀ ζ Γ hζ hf hZ₀ hΓ
  obtain ⟨hRs, -, θ, p, hp, hC⟩ := hC (fun _ => t) contDiff_const
    (fun _ => ⟨ht, by simp [hκ.le], by simp [hκ.le]⟩) R (hη₁.2.trans (min_le_left _ _)) hR hroom
  -- the monopoles
  obtain ⟨x₁, D, hx₁, Λ₀, hΛ₀, ⟨r, hr⟩, -, hp, hτ⟩ := hS R hδ₁.2 (hη₁.2.trans (min_le_right _ _))
    hRG hst hroom hraised hroom' hwidth hright hB0 hw hμ.1 (hA.pos_left n)
    (hAi.mono_right subset_union_right) (hdir ▸ hfit) hRs.frame_eq ((K 0).vector_ne_zero hm1)
    ((K 0).contMDiff_vector_comp hm) ((hF.isFine_iff n).2 hfine) (hK.frame_eq t) rfl
    ⟨_, _, hKv t ht⟩ hx (hR.exists_isLabelSection (1, K t) (.inr rfl))
    (p := fun l ε' S r K τ => p l ε' S r K τ ∧ τ ≤ 1 / 2048) (by
      filter_upwards [hp] with l hp
      filter_upwards [hp] with ε' hp
      filter_upwards [hp] with S hp
      filter_upwards [hp] with r hp K
      filter_upwards [hp K, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2048)] with τ hp hτ
      exact ⟨hp, hτ.2⟩)
  rw [hdir] at hx₁
  let Λ := Λ₀.mono (pairBound_le_lineBound Y _ _)
  have hΛ : Λ.IsStatic := { hΛ₀ with }
  -- the curve
  obtain ⟨X, hX, hXZ, hXS, hclass, hline, -, hXc⟩ := hC Λ hr hp
  obtain ⟨h1, h2, h3⟩ := hXc (fun _ => rfl) (fun t => (hst t).1) hΛ
  have hline' : X.HasLine (K 0).isFrame (fun y => (K 0).vector (m y) y) Z vortexProfile (fun _ => θ)
      (m := 0) (n := 0) nofun (fun _ i => clockField (K 0).isFrame (R.weight i) (R.test i)) Λ.A Λ.φ
      fun ρ _ => x₁ (ρ ^ 2) := by
    convert hline using 2
  refine ⟨Z, hZ, ?_, AlignedField.SolvableSurface.plugLine hRs hr hX hclass hline',
    AlignedField.SolvableSurface.isStill_plugLine hRs hr hX hclass hline' (fun _ => by
      simp only [hRG]) hΛ hXZ ⟨h1, h2⟩, congrArg ExactField.field (congrFun hRG 0), ?_, ⟨D, hx₁⟩,
    hXS, h3⟩
  · rw [hZb]
    have h1 := Nat.le_ceil (max (b n s).K (max (b n s).κ (max (b n s).A (max (b n s).inner
      (max (b n s).ends (b n s).exchange)))))
    simpa only [max_le_iff] using h1
  · exact hΛ.isNearExplicit hτ fun r t => congrArg (r • ·) (funext fun y => by
      rw [hRG]
      simp [stoppedField])

end SeibergWitten.HeegaardPlug
