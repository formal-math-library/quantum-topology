/-
The lines of slow slides are lines of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LargerLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlainWalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugStarts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortOrbitTube
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidePlugLines
import Canon.Lemmas.SeibergWitten.VortexSurface.LargerEnds

/-!
# The lines of slow slides in a plug

While the field of a plug slides slowly in a neck, there are monopoles near the moving lines, with
wide curves. So these lines can be compared with those of another copy of the plug. Before and after
the slide the curves are those of lines at rest.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_plugLine_slide`: **the lines of slow slides**.
-/

open Filter FloerAnalysis HeegaardFloer Manifold Set SymmetricProductSpace
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L w δ₀ : ℝ} {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}
  {m : Y → Fin 3 → ℝ}

/-- **The lines of a slow slide** are lines of the plug, for strips with all large bounds. Before
and after the slide their curves are those of lines at rest. -/
theorem exists_holds_plugLine_slide (hD : IsPlugDiagram E.upper E.lower c T) (hF : IsThinning F)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) (hw : 0 < w)
    (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀)
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) (x : E.Generator)
    {x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x.1)
    (j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) (S : ℝ → Slide) :
    ∃ δ₂ > 0, ∃ η₂ > 0, ∀ {ε₁ : ℝ}, (F 0).IsFine ε₁ → ∀ δ₁ ∈ Ioc 0 δ₂, ∀ η₁ ∈ Ioc 0 η₂,
      ∃ k₀ : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ,
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), k₀ n { s with bound := K } = k₀ n s) ∧
      HoldsWithScale F w A P ν ε δ fun {n d H μ _} s η N => N.IsFitting m → ∀ G, N.IsStill η x' G →
        ∀ (Θ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) (K : ℝ → ExactField (-o)), N.IsSlide j (S d) Θ K →
        ∀ μ₁, (∀ t ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (K t) L μ₁) →
        ∀ s₁ ∈ Icc (0 : ℝ) 1, N.IsStillAt j (S d) K x.1 x' G s₁ →
        (∀ t ∈ Icc (0 : ℝ) 1, ∃ c > 0, ∀ y, c ≤ 1 +
          N.exchangeUnit (N.inFrame (K t)).field y ⬝ᵥ N.exchangeUnit (K t).field y) →
        let f (p : ℂ × ℝ) : Y := N.neck j (p.1 + (S d).curve (0, p.2), p.2)
        ∀ (Z : ℝ → Y → Fin 3 → ℝ) (ζ : ℝ) (Γ : ℝ → ℝ → ExactField (-o)), ζ ∈ Ioc 0 (1 / 4) →
          MapsTo f (lineBox (S d).first (S d).last ζ) (N.handle j).target →
          IsSlidingLine K Θ Z f (S d).first (S d).last ζ →
          IsSpeedFamily K Θ Z f (S d).first (S d).last ζ Γ →
        let e := (K 0).isFrame
        let u (y : Y) := (K 0).vector (m y) y
        ∀ k : ℕ, k < T → ∃ κ > 0, ∀ (c' : ℝ → ℝ) (t₁ t₂ : ℝ), ContDiff ℝ ∞ c' →
          (∀ᶠ t in atBot, c' t = t₁) → (∀ᶠ t in atTop, c' t = t₂) →
          (∀ t, c' t ∈ Icc 0 1 ∧ |deriv c' t| ≤ κ ∧ |deriv (deriv c') t| ≤ κ) →
        ∀ R : N.SolvableSurface e u (K t₁) (K t₂) k k 0 δ₁ η₁,
          R.IsSliding Γ Θ c' s₁ x.1 x' s.bound → R.HasRoom s →
        (∀ j, ∀ y ∈ Ioc (N.rayPlace s s.strip j - 4 * μ) (N.axisPlace 0 j),
          Function.Injective ((s.axis (-o) E.inclusion E.upper E.lower c T L j).frame H
            ((N.delay j + (1 - 2 * ε n) * y) / μ))) ∧
        ∃ x₁ x₂ z, R.AreLines x.1 x.1 ε₁ x₁ x₂ z ∧
          ∀ {Z : StripSize (E.genus + 1 - 1)}, N.IsStripSize s Z →
            Z.toStripBounds.IsAtLeast (k₀ n s) →
          ∃ Λ : N.PlugLine s Z vortexProfile e u, Λ.monopole = z ∧ Λ.n = 0 ∧ Λ.l = 0 ∧
            Λ.surface.field = R.field ∧ Λ.curve.Z = ∅ ∧ (∀ q ∈ HeegaardFloer.strip,
              Λ.curve.S q = Ω.restPotential (ε n * δ n) (ε n) μ x q.1) ∧
            ∀ ς ∈ ({-1, 1} : Set ℝ), ∃ X, Λ.curve.IsEnd e u Z ς X ∧ N.HasPlainWalls s Z e u X ∧
              (∀ q ∈ HeegaardFloer.strip, X.S q = Ω.restPotential (ε n * δ n) (ε n) μ x q.1) ∧
              ∃ ξ h, N.IsStillCurve s (K (if ς = 1 then t₂ else t₁)) x.1
                (Ω.restFrame (ε n * δ n) x) ξ h X := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hx : x.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) := ⟨x.2.2, x.2.1⟩
  have hf : IsProfile (1 / 2) vortexProfile :=
    (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec
  obtain ⟨η₂, hη₂, b, hb, hC⟩ := exists_holds_isPlugCurve_slide hD hF hwind hw hA Ω hm hm1 x hx' j S
  obtain ⟨δ₃, hδ₃, η₃, hη₃, hS⟩ := AlignedField.SolvableSurface.exists_isPlugStart (M := Y)
    (o := -o) (ι := E.inclusion) (L := L) hD hf
  let k₀ (n : ℕ) {d : ℝ} (s : FineScale w d) : ℕ :=
    ⌈max (b n s).K (max (b n s).κ (max (b n s).A (max (b n s).inner (max (b n s).ends
      (b n s).exchange))))⌉₊
  have hsizes : HoldsWithScale F w A P ν ε δ fun {n d H μ B} s _ _ =>
      s.handle.IsRaised H s.left s.right ∧ 156 ≤ s.room ∧ s.handle.tubeWidth = 1 / 2 ∧
        H.radius 0 < B ∧ 0 < μ ∧ Disjoint (A n) ((F n).short.image (F n).short.radius) := by
    refine .of_isFlat ⟨156, 0, 1, one_pos, fun _ _ _ _ _ _ hl _ _ hw _ => ?_⟩
    filter_upwards [hA.eventually_disjoint_short hF hwind] with n hn
    refine .of_forall fun _ => .of_forall fun _ H' hH' _ => ?_
    filter_upwards [eventually_gt_atTop (H'.radius 0)] with B hB
    refine .of_forall fun _ => ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ N _
    exact ⟨hH', hl, hw, hB, hμ, hn⟩
  refine ⟨δ₃, hδ₃, min η₂ η₃, lt_min hη₂ hη₃, fun {ε₁} hfine δ₁ hδ₁ η₁ hη₁ => ⟨k₀, fun n d s K => by
    simp only [k₀, hb n s K], (hC.and hsizes).mono ?_⟩⟩
  rintro n d H μ B s η N ⟨⟨Z, hZ, hZb, hC⟩, hH, hroom, hwidth, hB, hμ, hAs⟩ hfit G hG Θ K hK μ₁ hKv
    s₁ hs₁ hKG hKN f Z₀ ζ Γ hζ hf hZ₀ hΓ e u k hk
  have hright : s.right + s.room ≤ B := by
    linarith [s.hasLongRay.add_le_tubeLength, hH.tubeLength_eq, H.tubeLength_le_core,
      H.le_radius 0 le_rfl]
  have hdir : direction (K 0).isFrame (fun y => (K 0).vector (m y) y) = m :=
    ExactField.direction_eq hm1
  obtain ⟨κ, hκ, hC⟩ := hC G hG Θ K hK s₁ hs₁ hKG hKN Z₀ ζ Γ hζ hf hZ₀ hΓ
  refine ⟨κ, hκ, fun c' t₁ t₂ hc' hc₁ hc₂ hcκ R hR hRs => ?_⟩
  have ht (t : ℝ) (h : ∃ t', c' t' = t) : t ∈ Icc (0 : ℝ) 1 := h.elim fun t' h => h ▸ (hcκ t').1
  have ht₁ := ht t₁ hc₁.exists
  have ht₂ := ht t₂ hc₂.exists
  obtain ⟨hRp, haxis, θ, p, hp, hC⟩ := hC c' hc' hcκ R (hη₁.2.trans (min_le_left _ _)) hR hRs
  obtain ⟨x₁, x₂, z, hz, Λ₀, ⟨r, hr⟩, -, hΛp⟩ := hS R hδ₁.2 (hη₁.2.trans (min_le_right _ _)) hRs hH
    hroom (by rw [hwidth]; norm_num) hright hB hw hμ (hA.pos_left n) hAs (hdir ▸ hfit)
    hRp.frame_eq hR.nonempty_surface hR.surface_subset ((K 0).vector_ne_zero hm1)
    ((K 0).contMDiff_vector_comp hm) ((hF.isFine_iff n).2 hfine) (G₁' := K t₁) (G₂' := K t₂)
    ⟨hK.frame_eq t₁, rfl⟩ ⟨hK.frame_eq t₂, rfl⟩ (x := x.1) (y := x.1) (by
      rintro p (rfl | rfl)
      exacts [⟨⟨_, _, hKv t₁ ht₁⟩, hx, hR.exists_isLabelSection (-1, K t₁) (.inl rfl)⟩,
        ⟨⟨_, _, hKv t₂ ht₂⟩, hx, hR.exists_isLabelSection (1, K t₂) (.inr rfl)⟩]) hp
  refine ⟨haxis, x₁, x₂, z, hz, fun {Z'} hZ' hZk => ?_⟩
  set Λ := Λ₀.mono (pairBound_le_lineBound Y (E.genus + 1 - 1) vortexProfile)
  obtain ⟨X, hX, hXZ, hXS, hclass, hline, hends, -⟩ := hC _ hr hΛp
  have hline' : X.HasLine (K 0).isFrame (fun y => (K 0).vector (m y) y) Z vortexProfile (fun _ => θ)
      (m := 0) (n := 0) nofun (fun _ i => clockField (K 0).isFrame (R.weight i) (R.test i)) Λ.A Λ.φ
      fun ρ => z (ρ ^ 2) := by
    convert hline using 2
  -- larger bounds
  obtain ⟨B', rfl⟩ := hZ.exists_eq hZ'
  have hℓ : B'.ℓ = Z.ℓ := hZ'.ℓ_eq.trans hZ.ℓ_eq.symm
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ : Z.K ≤ B'.K ∧ Z.κ ≤ B'.κ ∧ Z.A ≤ B'.A ∧ Z.inner ≤ B'.inner ∧
      Z.ends ≤ B'.ends ∧ Z.exchange ≤ B'.exchange := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := by simpa only [max_le_iff] using Nat.le_ceil (max (b n s).K
      (max (b n s).κ (max (b n s).A (max (b n s).inner (max (b n s).ends (b n s).exchange)))))
    obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hZk
    rw [hZb]
    exact ⟨h1.trans h1', h2.trans h2', h3.trans h3', h4.trans h4', h5.trans h5', h6.trans h6'⟩
  refine ⟨(AlignedField.SolvableSurface.plugLine hRp hr hX hclass hline').withBounds B' h1 h2 h3 hℓ
    h4 h5 h6, rfl, rfl, rfl, rfl, hXZ, hXS, fun ς hς => ?_⟩
  obtain ⟨X₀, hX₀, hray₀, hXS₀, hX₀'⟩ := hends ς hς (if ς = 1 then t₂ else t₁) (by
    obtain rfl | rfl := hς
    · rw [if_neg (by norm_num)]
      simpa using tendsto_neg_atTop_atBot.eventually hc₁
    · simpa using hc₂)
  exact ⟨X₀, hX₀.mono h1 h2 h3 hℓ, ⟨hray₀.lift_smul, hray₀.wall_eq⟩, hXS₀, hX₀'⟩

end SeibergWitten.HeegaardPlug
