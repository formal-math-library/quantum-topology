/-
The lines of slow slides, with their curves.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugAtRest
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideLinearClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidePlugCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillGuide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillSlideEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripNumbers

/-!
# The lines of slow slides are fit for an exchange

While the field of a plug slides in a neck, its lines move. If the slide is slow, then the lines
near their surface have wide curves, and they can be exchanged for those of another field.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_isPlugCurve_slide`: **the lines of slow slides**.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexEnd SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open scoped BoundedContinuousFunction ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L w δ₀ : ℝ} {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}
  {m : Y → Fin 3 → ℝ}

/-- **The lines of a slow slide are fit for an exchange**, with their wide curves and the static
curves at their ends. If the clock rests, then the curve consists of lines at rest. -/
theorem exists_holds_isPlugCurve_slide (hD : IsPlugDiagram E.upper E.lower c T) (hF : IsThinning F)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) (hw : 0 < w)
    (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀)
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) (x : E.Generator)
    {x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x.1)
    (j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) (S : ℝ → Slide) :
    ∃ η₀ > 0, ∃ b : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds,
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (M : ℝ), b n { s with bound := M } = b n s) ∧
    HoldsWithScale F w A P ν ε δ fun {n d H μ _} s η N =>
      ∃ Z : StripSize (E.genus + 1 - 1), N.IsStripSize s Z ∧ Z.toStripBounds = b n s ∧
      ∀ G, N.IsStill η x' G → ∀ (Θ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) (K : ℝ → ExactField (-o)),
        N.IsSlide j (S d) Θ K → ∀ s₁ ∈ Icc (0 : ℝ) 1, N.IsStillAt j (S d) K x.1 x' G s₁ →
        (∀ t ∈ Icc (0 : ℝ) 1, ∃ c > 0, ∀ y,
          c ≤ 1 + N.exchangeUnit (N.inFrame (K t)).field y ⬝ᵥ N.exchangeUnit (K t).field y) →
        let f (p : ℂ × ℝ) : Y := N.neck j (p.1 + (S d).curve (0, p.2), p.2)
        ∀ (Z' : ℝ → Y → Fin 3 → ℝ) (ζ : ℝ) (Γ : ℝ → ℝ → ExactField (-o)), ζ ∈ Ioc 0 (1 / 4) →
          MapsTo f (lineBox (S d).first (S d).last ζ) (N.handle j).target →
          IsSlidingLine K Θ Z' f (S d).first (S d).last ζ →
          IsSpeedFamily K Θ Z' f (S d).first (S d).last ζ Γ →
        let e := (K 0).isFrame
        let u (y : Y) := (K 0).vector (m y) y
        ∃ κ > 0, ∀ c' : ℝ → ℝ, ContDiff ℝ ∞ c' →
          (∀ t, c' t ∈ Icc 0 1 ∧ |deriv c' t| ≤ κ ∧ |deriv (deriv c') t| ≤ κ) →
        ∀ {G₁ G₂ : ExactField (-o)} {k : ℕ} {δ₁ η₁ : ℝ}
          (R : N.SolvableSurface e u G₁ G₂ k k 0 δ₁ η₁), η₁ ≤ η₀ →
          R.IsSliding Γ Θ c' s₁ x.1 x' s.bound → R.HasRoom s →
        R.IsPlugSurface s ∧ (∀ j, ∀ y ∈ Ioc (N.rayPlace s s.strip j - 4 * μ) (N.axisPlace 0 j),
          Function.Injective ((s.axis (-o) E.inclusion E.upper E.lower c T L j).frame H
            ((N.delay j + (1 - 2 * ε n) * y) / μ))) ∧
        ∃ (θ : Y → ℝ) (p : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop),
          (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ K, ∀ᶠ τ in 𝓝[>] 0,
            p l ε' S r K τ) ∧
          ∀ {x₁ x₂ : ℝ → MonopoleFloer.Field Y} {z : ℝ → ℝ → MonopoleFloer.Field Y}
            (Λ : R.LineStart vortexProfile (lineBound Y (E.genus + 1 - 1)) x₁ x₂ z) {r : ℝ},
            R.IsPlugStart s r Λ → p Λ.l Λ.ε' Λ.S Λ.r Λ.K Λ.τ' →
            ∃ X : WideCurve Y (E.genus + 1 - 1), R.IsPlugCurve s Z Λ θ X ∧ X.Z = ∅ ∧
              (∀ q ∈ HeegaardFloer.strip, X.S q = Ω.restPotential (ε n * δ n) (ε n) μ x q.1) ∧
              Λ.HasClass Z θ (l := 0) nofun X ∧ X.HasLine e u Z vortexProfile (fun _ => θ) (m := 0)
                (n := 0) nofun (fun _ => nofun) Λ.A Λ.φ (fun ρ => z (ρ ^ 2)) ∧
              -- the ends
              (∀ ς ∈ ({-1, 1} : Set ℝ), ∀ t₀ : ℝ, (∀ᶠ t in atTop, c' (ς * t) = t₀) →
                ∃ X₀, X.IsEnd e u Z ς X₀ ∧ N.IsRayCurve s Z e u X₀ ∧ (∀ q ∈ HeegaardFloer.strip,
                    X₀.S q = Ω.restPotential (ε n * δ n) (ε n) μ x q.1) ∧
                  ∃ ξ h, N.IsStillCurve s (K t₀) x.1 (Ω.restFrame (ε n * δ n) x) ξ h X₀) ∧
              -- lines at rest
              ((∀ t, c' t = c' 0) → (∀ t, R.unit t = R.unit 0) → Λ.IsStatic → X.IsStatic Z.c ∧
                (∀ t, X.stripTerm Z t = X.stripTerm Z 0) ∧
                ∃ ξ h, N.IsStillCurve s (K (c' 0)) x.1 (Ω.restFrame (ε n * δ n) x) ξ h X) := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hf : IsProfile (1 / 2) vortexProfile :=
    (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec
  have hx : x.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) := ⟨x.2.2, x.2.1⟩
  have hP (j) := And.intro (hA.isCollar j) (hA.isSqueeze j)
  obtain ⟨C₀, ε₁, η₀, hε₁, hη₀, hC₀, h1⟩ := exists_holds_hasLine_slide (M := Y) (o := -o)
    (ι := E.inclusion) (L := L) hD hf
  obtain ⟨C₂, hC₂, hlin⟩ := hA.exists_holds_isLinearClass_slide hF hD hw hx hx' j S hf
  obtain ⟨τ, v, hv⟩ := hD.exists_isCorner hA.pos hP hx hx'
  -- the frames over the pages
  have hpage (n : ℕ) : ∃ K₁ μ₁ : ℝ, 1 ≤ K₁ ∧ 0 < μ₁ ∧ (ε n * δ n ≤ 1 / 2 → ∀ μ ∈ Ioc 0 μ₁,
      ∀ ε' ∈ Ioc (0 : ℝ) (1 / 4),
      ∃ (G : ℝ → EuclideanSpace ℂ (Fin (E.genus + 1 - 1)) →L[ℝ]
          EuclideanSpace ℂ (Fin (E.genus + 1 - 1)))
        (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin (E.genus + 1 - 1)) →L[ℝ]
          EuclideanSpace ℂ (Fin (E.genus + 1 - 1))),
        IsPageFrame τ (fun i => conj (v i) / v i) (ε n * δ n / 6) K₁
          (fun i s => if s then (v i)⁻¹ else 1) G ∧
        ‖S‖ ≤ K₁ ∧ (∀ q ∈ HeegaardFloer.strip, S q = Ω.restPotential (ε n * δ n) ε' μ x q.1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t b, G s (S (s, t) b) = -(I • deriv G s b)) ∧
        (∃ k ≤ 1, ∃ w : SquarePaths (IntervalFunctions (E.genus + 1 - 1) 0 1) →L[ℝ] Fin k → ℝ,
          ‖w‖ ≤ K₁ ∧
          let T := clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S) w
          T.IsInvertible ∧ ∀ x, ‖x‖ ≤ K₁ * ‖T x‖) ∧
        ∀ i, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω E.Surface, ∀ (c : ℂ) (r : ℝ),
          closedBall c r ⊆ φ.target → x.1 ∈ onePoint φ c r (E.genus + 1 - 1) →
          P (.inl i) (x' (.inl i)) ∈ φ.source → ‖φ (P (.inl i) (x' (.inl i))) - c‖ < r →
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ b : EuclideanSpace ℂ (Fin (E.genus + 1 - 1)),
          let k := Sum.inr (α := Fin (E.genus + 1 - 1)) (τ i)
          fderiv ℝ (fun v => coordinate φ c r
              ((extChartAt 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) x.1).symm v))
            (extChartAt 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) x.1 x.1)
              (Ω.restFrame (ε n * δ n) x (discPlace ε' μ s).re b) =
          fderiv ℝ (fun y => φ (P k y)) (x' k) (collarFrame (ν k) (x' k) (G s b i))) := by
    by_cases h : ε n * δ n ≤ 1 / 2
    · obtain ⟨K₁, μ₁, hK₁, hμ₁, h2⟩ := Ω.exists_isPageFrame
        ⟨mul_pos (hA.pos_left n) (hA.pos_right n), h⟩ hw hA.pos hP hx' hv
      exact ⟨K₁, μ₁, hK₁, hμ₁, fun _ => h2⟩
    · exact ⟨1, 1, le_rfl, one_pos, fun h' => (h h').elim⟩
  choose K₁ μ₁ hK₁ hμ₁ hpage using hpage
  obtain ⟨K₀, K', hK₀, hK', h1⟩ := h1 hF hwind hw hA hx hx' hv j S hK₁
  -- the bounds of the strip
  let b (n : ℕ) {d : ℝ} (s : FineScale w d) : StripBounds :=
    { K := max (K₀ n s) 1
      κ := 3 * (max (K₀ n s) 1 / 2)
      A := K₁ n
      ℓ := ε n * δ n / 40
      inner := max (K₀ n s) 1
      ends := C₀ (max (K₀ n s) 1)
      exchange := max (8 * K' n s) (C₂ n s)
      K_pos := by positivity
      κ_pos := by positivity
      A_nonneg := zero_le_one.trans (hK₁ n)
      ℓ_pos := by
        have h1 := hA.pos_left n
        have h2 := hA.pos_right n
        positivity
      inner_nonneg := by positivity
      ends_nonneg := hC₀ _ (by positivity) }
  have hb (n : ℕ) {d : ℝ} (s : FineScale w d) (M : ℝ) : b n { s with bound := M } = b n s := by
    simp only [b, hK₀ n s M, hC₂ n s M]
  refine ⟨η₀, hη₀, b, hb, ?_⟩
  have hsmall : ∀ᶠ n in atTop, ε n * δ n ≤ 1 / 2 ∧ δ n ≤ δ₀ := by
    have h0 : Tendsto (fun n => ε n * δ n) atTop (𝓝 0) := by
      simpa using hA.tendsto.mul hA.tendsto_right
    exact (h0.eventually_le_const (by norm_num)).and hA.eventually_le
  refine (((h1 (B := b) fun n {d} s => ⟨hb n s, le_max_left _ _, rfl, rfl, rfl⟩).and
    (hA.holdsWithScale_strip (g := E.genus + 1 - 1) (t := fun n {d} _ => min (μ₁ n) (1 / 4))
      fun n {d} _ => lt_min (hμ₁ n) (by norm_num))).and
    (((hA.holds_exists_page_eq hF hD hw hx hx').holdsWithScale.and
      (hA.holds_isGuided_const hD hw one_pos one_pos (C := fun _ => ∑ j, |x' j|)
        fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _).holdsWithScale).and
      (HoldsForFineFields.of_eventually (Q := fun {n _ _ _ _} _ _ => ε n * δ n ≤ 1 / 2 ∧ δ n ≤ δ₀)
        (hsmall.mono fun _ h _ => h)).holdsWithScale)).and hlin |>.mono
          fun {n d H μ B'} s η N h => ?_
  obtain ⟨⟨⟨h1, hraised, hroom, hsb, hd, hμs, -⟩, ⟨⟨hd0, hμ0, hB, hεn, hpg, -, -⟩, K₂, hguid⟩, hn⟩,
    hlin⟩ := h
  obtain ⟨Z, hZb, hZ⟩ :=
    N.exists_isStripSize s hroom hsb hw hd (by linarith [hεn.2]) hμ0 (b n s) rfl
  obtain ⟨G₀, S₁, hG₀, hSA, hS, hGS, ⟨k₀, hk₀, w', hw', hinv, hbd⟩, hframe⟩ :=
    hpage n hn.1 μ ⟨hμ0, hμs.2.trans (min_le_left _ _)⟩ (ε n) ⟨hεn.1, hεn.2.le⟩
  have hZA : Z.A = K₁ n := congrArg StripBounds.A hZb
  have hZℓ : Z.ℓ = ε n * δ n / 40 := hZ.ℓ_eq
  have hεδ : 0 < ε n * δ n := mul_pos (hA.pos_left n) (hA.pos_right n)
  have hG₀' : IsPageFrame τ (fun i => conj (v i) / v i) (4 * Z.ℓ) (K₁ n)
      (fun i s => if s then (v i)⁻¹ else 1) G₀ :=
    { hG₀ with
      left := fun s hs => hG₀.left s (hs.trans (by linarith))
      right := fun s hs => hG₀.right s (hs.trans' (by linarith)) }
  -- where the curve can be exchanged with others
  have hr := s.hasLongRay
  have hcore := H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)
  have hlen := hr.add_le_tubeLength
  rw [← hraised.tubeLength_eq] at hlen
  have hrad : H.radius 0 ≤ H.radius (d + 1) := H.strictMono_radius.monotone (by linarith)
  obtain ⟨θ₀, hθ₀⟩ := N.exists_isEdgeFunction (x := (1 - 2 * ε n) * (Z.ℓ / 2))
    (r₁ := s.right + s.room / 4) (r₂ := s.right + s.room / 4 + 1) hD.lt hμ0 (hA.pos_right n)
    ⟨hεn.1, hεn.2.le⟩ (fun x hx hx2 => (hpg x hx hx2).1)
    (mul_pos (by linarith [hεn.2]) (half_pos Z.ℓ_pos)) (lt_add_one _)
    (by linarith [hr.one_le, hr.add_le, hr.lt]) (by linarith) (by linarith)
  obtain ⟨θ, hθ, hθ1⟩ := hθ₀.exists_eventually_eq_one
  refine ⟨Z, hZ, hZb, fun G hG Θ K hK s₁ hs₁ hstill hex Z' ζ Γ hζ hmaps hline hspeed => ?_⟩
  obtain ⟨κ₁, hκ₁, h1⟩ := h1 hZb hZ hθ hG₀' hGS (hSA.trans_eq hZA.symm) ⟨k₀, hk₀, w',
    hw'.trans_eq hZA.symm, hinv, fun x => (hbd x).trans_eq (by rw [hZA])⟩ G hG Θ K hK s₁ hs₁ hstill
    Z' ζ Γ hζ hline hspeed
  obtain ⟨-, -, hguid⟩ := hguid x.1 x' G hx (fun j => ⟨hx' j, Finset.single_le_sum
    (f := fun j => |x' j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)⟩) hG
  obtain ⟨κ₂, hκ₂, h2⟩ :=
    hK.exists_isPlugSurface hμ0 hB hguid hstill hζ rfl hmaps hline hspeed hex
  obtain ⟨κ₃, hκ₃, h3⟩ := hlin G hG Θ K hK s₁ hstill Z' ζ hζ hmaps hline Γ hspeed
  refine ⟨min κ₁ (min κ₂ κ₃), by positivity, fun c' hc hc' {G₁ G₂ k δ₁ η₁} R hη hR hroomR => ?_⟩
  have hcκ {κ : ℝ} (h : min κ₁ (min κ₂ κ₃) ≤ κ) (t : ℝ) :
      c' t ∈ Icc 0 1 ∧ |deriv c' t| ≤ κ ∧ |deriv (deriv c') t| ≤ κ :=
    ⟨(hc' t).1, (hc' t).2.1.trans h, (hc' t).2.2.trans h⟩
  have hle₂ : min κ₁ (min κ₂ κ₃) ≤ κ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hsurf : R.IsPlugSurface s :=
    h2 c' (fun t => ⟨(hcκ hle₂ t).1, (hcκ hle₂ t).2.1⟩) (by linarith) hR hroomR
  obtain ⟨F₁, E₁, B₁, m₁, c₁, A₁, A₁', Q, θ', p, hstrips, hfollow, ⟨O, hO, hθO, hOs⟩, -, hθ's,
    hθ'z, hp, h1⟩ := h1 c' hc (hcκ (min_le_left _ _)) R hR hroomR hη
      (ExactField.vector_ne_zero _ hm1)
      (ExactField.contMDiff_vector_comp _ hm)
  refine ⟨hsurf, fun j y hy => hstrips.injective_frame (by linarith [hεn.2]) hμ0 j hy, θ', p, hp,
    fun {x₁ x₂ z} Λ {r} hΛ hpΛ => ?_⟩
  obtain ⟨d₁, hd₁, X, hXZ, hXS, hXμ, hXv, hXΩ, hXσ, hXP, hXB, hXd, hXf, ⟨π₀, L₀, L₀', k', n₁, n₂,
    S₂, hXs⟩, hXc, hclass, hXline⟩ := h1 Λ hε₁ hpΛ
  have hE : 8 * K' n s ≤ Z.exchange := by
    rw [congrArg StripBounds.exchange hZb]
    exact le_max_left _ _
  have hE' : C₂ n s ≤ Z.exchange := by
    rw [congrArg StripBounds.exchange hZb]
    exact le_max_right _ _
  have hray : N.IsRayCurve s Z (K 0).isFrame (fun y => (K 0).vector (m y) y) X :=
    hstrips.isRayCurve hroom hw hd ⟨hεn.1.le, by linarith [hεn.2]⟩ hμ0 (by linarith)
      (s.isRaised_strip hraised).1 hZ (by linarith) hE hXs (fun _ => ⟨rfl, rfl⟩) hXv hXline.isWide
      hG₀' (hXS ▸ hGS)
  have hcurve : R.IsPlugCurve s Z Λ θ' X := by
    refine hR.isPlugCurve hK (by linarith) ?_ hraised ⟨hXv, hXσ, hXP, hXB, hXf, hXd ▸ hd₁⟩
      (by rw [hXd]; exact hXc) hray hO hθO hOs hθ1 fun ε₁ => ?_
    · linarith [H.strictMono_radius (show d < d + 1 by linarith)]
    · exact h3 hc (hcκ ((min_le_right _ _).trans (min_le_right _ _))) hR hroomR Λ hΛ.four_mul_lt hθ
        (by linarith) hθ's (fun y hy => hθ'z y (.inl hy)) (fun y hy => hθ'z y (.inr hy))
        (hθO.mono (subset_closure.trans hOs)) hZ hE' ε₁
  have hwindn : ∀ y ∈ (F n).short.image (F n).short.radius, ‖(F n).winding y‖ < 1 / 2 := by
    rw [(hF.short_eq n).1, hF.winding_eq n]
    rwa [show (F 0).short.image (F 0).short.radius = _ from
      image_congr fun p _ => ((hF.short_eq n).2 p).symm] at hwind
  have hZK : 4 * K₁ n ^ 2 * K' n s ^ 6 ≤ Z.K := by
    rw [congrArg StripBounds.K hZb]
    exact (hK' n s).2.trans (le_max_left _ _)
  have hZκ : 3 * (1 / 2) ≤ Z.κ := by
    rw [congrArg StripBounds.κ hZb]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_max_right _ _) zero_le_two)
      zero_le_three
  have hcol (j) : IsCollar (range (Sum.elim E.upper E.lower j)) w (δ n) (P j) :=
    (hA.isCollar j).mono hn.2
  have hpts (p : E.Surface) : p ∈ points x.1 ↔ ∃ i, P (.inl i) (x' (.inl i)) = p := by
    refine (hD.mem_points_iff hx hA.pos hA.isCollar hx' (.inl (j.elim id id)) p).trans
      ⟨?_, fun ⟨i, hi⟩ => ⟨.inl i, rfl, hi.symm⟩⟩
    rintro ⟨i | i, hi, hp⟩
    · exact ⟨i, hp.symm⟩
    · norm_num [zeroSign] at hi
  refine ⟨X, hcurve, hXZ, fun q hq => by rw [hXS, hS q hq], hclass, hXline, fun ς hς t₀ ht₀ => ?_,
    fun hc0 hunit hΛs => ?_⟩
  · -- the ends
    obtain ⟨ξ, l, hF'⟩ := hfollow t₀
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ht₀
    have hς' : ς = 1 ∨ ς = -1 := hς.symm
    have hςς : ς * ς = 1 := by rcases hς' with rfl | rfl <;> norm_num
    have hrest (t : ℝ) (ht : T₀ < t) : c' (ς * t) = t₀ ∧ deriv c' (ς * t) = 0 ∧
        deriv (deriv c') (ς * t) = 0 := by
      have h4 : c' =ᶠ[𝓝 (ς * t)] fun _ => t₀ := by
        have h5 : Continuous fun t => ς * t := by fun_prop
        have h6 : T₀ < ς * (ς * t) := by rwa [← mul_assoc, hςς, one_mul]
        filter_upwards [(isOpen_Ioi.preimage h5).mem_nhds h6] with t' ht'
        have h7 := hT₀ (ς * t') (le_of_lt ht')
        rwa [← mul_assoc, hςς, one_mul] at h7
      have h5 := h4.deriv
      simp only [deriv_const'] at h5
      exact ⟨h4.self_of_nhds, h5.self_of_nhds, by rw [h5.deriv_eq, deriv_const']⟩
    obtain ⟨X₀, h4, h5, h6, h7⟩ := hstrips.exists_isEnd_isStillCurve (G₃ := K t₀) hroomR hwindn hD
      hcol hroom hw hd hraised (by linarith) ⟨hμ0, hμs.2.trans (min_le_right _ _)⟩ (hA.pos_right n)
      ⟨hεn.1, hεn.2.le⟩ (hK' n s).1 (by norm_num) (hK₁ n) hZ (by linarith) hZK hZκ le_rfl hE hpts hv
      hG₀' (hXS ▸ hGS) hframe Λ (by linarith [hΛ.four_mul_lt, Λ.r_pos]) hXv hXσ hXP hXB hXμ hXΩ hXZ
      hXline.isWide hXs hς' (by
        filter_upwards [eventually_gt_atTop T₀] with t ht
        exact ⟨hrest t ht, by
          rw [hR.field_eq, (hrest t ht).1, (hrest t ht).2.1, hspeed.eq_static]⟩) hF'
    exact ⟨X₀, h4, h5, fun q hq => by rw [h6, hXS, hS q hq], ξ, l, h7⟩
  · -- lines at rest
    obtain ⟨ξ, l, hF'⟩ := hfollow (c' 0)
    have h0 : c' = fun _ => c' 0 := funext hc0
    rw [show {t | c' t = c' 0 ∧ deriv c' t = 0 ∧ deriv (deriv c') t = 0} = univ by
      rw [h0]; ext; simp] at hF'
    obtain ⟨h4, h5⟩ := hcurve.isStatic hXline.isWide hunit hΛs hZ hstrips hXs (by linarith) hF'
      fun s hs t => by rw [hXS, hS _ ⟨hs, trivial⟩, hS _ ⟨hs, trivial⟩]
    refine ⟨h4, h5, ξ, l, hstrips.isStillCurve hroomR hF' hZ hXs hXv
      (hXσ ▸ Λ.isCurveSetting.isNormalSection.contMDiff)
      (fun t => by rw [hXσ, (hΛs.section_eq t).1]) ?_ hpts hv hD hcol hG₀.contDiff.continuous hframe
      hroom hw hd hraised (by linarith) hμ0 (hA.pos_right n) ⟨hεn.1, hεn.2.le⟩
      ⟨by linarith [Z.ℓ_pos], by linarith⟩⟩
    rw [hR.field_eq, show deriv c' 0 = 0 by rw [h0]; simp, hspeed.eq_static]

end SeibergWitten.HeegaardPlug
