/-
The wide curves of the lines near the surface of a slide.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideSurfaceStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripCurveLines

/-!
# The lines near the surfaces of slides

One line of a generator slides slowly in the neck of a handle. The surface of all lines consists of
strips, so the solutions near it have wide curves with the maps of these strips. All bounds are
chosen before the slide and its clock.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_hasLine_slide`: **the lines near the surface of a slide
  have wide curves**, for all fine fields and slow clocks.
-/

open Complex Filter FloerAnalysis HeegaardFloer FurtherProofs.InstantonKnot
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped BoundedContinuousFunction ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- **The lines near the surface of a slide have wide curves**, for all fine fields and slow clocks.
The strips, the sizes of the lines and the function `θ'` are chosen before the lines. Where the
clock stands still, the strips are pages and follow lines. -/
theorem exists_holds_hasLine_slide (hD : IsPlugDiagram a b c T) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) :
    ∃ (C₀ : ℝ → ℝ) (ε₁ η₁ : ℝ), lineBound M g ≤ ε₁ ∧ 0 < η₁ ∧ (∀ K > 0, 0 ≤ C₀ K) ∧
    ∀ {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {w : ℝ} {A : ℕ → Set M}
      {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ},
      IsThinning F → (∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) →
      0 < w → IsAligning F w A P ν ε δ δ₀ →
    -- the generator, its corners, and the handle of the slide
    ∀ {x : SymmetricProductSpace S g}, x ∈ torus (range ∘ a) ∩ torus (range ∘ b) →
    ∀ {x' : Fin g ⊕ Fin g → ℝ}, (∀ j, P j (x' j) ∈ points x) →
    ∀ {τ : Fin g ≃ Fin g} {v : Fin g → ℂ}, (∀ i, IsCorner P ν x' i (τ i) (v i)) →
    ∀ (j : Fin g ⊕ Fin g) (E₀ : ℝ → Slide) {K₁ : ℕ → ℝ}, (∀ n, 1 ≤ K₁ n) →
    -- the bounds of the strips
    ∃ K₀ K' : ℕ → ∀ {d : ℝ}, FineScale w d → ℝ,
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (M : ℝ),
        K₀ n { s with bound := M } = K₀ n s ∧ K' n { s with bound := M } = K' n s) ∧
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d), 1 ≤ K' n s ∧ 4 * K₁ n ^ 2 * K' n s ^ 6 ≤ K₀ n s) ∧
    ∀ {B : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds}, (∀ (n : ℕ) {d : ℝ} (s : FineScale w d),
        (∀ M, B n { s with bound := M } = B n s) ∧ K₀ n s ≤ (B n s).K ∧
        (B n s).κ = 3 * ((B n s).K / 2) ∧ (B n s).inner = (B n s).K ∧
        (B n s).ends = C₀ (B n s).K) →
    HoldsWithScale F w A P ν ε δ fun {n d _ _ _} s η N => ∀ {Z : StripSize g},
      Z.toStripBounds = B n s → N.IsStripSize s Z →
    -- where the curve can be exchanged with others
    ∀ {θ : M → ℝ}, N.IsEdgeFunction ((1 - 2 * ε n) * (Z.ℓ / 2)) (s.right + s.room / 4)
      (s.right + s.room / 4 + 1) θ →
    -- the frame over the pages, and the potential
    ∀ {G₀ : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
      {S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)},
      let a₁ (i : Fin g) (s : Bool) : ℂ := if s then (v i)⁻¹ else 1
      IsPageFrame τ (fun i => conj (v i) / v i) (4 * Z.ℓ) (K₁ n) a₁ G₀ →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t b, G₀ s (S₁ (s, t) b) = -(I • deriv G₀ s b)) → ‖S₁‖ ≤ Z.A →
      (∃ k ≤ 1, ∃ w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin k → ℝ, ‖w‖ ≤ Z.A ∧
        let T := clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S₁) w
        T.IsInvertible ∧ ∀ x, ‖x‖ ≤ Z.A * ‖T x‖) →
    -- the slide
    ∀ G, N.IsStill η x' G → ∀ (Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (K : ℝ → ExactField o),
      N.IsSlide j (E₀ d) Θ K → ∀ s₁ ∈ Icc (0 : ℝ) 1, N.IsStillAt j (E₀ d) K x x' G s₁ →
      let f₁ (p : ℂ × ℝ) : M := N.neck j (p.1 + (E₀ d).curve (0, p.2), p.2)
      ∀ (Z' : ℝ → M → Fin 3 → ℝ) (ζ : ℝ) (Γ : ℝ → ℝ → ExactField o), ζ ∈ Ioc 0 (1 / 4) →
        IsSlidingLine K Θ Z' f₁ (E₀ d).first (E₀ d).last ζ →
        IsSpeedFamily K Θ Z' f₁ (E₀ d).first (E₀ d).last ζ Γ →
    ∃ κ > 0, ∀ c' : ℝ → ℝ, ContDiff ℝ ∞ c' →
      (∀ t, c' t ∈ Icc 0 1 ∧ |deriv c' t| ≤ κ ∧ |deriv (deriv c') t| ≤ κ) →
    -- the surface
    ∀ {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k : ℕ} {δ₂ η₂ : ℝ}
      (R : N.SolvableSurface (K 0).isFrame u G₁ G₂ k k 0 δ₂ η₂),
      R.IsSliding Γ Θ c' s₁ x x' s.bound → R.HasRoom s → η₂ ≤ η₁ → (∀ y, u y ≠ 0) →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) →
    -- its strips, and the sizes of the lines
    ∃ (F₁ : Fin g → ℂ → ℝ × M) (E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]) (B₁ : Fin g → Set ℝ)
      (m₁ c₁ : Fin g → ℂ → ℝ) (A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ) (θ' : M → ℝ)
      (p : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop),
      R.HasStrips s (K' n s) (1 / 2) Z.h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q ∧
      (∀ r, ∃ ξ l, N.FollowLines (K 0).frame τ v x' (N.rayPlace s s.strip) ξ l F₁ E m₁ c₁ A₁ A₁' Q
        {t | c' t = r ∧ deriv c' t = 0 ∧ deriv (deriv c') t = 0}) ∧
      (∃ O, IsOpen O ∧ EqOn θ' θ O ∧ closure (Prod.snd '' R.surface) ⊆ O) ∧
      (∀ y, θ' y ≠ 0 → θ y ≠ 0) ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ' ∧
      (∀ y ∈ R.still.carrier ∪ R.tube.image R.radius, θ' y = 0) ∧
      (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ K, ∀ᶠ τ in 𝓝[>] 0,
        p l ε' S r K τ) ∧
    -- the lines and their curve
    ∀ {ε₂ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
      (Λ : R.LineStart f ε₂ x₁ x₂ z), ε₂ ≤ ε₁ → p Λ.l Λ.ε' Λ.S Λ.r Λ.K Λ.τ' →
      ∃ d₁ ∈ Ioc 0 Λ.d, ∃ X : WideCurve M g, X.Z = ∅ ∧ X.S = S₁ ∧ X.μ = R.length ∧ X.v = R.unit ∧
        X.Ω = simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => k)
          (Λ.S + Λ.l) Λ.r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier} ∧
        X.σ = Λ.σ ∧ X.P = Λ.P ∧ X.B = Λ.B ∧ X.d = d₁ ∧ X.foot = Λ.foot ∧
        (∃ (π₀ : ℝ × M → ℂ) (L₀ L₀' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ])
          (k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]) (n n' : Fin g → ℂ → ℂ) (S₂ : Fin g → ℂ → ℂ →L[ℝ] ℂ),
          IsStripCurve (K 0).isFrame u Z.K Z.r (4 * Z.ℓ) τ a₁ G₀ Z.p Z.q' F₁ E m₁ c₁ A₁ A₁' Q π₀ L₀
            L₀' k' n n' S₂ X) ∧
        (∀ t y, ‖Λ.σ t y‖ < d₁ → X.IsOverStrip Z (Λ.foot (t, y)) → y ∉ R.still.carrier) ∧
        Λ.HasClass Z θ' (l := 0) nofun X ∧ X.HasLine (K 0).isFrame u Z f (fun _ => θ') (m := 0)
          (n := 0) nofun (fun _ => nofun) Λ.A Λ.φ fun ρ => z (ρ ^ 2) := by
  obtain ⟨ε₁, η₁, hε₁, hη₁, h4⟩ := AlignedField.SolvableSurface.exists_hasLine_of_hasStrips (M := M)
    (S := S) (g := g) (o := o) (ι := ι) (a := a) (b := b) (c := c) (L := L) hD.irrational hf
  choose! C₀ hC₀ h4 using h4
  refine ⟨C₀, ε₁, η₁, hε₁, hη₁, hC₀, ?_⟩
  intro thin F w A P ν ε δ δ₀ hF hshort hw hA x hx x' hx' τ v hv j E₀ K₁ hK₁
  obtain ⟨K', hK', h1⟩ := exists_holds_hasStrips hD hF hA hw hx hx' hv j E₀
  refine ⟨fun n {_} s => 4 * K₁ n ^ 2 * K' n s ^ 6, K',
    fun n {_} s M => ⟨congrArg (fun y => 4 * K₁ n ^ 2 * y ^ 6) ((hK' n s).2 M), (hK' n s).2 M⟩,
    fun n {_} s => ⟨(hK' n s).1, le_rfl⟩, fun {B} hB => ?_⟩
  -- the room on the rays
  have h2 : HoldsWithScale F w A P ν ε δ fun {n d H _ _} s _ _ =>
      s.handle.IsRaised H s.left s.right ∧ 156 ≤ s.room ∧ 2 < d ∧ δ n ≤ 1 ∧
        ∀ y ∈ (F n).short.image (F n).short.radius, ‖(F n).winding y‖ < 1 / 2 := by
    refine .of_isFlat ⟨156, 3, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd _ _ _ => ?_⟩
    filter_upwards [hA.tendsto_right.eventually_le_const one_pos] with n hn
    refine .of_forall fun _ => .of_forall fun _ H' hH' _ => .of_forall fun _ => .of_forall fun _ =>
      .of_forall fun _ _ _ => ⟨hH', hl, by linarith, hn, ?_⟩
    rw [(hF.short_eq n).1, hF.winding_eq n]
    rwa [show (F 0).short.image (F 0).short.radius = _ from
      image_congr fun p _ => ((hF.short_eq n).2 p).symm] at hshort
  refine ((h1 (1 / 2) (by norm_num)).and ((hA.holds_sizes hF hD hshort
    (e := 1 / 8) (by norm_num)).holdsWithScale.and h2)).mono ?_
  intro n d H μ B' s η N h Z hZB hZ θ hθ G₀ S₁ a₁ hG₀ hS₁ hS₁A hclock G hG Θ K hK s₁ hs₁ hKG f₁ Z' ζ
    Γ hζ hZ' hΓ
  obtain ⟨h1, ⟨hd, hBd, hμ, hε, hwind, -⟩, hH, hroom, hd2, hδ, hshort⟩ := h
  obtain ⟨κ, hκ, h1⟩ := h1 G hG Θ K hK s₁ hs₁ hKG Z' ζ Γ hζ hZ' hΓ
  refine ⟨κ, hκ, fun c' hc' hcκ {u G₁ G₂ k δ₂ η₂} R hR hRs hη₂ hu0 hu => ?_⟩
  obtain ⟨F₁, E, B₁, m₁, c₁, A₁, A₁', Q, hst, hrest⟩ := h1 c' hc' hcκ R hR hRs
  have hh : (∫ t in s.left..s.right, H.rate t) / 2 = Z.h := by linarith [hZ.two_mul_h]
  rw [hh] at hst
  obtain ⟨-, hBK, hBκ, hBi, hBe⟩ := hB n s
  rw [← hZB] at hBK hBκ hBi hBe
  have hK1 := (hK' n s).1
  have hK2 : 1 ≤ Z.K := by
    refine le_trans ?_ hBK
    nlinarith [one_le_pow₀ (hK₁ n) (n := 2), one_le_pow₀ hK1 (n := 6)]
  have hR0 := H.strictMono_radius (show 0 < d + 1 by linarith)
  have hε0 := hA.pos_left n
  have hℓ : Z.ℓ ≤ 1 / 8 := by
    rw [hZ.ℓ_eq]
    nlinarith [hA.pos_right n]
  obtain ⟨θ', p, h4⟩ := h4 Z.K Z.K_pos R hη₂ hw hd2
    ⟨hμ.1, by linarith [hμ.2]⟩ ⟨hε0, by linarith⟩ (by linarith) hshort hwind hu0 hu hH hroom hRs
    hR.isInvertibleWith hst hK1 (by norm_num) (hK₁ n) hG₀ hS₁ hS₁A hclock hZ hℓ rfl hBi hBe hBK
    (by linarith) le_rfl hθ
  exact ⟨F₁, E, B₁, m₁, c₁, A₁, A₁', Q, θ', p, hst, hrest, h4⟩

end SeibergWitten.HeegaardPlug
