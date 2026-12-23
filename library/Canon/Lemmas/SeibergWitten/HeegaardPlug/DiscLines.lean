/-
The lines near the surfaces of holomorphic discs in the plug have wide strips.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineAtlas
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaceOrder
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideDiscCurve
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceMovingStart

/-!
# The lines near the surface of a disc

For large perturbations there are solutions of the equations near the surface of a holomorphic disc
in the plug. The equations along such a line are those on the wide strip of the disc: pages over the
disc, and sheets along the rays of the handles. We put the two descriptions together, for one fine
field.

## Main result

* `SeibergWitten.HeegaardPlug.IsPlugDiagram.exists_isWideCurve`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Metric
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold
open private exists_tsupport_clockField_subset from
  Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceMovingStart

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- A name for a property of late numbers. -/
private theorem exists_sizes {Q : ℝ → ℝ → ℝ → ℝ → Prop} (h : ∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] (0 : ℝ),
      ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] (0 : ℝ), Q l ε' S r) :
    ∃ p : ℝ → ℝ → ℝ → ℝ → Prop, (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0,
      p l ε' S r) ∧ ∀ l ε' S r, p l ε' S r → Q l ε' S r :=
  ⟨Q, h, fun _ _ _ _ => id⟩

/-- **The lines near the surface of a disc have a wide strip** with the numbers of their fine field.
The numbers `K₀` and `t₀` do not depend on the bound of the scale `s`. -/
theorem IsPlugDiagram.exists_isWideCurve (hD : IsPlugDiagram a b c T) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) :
    ∃ (C₀ : ℝ → ℝ) (ε₁ η₁ : ℝ), lineBound M g ≤ ε₁ ∧ 0 < η₁ ∧ (∀ K > 0, 0 ≤ C₀ K) ∧
    ∀ {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {w d : ℝ} {s : FineScale w d}
      {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ : ℝ},
      (∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2) → 156 ≤ s.room →
    -- the disc, with its edges and its frame
    ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : SymmetricProductSpace S g}
      {q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {n₀ : ℕ}
      (D : RegularDisc p a b (c.symm 0) x y q n₀) {e : Fin g ⊕ Fin g → ℝ × ℝ → ℂ},
      IsDiscPlan F s.handle P ν ε δ K κ ℓ 9 (s.start + s.room / 2 + 3 / 2) s.strip s.right
        (fun ζ => stripForm q (ζ.re, ζ.im)) (fun j z => e j (z.im, z.re)) → ε * δ / 5 ≤ ℓ / 4 →
    ∀ {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)},
      IsWideFrame D P ν (fun j z => e j (z.im, z.re)) (ε * δ / 5) G →
    ∃ K₀ t₀ : ℝ, 0 < K₀ ∧ 0 < t₀ ∧ ∀ K' : ℝ, let s : FineScale w d := { s with bound := K' }
    -- the fixed field
    ∀ {t : ℝ} {A : Set M} {H : Handle w d} {μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B},
      t ≤ t₀ → s.handle.IsRaised H s.left s.right → t⁻¹ ≤ ∫ x in s.left..s.right, H.rate x → 0 < μ →
      μ ≤ t → μ ≤ ε → s.handle.radius (d + 1) + 1 ≤ B →
      (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) →
      (∀ y ∈ A, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
        F.winding y = exp (2 * Real.pi / T * (t * I))) →
      (∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖) →
    -- the numbers of the strip
    ∀ {Z : StripSize g}, N.IsStripSize s Z → K₀ ≤ Z.K → Z.κ = 3 * (Z.K / 2) → Z.inner = Z.K →
      Z.ends = C₀ Z.K → (Z.K / 2) ^ 2 + |Real.log δ| + d + 2 ≤ Z.h →
    -- where the curve can be exchanged with others
    ∀ {θ : M → ℝ}, N.IsEdgeFunction ((1 - 2 * ε) * (Z.ℓ / 2)) (s.right + s.room / 4)
      (s.right + s.room / 4 + 1) θ →
    -- the potential on the strip
    ∀ {S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)},
      (∀ q ∈ strip, S₁ q =
        widePotential (Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)) G
          (-μ / (1 - 2 * ε)) ((1 - 2 * ε + 2 * μ) / (1 - 2 * ε)) (q.1 + q.2 * I)) →
      ‖S₁‖ ≤ Z.A →
      (∃ k ≤ 1, ∃ w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin k → ℝ, ‖w‖ ≤ Z.A ∧
        let T := clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S₁) w
        T.IsInvertible ∧ ∀ x, ‖x‖ ≤ Z.A * ‖T x‖) →
    -- the surface
    ∀ {C : ℕ → ℝ} {η : ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n₁ : ℕ}
      {δ₂ η₂ : ℝ} {σ₀ : Option ℂ} (R : N.RigidSurface K κ ℓ C η
        (fun ζ => stripForm q (ζ.re, ζ.im)) u G₁ G₂ x k m n₁ δ₂ η₂ σ₀), R.IsUniform s e → 0 < η →
      η₂ ≤ η₁ → (∀ y, u y ≠ 0) →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) →
    -- the clocks that do not meet the strip
    ∀ {n₂ : ℕ} (j : Fin n₂ ↪ Fin n₁), (∀ i, ∀ p ∈ N.surface (fun ζ => stripForm q (ζ.re, ζ.im))
      R.curve, p.2 ∉ tsupport (R.test (j i))) →
    -- the places that are left out
    ∀ {Z₁ : Set ℂ}, IsClosed Z₁ → (∀ z ∈ Z₁, z.re ∈ Icc (4 * Z.ℓ) (1 - 4 * Z.ℓ)) →
      (∀ z : ℂ, discPlace ε μ z ∈ verticalStrip 0 1 →
        ¬((points (stripForm q ((discPlace ε μ z).re, (discPlace ε μ z).im))).Nodup ∧
          c.symm 0 ∉ points (stripForm q ((discPlace ε μ z).re, (discPlace ε μ z).im))) →
        z ∈ interior Z₁) →
    -- the sizes of the lines
    ∃ (θ' : M → ℝ) (p : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop),
      (∃ O, IsOpen O ∧ EqOn θ' θ O ∧
        closure (Prod.snd '' N.surface (fun ζ => stripForm q (ζ.re, ζ.im)) R.curve) ⊆ O) ∧
      (∀ y, θ' y ≠ 0 → θ y ≠ 0) ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ' ∧
      (∀ y ∈ R.still.carrier ∪ R.tube.image R.radius, θ' y = 0) ∧
      (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ K, ∀ᶠ τ in 𝓝[>] 0,
        p l ε' S r K τ) ∧
    -- the lines and their curve
    ∀ {ε₂ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
      (Λ : R.toSolvable.LineStart f ε₂ x₁ x₂ z), ε₂ ≤ ε₁ → p Λ.l Λ.ε' Λ.S Λ.r Λ.K Λ.τ' →
      ∃ d₁ ∈ Ioc 0 Λ.d, ∃ X : WideCurve M g, X.Z = Z₁ ∧ X.S = S₁ ∧ X.μ = R.length ∧
        X.Ω = simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m)
          (Λ.S + Λ.l) Λ.r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier} ∧
        (∀ i, tsupport (fun p : ℝ × M => clockField N.isFrame (R.weight i) (R.test i) p.1 p.2) ⊆
          interior X.Ω) ∧
        (∃ (D' : DiscSetting F s.handle P ν ε δ K κ ℓ (s.start + s.room / 2 + 3 / 2) s.strip s.right
            (fun ζ => stripForm q (ζ.re, ζ.im)) (fun j z => e j (z.im, z.re)) t)
            (Z' : Set (ℝ × M)),
          R.IsSetting (X.Ω ∩ {p | ∀ ζ ∈ σ₀, p ∉ F.plane ζ}) Z' Λ.σ Λ.P Λ.B d₁ Λ.foot Λ.R D' ∧
          (∀ τ y, ‖Λ.σ τ y‖ < d₁ → Λ.foot (τ, y) ∈ Z' → y ∉ R.still.carrier) ∧
          D'.IsWideCurve D G (s.axis o ι a b c T L) Z.K (4 * Z.ℓ) (N.rayPlace s s.right)
            (N.rayPlace s s.strip) X) ∧
        let G' : Fin n₂ → ℝ → ℝ → M → SpinorPair := fun i ρ => unitMode N.isFrame u R.unit (1 / 2) f
          Λ.σ d₁ Λ.foot (clockNormal N.isFrame u R.unit Λ.σ (R.weight (j i)) (R.test (j i))) ρ
        Λ.HasClass Z θ' G' X ∧ X.HasLine N.isFrame u Z f (fun _ => θ') G'
          (fun _ i => clockField N.isFrame (R.weight i) (R.test i)) Λ.A Λ.φ fun ρ => z (ρ ^ 2) := by
  obtain ⟨ε₁, η₁, hε₁, hη₁, hG⟩ := AlignedField.SolvableSurface.exists_hasLine (M := M) (S := S)
    (g := g) (o := o) (ι := ι) (a := a) (b := b) (c := c) (L := L) hD.irrational hf
  choose! C₀ hC₀ hG using hG
  refine ⟨C₀, ε₁, η₁, hε₁, hη₁, hC₀, ?_⟩
  intro thin F w d s P ν ε δ K κ ℓ hF hroom p _ x y q n₀ D e hP hℓ G hGf
  have hε := hP.mem_Ioc
  have hδ : 0 < δ := hP.edge_mem_Ioc.1.trans_le hP.edge_le
  have hray := s.hasLongRay
  have hray₁ := hray.add_le
  have hray₂ := hray.lt
  have hray₃ := hray.add_le_tubeLength
  have hray₄ := hray.one_le
  have hstrip : s.strip = s.start + 5 * s.room / 8 := rfl
  obtain ⟨-, hA⟩ := s.isCommon_axis hroom hP.circumference_pos hP.two_lt o ι a b c T L
  obtain ⟨K₀, t₀, hK₀, ht₀, h1⟩ := hP.exists_lineStrip hD D hF (by positivity [hε.1]) hℓ hGf hA
    fun j => (s.point_invFun hroom hP.circumference_pos hP.two_lt (by linarith) j).1
  refine ⟨K₀, t₀, hK₀, ht₀, fun K' => ?_⟩
  intro s' t A H μ B N ht hH hHt hμ hμt hμε hB hFA hAF hN Z hZ hZK hZκ hZi hZe hZh θ hθ S₁ hS₁ hS₁A
    hclock C η u G₁ G₂ k m n₁ δ₂ η₂ σ₀ R hR hη hη₂ hu0 hu n₂ j hj Z₁ hZ₁ hZ₁' hZb
  obtain ⟨hH', hint⟩ := s.isRaised_strip hH
  have hB' : H.radius 0 < B := by
    rw [hH.radius_eq]
    linarith [s.handle.strictMono_radius (show 0 < d + 1 by linarith [hP.two_lt])]
  -- the functions
  obtain ⟨W, O₁, ψ, θ', hW, hStW, hWs, hO₁, hsO, hθO, hθ', hθ's, hθ't, hWψ, hψ, N₀, hN₀, h2⟩ :=
    hG Z.K (hK₀.trans_le hZK) R.toSolvable hη₂ hμ hB' hF hN hu0 hu hH hroom hR.hasRoom
      hR.isInvertibleWith hθ j fun l i => disjoint_left.2 fun y hy hyi =>
        (R.notMem_tsupport _ y hy).1 (.inl (N.handle_subset i hyi))
  -- the pages and sheets
  obtain ⟨r₁, E, hr₁, hE, h1⟩ := h1 Z.K hZK t ht hH' (hHt.trans hint) hμ hμt hμε hB hFA hAF hN
    (Z₁ := Z₁) (fun z hz => by
      have h3 := hZ₁' z hz
      rw [hZ.ℓ_eq] at h3
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩) hZb
  obtain ⟨S₀, h1⟩ := h1 R hη (fun j s t ht => by
    rw [hR.curve_eq j s t ht, div_ofReal_re, div_ofReal_im]
    congr 2 <;> simp) hW hStW (fun p hp => hWs p (N.surface_subset_surfaceWith hp))
  -- the supports of the clocks
  choose S₂ r₂ hr₂ hclocks using fun i => exists_tsupport_clockField_subset (he := N.isFrame)
    (N := R.still) (T := fun _ : Unit => R.tube) (k := fun _ => k) (m := fun _ => k)
    (m' := fun _ => m) (b := R.weight i) (η := R.test i) (R.hasCompactSupport_weight i)
    (disjoint_left.2 fun y hy h => (R.notMem_tsupport i y hy).1 (.inr h))
    fun _ x hx => (R.notMem_tsupport i _ hx).2 x rfl
  obtain ⟨Q, hQ, h2⟩ := exists_sizes h2
  choose! r₀ hr₀ h1 using h1
  refine ⟨θ', fun l ε' S r _ τ => Q l ε' S r ∧ 0 < l ∧ S₀ ≤ S ∧ r ∈ Ioc 0 (r₀ S) ∧
    (∀ i, S₂ i ≤ S ∧ r ≤ r₂ i) ∧ N₀ * τ ≤ 1, ⟨O₁, hO₁, hθO,
      (closure_mono (image_mono N.surface_subset_surfaceWith)).trans hsO⟩, hθ', hθ's,
    fun y hy => hy.elim (fun h => (hWψ y (hStW h)).2) (hθ't y), ?_, ?_⟩
  · filter_upwards [hQ, eventually_gt_atTop 0] with l hQ hl
    filter_upwards [hQ] with ε' hQ
    filter_upwards [hQ, eventually_ge_atTop S₀,
      eventually_all.2 fun i => eventually_ge_atTop (S₂ i)] with S hQ hS hS'
    filter_upwards [hQ, Ioc_mem_nhdsGT (hr₀ S hS), eventually_all.2 fun i =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hr₂ i))] with r hQ hr hr' _
    filter_upwards [Ioc_mem_nhdsGT (inv_pos.2 hN₀)] with τ hτ
    exact ⟨hQ, hl, hS, hr, fun i => ⟨hS' i, hr' i⟩,
      (mul_le_mul_of_nonneg_left hτ.2 hN₀.le).trans_eq (mul_inv_cancel₀ hN₀.ne')⟩
  rintro ε₂ x₁ x₂ z Λ hε₂ ⟨hQ, hl, hS, hr, hS', hτ⟩
  obtain ⟨d₁, hd₁, h2⟩ := h2 _ _ _ _ hQ Λ hε₂ rfl rfl rfl rfl hτ
  obtain ⟨hcarrier, h2⟩ := h2 d₁ ⟨hd₁.1, le_rfl⟩
  obtain ⟨D', π, N₁, N₁', F₁, E', k₁, n₃, n₄, S₃, B₁, m₁, c₁, B₂, W₁, W₁', V₁, V₁', hset, hover,
    hmot, hsheet, hw, hw', hwc, hat, hparts, hwall, hrayw, hrays⟩ := h1 Λ.S hS Λ.l Λ.r Λ.ε' d₁ Λ.σ
      Λ.P Λ.B Λ.foot Λ.R hl hr.1 hr.2 (Λ.isCurveSetting.mono hd₁.1 hd₁.2) Λ.isPositiveMultiple hS₁
  -- the places on the rays
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hx {r : ℝ} (hr : r ≤ s.handle.tubeLength - 1 / 2) :=
    N.axisPlace_add_eq_rayPlace hroom hP.circumference_pos hP.two_lt hr
      (by linarith : s.strip ≤ s.handle.tubeLength - 1 / 2)
  have h3 : (4 * Z.ℓ : ℝ) = ε * δ / 5 / 2 := by
    rw [hZ.ℓ_eq]
    ring
  have hℓ0 : 0 < ε * δ := mul_pos hε.1 hδ
  have hx₁ : s.right + s.room / 4 ∈ Icc s.strip (s.handle.tubeLength - 1 / 2) := by
    constructor <;> linarith
  have hx₂ : s.right + 3 * s.room / 4 < s.handle.tubeLength - 1 / 2 := by linarith
  have hα : Z.α = -(∑ j, |N.rayPlace s s.strip j| + 4 * μ) := hZ.α_eq
  have hq : Z.q = edgePlaces (N.rayPlace s s.right) := hZ.q_eq
  have hq' : Z.q' = edgePlaces (N.rayPlace s s.strip) := hZ.q'_eq
  have hp₁ : Z.p₁ = edgePlaces (N.rayPlace s (s.right + s.room / 4)) := hZ.p₁_eq
  obtain ⟨hwall, hbar⟩ := hwall Z.α Z.β fun i => by
    beta_reduce
    rw [hx (show s.strip ≤ _ by linarith), hZ.β_eq, hα]
    have h4 := abs_le.1 (Finset.single_le_sum (fun i _ => abs_nonneg (N.rayPlace s s.strip i))
      (Finset.mem_univ i))
    constructor <;> linarith [h4.1]
  obtain ⟨hbar, hhigh⟩ := hbar Z.h hZh (hZ.two_mul_h.trans_le hint)
  replace hparts := hparts (⋃ i, tsupport (R.test (j i))) (fun p hp h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hj i p hp hi) fun y hy i => by
      by_contra h4
      exact hy i (image_mono (closedBall_subset_closedBall (by linarith))
        (hR.hasRoom.tsupport_cutoff_subset hμ i (subset_tsupport _ h4)))
  replace hrays := hrays (r₁ := s.right + s.room / 4) (r₂ := s.right + 3 * s.room / 4) hx₁ hx₂
    (S₂ := {y | ∃ j, ∃ r : ℝ, |r - (s.start + 5 * s.room / 8)| ≤ 4 ∧
      N.handle j (spacePoint (r, 0)) = y}) (fun j r hr => ⟨j, r, hr, rfl⟩) hWψ
    (hH.radius_eq ▸ hψ) hθ' (r₃ := s.right + s.room / 4 + 1) (by
      rwa [show ε * δ / 5 / 16 = Z.ℓ / 2 by linarith])
  replace hrayw := hrayw (s.right + 3 * s.room / 4) hx₂.le fun x hx =>
    hray.rate_eq_of_le x (by linarith)
  simp only [hx hx₁.2, hx hx₂.le, hx (show s.strip ≤ _ by linarith),
    hx (show s.right ≤ _ by linarith), ← h3, ← hZ.r_eq, ← hZ.p_eq, ← hq, ← hq', ← hp₁, ← hZκ]
    at hat hparts hwall hbar hhigh hrayw hrays
  have hle {r r' x : ℝ} := N.rayPlace_add_le hroom hP.circumference_pos hP.two_lt
    ⟨hε.1.le, by linarith [hε.2]⟩ hμ (r := r) (r' := r') (x := x)
  obtain ⟨X, hXv, hXΩ, hXσ, hXP, hXB, hXd, hXf, hXμ, hXZ, hXS, hXm, hXc, hjoin, hclass, hline⟩ :=
    h2 rfl hZi hZe hZ.r_eq (by linarith [hP.edge_mem_Ioc.2]) hZ.K₁_eq.ge hZ₁ (fun z hz =>
      ⟨by linarith [(hZ₁' z hz).1], by linarith [(hZ₁' z hz).2]⟩) hat hparts
      ⟨B₂, W₁', V₁', fun i => ⟨hwall i, hhigh i⟩⟩ hbar hS₁A hclock hc hrays hrayw (fun i => by
        have h4 := hle le_rfl ((add_zero _).trans_le hx₁.1) hx₁.2
        have h5 := hle four_pos.le (by linarith :
          s.right + s.room / 4 + 4 ≤ s.right + 3 * s.room / 4) hx₂.le
        rw [hq', hp₁, hZ.p_eq, hZ.r_eq]
        simp only [edgePlaces, if_true, Bool.false_eq_true, if_false]
        exact ⟨by linarith [h4 (.inr i)], (h5 _).1, (h5 _).2, by linarith [(h5 (.inl i)).2],
          by linarith [(h5 (.inl i)).1], by linarith [(h4 (.inl i)).1]⟩)
      fun l => subset_iUnion_of_subset l subset_rfl
  have hi (i : Fin n₁) : tsupport (fun p : ℝ × M =>
      clockField N.isFrame (R.weight i) (R.test i) p.1 p.2) ⊆ interior X.Ω :=
    hXΩ ▸ hclocks i _ _ _ (by linarith [(hS' i).1]) (hS' i).2
  refine ⟨d₁, hd₁, X, hXZ, hXS, hXμ, hXΩ, hi,
    ⟨D', _, hXΩ ▸ hset, fun τ y hy h => hcarrier τ y hy h.2.1, ?_⟩, hclass, hline⟩
  simp only [hx (show s.strip ≤ _ by linarith), hx (show s.right ≤ _ by linarith)]
    at hsheet hw hw' hwc
  rw [hZ.r_eq, hZ.p_eq, hq'] at hat
  rw [hZ.r_eq, hq'] at hjoin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hset
  exact {
    setting_eq := ⟨hXv, hXσ, hXP, hXB, hXd, hXf⟩
    wall_eq := fun i x τ => by
      rw [hXm, hXc]
      exact hwc i x τ
    exists_isAtlas := by
      refine ⟨r₁, E, π, N₁, N₁', F₁, E', k₁, n₃, n₄, S₃, B₁, m₁, c₁, hXZ ▸ hE, hr₁, hover, hmot,
        hsheet, ?_, ?_, ?_, hjoin⟩
      · rwa [hXm, hXc]
      · rwa [hXm, hXc]
      · rw [hXv, hXΩ, hXσ, hXP, hXB, hXd, hXf, hXZ, hXS, hXm, hXc]
        exact hat }

end SeibergWitten.HeegaardPlug
