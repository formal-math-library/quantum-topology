/-
Lines near the surfaces of holomorphic discs come to rest at the generators.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ConstantCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaceOrder
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingCurveEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingPotential
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingSettings
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticTerm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillGuide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillLifts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.LargerBounds

/-!
# Lines come to rest

A line near the surface of a holomorphic disc in the plug has two ends. There the disc tends to a
generator, and the line to a line near the surface of the constant disc. We choose this disc and its
frame once for each generator. So all lines with an end at the generator have the same end: a wide
curve that does not move.

## Main definitions and results

* `SeibergWitten.HeegaardPlug.AlignedField.HoldsAtEnds`: a property of the ends of lines.
* `SeibergWitten.HeegaardPlug.AlignedField.HasRestingEnds`: the lines come to rest at a generator.
* `SeibergWitten.HeegaardPlug.IsDiscPlan.hasRestingEnds`: this is so for a fine field.
* `SeibergWitten.HeegaardPlug.exists_holds_hasRestingEnds`: **the lines come to rest**, for all late
  fields.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Metric
open SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K₀ κ₀ ℓ₀ : ℝ}

omit [CompactSpace S] in
/-- All ends of lines at the generator `z` have the property `Q`. Such a line is near the surface of
a disc over the fine field `N` which tends to `z` at its end `ς`, and there the frame of the disc
tends to `W`. The line has the wide curve `X`, and at the end it has the field `G`, which leads the
places `z'` to the handles. -/
def AlignedField.HoldsAtEnds {A : Set M} {H : Handle w d} {μ B : ℝ}
    (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d) (η : ℝ) {z : SymmetricProductSpace S g}
    (z' : Fin g ⊕ Fin g → ℝ) (W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) z)
    (Z : StripSize g)
    (Q : ((y : M) → TangentSpace (𝓡 3) y) → ExactField o → ℤˣ → WideCurve M g → Prop) : Prop :=
  -- the disc
  ∀ ⦃K κ ℓ K₂ ℓ₂ K₃ δ₁ η₁ t : ℝ⦄ ⦃C : ℕ → ℝ⦄ ⦃u : (y : M) → TangentSpace (𝓡 3) y⦄
    ⦃G₁ G₂ G : ExactField o⦄ ⦃x y : SymmetricProductSpace S g⦄ ⦃k m n₁ n₀ : ℕ⦄ ⦃σ₀ : Option ℂ⦄
    ⦃f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)⦄ ⦃e : Fin g ⊕ Fin g → ℝ × ℝ → ℂ⦄
    ⦃p : ℝ≥0∞⦄ [Fact (1 ≤ p)] (D : RegularDisc p a b (c.symm 0) x y f n₀)
    {G' : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {ς : ℤˣ}
    {Λ₀ : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)},
    IsDiscPlan F s.handle P ν ε δ K₂ κ ℓ₂ 9 (s.start + s.room / 2 + 3 / 2) s.strip s.right
      (fun ζ => stripForm f (ζ.re, ζ.im)) (fun j z => e j (z.im, z.re)) → 8 * μ ≤ ℓ₂ →
    ℓ₂ ∈ Icc (32 * Z.ℓ) ℓ → ConvergesAtEnd (fun q => ((Transverse.chartRep D.chart
      (complexStructurePath _) (CR.rep D.curve)).frameInChart z q).comp (G' q)) Λ₀ ς →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ v, Λ₀ s v = W s v) →
    IsWideFrame D P ν (fun j z => e j (z.im, z.re)) (ε * δ / 5) G' →
  -- the surface and its end
  ∀ (R : N.RigidSurface K κ ℓ C η (fun ζ => stripForm f (ζ.re, ζ.im)) u G₁ G₂ x k m n₁ δ₁ η₁ σ₀),
    R.IsUniform s e → (ς = 1 ∧ G = G₂ ∧ z = y ∨ ς = -1 ∧ G = G₁ ∧ z = x) → N.IsStill η z' G →
  -- the line and its curve
  ∀ {fv : ℂ → ℝ} {ε₂ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z₁ : ℝ → ℝ → MonopoleFloer.Field M}
    (Λ : R.toSolvable.LineStart fv ε₂ x₁ x₂ z₁) {d₁ : ℝ} {X : WideCurve M g} {Ω' Z' : Set (ℝ × M)}
    {D' : DiscSetting F s.handle P ν ε δ K₂ κ ℓ₂ (s.start + s.room / 2 + 3 / 2) s.strip s.right
      (fun ζ => stripForm f (ζ.re, ζ.im)) (fun j z => e j (z.im, z.re)) t},
    2 * Λ.r ≤ R.radius → X.μ = R.length →
    X.Ω = simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m)
      (Λ.S + Λ.l) Λ.r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier} → IsCompact X.Z →
    (∀ z ∈ X.Z, z.re ∈ Icc 0 1) → (∀ q ∈ HeegaardFloer.strip, X.S q =
      widePotential (Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)) G'
        (-μ / (1 - 2 * ε)) ((1 - 2 * ε + 2 * μ) / (1 - 2 * ε)) (q.1 + q.2 * I)) →
    R.IsSetting Ω' Z' Λ.σ Λ.P Λ.B d₁ Λ.foot Λ.R D' →
    D'.IsWideCurve D G' (s.axis o ι a b c T L) K₃ (4 * Z.ℓ) (N.rayPlace s s.right)
      (N.rayPlace s s.strip) X →
    X.IsWide N.isFrame u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q' → Q u G ς X

omit [CompactSpace S] in
/-- Weaker properties of the ends. -/
theorem AlignedField.HoldsAtEnds.mono {A : Set M} {H : Handle w d} {μ B : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {η : ℝ} {z : SymmetricProductSpace S g}
    {z' : Fin g ⊕ Fin g → ℝ} {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) z}
    {Z : StripSize g}
    {Q Q' : ((y : M) → TangentSpace (𝓡 3) y) → ExactField o → ℤˣ → WideCurve M g → Prop}
    (h : N.HoldsAtEnds s η z' W Z Q) (hQ : ∀ u G ς X, Q u G ς X → Q' u G ς X) :
    N.HoldsAtEnds s η z' W Z Q' := by
  intro K κ ℓ K₂ ℓ₂ K₃ δ₁ η₁ t C u G₁ G₂ G x y k m n₁ n₀ σ₀ f e p _ D G' ς Λ₀ h1 h2 h3 h4 h5 h6 R h7
    h8 h9 fv ε₂ x₁ x₂ z₁ Λ d₁ X Ω' Z' D' h10 h11 h12 h13 h14 h15 h16 h17 h18
  exact hQ _ _ _ _ (h D h1 h2 h3 h4 h5 h6 R h7 h8 h9 Λ h10 h11 h12 h13 h14 h15 h16 h17 h18)

/-- **Lines come to rest at the generator `z`**: their curves tend to a curve that does not move.
This is the curve of the constant disc `z` with the places `z'`, and it has the potential `S₁` on
the strip. -/
def AlignedField.HasRestingEnds {A : Set M} {H : Handle w d} {μ B : ℝ}
    (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d) (η : ℝ) {z : SymmetricProductSpace S g}
    (z' : Fin g ⊕ Fin g → ℝ) (W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) z)
    (Z : StripSize g)
    (S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)) : Prop :=
  N.HoldsAtEnds s η z' W Z fun u G ς X => ∃ X₀, N.IsRestingCurve s u G z z' W X₀ ∧ X₀.S = S₁ ∧
    X.IsEnd N.isFrame u Z ((ς : ℤ) : ℝ) X₀

omit [T2Space M] [CompactSpace M] [RiemannSurface S] [CompactSpace S] [Nonempty S] in
/-- The edges of a rigid surface tend to the places to which the field at the end leads. -/
theorem AlignedField.RigidSurface.tendsto_edge {thin : Set (S × ℝ)} {w d : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B K κ ℓ η δ₁ η₁ : ℝ} {N : AlignedField F A H P ν ε δ μ B}
    {C : ℕ → ℝ} {q : ℂ → SymmetricProductSpace S g} {u : (y : M) → TangentSpace (𝓡 3) y}
    {G₁ G₂ G : ExactField o} {x : SymmetricProductSpace S g} {k m n : ℕ} {σ₀ : Option ℂ}
    (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀) {ς : ℤˣ}
    (hμ : 0 < μ) (hd : 2 < d) (hη : 0 < η) (hς : ς = 1 ∧ G = G₂ ∨ ς = -1 ∧ G = G₁)
    {z' : Fin g ⊕ Fin g → ℝ} (hG : N.IsStill η z' G) (j : Fin g ⊕ Fin g) :
    Tendsto (fun s : ℝ => R.edge j ((ς : ℤ) * s, 0)) atTop (𝓝 (z' j : ℂ)) := by
  obtain ⟨x', hx'⟩ := R.exists_isStill
  rcases hς with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hG.lift_unique hμ hd hη hη (hx' 1).1]
    exact ((hx' 1).2 j).congr fun s => by simp
  · rw [hG.lift_unique hμ hd hη hη (hx' 0).1]
    exact (((hx' 0).2 j).comp tendsto_neg_atTop_atBot).congr fun s => by simp

/-- **Lines come to rest at a generator**, for one fine field. The numbers `K₁` and `t₀` do not
depend on the bound of the scale `s`. -/
theorem IsDiscPlan.hasRestingEnds (hD : IsPlugDiagram a b c T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {z : SymmetricProductSpace S g} (D : RegularDisc p a b (c.symm 0) z z (.const _ z) 0)
    {s : FineScale w d} (hroom : 156 ≤ s.room) {z' : Fin g ⊕ Fin g → ℝ}
    (hP : IsDiscPlan F s.handle P ν ε δ K₀ κ₀ ℓ₀ 9 (s.start + s.room / 2 + 3 / 2) s.strip s.right
      (fun ζ => stripForm (.const (closedBall (0 : ℂ) 1) z) (ζ.re, ζ.im)) fun j _ => z' j)
    (hℓ₀ : ε * δ ≤ ℓ₀) {G₀ : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hG₀ : IsWideFrame D P ν (fun j _ => z' j) (ε * δ / 5) G₀)
    {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) z}
    (hW : ∀ q ∈ strip, ∀ v, GLUB.fibreDeriv D.chart (q, CR.rep D.curve q) (G₀ q v) = W q.1 v) :
    ∃ K₁ t₀ : ℝ, 0 < K₁ ∧ 0 < t₀ ∧ ∀ K' : ℝ, let s : FineScale w d := { s with bound := K' }
    -- the field
    ∀ {A : Set M} {H : Handle w d} {μ B η : ℝ} {N : AlignedField F A H P ν ε δ μ B},
      s.handle.IsRaised H s.left s.right → t₀⁻¹ ≤ ∫ x in s.left..s.right, H.rate x → 0 < μ →
      μ ≤ t₀ → s.handle.radius (d + 1) + 1 ≤ B → IsClosed A →
      (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) → 0 < η →
    -- the numbers of the strip
    ∀ {Z : StripSize g}, N.IsStripSize s Z → K₁ ≤ Z.K → 3 * (K₁ / 2) ≤ Z.κ →
      (K₁ / 2) ^ 2 + |Real.log δ| + d + 2 ≤ Z.h →
    -- the potential on the strip
    ∀ {S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)},
      (∀ q ∈ strip, S₁ q =
        widePotential (Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)) G₀
          (-μ / (1 - 2 * ε)) ((1 - 2 * ε + 2 * μ) / (1 - 2 * ε)) (q.1 + q.2 * I)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ t', S₁ (t, t') = S₁ (t, 0)) → ‖S₁‖ ≤ Z.A →
      (∀ G, N.IsStill η z' G → ∃ V, N.IsGuided K₀ κ₀ ℓ₀ η (fun _ => z) (fun _ => G)
        (fun j => (N.guide j fun _ => z' j).curve) V) → N.HasRestingEnds s η z' W Z S₁ := by
  have hε := hP.mem_Ioc
  have hδ : 0 < δ := hP.edge_mem_Ioc.1.trans_le hP.edge_le
  have hray := s.hasLongRay
  have hray₁ := hray.add_le
  have hray₂ := hray.lt
  have hray₃ := hray.add_le_tubeLength
  have hray₄ := hray.one_le
  have hstrip : s.strip = s.start + 5 * s.room / 8 := rfl
  obtain ⟨-, hA⟩ := s.isCommon_axis hroom hP.circumference_pos hP.two_lt o ι a b c T L
  have hεδ := mul_pos hε.1 hδ
  obtain ⟨K₁, t₀, hK₁, ht₀, key⟩ := hP.exists_isWideCurve_const hD D (by positivity)
    (by linarith : ε * δ / 5 ≤ ℓ₀ / 4) hG₀ hA
    fun j => (s.point_invFun hroom hP.circumference_pos hP.two_lt (by linarith) j).1
  refine ⟨K₁, min t₀ (ℓ₀ / 8), hK₁, lt_min ht₀ (by linarith [hP.edge_mem_Ioc.1]), fun K' => ?_⟩
  intro s' A H μ B η N hH hHt hμ hμt hB hAc hFA hη Z hZ hZK hZκ hZh S₁ hS₁ hS₁t hS₁A hguided
    K κ ℓ K₂ ℓ₂ K₃ δ₁ η₁ t C u G₁ G₂ G x y k m n₁ n₀ σ₀ f e p' _ D₁ G₃ ς Λ₀ hP₁ hμℓ₂ ⟨hZℓ₂, hℓ₂⟩
    hconv hΛ₀ hG₃ R hR hς hGz fv ε₂ x₁ x₂ z₁ Λ d₁ X Ω' Z' D' hr hXμ hXΩ hXZ hXZ' hXS₁ hset hwide hXw
  obtain ⟨V, hGV⟩ := hguided G hGz
  have hz' := R.tendsto_edge hμ hP.two_lt hη
    (hς.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩) hGz
  obtain ⟨j, hςj⟩ : ∃ j, ς = 1 ∧ G = G₂ ∧ z = y ∧ j = m ∨ ς = -1 ∧ G = G₁ ∧ z = x ∧ j = k := by
    rcases hς with h | h
    exacts [⟨m, .inl ⟨h.1, h.2.1, h.2.2, rfl⟩⟩, ⟨k, .inr ⟨h.1, h.2.1, h.2.2, rfl⟩⟩]
  obtain ⟨hXv, hXσ, hXP, hXB⟩ : X.v = R.unit ∧ X.σ = Λ.σ ∧ X.P = Λ.P ∧ X.B = Λ.B := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hset
    obtain ⟨h1, h2, h3, h4, -, -⟩ := hwide.setting_eq
    exact ⟨h1, h2, h3, h4⟩
  have hXS := hXw.isCurveSetting
  have hℓ : 0 < ℓ := hP₁.edge_mem_Ioc.1.trans_le hℓ₂
  obtain ⟨hH', hint⟩ := s.isRaised_strip hH
  obtain ⟨W', hW'o, hW'c, hW's, -⟩ := hR.exists_isOpen
  have hε' : ε ∈ Ioo 0 (1 / 2) := ⟨hε.1, by linarith [hε.2]⟩
  have hd : 0 < d := two_pos.trans hP.two_lt
  obtain ⟨D₀, h, U, Q, hD₀N, hD₀r, rfl, hD₀m, hD₀c, hD₀R, hU, hQ, hQW, hst, hT, hh, hh0, hh1, hev,
    hE1, hE2, hE3, hE4, hE5⟩ := R.exists_setting_end hD hP₁.exponent_pos hℓ hμ
      (by linarith) hd.le hδ hδ hP.isSqueeze hε' hAc hFA D₁.isWhitneyDisk
      D₁.hasExponentialEnds hςj hz' hP hGV hH' (hHt.trans hint) hμt hη hB hXΩ hr (hXv ▸ hXS)
      (hXv ▸ hXw.isTransverseSection) (by rw [hXσ, hXP, hXB]; exact Λ.isSteady)
      (by rw [hXΩ, hXσ]; exact Λ.isPositiveMultiple) hW'o hW'c
      fun p hp h => hW's p (N.surface_subset_surfaceWith hp) h
  obtain ⟨rfl, rfl, rfl, rfl, hN⟩ := hD₀N
  obtain rfl := eq_of_heq hN
  -- the places on the rays
  have hx {r : ℝ} (hr : r ≤ s.handle.tubeLength - 1 / 2) :=
    D₀.field.axisPlace_add_eq_rayPlace hroom hP.circumference_pos hP.two_lt hr
      (by linarith : s.strip ≤ s.handle.tubeLength - 1 / 2)
  let Z₀ : StripSize g :=
    { Z with
      K := K₁
      κ := 3 * (K₁ / 2)
      K_pos := hK₁
      κ_pos := by positivity }
  have hq : Z.q = edgePlaces (D₀.field.rayPlace s s.right) := hZ.q_eq
  have hq' : Z.q' = edgePlaces (D₀.field.rayPlace s s.strip) := hZ.q'_eq
  have hα : Z.α = -(∑ j, |D₀.field.rayPlace s s.strip j| + 4 * D₀.μ) := hZ.α_eq
  have hx₁ := hx (r := s.right) (by linarith)
  have hx₂ := hx (r := s.strip) (by linarith)
  obtain ⟨X₀, hX1, hX2, hX3, hX4, hX5, hX6⟩ := key D₀ (min_le_left _ _) hD₀R hD₀r hT hU hQ hW'o hQW
    R.still hW'c hh hh0 hh1 (Z := Z₀) le_rfl rfl hZ.r_eq (by
      rw [show Z₀.ℓ = Z.ℓ from rfl, hZ.ℓ_eq]
      ring) hZ.p_eq (hq.trans (congrArg _ hx₁.symm)) (hq'.trans (congrArg _ hx₂.symm)) (fun i => by
      beta_reduce
      rw [hx₂, show Z₀.β = Z.β from rfl, hZ.β_eq, show Z₀.α = Z.α from rfl, hα]
      have h4 := neg_le_of_abs_le (Finset.single_le_sum
        (fun i _ => abs_nonneg (D₀.field.rayPlace s s.strip i)) (Finset.mem_univ i))
      constructor <;> linarith) hZh (hZ.two_mul_h.trans_le hint) hS₁ hS₁A
  simp only [hx₁, hx₂] at hX5
  obtain ⟨hXv₀, hXσ₀, hXP₀, hXB₀, -, -⟩ := hX5.setting_eq
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hX7 := hX6.mono (K' := Z.K) (κ' := Z.κ) (A' := Z.A) Z₀.r_pos hK₁ hZK Z₀.κ_pos.le hZκ le_rfl
  have hE1' : HasEnd D₀.field.frame (fun y => imQ (X₀.v 0 y))
      fun t y => imQ (R.unit (((ς : ℤ) : ℝ) * t) y) := by
    rw [hXv₀]
    exact hE1
  have hE2' : HasEnd D₀.field.frame (X₀.σ 0) fun t => Λ.σ (((ς : ℤ) : ℝ) * t) := by
    rw [hXσ₀, ← hXσ]
    exact hE2
  have hrest : D₀.field.IsRestingCurve s' D₀.u G z z' W X₀ :=
    ⟨hX1, K₀, κ₀, ℓ₀, _, Z₀.K, D₀, p, _, D, G₀, hP, by linarith [(le_min_iff.1 hμt).2], hℓ₀,
      ⟨rfl, rfl, rfl, rfl, .rfl⟩, hD₀r, rfl, hD₀m, hD₀c, hG₀, hW,
        by rwa [show ε * δ / 10 = ε * δ / 5 / 2 by ring]⟩
  -- the limits
  have hend₀ := hrest.isDiscEnd hX7.isCurveSetting hΛ₀ ς
  have h0y : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : M => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  have hend := hset.isDiscEnd hP₁ hμℓ₂ hℓ₂ (by linarith) hwide hXS hXZ
    (hς.imp (fun h => ⟨h.1, h.2.2⟩) fun h => ⟨h.1, h.2.2⟩) hz' hconv
    (v₀ := fun y => imQ (X₀.v 0 y)) (s₀ := X₀.σ 0)
    (imQCLM.continuous.comp (hX7.isCurveSetting.contMDiff.comp h0y).continuous) hE1'
    (hX7.isCurveSetting.isNormalSection.contMDiff.comp h0y) hE2'
  rw [show 4 * Z.ℓ = ε * δ / 10 by rw [hZ.ℓ_eq]; ring] at hend
  have hx0 (j : Fin g ⊕ Fin g) : D₀.field.rayPlace s s.strip j ≤ 0 := by
    have h1 := (D₀.field.rayPlace_add_le hroom hP.circumference_pos hP.two_lt
      ⟨hε.1.le, by linarith [hε.2]⟩ hμ le_rfl (add_zero s.strip).le (by linarith) j).2
    have h2 := D₀.field.delay_pos hμ (by linarith [hP.two_lt]) j
    have h3 : D₀.field.axisPlace 0 j = -D₀.field.delay j / (1 - 2 * ε) := by
      simp [AlignedField.axisPlace]
    rw [h3] at h1
    exact h1.trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le)
  have hzT : z ∈ torus (range ∘ a) ∩ torus (range ∘ b) :=
    ⟨D.isWhitneyDisk.2.2.1 ⟨I, by simp⟩ (by simp) (by simp),
      D.isWhitneyDisk.2.2.2 ⟨I, by simp⟩ (by simp) (by simp)⟩
  obtain ⟨hzn, hzc⟩ := hD.nodup_points hzT
  obtain ⟨hΛc, hΛb⟩ := hrest.contDiffOn_and_bijective hΛ₀
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := hend.exists_common_liftEnd hD hμ hε' hP.isSqueeze (by positivity) hx0
    hzn (fun h => hzc _ h ⟨0, by simp, rfl⟩) (hΛc.continuousOn.mono Ioo_subset_Icc_self)
    (fun x hx => (hΛb x (Ioo_subset_Icc_self hx)).surjective) hend₀ (fun _ _ _ _ => rfl)
    fun _ _ _ => rfl
  refine ⟨X₀, hrest, hX2, {
      isWide := hX7
      isStatic := ?_
      eq_empty := hX1
      connection_eq := fun t => ?_
      spinor_eq := fun t => ?_
      strength_eq := fun t => ?_
      mem_iff := fun t y => ?_
      stripTerm_eq := ?_
      hasEnd_field := hXv ▸ hE1'
      hasEnd_section := hXσ ▸ hE2'
      hasEnd_connection := ?_
      hasEnd_spinor := ?_
      hasEnd_strength := ?_
      eventually_mem := ?_
      exists_liftEnd := ⟨Q, hQ1, fun y hy => ?_, ?_⟩
      exists_norm_coefficient_le := fun {η'} hη' => ?_ }⟩
  · rw [hZ.c_eq]
    exact hX5.isStatic hD hD₀r hε (by linarith) hX1 hW
  · rw [hXP₀, (hst t).1]
  · rw [hXB₀, (hst t).2]
  · rw [hX4]
  · rw [hX3, hU]
    simp
  · exact hX5.stripTerm_eq (Z := Z) (by linarith [hε.2]) hP.edge_mem_Ioc.1
      (fun _ => by rw [hD₀m]) (fun j s x => by rw [hD₀c, D₀.field.curve_guide_const_eq]) hq hq' hX7
      (hX2 ▸ hS₁t)
  · rw [hXP₀]
    exact hE3
  · rw [hXB₀]
    exact hE4
  · rw [hX4, hXμ]
    exact hE5
  · intro y hy
    rw [hX3, hU] at hy
    exact hev y hy.2
  · obtain ⟨⟨j, b, h1, -, h2⟩, -⟩ := hQ2 y hy
    rw [hZ.r_eq, hq']
    exact ⟨j, b, h1, h2⟩
  · rw [hZ.r_eq, hq', hZ.c_eq]
    exact hQ3
  · obtain ⟨T₁, hT₁⟩ := hend.exists_norm_coefficient_le hZ (by linarith) hend₀ (fun _ _ _ => rfl)
      hXw hX7 hXZ' (by simp [hX1]) hη'
    obtain ⟨T₂, hT₂⟩ := exists_norm_potential_sub_le D₁ D
      (hς.imp (fun h => ⟨h.1, h.2.2⟩) fun h => ⟨h.1, h.2.2⟩)
      (by rcases Int.units_eq_one_or ς with h | h <;> simp [h]) hG₃.contDiffOn hG₀.contDiffOn hΛc
      (fun s hs => ContinuousLinearMap.isUnit_iff_bijective.2 (hΛb s hs)) hconv
      (convergesAtEnd_frameInChart_const D (fun q hq v => (hW q hq v).trans (hΛ₀ _ hq.1 v).symm) ς)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le) (by
        rw [le_div_iff₀ hc, sub_mul, div_mul_cancel₀ _ hc.ne']
        linarith) hXS₁ (hX2 ▸ hS₁) hη'
    exact ⟨max T₁ T₂, fun z hz => ⟨hT₂ z ((le_max_right _ _).trans hz), fun j =>
      ⟨fun _ => (hT₁ z ((le_max_left _ _).trans hz) j).1,
        (hT₁ z ((le_max_left _ _).trans hz) j).2⟩⟩⟩

/-- **Lines come to rest at a generator**, for all fine fields. -/
theorem exists_holds_hasRestingEnds (hD : IsPlugDiagram a b c T) {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} (hFT : IsThinning F)
    (hFw : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) {w : ℝ}
    (hw : 0 < w) {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
    {ε δ : ℕ → ℝ} {δ₀ : ℝ} (hA : IsAligning F w A P ν ε δ δ₀)
    -- the generator at the end, with its frame
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {z : SymmetricProductSpace S g}
    (D : RegularDisc p a b (c.symm 0) z z (.const _ z) 0) {z' : Fin g ⊕ Fin g → ℝ}
    (hz : ∀ j, P j (z' j) ∈ points z) {G₀ : ℕ → ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {W : ℕ → ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) z}
    (hG₀ : ∀ᶠ n in atTop, IsWideFrame D P ν (fun j _ => z' j) (ε n * δ n / 5) (G₀ n) ∧
      ∀ q ∈ strip, ∀ v, GLUB.fibreDeriv D.chart (q, CR.rep D.curve q) (G₀ n q v) = W n q.1 v) :
    ∃ K₀ : ℕ → ∀ {d : ℝ}, FineScale w d → ℝ,
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (M : ℝ), K₀ n { s with bound := M } = K₀ n s) ∧
    HoldsWithScale F w A P ν ε δ fun {n _ _ μ _} s η N => ∀ {Z : StripSize g},
      N.IsStripSize s Z → K₀ n s ≤ Z.K → 3 * (K₀ n s / 2) ≤ Z.κ →
    -- the potential on the strip
    ∀ {S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)},
      (∀ q ∈ strip, S₁ q =
        widePotential (Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)) (G₀ n)
          (-μ / (1 - 2 * ε n)) ((1 - 2 * ε n + 2 * μ) / (1 - 2 * ε n)) (q.1 + q.2 * I)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ t', S₁ (t, t') = S₁ (t, 0)) → ‖S₁‖ ≤ Z.A →
      N.HasRestingEnds s η z' (W n) Z S₁ := by
  have hzT : z ∈ torus (range ∘ a) ∩ torus (range ∘ b) :=
    ⟨D.isWhitneyDisk.2.2.1 ⟨I, by simp⟩ (by simp) (by simp),
      D.isWhitneyDisk.2.2.2 ⟨I, by simp⟩ (by simp) (by simp)⟩
  -- the bounds of the constant disc
  let C₀ (_ : ℕ) : ℝ := ∑ j, |z' j|
  have hC₀ (k : ℕ) : 0 ≤ C₀ k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hz'C (j : Fin g ⊕ Fin g) : |z' j| ≤ C₀ 0 :=
    Finset.single_le_sum (f := fun j => |z' j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  obtain ⟨K₁, ℓ₁, hℓ₁, hplan⟩ := hA.exists_isDiscPlan hFT hD hw D one_pos one_pos
    (C := C₀) (e := fun j _ => z' j) (fun j => isEdge_const (hz'C j) hC₀) fun j s r _ => by
      rw [stripForm_const]
      exact hz j
  obtain ⟨d₀, hguide⟩ := exists_forall_isGuided_const (o := o) (ι := ι) (L := L) hD hw hA.pos
    (fun j => ⟨hA.isCollar j, hA.isSqueeze j⟩) one_pos one_pos hC₀
  choose! Kg hguide using hguide
  let K' {d : ℝ} (s : FineScale w d) : ℝ := max (max K₁ 1) (Kg d s.handle)
  let ℓ' (n : ℕ) {d : ℝ} (s : FineScale w d) : ℝ := min (min ℓ₁ 1) (δ n / (2 * K' s))
  have hK' {d : ℝ} (s : FineScale w d) : 1 ≤ K' s := (le_max_right _ _).trans (le_max_left _ _)
  let E (n : ℕ) {d : ℝ} (s : FineScale w d) : Prop := 156 ≤ s.room ∧
    IsDiscPlan (F n) s.handle P ν (ε n) (δ n) (K' s) 1 (ℓ' n s) 9 (s.start + s.room / 2 + 3 / 2)
      s.strip s.right (fun ζ => stripForm (.const (closedBall (0 : ℂ) 1) z) (ζ.re, ζ.im))
      (fun j _ => z' j) ∧ ε n * δ n ≤ ℓ' n s ∧
    IsWideFrame D P ν (fun j _ => z' j) (ε n * δ n / 5) (G₀ n) ∧
    ∀ q ∈ strip, ∀ v, GLUB.fibreDeriv D.chart (q, CR.rep D.curve q) (G₀ n q v) = W n q.1 v
  have hE {d : ℝ} (s : FineScale w d) (hs : 156 ≤ s.room) (hd : 3 ≤ d) :
      ∀ᶠ n in atTop, ∀ M, E n { s with bound := M } := by
    have hKs : 0 < K' s := one_pos.trans_le (hK' s)
    filter_upwards [hplan, hG₀, hA.tendsto_right.eventually_le_const one_pos,
      hA.tendsto.eventually_le_const (lt_min (lt_min hℓ₁ one_pos)
        (by positivity : 0 < 1 / (2 * K' s)))] with n h1 h2 hδ hε M
    have hδ0 := hA.pos_right n
    have hε0 := hA.pos_left n
    obtain ⟨h3, h4⟩ := le_min_iff.1 hε
    have h5 : 0 < min ℓ₁ 1 := lt_min hℓ₁ one_pos
    refine ⟨hs, h1 _ (by linarith) hs _ ((le_max_left _ _).trans (le_max_left _ _)) _
      ⟨lt_min h5 (by positivity), (min_le_left _ _).trans (min_le_left _ _)⟩ ?_, ?_, h2⟩
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    · refine le_min (by nlinarith) ((le_div_iff₀ (by positivity)).2 ?_)
      rw [le_div_iff₀ (by positivity)] at h4
      nlinarith
  -- the numbers of its wide curve
  have hεδ (n : ℕ) : 0 < ε n * δ n := mul_pos (hA.pos_left n) (hA.pos_right n)
  have hone (n : ℕ) (d : ℝ) (s : FineScale w d) (h : E n s) :=
    h.2.1.hasRestingEnds hD D h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  choose! K₀ t₀ hK₀ ht₀ hone using hone
  let K₁ (n : ℕ) {d : ℝ} (s : FineScale w d) : ℝ := K₀ n d { s with bound := 0 }
  let t₁ (n : ℕ) {d : ℝ} (s : FineScale w d) : ℝ := t₀ n d { s with bound := 0 }
  -- the lines of the generator
  have hguided : HoldsWithScale F w A P ν ε δ fun {n d H μ _} s η N => ∀ G, N.IsStill η z' G →
      ∃ V, N.IsGuided (Kg d s.handle) 1 1 η (fun _ => z) (fun _ => G)
        (fun j => (N.guide j fun _ => z' j).curve) V := by
    refine .of_isFlat ⟨0, d₀, 1, one_pos, fun l d H a₀ a₁ b₁ _ hd hH _ _ => ?_⟩
    filter_upwards [hA.eventually_le] with n hn
    refine .of_forall fun K => .of_forall fun α H' hH' _ => ?_
    filter_upwards [eventually_ge_atTop (H.radius (d + 1) + 1)] with B hB
    obtain ⟨η₁, hη₁, h⟩ := hguide d hd H H' hH'.stretch_eq hH'.radius_eq (thin n) (F n) (A n) (ε n)
      (δ n) B ⟨hA.pos_right n, hn⟩ hB
    filter_upwards [Ioc_mem_nhdsGT hη₁] with η hη
    filter_upwards [h η hη] with μ h N _ G hG
    exact ⟨_, (h N z z' G hzT (fun j => ⟨hz j, hz'C j⟩) hG).2.2⟩
  refine ⟨K₁, fun n {d} s M => rfl, (((HoldsWithScale.of_sizes (F := F) (A := A) (P := P) (ν := ν)
    (ε := ε) (δ := δ) 156 3 hE (fun n {d} s => max (t₁ n s)⁻¹
      (2 * ((K₁ n s / 2) ^ 2 + |Real.log (δ n)| + d + 2)))
    (t := fun n {d} s η => min (min (t₁ n s) (ℓ' n s / 8)) (η / (4 * K' s))) ?_).and
    (hA.holds_sizes hFT hD hFw (e := 1) one_pos).holdsWithScale).and hguided).mono ?_⟩
  · intro n d s hs η hη
    have h1 : 0 < t₁ n s := ht₀ n d { s with bound := 0 } hs
    have h2 := hs.2.2.1
    have h3 := hK' s
    have h4 := hεδ n
    exact lt_min (lt_min h1 (by linarith)) (by positivity)
  rintro n d H μ B' s η N ⟨⟨⟨hEn, hH, hα, hη, hμ, hμt⟩, hd, hB, -, -, -, hNA, -⟩, hguided⟩ Z hZ hZK
    hZκ S₁ hS₁ hS₁t hS₁A
  obtain ⟨hμt, hμη⟩ := le_min_iff.1 hμt
  obtain ⟨hαt, hαh⟩ := max_le_iff.1 hα
  refine hone n d { s with bound := 0 } hEn s.bound hH hαt hμ (hμt.trans (min_le_left _ _))
    (by rw [← hH.radius_eq]; exact hB) (hA.isClosed n) (fun x hx hx2 => (hNA x hx hx2).1) hη hZ hZK
    hZκ (by linarith [hZ.two_mul_h]) hS₁ hS₁t hS₁A fun G hG => ?_
  obtain ⟨V, hV⟩ := hguided G hG
  refine ⟨V, hV.mono hμ (le_max_right _ _) ((min_le_left _ _).trans (min_le_right _ _)) ?_⟩
  have h1 := hK' s
  rw [le_div_iff₀ (by positivity)] at hμη
  nlinarith

end SeibergWitten.HeegaardPlug
