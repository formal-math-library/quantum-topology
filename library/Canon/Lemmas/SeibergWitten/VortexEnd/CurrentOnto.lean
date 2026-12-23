/-
Approximate solutions of the Seiberg-Witten equations near rigid currents, with uniform estimates.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameStructure
import Canon.Lemmas.EmbeddedContact.Nearby.GraphSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.CurrentSection
import Canon.Lemmas.SeibergWitten.VortexEnd.CurrentStart
import Canon.Lemmas.SeibergWitten.VortexEnd.EndVortices
import Canon.Lemmas.SeibergWitten.VortexEnd.NormalTubeExists
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange
import Canon.Lemmas.SeibergWitten.VortexEnd.SpinorLength
import Canon.Lemmas.SeibergWitten.VortexEnd.StartOnto
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableCurrent

/-!
# Approximate solutions near rigid currents

Near a rigid current there are approximate solutions of the Seiberg-Witten equations, with vortices
along the current and along the closed orbits at its ends. The equation is linearised at them. It is
onto, with uniform bounds, because the linearised equation of the current can be solved.

## Main result

* `SeibergWitten.VortexEnd.IsCurrentSection.exists_isUniformlyOnto`
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Filter Manifold MeasureTheory
open MonopoleFloer Polynomial FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {L : ℝ} {ι : Type*}
  {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {κ : ℝ} {f : ℂ → ℝ} {g : ℕ → ℂ → ℝ}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {x x' : Y → ℍ[ℝ]}
  {σ₀ : ℝ → Y → ℍ[ℝ]} [Finite ι] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {d : OrientationData α J}
  {E : TangentBundle (𝓡 3) Y → Y} {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} {l₀ : List ℝ}
  {p q : Set Y →₀ ℕ}

/-- **Approximate solutions near a rigid current** for which the linearised equation is uniformly
onto. At large times they are constant, with vortices along the closed orbits. -/
theorem IsCurrentSection.exists_isUniformlyOnto
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hα : Manifold3.IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hv : IsReebFrame o he α' v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hκ : 0 < κ)
    (hf : IsProfile κ f) (hg : ∀ d, IsRadialVortex κ d (g d)) (hT : ∀ i, (T i).IsAdapted he u v b)
    (hL : IsFlatBelow v L T) (C : RigidCurrent d α' (leftMul he v) E T B η l₀ p q)
    (hσ : IsCurrentSection he u v T k m m' ν C.graphCurve.image a a' x x' σ₀) :
    ∃ K : ℝ, ∀ (S₁ l₁ ε₁ : ℝ) (r₁ : ℝ → ℝ → ℝ), 0 < ε₁ → (∀ S l, 0 < r₁ S l) →
      ∃ (S l r d ε K' : ℝ) (σ P B : ℝ → Y → ℍ[ℝ]) (w w' : Fin 3 → Y → ℍ[ℝ])
        (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
        S₁ ≤ S ∧ l₁ ≤ l ∧ r ≤ r₁ S l ∧ 0 < ε ∧ ε ≤ ε₁ ∧
        IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R ∧
        IsPositiveMultiple (simpleRegion T k m m' (S + 2 * l) r (1 / 2)) ε σ₀ σ ∧
        (∀ j, HasEnd e (w j) (fun s => ![σ, P, B] j (-s)) ∧ HasEnd e (w' j) (![σ, P, B] j)) ∧
        IsSolvable he u (fun _ => v) σ P B d foot
          (curveRegion σ d foot (simpleRegion T k m m' (S + l) r (1 / 2)))
          (curveRegion σ d foot (simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2))) K (1 / 4) ∧
        ∀ τ : ℝ, 0 < τ → τ < 1 →
          ∃ (A φ : ℝ → ℝ → Y → ℍ[ℝ]) (n : ℝ → ℝ → Y → Fin 3 → ℝ),
            (∀ᶠ ρ in atTop,
              IsStart he u v T k m m' ν κ ρ S (2 * l) r (ρ ^ (τ - 1)) ε K' f σ P B a a' (A ρ)
                (φ ρ) ∧
              (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t → ∀ y, n ρ (s * t) y = n ρ (s * ρ ^ τ) y ∧
                A ρ (s * t) y = A ρ (s * ρ ^ τ) y ∧ φ ρ (s * t) y = φ ρ (s * ρ ^ τ) y) ∧
              IsUniformlyOnto he u (fun _ => v) (n ρ) τ ρ (fun _ _ => 1) (A ρ) (φ ρ) ∧
              let E := pathError he u (fun _ y => (2 * κ * ρ ^ 2) • v y - b y) (A ρ) (φ ρ)
              (∀ t y, ‖A ρ t y‖ ≤ ρ ^ (1 + τ) ∧ ‖φ ρ t y‖ ≤ ρ ^ (1 + τ) ∧ ‖E t y‖ ≤ ρ ^ (1 + τ)) ∧
              ∀ s, windowMean e E s ≤ ρ ^ (τ - 1)) ∧
            ∀ δ : ℝ, 0 < δ → ∀ᶠ ρ in atTop,
              (∀ q ∈ ({(-1, m), (1, m')} : Set (ℝ × (ι → ℕ))),
                HasVortices T g q.2 δ ρ fun y => (√(2 * κ * ρ ^ 2))⁻¹ •
                  alphaPart (v y) (direction he u y) (φ ρ (q.1 * ρ ^ τ) y)) ∧
              ∀ t y, δ ≤ ‖σ₀ t y‖ → 1 - δ ≤ ‖(√(2 * κ * ρ ^ 2))⁻¹ •
                alphaPart (v y) (direction he u y) (φ ρ t y)‖ := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv0 := hv.contMDiff
  have hv1 := hv.dotProduct_self
  obtain ⟨c, c', j, j', S₂, hc, hc', hx, hx', hs, hs'⟩ := hσ.exists_end
  have hZ (p : ℝ × Y) (hp : p ∈ C.graphCurve.image) (i : ι) (t : ℝ) (hi : k i ≠ 0) :
    p.2 ≠ T i (t, 0) := hσ.ne_core p hp i t hi
  have htube (l : ℝ) := exists_isNormalTube hn hn1 hv0 hv1 hL.disjoint hσ.isSectionAt hc hc' hx hx'
    hs hs' (l := l)
  have hk (i : ι) (hi : 1 < k i) : 1 < m i ∧ 1 < m' i :=
    ⟨hi.trans_le ((htube 0).1 i).1, hi.trans_le ((htube 0).1 i).2⟩
  have hnd (i : ι) (_ : k i = 1) : (T i).IsNondegenerate := fun w hw hw' =>
    hL.isNondegenerate i 1 one_pos w hw (by simpa using hw')
  have hν (i : ι) (hi : 1 < m i ∨ 1 < m' i) := (hσ.rotation_eq i hi).2
  -- the equation of the curve
  obtain ⟨N, x₀, K₀, Ω, hbox, hcover⟩ := C.exists_isNormalBox
  obtain ⟨K, l₂, S₃, hK⟩ := exists_isSolvable hu hu0 hv0 hv1 C.isFramedCurve hbox hcover
    C.isRigidGraph.contMDiffOn C.isRigidGraph.exists_lt rfl hT hL.disjoint hk
    (C.hasComplexPlanes_graph hα hJ (isInvariantStructure_leftMul hv)) C.injOn_graph
    C.continuous_weight C.tsupport_subset C.isRigidGraph.isRegularTerm hnd
    (σ₀ := σ₀) (c := c) (c' := c') (C.image_graph ▸ hZ) (C.image_graph ▸ hσ.isSectionAt)
    (C.image_graph ▸ hc) (C.image_graph ▸ hc')
  obtain ⟨l₃, S₆, ε₂, hε₂, honto⟩ := exists_isUniformlyOnto_of_isStart hu hu0 hv0 hv1 hκ hf hT
    hL.disjoint hk hσ.rotation_eq (S₀ := S₂) (a := a) (a' := a') (fun i hi => by
      simpa using (hs i hi).isSheets) (fun i hi => by simpa using (hs' i hi).isSheets) K
  refine ⟨K, fun S₁ l₁ ε₁ r₁ hε₁ hr₁ => ?_⟩
  have hε := lt_min (lt_min hε₁ hε₂) one_pos
  obtain ⟨l, hl⟩ : ∃ l, l₁ ≤ l ∧ l₂ ≤ l ∧ l₃ ≤ l ∧ 1 ≤ l := ⟨max l₁ (max l₂ (max l₃ 1)), by simp⟩
  have hl0 : 0 < 2 * l := by linarith [hl.2.2.2]
  obtain ⟨S₄, h4⟩ := exists_isStart hn hn1 hv0 hv1 hT hL.disjoint hν hZ hσ.isSectionAt hc hc' hx hx'
    hs hs' hl0.le hb hκ hf hε
  obtain ⟨-, S₅, h5⟩ := htube l
  obtain ⟨r₇, hr₇, h7⟩ := exists_hasVortices_of_isStart hn1 hv1 hT hL.disjoint hσ.isSectionAt hc hc'
    hx hx' hs hs' hκ hf hg
  obtain ⟨S₈, h10⟩ := ((isSurfaceSection_of_hasPolynomialEnd hn hv0 hv1 hL.disjoint hν hZ
    hσ.isSectionAt hc hc' hx hx' hs hs').hasSurface hT hL.disjoint).exists_le_norm_alphaPart hn hn1
      hκ hf
  obtain ⟨S, hS⟩ : ∃ S, S₁ ≤ S ∧ S₃ ≤ S ∧ S₄ ≤ S ∧ S₅ ≤ S ∧ S₆ ≤ S ∧ S₈ ≤ S :=
    ⟨max S₁ (max S₃ (max S₄ (max S₅ (max S₆ S₈)))), by simp⟩
  obtain ⟨hS₁, hS₃, hS₄, hS₅, hS₆, hS₈⟩ := hS
  obtain ⟨r₄, hr₄, h4⟩ := h4 _ hS₄
  obtain ⟨r₅, hr₅, h5⟩ := h5 _ hS₅
  obtain ⟨r₃, hr₃, h3⟩ := hK _ _ hl.2.1 hS₃
  replace hr₁ := hr₁ S l
  obtain ⟨r, hr, hr', hrl⟩ : ∃ r, 0 < r ∧ (r ≤ r₃ ∧ r ≤ r₄ ∧ r ≤ r₅ ∧ r ≤ r₇) ∧ r ≤ r₁ S l :=
    ⟨min (min r₃ (min r₄ (min r₅ r₇))) (r₁ S l), by positivity, by simp⟩
  obtain ⟨σ, P, B, w, w', d₀, K', foot, R, hσn, hσr, hσw, hσp, hst⟩ := h4 _ hr hr'.2.1
  obtain ⟨d', hd', htu⟩ := h5 _ _ _ σ P B foot R hr hr'.2.2.1 hσn hσp hσr
  have hso := h3 hr'.1 htu hσp
  refine ⟨S, l, r, d', _, K', σ, P, B, w, w', foot, R, hS₁, hl.1, hrl, hε,
    (min_le_left _ _).trans (min_le_left _ _), htu, hσp, hσw,
    hso, fun τ hτ hτ1 => ?_⟩
  obtain ⟨δ, ρ₁, hδ, h8⟩ := honto hS₆ hl.2.2.1 htu (hσw 0).1 (hσw 0).2 hso K' τ hτ
  obtain ⟨ρ₂, h9⟩ := hst τ hτ
  choose! A φ hA hAc hE using h9
  choose! n hnc hon using h8
  refine ⟨A, φ, n, ?_, fun δ' hδ' => ?_⟩
  · filter_upwards [eventually_ge_atTop ρ₁, eventually_ge_atTop ρ₂,
      (tendsto_rpow_neg_atTop (sub_pos.2 hτ1)).eventually_le_const hδ] with ρ h1 h2 h6
    exact ⟨hA ρ h2, fun s hs t ht y => ⟨hnc ρ h1 s hs t ht y, hAc ρ h2 s hs t ht y⟩,
      hon ρ h1 _ _ ((hA ρ h2).mono (by simpa using h6)
      ((min_le_left _ _).trans (min_le_right _ _))), hE ρ h2⟩
  · obtain ⟨ρ₃, h6⟩ := h7 hr'.2.2.2 hσn (hσw 0).1 (hσw 0).2 hσp τ δ' hτ hτ1 hδ'
    obtain ⟨ρ₄, h11⟩ := h10 hS₈ hl0 (fun i => by linarith [htu.lt_radius i]) (hσn.mono sdiff_subset)
      (hσp.mono sdiff_subset le_rfl fun _ _ => rfl) (min_le_right _ _) δ' hδ'
    filter_upwards [eventually_ge_atTop ρ₂, eventually_ge_atTop ρ₃, eventually_ge_atTop ρ₄,
      eventually_ge_atTop 1] with ρ h1 h2 h3 h4
    refine ⟨h6 ρ h2 _ _ (hA ρ h1) _ le_rfl, fun t y hy => ?_⟩
    have h5 := h11 ρ h3 _ _ (((hA ρ h1).mono (Real.rpow_le_one_of_one_le_of_nonpos h4
      (sub_nonpos.2 hτ1.le)) le_rfl).isSurfaceStart 0) t y (by simp [emptyStillSet]) hy
    have hρ0 := one_pos.trans_le h4
    rwa [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      le_inv_mul_iff₀ (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hρ0.le, mul_comm,
      mul_comm √(2 * κ), ← mul_one (2 * κ)]

end SeibergWitten.VortexEnd
