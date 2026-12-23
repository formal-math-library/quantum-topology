/-
Signed systems of linearised monopole equations at the flow lines of rigid currents.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SignedLines
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.CurrentLine
import Canon.Lemmas.SeibergWitten.VortexSurface.SignedCurrents

/-!
# Signed systems at the flow lines of rigid currents

For large perturbations, there are systems of linearised Seiberg-Witten equations at the flow lines
near rigid currents, whose signs are the signs of the currents up to signs of their ends.

## Main result

* `SeibergWitten.VortexSurface.IsFlatPath.exists_isSignedSystem`
-/

open EmbeddedContact Filter MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexLine
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ c : ℝ} {ι : Type} [Fintype ι]
  {T : ι → LinearTube (P.frame 0)} {g : ℕ → ℂ → ℝ}
  {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {k : GeneratorBelow α Γ L → ℤ}
  {d : FarFloer.Taubes.OrientationData α J}
  (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α)
  (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁) (hL' : ∀ q : ι → ℕ, ∑ i, q i * (T i).period ≠ L)
  (hc : IsZeroEnergy P α' v c) (hx : IsVortexFamily P α' v c T g x k) (hJ : IsRegularStructure α J)
  (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T)

include hα hn hP hL hL' hc hx hJ

/-- The flow lines near the starts of rigid currents have systems with the signs of the currents. -/
private theorem IsFlatPath.exists_isSignedSystem_start [MeasurableSpace Y] [BorelSpace Y] :
    ∃ (δ a : ℝ) (F F' : GeneratorBelow α Γ L → FunctionBorder Y)
      (ζ : GeneratorBelow α Γ L → ℤˣ), 0 < a ∧ (∀ m, Even (F m).m) ∧ ∀ k,
      ∃ (χ : ℝ → Y → ℝ) (c : FunctionBorder Y) (s₀ : ℝ) (z : ℝ → ℝ → MonopoleFloer.Field Y),
        IsCurrentLine P α' v x (R.upper k) (R.lower k) (R.current k).toCurrent z ∧
        (∀ (r : ℕ → ℝ) (y : ℕ → ℝ → MonopoleFloer.Field Y), Tendsto r atTop atTop →
          (∀ n, ∃ f, IsLineBetween P (r n) (x (r n) (R.lower k)) (x (r n) (R.upper k)) f (y n)) →
          HasCurrentLimit P α' v r y (R.upper k).1.1 (R.lower k).1.1 (R.current k).toCurrent →
            ∀ᶠ n in atTop, IsSameLine P (r n) (y n) (z (r n))) ∧
        ∀ᶠ r in atTop, ∃ h ∈ gaugeGroup Y, ∃ K 𝒮,
          IsSignedSystem (P.isLocalFrameOn 0) (P.datum 0).field v r δ a s₀ K
            (fun t => gaugeField (P.isLocalFrameOn 0) (P.datum 0).field h (z r t)) χ c
              (F (R.lower k)) (F' (R.lower k)) (F (R.upper k))
                ((R.current k).sign * ζ (R.upper k) * ζ (R.lower k)) 𝒮 := by
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y : Y =>
      (⟨y, (P.datum 0).field y⟩ : TangentBundle (𝓡 3) Y) := (P.datum 0).contMDiff_field
  have hu0 := (P.datum 0).field_ne_zero
  obtain ⟨f, hf⟩ := exists_isProfile (κ := 1 / 2) (by norm_num)
  choose ν a a' s s' σ hσ using fun k => hP.exists_isCurrentSection hα hL hL' hc hx (R.current k)
  obtain ⟨c, a₀, hc₀, ha₀, h1⟩ := VortexEnd.exists_isSignedSystem (he := P.isLocalFrameOn 0) hu hu0
    hP.isReebFrame.contMDiff hP.isReebFrame.dotProduct_self (κ := 1 / 2) (by norm_num) hf
    hP.isAdapted hP.isFlatBelow.disjoint
  choose δ₀ hδ₀ h1 using fun k => h1 (hσ k)
  obtain ⟨δ₁, hδ₁, h2⟩ := hP.exists_hasSystemSign hα hn hJ hL R
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ, (∀ k, δ ∈ Ioc 0 (δ₀ k)) ∧ δ ∈ Ioo 0 δ₁ :=
    ((eventually_all.2 fun k => Ioc_mem_nhdsGT (hδ₀ k)).and (Ioo_mem_nhdsGT hδ₁)).exists
  obtain ⟨F, F', ζ, hF, h2⟩ := h2 δ hδ0.1 hδ0.2
  refine ⟨c * δ, a₀, F, F', ζ, ha₀, hF, fun k => ?_⟩
  obtain ⟨χ, b, N, s₀, K, l₀, S₁, hχ, hχ', h2⟩ := h2 k (hσ k)
  obtain ⟨C, hC, h3⟩ := hP.exists_isNearbyLine hα hn hL hc hx hJ R k (hσ k) hf
  obtain ⟨l₂, S₂, ε₂, τ₂, hε₂, hτ₂, h1⟩ := h1 k N K C hC
  choose! r₀ hr₀ h2 using h2
  obtain ⟨S, l, r₁, δ', ε, M, τ, σ', P', B', foot, R', A, φ, m, z, hS, hl, hr, hε, hτ, hτ', hT,
    hσ', hst, hz, h3⟩ := h3 (max S₁ S₂) (max l₀ l₂) ε₂ τ₂
      (fun S l => if 0 < r₀ l S then r₀ l S else 1) hε₂ hτ₂ fun S l => by
        split_ifs with h
        exacts [h, one_pos]
  obtain ⟨hS₁, hS₂⟩ := max_le_iff.1 hS
  obtain ⟨hl₀, hl₂⟩ := max_le_iff.1 hl
  refine ⟨χ, b, s₀, z, hz, h3, ?_⟩
  rw [if_pos (hr₀ l S hl₀ hS₁)] at hr
  have h4 := h1 hS₂ hl₂ hT hσ' hδ0.1.le (hδ k).2 hχ hχ' (h2 l S hl₀ hS₁ hr hT hσ') M τ hτ hτ'
  have h5 (ρ : ℝ) : 2 * (1 / 2) * ρ ^ 2 = ρ ^ 2 := by ring
  simp only [h5, Pi.zero_apply, sub_zero] at h4
  have h6 : ∀ᶠ ρ in atTop, ∃ h ∈ gaugeGroup Y, ∃ K 𝒮,
      IsSignedSystem (P.isLocalFrameOn 0) (P.datum 0).field v (ρ ^ 2) (c * δ) a₀ s₀ K
        (fun t => gaugeField (P.isLocalFrameOn 0) (P.datum 0).field h (z (ρ ^ 2) t)) χ b
          (F (R.lower k)) (F' (R.lower k)) (F (R.upper k))
            ((R.current k).sign * ζ (R.upper k) * ζ (R.lower k)) 𝒮 := by
    filter_upwards [hst, h4] with ρ ⟨h6, h7, V, h8⟩ h4
    exact h4 (h6.mono le_rfl hε) h7 h8
  filter_upwards [Real.tendsto_sqrt_atTop.eventually h6, eventually_ge_atTop 0] with r h7 h8
  rwa [Real.sq_sqrt h8] at h7

/-- **The flow lines of rigid currents** have systems with the signs of the currents. -/
theorem IsFlatPath.exists_isSignedSystem {z : Fin R.card → ℝ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ k, IsCurrentLine P α' v x (R.upper k) (R.lower k) (R.current k).toCurrent (z k)) :
    ∃ (δ a : ℝ) (F F' : GeneratorBelow α Γ L → FunctionBorder Y)
      (ζ : GeneratorBelow α Γ L → ℤˣ), 0 < a ∧ (∀ m, Even (F m).m) ∧ ∀ k,
      ∃ (χ : ℝ → Y → ℝ) (c : FunctionBorder Y) (s₀ : ℝ), ∀ᶠ r in atTop, ∃ h ∈ gaugeGroup Y,
        ∃ t₀ K 𝒮, IsSignedSystem (P.datum r).isLocalFrameOn (P.datum r).field v r δ a s₀ K
          (fun t => gaugeField (P.datum r).isLocalFrameOn (P.datum r).field h (z k r (t + t₀))) χ c
            (F (R.lower k)) (F' (R.lower k)) (F (R.upper k))
              ((R.current k).sign * ζ (R.upper k) * ζ (R.lower k)) 𝒮 := by
  borelize Y
  obtain ⟨δ, a, F, F', ζ, ha, hF, h1⟩ := hP.exists_isSignedSystem_start hα hn hL hL' hc hx hJ R
  refine ⟨δ, a, F, F', ζ, ha, hF, fun k => ?_⟩
  obtain ⟨χ, b, s₀, z₀, -, h2, h3⟩ := h1 k
  have h4 : ∀ᶠ r in atTop, IsSameLine P r (z k r) (z₀ r) := by
    refine eventually_iff_seq_eventually.2 fun r hr => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (hz k).eventually_isLineBetween)
    have hN (n : ℕ) := (hN (n + N) (Nat.le_add_left _ _)).1
    have hr' := hr.comp (tendsto_add_atTop_nat N)
    rw [← map_add_atTop_eq_nat N, eventually_map]
    exact h2 _ _ hr' (fun n => ⟨1, hN n⟩) ((hz k).hasCurrentLimit _ hr' hN)
  refine ⟨χ, b, s₀, ?_⟩
  filter_upwards [h3, h4] with r ⟨h, hh, K, 𝒮, h5⟩ ⟨g, hg, s, h6⟩
  have h7 (t : ℝ) : gaugeField (P.datum r).isLocalFrameOn (P.datum r).field
      (fun y => (g y)⁻¹ * h y) (z k r (t + -s)) =
        gaugeField (P.datum r).isLocalFrameOn (P.datum r).field h (z₀ r t) := by
    have hu0 := (P.datum r).field_ne_zero
    rw [h6, neg_add_cancel_right]
    exact (gaugeField_gaugeField hu0 hh (inv_mem_gaugeGroup hg) _).symm.trans
      (congrArg _ (gaugeField_inv_gaugeField hu0 hg _))
  refine ⟨_, mul_mem_gaugeGroup (inv_mem_gaugeGroup hg) hh, -s, K, 𝒮, ?_⟩
  obtain ⟨e, he, n, h₁, h₂, h₃, h₄, h₅, rfl⟩ := hP.toIsReebPath.exists_eq
  exact Eq.subst (motive := fun y => IsSignedSystem _ _ v r δ a s₀ K y χ b _ _ _ _ 𝒮)
    (funext h7).symm h5

end SeibergWitten.VortexSurface
