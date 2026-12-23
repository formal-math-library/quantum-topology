/-
Solutions of the Seiberg-Witten equations near a rigid surface are determined by their clocks.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.PositionsOfClocks
import Canon.Lemmas.SeibergWitten.MovingPath.SurfacePhases
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceCounts
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceKernel
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceNearZero

/-!
# Solutions near a rigid surface

Two solutions whose zeros are near a surface that is rigid up to finitely many clocks differ by
phases if they have the same clocks. If there are no clocks, the solutions have to solve the
equations only over a part of the three-manifold, and differ by phases there.

## Main results

* `SeibergWitten.VortexEnd.StillSet.IsRigidSurface.eventually_isNearWithin`.
* `SeibergWitten.VortexEnd.StillSet.IsRigidSurface.exists_hasPhaseNear_over`: solutions over a part
  of the three-manifold.
-/

open Complex EmbeddedContact.Ends Filter Metric Set Topology
open SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open SeibergWitten.MovingPath (HaveBoundsOver IsNearOver IsNormalSolutionOver IsSteadySurface)
open SeibergWitten.MovingPath (IsTangentOver exists_le_dist zeroSet)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The limits of a surface at the ends lie in each closed set over which the surface lies. -/
private theorem mem_of_isSteadySurface {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {d : ℝ → Y → Fin 3 → ℝ}
    {S : Set (ℝ × Y)} {O C : Set Y} {d' : ℤˣ → Y → Fin 3 → ℝ} {L : ℤˣ → Set Y}
    (hS : IsSteadySurface he d S O d' L) (hC : IsClosed C) (hSC : ∀ p ∈ S, p.2 ∈ C) {ς : ℤˣ} {y : Y}
    (hy : y ∈ L ς) (hO : y ∈ O) : y ∈ C := by
  obtain ⟨Ψ, Ψ', h0, K, J, J', -, h1, h2⟩ := hS.exists_tendstoAxisChart ς y hO hy
    (fun n => (ς : ℤ) * n) (by
      rcases Int.units_eq_one_or ς with rfl | rfl <;> simpa using tendsto_natCast_atTop_atTop)
  have h3 := (h2 0 (mem_ball_self two_pos)).snd_nhds
  rw [h0] at h3
  exact hC.mem_of_tendsto h3 (h1.mono fun n hn => hSC (EmbeddedContact.raise ((ς : ℤ) * n) (Ψ n 0))
    ((hn.mem_iff 0 (mem_ball_self two_pos)).2 rfl))

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {J ι : Type*} [Finite J] [Finite ι] {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → VortexLine.LinearTube e} {k m m' : ι → ℕ}
  {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]}
  (h : N.HasSurface v μ T k m m' ν V Z a a' σ) (hN : N.IsSlow (1 / 10)) {χ : J → Y → ℝ}
  (hχ : N.AreCutoffs (1 / 4) χ) {q : ℕ} {b : Fin q → ℝ → ℝ}
  (hb : ∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i)) {η : Fin q → Y → Fin 3 → ℝ}
  (hη : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i))
  (hR : N.IsRigidSurface χ v T k m m' ν V Z σ b η) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
  {W : ℕ → ℝ → Y → Fin 3 → ℝ} {K : ℝ}
  (hW : ∀ᶠ n in atTop,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => W n p.1 p.2) ∧
      ∀ t y h, ‖VortexSurface.pathDeriv e (W n) t y h‖ ≤ K * r n * ‖h‖)
  (hWN : ∀ n t, ∀ y ∈ N.domain, W n t y = r n • N.field y)
  (hWT : ∀ n t i (p : ℝ × ℂ), ‖p.2‖ < (T i).radius → W n t (T i p) = r n • ![1, 0, 0])
  {M : ℕ} {κ : Y → EuclideanSpace ℝ (Fin M)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin M)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin M)) κ y))
  {σ' : ℝ → Y → ℍ[ℝ]} (hσ : ∀ η > 0, ∃ δ > 0, ∀ t y, ‖σ' t y‖ < δ →
    ∃ q : ℝ × Y, dist (t, κ y) (q.1, κ q.2) ≤ η ∧ (q ∈ N.surface V Z ∨
      q.2 ∈ N.domain ∧ N.field q.2 = 0 ∨ ∃ i s, k i ≠ 0 ∧ T i (s, 0) = q.2))
  {E : ℝ} {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}

include hu hu0 h hN hχ hb hη hR hr hWN hWT hκ hσ

section Part

variable {O C : Set Y} (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
  (hNO : ∀ j, (N.chart j).toFun '' (N.chart j).region ⊆ O)
  (hTO : ∀ i, (T i).image (T i).radius ⊆ O) (hVC : ∀ p ∈ N.surface V Z, p.2 ∈ C)
  (hz : ∀ j, HasZeroLimitOver he u O E r W σ' (z j))
  (hz' : HaveBoundsOver he u r W (N.unitField v) (O ∩ {y | y ∈ N.domain → N.field y ≠ 0}) z)
  (hm : ∀ j i (ς : ℤˣ), ∃ s ∈ Ioo 0 (T i).radius, ∀ᶠ n in atTop, ∃ᶠ t : ℝ in atTop,
    HasWinding (fun x => tubeSection he u (T i) (ν i)
      (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
        (((ς : ℤ) * t : ℝ), s * exp (2 * Real.pi * x * I))) 1 (if ς = 1 then m' i else m i))
  (h1 : ∀ A, IsCompact A → A ⊆ O ∩ N.offZeros T → ∀ η > 0, ∀ᶠ n in atTop,
    IsNearOver κ A (η / √(r n)) (zeroSet he u (W n) (z 1 n)) (N.surface V Z))

include hO hC hCO hNO hTO hVC hz hz' hm h1

/-- Solutions over `O` with the same clocks differ by phases. If there are clocks, then `O` is the
whole three-manifold. -/
private theorem exists_hasPhaseNear_of_clocks (hq : Fin q → O = univ)
    (hclock : ∀ i, ∀ᶠ n in atTop,
      curvatureMean he u (b i) (η i) (z 1 n) = curvatureMean he u (b i) (η i) (z 0 n))
    {A : Set Y} (hA : IsCompact A) (hAO : A ⊆ O) : ∃ K, ∀ δ X : ℝ, 0 < δ → 0 < X →
      ∀ᶠ n in atTop, ∀ t, ∀ y ∈ A,
        HasPhaseNear he u K X δ (localScale (W n) (r n) t y) (z 0 n) (z 1 n) (t, y) := by
  have hdir := contMDiff_direction he u hu hu0
  have hn (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hN1 : N.IsSlow 1 := hN.mono (by norm_num)
  have hP : IsOpen (O ∩ N.offZeros T) := hO.inter N.isOpen_offZeros
  -- the ends
  choose v' μ' σ₁ k' L h2 hL h3 h4 using hR.exists_end
  have h5 (ς : ℤˣ) : N.surface V (univ ×ˢ L ς) =
      univ ×ˢ {y | (0, y) ∈ N.surface V (univ ×ˢ L ς)} := by
    ext p
    simp [StillSet.surface]
  have hS' {P : Set Y} (hP : IsOpen P) (hPT : P ⊆ N.offZeros T) :=
    h.isSteadySurface hdir hn hN1 (fun ς y => (h2 ς y).1) (fun ς y => (h2 ς y).2) hP hPT
    (L := fun ς => {y | (0, y) ∈ N.surface V (univ ×ˢ L ς)}) fun ς y hy => or_congr_left (by
      refine and_congr_left fun hyV => ?_
      have h6 := ((h3 ς).isMovingSectionAt (0, y) hyV).eventually_eq_zero_iff.self_of_nhds
      simp only [mem_prod, mem_univ, true_and] at h6 ⊢
      exact ⟨fun h7 => h6.2 (.inl h7), fun h7 => (h6.1 h7).resolve_right
        fun ⟨i, t, _, h8⟩ => (hPT hy).2 i t h8.symm⟩)
  have hS := hS' hP inter_subset_right
  have h6 (ς : ℤˣ) (X : ℝ × Y → ℍ[ℝ]) (hX : ∃ M, ∀ p, ‖X p‖ ≤ M) (hX' : IsNormalSolutionOver he
      (fun _ => N.unitField (fun _ => v' ς) 0) (univ ×ˢ {y | (0, y) ∈ N.surface V (univ ×ˢ L ς)})
        (O ∩ N.offZeros T) X) : IsTangentOver he (fun _ => N.unitField (fun _ => v' ς) 0)
          (univ ×ˢ {y | (0, y) ∈ N.surface V (univ ×ˢ L ς)}) (O ∩ N.offZeros T) X := by
    have h7 : IsNormalSolutionOver he (fun _ => N.unitField (fun _ => v' ς) 0)
        (univ ×ˢ {y | (0, y) ∈ N.surface V (univ ×ˢ L ς)}) (N.offZeros T) X := fun p hp hpT =>
      hX' p hp ⟨hCO (mem_of_isSteadySurface (hS' N.isOpen_offZeros subset_rfl) hC.isClosed hVC
        hp.2 hpT), hpT⟩
    rw [← h5] at h7 ⊢
    exact fun p hp hpO => (h3 ς).isTangentOver (Ψ := ![]) (J' := ![]) (K := 0) hu hu0
      (fun p hp i t => hL ς p.2 hp.2 i t) hN hχ (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (h4 ς) hX h7 (fun i => i.elim0) p hp hpO.2
  -- the zeros of both solutions tend to the surface, and they are simple
  have h7 (j : Fin 2) (A : Set Y) (hA : IsCompact A) (hAO : A ⊆ O ∩ N.offZeros T) (η : ℝ)
      (hη : 0 < η) := StillSet.eventually_isNearOver hn hr hκ hσ (hz j) hz' hP hA hAO hη
  have hc (j : Fin 2) := hR.countsOneOver h hC hCO hNO hTO hVC hdir hn hr hWT hκ hσ hS (hz j) hz' hN
    (hm j)
  have hk (j : Fin 2) (i : ι) := hR.eventually_hasWinding_core h hTO hdir hn hr hWT hκ hσ hS (hz j)
    hz' (hc j) (hm j i 1)
  -- the positions off the zeros of the field and the orbits
  have hz₀ : HaveBoundsOver he u r W (N.unitField v) (O ∩ N.offZeros T) z :=
    fun A hA hAO => hz' A hA (hAO.trans fun y hy => ⟨hy.1, hy.2.1⟩)
  have h8 (y : Y) (hyO : y ∈ O) (hy : y ∉ O ∩ N.offZeros T) :
      (y ∈ N.domain ∧ N.field y = 0) ∨ ∃ i t, T i (t, 0) = y := by
    by_contra! h8
    exact hy ⟨hyO, h8⟩
  obtain ⟨A₀, C₀, hA₀, hA₀O, h9⟩ := MovingPath.exists_isNearOver_of_local hP
    (Z := fun n => zeroSet he u (W n) (z 0 n)) (κ := κ) (r := r) (S := N.surface V Z) fun y hy => by
      by_cases hyO : y ∈ O
      · obtain ⟨hy, hy0⟩ | ⟨i, t, rfl⟩ := h8 y hyO hy
        · exact hR.exists_isNearOver_zero h hN1 hdir hn hr hWN hκ hσ hy hy0 hNO (hz 0)
        · exact hR.exists_isNearOver_core h hTO hdir hn hr hWT hκ hσ hS hz hz' hc
            (fun j _ => hk j i) 0 t
      -- off `O` there are no zeros
      obtain ⟨B, hB, hBc, hBC⟩ := exists_mem_nhds_isClosed_subset
        (hC.isClosed.isOpen_compl.mem_nhds fun h9 => hyO (hCO h9))
      obtain ⟨c, hc, h9⟩ :=
        exists_le_dist hκ.1.continuous hκ.2.1 hBc hC.isClosed (disjoint_left.2 hBC)
      refine ⟨B, hB, ∅, 0, isCompact_empty, empty_subset _, fun A hA hAO η hη => ⟨1, one_pos, ?_⟩⟩
      filter_upwards [h7 0 A hA hAO (c / 2) (half_pos hc)] with n hn H _ _ _ p hp hpA
      obtain ⟨q, hq, h10⟩ := hn p hp hpA.1
      linarith [(h9 p.2 hpA.2 q.2 (hVC q hq)).trans ((le_max_right _ _).trans h10)]
  -- the clocks
  choose K₁ Ψ J' A₁ hΨ hA₁ hA₁T hΨA hJ hbΨ hη0 using hR.exists_isAxisChart
  have hA₁O (i : Fin q) : A₁ i ⊆ O ∩ N.offZeros T := subset_inter (by simp [hq i]) (hA₁T i)
  obtain ⟨K₂, hK₂⟩ := (finite_range K₁).bddAbove
  have hΨ₂ (i : Fin q) := (hΨ i).of_le (hK₂ (mem_range_self i))
  have h10 (j : Fin 2) (A : Set Y) (hA : IsCompact A) (hAO : A ⊆ O ∩ N.offZeros T) (η₀ : ℝ)
      (hη₀ : 0 < η₀) : ∀ᶠ n in atTop,
        IsNearOver κ A (η₀ / √(r n)) (zeroSet he u (W n) (z j n)) (N.surface V Z) := by
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, h1 A hA hAO η₀ hη₀⟩
    exact hS.eventually_isNearOver_of_clock hdir hn hκ hr hz₀ (hc 1) (hc 0)
      (fun A hA hAO η hη => (h1 A hA hAO η hη).and (h7 0 A hA hAO η hη)) hA₀ hA₀O h9
      (fun i => ⟨(hb i).1, (hb i).2, hη i, hbΨ i⟩)
      (fun i => ⟨hΨ₂ i, fun p hp => ⟨hA₁O i (hΨA i hp).2, hJ i p hp⟩,
        hz₀.eventually_exists_isUnitSection hdir hn hr (hA₁ i) (hA₁O i) (hΨ i).toIsFieldChart
          (hΨA i)⟩)
      hclock h6 (fun X hX hX' h0 p hp hpO => h.isTangentOver hu hu0
        (fun p hp i t => hR.ne_core p hp i t) hN hχ hb hη (fun i => ⟨hΨ₂ i, (hΨA i).mono_right
          (prod_mono subset_rfl (hA₁T i)), hbΨ i, hη0 i⟩) hR.isInvertible hX
        (fun p hp hpT => hX' p hp ⟨hCO (hVC p hp), hpT⟩) h0 p hp hpO.2) hA hAO hη₀
  -- the phases
  have h11 (A : Set Y) (hA : IsCompact A) (hAO : A ⊆ O ∩ N.offZeros T) :=
    (hS.exists_hasPhaseNear hdir hn hκ hr hz₀ hc h10 hA hAO).imp
      fun K h δ X hδ (_ : 0 < X) => h δ X hδ
  refine MovingPath.exists_hasPhaseNear_of_local hr hA fun y hy => ?_
  by_cases hyT : y ∈ O ∩ N.offZeros T
  · obtain ⟨B, hB, hyB, hBO⟩ := exists_compact_subset hP hyT
    exact ⟨B, mem_interior_iff_mem_nhds.1 hyB, h11 B hB hBO⟩
  obtain ⟨hy, hy0⟩ | ⟨i, t, rfl⟩ := h8 y (hAO hy) hyT
  · exact hR.exists_hasPhaseNear_zero h hN1 hdir hn hr hWN hκ hσ hy hy0 hNO hz h10
  · exact hR.exists_hasPhaseNear_core h hTO hdir hn hr hWT hκ hσ hS hz hz' hc (fun j _ => hk j i)
      h10 h11 t

omit hb hη hR in
/-- **Solutions over a part of the three-manifold** near a rigid surface differ by phases there, if
the surface is rigid without clocks. -/
theorem StillSet.IsRigidSurface.exists_hasPhaseNear_over {b : Fin 0 → ℝ → ℝ}
    {η : Fin 0 → Y → Fin 3 → ℝ} (hR : N.IsRigidSurface χ v T k m m' ν V Z σ b η) {A : Set Y}
    (hA : IsCompact A) (hAO : A ⊆ O) : ∃ K, ∀ δ X : ℝ, 0 < δ → 0 < X → ∀ᶠ n in atTop, ∀ t,
      ∀ y ∈ A, HasPhaseNear he u K X δ (localScale (W n) (r n) t y) (z 0 n) (z 1 n) (t, y) :=
  exists_hasPhaseNear_of_clocks hu hu0 h hN hχ (fun i => i.elim0) (fun i => i.elim0) hR hr hWN hWT
    hκ hσ hO hC hCO hNO hTO hVC hz hz' hm h1 (fun i => i.elim0) (fun i => i.elim0) hA hAO

end Part

variable (hz : ∀ j, HasZeroLimit he u E r W σ' (z j))
  (hz' : HaveBoundsOver he u r W (N.unitField v) {y | y ∈ N.domain → N.field y ≠ 0} z)

include hW hz hz'

/-- **Solutions near a rigid surface** with the same clocks differ by phases. -/
theorem StillSet.IsRigidSurface.eventually_isNearWithin
    (hm : ∀ j i (ς : ℤˣ), ∃ s ∈ Ioo 0 (T i).radius, ∀ᶠ n in atTop, ∃ᶠ t : ℝ in atTop,
      HasWinding (fun x => tubeSection he u (T i) (ν i)
        (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
          (((ς : ℤ) * t : ℝ), s * exp (2 * Real.pi * x * I))) 1 (if ς = 1 then m' i else m i))
    (h1 : ∀ A, IsCompact A → A ⊆ N.offZeros T → ∀ η > 0, ∀ᶠ n in atTop,
      IsNearOver κ A (η / √(r n)) (zeroSet he u (W n) (z 1 n)) (N.surface V Z))
    (hclock : ∀ i, ∀ᶠ n in atTop,
      curvatureMean he u (b i) (η i) (z 1 n) = curvatureMean he u (b i) (η i) (z 0 n))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop,
      IsNearWithin he u (fun t y => ε * localScale (W n) (r n) t y) (z 0 n) (z 1 n) :=
  eventually_isNearWithin_of_iUnion (ι := Unit) (fun y => dotProduct_direction_self he u (hu0 y))
    (iUnion_const univ) hr hW (fun _ => exists_hasPhaseNear_of_clocks hu hu0 h hN hχ hb hη hR hr hWN
      hWT hκ hσ isOpen_univ isCompact_univ subset_rfl (fun _ => subset_univ _)
      (fun _ => subset_univ _) (fun _ _ => mem_univ _) (fun j => (hz j).over univ)
      (by rwa [univ_inter]) hm (by rwa [univ_inter]) (fun _ => rfl) hclock isCompact_univ
      subset_rfl) hε

end SeibergWitten.VortexEnd
