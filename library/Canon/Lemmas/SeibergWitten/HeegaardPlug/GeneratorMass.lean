/-
The mass of the solutions near a generator of a plug.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LateLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OffSequence

/-!
# The mass on the screen

The stationary solutions near a generator of the Floer complex of a Heegaard diagram have a bounded
mass on the screen of the plug, for thin handles and large perturbations: a sequence of them is a
sequence of solutions near the generator.

## Main result

* `SeibergWitten.HeegaardPlug.exists_integral_screen_le_of_hasLabel`
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory Set SymmetricProductSpace Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The vector of a spinor is near a unit field if its part `β` is small. -/
private theorem mul_norm_spinorVector_sub_le {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    {φ : ℍ[ℝ]} (hφ : ‖φ‖ ≤ 2) {r κ : ℝ} (hκ : 1 ≤ κ) (hr : κ ≤ r)
    (h : r * ‖betaPart v n φ‖ ^ 2 ≤ κ * (1 - ‖alphaPart v n φ‖ ^ 2 + κ / r)) :
    r * ‖spinorVector n φ - v‖ ≤ 6 * κ * (r * |1 - ‖alphaPart v n φ‖ ^ 2| + 1) := by
  have h1 := norm_spinorVector_sub_smul_le hv hn φ
  have h2 := norm_sq_eq (φ := φ) hv hn
  have hα := norm_nonneg (alphaPart v n φ)
  have hβ := norm_nonneg (betaPart v n φ)
  set α := ‖alphaPart v n φ‖
  set β := ‖betaPart v n φ‖
  have hr0 : 0 < r := by linarith
  have hv1 : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, ← hv, sq]
    exact Finset.single_le_sum (f := fun k => v k * v k) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  have h3 : ‖spinorVector n φ - v‖ ≤ 2 * (α * β) + (|1 - α ^ 2| + β ^ 2) := by
    have h4 : spinorVector n φ - v = spinorVector n φ - (α ^ 2 - β ^ 2) • v +
        (α ^ 2 - β ^ 2 - 1) • v := by module
    rw [h4]
    refine (norm_add_le _ _).trans (add_le_add h1 ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) hv1).trans ?_
    rw [show α ^ 2 - β ^ 2 - 1 = -(1 - α ^ 2) - β ^ 2 by ring]
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_neg, abs_of_nonneg (sq_nonneg β)]
  set m := |1 - α ^ 2|
  have hm : 0 ≤ m := abs_nonneg _
  have hmr : 0 ≤ r * m := by positivity
  have h4 : r * β ^ 2 ≤ κ * (m + κ / r) := h.trans (by gcongr; exact le_abs_self _)
  have h5 : κ / r ≤ 1 := (div_le_one hr0).2 hr
  have h6 : m ≤ r * m := le_mul_of_one_le_left hm (hκ.trans hr)
  have h7 : r * β ^ 2 ≤ κ * (r * m + 1) := h4.trans (by gcongr)
  have h8 : r * β ≤ κ * (r * m + 1) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h9 : (r * β) ^ 2 ≤ κ * (r * m + κ) := by
      have h10 := mul_le_mul_of_nonneg_left h4 hr0.le
      have h11 : r * (κ * (m + κ / r)) = κ * (r * m + κ) := by field_simp
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hκ) hmr, sq_nonneg (r * m), sq_nonneg κ]
  have h9 : α ≤ 2 := by nlinarith [norm_nonneg φ, sq_nonneg β]
  have h10 : r * (α * β) ≤ 2 * (κ * (r * m + 1)) := by
    rw [mul_left_comm]
    exact mul_le_mul h9 h8 (by positivity) two_pos.le
  have h11 : r * m ≤ κ * (r * m + 1) := by nlinarith
  calc r * ‖spinorVector n φ - v‖ ≤ r * (2 * (α * β) + (m + β ^ 2)) := by gcongr
    _ ≤ 6 * κ * (r * m + 1) := by linarith

namespace PathSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {P : PathSequence o} {D : ℝ}

/-- Near a steady point the vector of the spinor is near the field where the part `α` has length
one. -/
private theorem IsSteadyAt.exists_forall_le {x : M} (h : P.IsSteadyAt D x) :
    ∃ U ∈ 𝓝 x, ∃ κ : ℝ, 0 ≤ κ ∧ ∀ᶠ n in atTop, ∀ y ∈ U,
      P.strength n * ‖spinorVector (P.direction y) ((P.path n 0).2 y) - (P.field n).field y‖ ≤
        κ * (P.strength n * |1 - ‖alphaPath (P.field n).isFrame
          (fun y => (P.field n).vector (P.direction y) y) (P.field n).field (P.path n) 0 y‖ ^ 2| +
            1) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨N, O, v, hO, hx, -, hv, hv1, hvN⟩ := h.exists_unit_field univ_mem
  obtain ⟨K, hK, hxK, hKO⟩ := exists_compact_subset hO.isOpen hx
  obtain ⟨κ, hκ, H⟩ := exists_isTamePathOn (P.contMDiff_direction_field N)
    (P.direction_field_self N) hv hv1 (b := 0) contMDiff_const hO.isOpen
    (hK.isClosed.closure_eq.trans_subset hKO) one_lt_two two_pos
  refine ⟨K, mem_interior_iff_mem_nhds.1 hxK, 6 * κ, by linarith, ?_⟩
  filter_upwards [hO.isPathOn 2, eventually_ge_atTop N, P.tendsto_strength.eventually_ge_atTop κ]
    with n hn hnN hr y hy
  have hs := hO.isSameOn hvN hnN
  have h1 := H _ hr D _ (hs.isPathOn subset_rfl hn)
  have h2 := h1.norm_sq_betaPath_le 0 (by simp) y hy
  rw [hs.alphaPath_eq (hKO hy), hs.field_eq y (hKO hy)]
  rw [betaPath, alphaPath, P.direction_eq] at h2
  rw [alphaPath, P.direction_eq]
  exact mul_norm_spinorVector_sub_le (hv1 y) (P.direction_self y)
    (h1.norm_le 0 (by simp) y hy) hκ hr h2

/-- The vectors of the spinors over a compact set of steady points. -/
private theorem exists_forall_le {K : Set M} (hK : IsCompact K) (h : ∀ x ∈ K, P.IsSteadyAt D x) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ᶠ n in atTop, ∀ y ∈ K,
      P.strength n * ‖spinorVector (P.direction y) ((P.path n 0).2 y) - (P.field n).field y‖ ≤
        κ * (P.strength n * |1 - ‖alphaPath (P.field n).isFrame
          (fun y => (P.field n).vector (P.direction y) y) (P.field n).field (P.path n) 0 y‖ ^ 2| +
            1) := by
  have hr := P.tendsto_strength.eventually_ge_atTop 0
  choose! U hU κ hκ h1 using fun x hx => (h x hx).exists_forall_le
  obtain ⟨t, ht, hKt⟩ := hK.elim_nhds_subcover U hU
  refine ⟨∑ x ∈ t, κ x, Finset.sum_nonneg fun x hx => hκ x (ht x hx), ?_⟩
  filter_upwards [(eventually_all_finset t).2 fun x hx => h1 x (ht x hx), hr] with n h1 hr y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hKt hy)
  refine (h1 x hx y hxy).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact Finset.single_le_sum (fun x hx => hκ x (ht x hx)) hx

/-- Constant paths with bounded masses over a compact set of steady points. -/
private theorem exists_integral_le {K : Set M} (hK : IsCompact K) (h : ∀ x ∈ K, P.IsSteadyAt D x)
    (hb : ∀ x ∈ K, P.IsBoundedAt x) {x : ℕ → MonopoleFloer.Field M} (hx : P.path = fun n _ => x n)
    (hxs : ∀ n, MonopoleFloer.IsSmoothFamily fun _ : ℝ => x n) : ∃ C, ∀ᶠ n in atTop,
      ∫ y in K, P.strength n * ‖spinorVector (P.direction y) ((x n).2 y) - (P.field n).field y‖
        ∂frameVolume (P.field n).frame ≤ C := by
  have hs (n : ℕ) : MonopoleFloer.IsSmoothFamily (P.path n) := hx ▸ hxs n
  obtain ⟨κ, hκ, h1⟩ := exists_forall_le hK h
  obtain ⟨C, hC⟩ := P.exists_mass_le hK hb (.of_forall hs) (s := 1 / 2) (by norm_num)
  obtain ⟨D', N, O, hO, hKO⟩ := exists_isSteadyOn hK h
  refine ⟨κ * (C + (frameVolume (P.field N).frame).real K), ?_⟩
  filter_upwards [h1, hC, eventually_ge_atTop N, P.tendsto_strength.eventually_ge_atTop 0]
    with n h1 hC hn hr
  let f (y : M) : ℝ := P.strength n * |1 - ‖alphaPath (P.field n).isFrame
    (fun y => (P.field n).vector (P.direction y) y) (P.field n).field (P.path n) 0 y‖ ^ 2|
  have hf : Continuous f := continuous_const.mul (continuous_const.sub
    (((isSmoothFunctionFamily_alphaPath (P.contMDiff_direction_field n) (P.field n).contMDiff
      (hs n)).contMDiff 0).continuous.norm.pow 2)).abs
  have hi {f : M → ℝ} (hf : Continuous f) : IntegrableOn f K (frameVolume (P.field n).frame) :=
    (MonopoleFloer.integrable_frameVolume (P.field n).isFrame hf).integrableOn
  have hm : P.mass n (1 / 2) K = ∫ y in K, f y ∂frameVolume (P.field n).frame := by
    have h2 : P.mass n (1 / 2) K =
        ∫ _ in (-(1 / 2) : ℝ)..1 / 2, ∫ y in K, f y ∂frameVolume (P.field n).frame := by
      simp only [mass, LargeField.mass, f, alphaPath, hx]
    rw [h2, intervalIntegral.integral_const]
    norm_num
  have hv := (hO.isSameOn (fun _ _ => rfl) hn).restrict_eq hKO
  calc _ ≤ ∫ y in K, κ * (f y + 1) ∂frameVolume (P.field n).frame :=
        integral_mono_of_nonneg (.of_forall fun y => mul_nonneg hr (norm_nonneg _))
          (hi (continuous_const.mul (hf.add continuous_const)))
            ((ae_restrict_iff' hK.measurableSet).2 (.of_forall fun y hy => by
              rw [show x n = P.path n 0 by rw [hx]]
              exact h1 y hy))
    _ = κ * (P.mass n (1 / 2) K + (frameVolume (P.field N).frame).real K) := by
        rw [integral_const_mul, integral_add (hi hf) (hi continuous_const), ← hm]
        simp [hv, Measure.real]
    _ ≤ _ := by gcongr

end PathSequence

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L ε : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {d : M → Fin 3 → ℝ}

/-- The mass on the screen of the solutions near one generator. -/
private theorem exists_integral_screen_le (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ x, d x ⬝ᵥ d x = 1) (hε : (F 0).IsFine ε) {y : SymmetricProductSpace S g}
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j))) {k : ℕ} (hk : k < T) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ᶠ r in atTop, ∀ G : ExactField o, (∀ x ∉ A n,
      (∀ k, G.frame k x = (F n).frame k x) ∧ G.field x = (F n).field x) → ∀ x,
        IsPath G.isFrame (fun y => G.vector (d y) y) G.field 0 r (fun _ => x) →
          (∀ y ∉ A n, ‖x.2 y‖ ≤ 2) → (F n).HasLabel d ε y k x → ∫ z in (F 0).screen,
            r * ‖spinorVector (d z) (x.2 z) - G.field z‖ ∂frameVolume G.frame ≤ C := by
  by_contra! H
  obtain ⟨φ, hφ, h1⟩ := extraction_forall_of_frequently fun j : ℕ => H j
  choose r h2 hr using fun j : ℕ => ((h1 j).and_eventually (eventually_ge_atTop (j : ℝ))).exists
  choose G hG x hx hx2 hxl hxC using h2
  have hs (j : ℕ) : IsSameOn (G j).isFrame (F (φ j)).isFrame (fun y => (G j).vector (d y) y)
      (fun y => (F (φ j)).vector (d y) y) (G j).field (F (φ j)).field (A (φ j))ᶜ :=
    ⟨(hA.isClosed _).isOpen_compl, fun y hy => (hG j y hy).1, fun y _ => by
      rw [ExactField.direction_eq hd1, ExactField.direction_eq hd1], fun y hy => (hG j y hy).2⟩
  -- the sequence of the constant paths
  obtain ⟨P, rfl, rfl, hPx, hP⟩ := exists_isPlugSequence (D := 0) hF hA hφ hd hd1
    (tendsto_atTop_mono hr tendsto_natCast_atTop_atTop) (z := fun j _ => x j)
    (fun j => (hx j).smooth) (fun j t y hy => ⟨(hs j).isPathAt hy ((hx j).isPathAt t y),
      hx2 j y hy⟩) fun j S => by simp [show imQ (fun _ => 0) = 0 from map_zero imQCLM]
  have hxs (j : ℕ) : MonopoleFloer.IsSmoothFamily fun _ : ℝ => x j := (hx j).smooth
  have hl : IsLevelSequence (fun n => F (φ n)) (fun n => A (φ n)) 0 P ε y k :=
    { hP with
      isFine := (hF.isFine_iff _).2 hε
      mem_torus := hy
      lt := hk
      exists_isNearLabel := by
        refine ⟨fun n => n, tendsto_natCast_atTop_atTop, ?_⟩
        filter_upwards [hP.isThinning.eventually_isThin hD.lt] with n hn s _
        refine (hP.isThinning.isNearLabel_iff n).1 (hn.isNearLabel_of_hasLabel hD
          ((hF.isFine_iff _).2 hε) hy (hP.field_eq n) (hPx ▸ hxs n) fun t _ =>
            ⟨x n, (isPath_const_iff.1 (hx n)).1, hxl n, fun z => ?_⟩)
        simp [hPx] }
  -- its mass
  have hv (z : M) (hz : z ∈ (F 0).screen) : z ∈ (F (φ 0)).visible :=
    (F (φ 0)).screen_subset_visible hD.lt (hF.screen_eq (φ 0) ▸ hz)
  obtain ⟨C, hC⟩ := PathSequence.exists_integral_le (F 0).isCompact_screen
    (fun z hz => hP.isSteadyAt (hv z hz)) (fun z hz => hl.isBoundedAt hD (hv z hz)) hPx hxs
  have hS : ∀ᶠ p : ℕ × M in atTop ×ˢ 𝓝ˢ (F 0).screen, p.2 ∉ A (φ p.1) :=
    (F 0).isCompact_screen.mem_prod_nhdsSet_of_forall fun z hz => hP.eventually_notMem z (hv z hz)
  obtain ⟨n, hn, hnC, hnS⟩ := (hC.and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop C).and
    hS.curry)).exists
  have hSA : (F 0).screen ⊆ (A (φ n))ᶜ := fun z hz => hnS.self_of_nhdsSet z hz
  refine (hxC n).not_ge (le_trans (le_of_eq ?_) (hn.trans hnC))
  rw [(hs n).restrict_eq hSA, hP.field_eq]
  exact setIntegral_congr_fun (F 0).isCompact_screen.measurableSet fun z hz => by
    simp only [(hs n).field_eq z (hSA hz)]

/-- **The mass on the screen** of the solutions near a generator is bounded. -/
theorem exists_integral_screen_le_of_hasLabel (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ x, d x ⬝ᵥ d x = 1) (hε : (F 0).IsFine ε) {k₀ : ℕ} (hk₀ : k₀ < T) : ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ᶠ r in atTop, ∀ G : ExactField o, (∀ x ∉ A n,
        (∀ k, G.frame k x = (F n).frame k x) ∧ G.field x = (F n).field x) → ∀ x,
          IsPath G.isFrame (fun y => G.vector (d y) y) G.field 0 r (fun _ => x) →
            (∀ y ∉ A n, ‖x.2 y‖ ≤ 2) →
            ∀ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ k ≤ k₀,
              (F n).HasLabel d ε y k x → ∫ z in (F 0).screen,
                r * ‖spinorVector (d z) (x.2 z) - G.field z‖ ∂frameVolume G.frame ≤ C := by
  have : Nonempty S := ⟨c.symm 0⟩
  have hfin := (FloerAnalysis.finite_generators hD.isCurveFamily_lower hD.isCurveFamily_upper
    hD.crosses).prod (finite_Iic k₀)
  choose! C hC using fun (q : SymmetricProductSpace S g × ℕ) (hq : q ∈ ((torus fun j =>
    range (a j)) ∩ torus (fun j => range (b j))) ×ˢ Iic k₀) => exists_integral_screen_le hD hF hA hd
      hd1 hε hq.1 ((Nat.cast_le.2 hq.2).trans_lt hk₀)
  obtain ⟨B, hB⟩ := (hfin.image C).bddAbove
  refine ⟨B, ?_⟩
  filter_upwards [(eventually_all_finite hfin).2 hC] with n hn
  filter_upwards [(eventually_all_finite hfin).2 hn] with r hr G hG x hx hx2 y hy k hk hxl
  exact (hr (y, k) ⟨hy, hk⟩ G hG x hx hx2 hxl).trans (hB ⟨(y, k), ⟨hy, hk⟩, rfl⟩)

end SeibergWitten.HeegaardPlug
