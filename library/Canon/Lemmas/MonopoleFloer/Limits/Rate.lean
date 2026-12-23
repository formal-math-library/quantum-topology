/-
The rate of lines on the blow-up near reducible pairs.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.RayleighQuotient
import Canon.Lemmas.MonopoleFloer.Limits.SpinorEquation

/-!
# The rate along lines

Near a reducible pair the rate of a line on the blow-up is nearly the quadratic form of the
perturbed Dirac operator there, at the unit spinor of the line.  As the unit spinor moves against
the gradient of this form, up to a bounded error, the rate grows at most linearly in the time while
the line below stays near a compact set.  If the line below stays near one reducible pair and the
square of the distance has a small integral, then the rate does not climb through the gaps between
the eigenvalues.

## Main results

* `MonopoleFloer.exists_rate_le_add_smul`: the rate grows slowly, also for perturbations with a
  weight.
* `MonopoleFloer.exists_rate_le_add`: the rate grows slowly.
* `MonopoleFloer.exists_rate_le_near`: **the rate near a reducible pair**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (exists_eigenBasis)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.InstantonKnot (IsDiagonal)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q)

/-- The Dirac operator at a reducible pair is diagonal in a basis. -/
theorem exists_isDiagonal_reducibleOperator {a : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame ℍ[ℝ]))) (lam : ι → ℝ),
      (∀ φ : FrameFields e.isFrame ℍ[ℝ], IsDiagonal b lam (φ : Completion _)
        (reducibleOperator hu hu0 hq ha φ : Completion _)) ∧
        ∀ r, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k| := by
  have hD := solvableOperator_reducibleOperator hu hu0 hq ha
  obtain ⟨ι, b, f, lam, hb, hf, hfin⟩ := exists_eigenBasis hD.toRegularOperator
  refine ⟨ι, b, lam, fun φ k => ?_, hfin⟩
  rw [← hb, Completion.inner_coe, Completion.inner_coe, ← hD.isSymmetric, hf, real_inner_smul_left]

/-- A quadratic function is bounded by its value at the vertex. -/
private theorem neg_two_mul_sq_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p η : H} {M : ℝ} (h : ‖η‖ ≤ M) : -2 * ‖p‖ ^ 2 - 2 * ⟪p, η⟫ ≤ M ^ 2 / 2 := by
  have h1 := (abs_le.1 (abs_real_inner_le_norm p η)).1
  nlinarith [sq_nonneg (2 * ‖p‖ - M), mul_le_mul_of_nonneg_left h (norm_nonneg p)]

/-- The right hand side of the equation of the unit spinor, in the completion. -/
private theorem coe_equation {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    (φ ψ η : S) : ((⟪φ, ψ + η⟫ • φ - (ψ + η) : S) : Completion S) =
      ⟪(φ : Completion S), (ψ : Completion S) + η⟫ • (φ : Completion S) - (ψ + η) := by
  rw [← Completion.coe_add, Completion.inner_coe, Completion.coe_sub, Completion.coe_smul]

variable [ConnectedSpace Y] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K : Set (Completion (FrameFields e.isFrame SpinorPair))} (hK : IsCompact K)

include hu hu0 hq hK

/-- **The rate does not jump** if the perturbation is a one-form and a term with a weight that
depends on the time. -/
theorem exists_rate_le_add_smul : ∃ C, ∀ Q : TameFamily e.isFrame u E, ∃ r > 0,
    ∀ (b : Y → Fin 3 → ℝ) (ε : E) (κ β : ℝ → ℝ) (I : Set ℝ)
      (v w : ℝ → FrameFields e.isFrame SpinorPair), ‖ε‖ ≤ r → ContDiff ℝ ∞ κ → ContDiff ℝ ∞ β →
      (∀ t, β t ∈ Icc 0 1) → IsLineOver u I
        (fun t => (fun _ => (b, 0)) + β t • (q + Q.map ε + radialTerm e.toFun κ)) v w →
      ∀ s t, s ≤ t → Icc s t ⊆ I → (∀ τ ∈ Icc s t, ∃ y ∈ K, ‖hT.embed 2 (w τ) - y‖ ≤ r) →
      ∀ p ∈ ({0, q, q + Q.map ε} : Set (Field Y → Field Y)),
        ∀ p' ∈ ({0, q, q + Q.map ε} : Set (Field Y → Field Y)),
          rate e.isFrame u p (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2) ≤
            rate e.isFrame u p' (pairPoint e.toFun (extendedSection.symm ⇑(v s)).2) +
              C * (1 + (t - s)) := by
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (0 : Y → Fin 3 → ℝ) := contMDiff_const
  obtain ⟨C, h⟩ := exists_spinor_equation_smul hu hu0 hq ha (E := E) (hT := hT) hK (x := 0)
    (map_zero extendedSection).symm
  obtain ⟨ι, b, lam, hb, -⟩ := exists_isDiagonal_reducibleOperator hu hu0 hq ha
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set M := |C| * (|R| + 2) + 1
  have hM : 0 ≤ M := by positivity
  refine ⟨2 * M + M ^ 2 / 2, fun Q => ?_⟩
  obtain ⟨ρ, hρ, h⟩ := h Q 1 one_pos
  refine ⟨min ρ 1, lt_min hρ one_pos, fun b' ε κ β I v w hε hκ hβ hβ1 hv s t hst hI hw p hp p'
    hp' => ?_⟩
  replace hε := hε.trans (min_le_left _ _)
  obtain ⟨φ, η, hφ, hη, hφd, hd, hηb⟩ := h b' ε κ β I v w hε hκ hβ hβ1 hv
  have h2 (τ : ℝ) (hτ : τ ∈ Icc s t) {r : ℝ} (hr : r ∈ Icc 0 1) :
      C * (‖hT.embed 2 (w τ) - hT.embed 2 0‖ + (1 - r)) + 1 ≤ M := by
    obtain ⟨y, hy, hwy⟩ := hw τ hτ
    have h3 := norm_le_norm_add_norm_sub y (hT.embed 2 (w τ))
    have h4 := (hR y hy).trans (le_abs_self R)
    have h5 := hwy.trans (min_le_right _ _)
    have h6 := sub_nonneg.2 hr.2
    rw [map_zero, sub_zero]
    refine add_le_add_left (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C)) 1
    rw [norm_sub_rev] at h3
    linarith [hr.1]
  have h1 (τ : ℝ) (hτ : τ ∈ Icc s t) := hηb τ (hI hτ)
    ((hw τ hτ).imp fun y hy => ⟨hy.1, hy.2.trans (min_le_left _ _)⟩)
  have h3 (τ : ℝ) := SemilinearFlow.hasDerivAt_rayleigh (b := b) (lam := lam) hφd.continuous
    (fun t => hb (φ t)) (fun t => (Completion.norm_coe _).trans (hφ t).2) (E := fun t => η t)
    (fun t => (hd t).congr_deriv (coe_equation _ _ _)) τ
  have h4 := (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le (C := M ^ 2 / 2)
    (fun τ _ => (h3 τ).continuousAt.continuousWithinAt)
    (fun τ _ => (h3 τ).differentiableAt.differentiableWithinAt) (fun τ hτ => ?_)
    s (left_mem_Icc.2 hst) t (right_mem_Icc.2 hst) hst
  · simp only [Completion.inner_coe] at h4
    have h5 (τ : ℝ) (hτ : τ ∈ Icc s t) {p : Field Y → Field Y}
        (hp : p ∈ ({0, q, q + Q.map ε} : Set (Field Y → Field Y))) :
        |rate e.isFrame u p (pairPoint e.toFun (extendedSection.symm ⇑(v τ)).2) -
          ⟪φ τ, reducibleOperator hu hu0 hq ha (φ τ)⟫| ≤ M := by
      obtain ⟨r, hr, ε', hε', rfl⟩ : ∃ r ∈ Icc (0 : ℝ) 1, ∃ ε', ‖ε'‖ ≤ ρ ∧
          r • (q + Q.map ε') = p := by
        rcases hp with rfl | rfl | rfl
        exacts [⟨0, ⟨le_rfl, zero_le_one⟩, ε, hε, zero_smul _ _⟩,
          ⟨1, ⟨zero_le_one, le_rfl⟩, 0, by simpa using hρ.le, by simp⟩,
          ⟨1, ⟨zero_le_one, le_rfl⟩, ε, hε, one_smul _ _⟩]
      exact ((h1 τ hτ).2 r hr ε' hε').trans (h2 τ hτ hr)
    have h6 := (abs_le.1 (h5 s (left_mem_Icc.2 hst) hp')).1
    have h7 := (abs_le.1 (h5 t (right_mem_Icc.2 hst) hp)).2
    nlinarith [mul_nonneg hM (sub_nonneg.2 hst), sq_nonneg M]
  · rw [interior_Icc] at hτ
    have hτ' := Ioo_subset_Icc_self hτ
    have h5 := (h1 τ hτ').1.trans (h2 τ hτ' (hβ1 τ))
    rw [← Completion.norm_coe] at h5
    rw [(h3 τ).deriv]
    exact neg_two_mul_sq_sub_le h5

/-- **The rate does not jump**: it grows at most linearly while the line below is near a compact
set. -/
theorem exists_rate_le_add : ∃ C, ∀ Q : TameFamily e.isFrame u E, ∃ r > 0, ∀ (ε : E) (κ : ℝ → ℝ)
    (I : Set ℝ) (v w : ℝ → FrameFields e.isFrame SpinorPair), ‖ε‖ ≤ r → ContDiff ℝ ∞ κ →
      IsLineOver u I (fun _ => q + Q.map ε + radialTerm e.toFun κ) v w →
      ∀ s t, s ≤ t → Icc s t ⊆ I → (∀ τ ∈ Icc s t, ∃ y ∈ K, ‖hT.embed 2 (w τ) - y‖ ≤ r) →
      rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2) ≤
        rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v s)).2) +
          C * (1 + (t - s)) := by
  obtain ⟨C, h⟩ := exists_rate_le_add_smul hu hu0 hq E (hT := hT) hK
  refine ⟨C, fun Q => ?_⟩
  obtain ⟨r, hr, h⟩ := h Q
  exact ⟨r, hr, fun ε κ I v w hε hκ hv s t hst hI hw => h 0 ε κ (fun _ => 1) I v w hε hκ
    contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩) (by
      convert hv using 2 with t
      rw [one_smul]
      exact zero_add _) s t hst hI hw q (.inr (.inl rfl)) q (.inr (.inl rfl))⟩

/-- **The rate does not climb near a reducible pair**, up to the integral of the square of the
distance. -/
theorem exists_rate_le_near {a : Y → Fin 3 → ℝ} {x : FrameFields e.isFrame SpinorPair}
    (hx : ⇑x = extendedSection (0, a, 0)) :
    ∃ C, ∃ ρ > 0, ∀ (Q : TameFamily e.isFrame u E) (B L : ℝ), ∃ r > 0, ∀ (ε : E) (κ : ℝ → ℝ)
      (I : Set ℝ) (v w : ℝ → FrameFields e.isFrame SpinorPair), ‖ε‖ ≤ r → ContDiff ℝ ∞ κ →
      IsLineOver u I (fun _ => q + Q.map ε + radialTerm e.toFun κ) v w →
      ∀ (g : ℝ → ℝ) (s t : ℝ), s ≤ t → Icc s t ⊆ I → Continuous g → (∀ τ, 0 ≤ g τ) →
      (∀ τ ∈ Icc s t, (∃ y ∈ K, ‖hT.embed 2 (w τ) - y‖ ≤ r) ∧
        ‖hT.embed 2 (w τ) - hT.embed 2 x‖ ≤ min ρ (g τ + r)) →
      ∫ τ in s..t, g τ ^ 2 ≤ B →
      rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v s)).2) ≤ L →
      rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2) ≤
        L + C * (B + g s + g t) + 3 := by
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := by
    have h := (isSmoothExtended_symm x.contMDiff).2.1
    rwa [hx, LinearEquiv.symm_apply_apply] at h
  obtain ⟨C₀, h⟩ := exists_spinor_equation hu hu0 hq ha (E := E) (hT := hT) hK hx
  obtain ⟨ι, b, lam, hb, hfin⟩ := exists_isDiagonal_reducibleOperator hu hu0 hq ha
  set C := |C₀|
  have hC : 0 ≤ C := abs_nonneg C₀
  refine ⟨C + C ^ 2, 1, one_pos, fun Q B L => ?_⟩
  -- a common bound for the errors at finitely many levels
  choose δ hδ H using fun j : ℕ => SemilinearFlow.exists_inner_le_add (b := b) hfin (C ^ 2 * B)
    (L + j)
  have hlim : Tendsto (fun σ : ℝ => 4 * σ) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.range (⌈C + 1⌉₊ + 1), 4 * σ ≤ δ j :=
    (Finset.eventually_all _).2 fun j _ => hlim.eventually_le_const (hδ j)
  obtain ⟨σ, ⟨h1, h3⟩, hσ⟩ := ((h1.and (hlim.eventually_le_const one_pos)).and
    eventually_mem_nhdsWithin).exists
  rw [mem_Ioi] at hσ
  obtain ⟨ρ, hρ, h⟩ := h Q σ hσ
  obtain ⟨r, hr, hrρ, hrσ⟩ : ∃ r > 0, r ≤ ρ ∧ C * r ≤ σ :=
    ⟨min ρ (σ / (C + 1)), by positivity, min_le_left _ _, by
      have h2 := mul_le_mul_of_nonneg_left (min_le_right ρ (σ / (C + 1))) hC
      have h4 : C * (σ / (C + 1)) ≤ σ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith
      exact h2.trans h4⟩
  refine ⟨r, hr, fun ε κ I v w hε hκ hv g s t hst hI hg hg0 hw hgB hL => ?_⟩
  obtain ⟨φ, η, hφ, hη, hφd, hd, hηb⟩ := h ε κ I v w (hε.trans hrρ) hκ hv
  have h4 (τ : ℝ) (hτ : τ ∈ Icc s t) :
      C₀ * ‖hT.embed 2 (w τ) - hT.embed 2 x‖ + σ ≤ C * min 1 (g τ + r) + σ :=
    add_le_add_left (mul_le_mul (le_abs_self C₀) (hw τ hτ).2 (norm_nonneg _) hC) σ
  have h5 (τ : ℝ) (hτ : τ ∈ Icc s t) := hηb τ (hI hτ)
    ((hw τ hτ).1.imp fun y hy => ⟨hy.1, hy.2.trans hrρ⟩)
  have h6 (τ : ℝ) : C * min 1 (g τ + r) + σ ≤ C * g τ + 2 * σ := by
    have h7 := mul_le_mul_of_nonneg_left (min_le_right 1 (g τ + r)) hC
    linarith
  have hs := left_mem_Icc.2 hst
  have ht := right_mem_Icc.2 hst
  have hB : 0 ≤ B := (intervalIntegral.integral_nonneg hst fun τ _ => sq_nonneg (g τ)).trans hgB
  -- the level at the start
  set A := C * min 1 (g s + r) + σ
  have hA : 0 ≤ A :=
    add_nonneg (mul_nonneg hC (le_min zero_le_one (add_nonneg (hg0 s) hr.le))) hσ.le
  have hA1 : A ≤ C + 1 :=
    add_le_add (mul_le_of_le_one_right hC (min_le_left _ _)) (by linarith)
  have h7 := H ⌈A⌉₊ (fun t => φ t) (fun t => reducibleOperator hu hu0 hq ha (φ t)) (fun t => η t)
    (fun τ => C * g τ) s t hst (hg.const_mul C) hη hφd (fun t => hb (φ t))
    (fun t => (Completion.norm_coe _).trans (hφ t).2)
    (fun t => (hd t).congr_deriv (coe_equation _ _ _)) (fun τ hτ => ?_) ?_ ?_
  · rw [Completion.inner_coe] at h7
    have h8 := (abs_le.1 ((h5 t ht).2.trans (h4 t ht))).2
    have h9 := Nat.ceil_lt_add_one hA
    nlinarith [mul_nonneg hC hB, mul_nonneg (sq_nonneg C) (hg0 s), mul_nonneg (sq_nonneg C) (hg0 t),
      h6 s, h6 t]
  · rw [Completion.norm_coe]
    have h8 := h1 ⌈A⌉₊ (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.ceil_mono hA1)))
    linarith [(h5 τ hτ).1.trans (h4 τ hτ), h6 τ]
  · simp only [mul_pow, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hgB (sq_nonneg C)
  · rw [Completion.inner_coe]
    have h8 := (abs_le.1 ((h5 s hs).2.trans (h4 s hs))).1
    have h9 := Nat.le_ceil A
    linarith

end MonopoleFloer
