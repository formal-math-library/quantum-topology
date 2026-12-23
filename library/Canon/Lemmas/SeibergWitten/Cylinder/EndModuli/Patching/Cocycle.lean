/-
Patching local conjugations along an integer cocycle.
-/
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.LocalConjugation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Patching local conjugations

A sequence of fields is given with conjugations to one field on the members of a finite open
cover, moving one-forms boundedly in `L²`, and with transition angles bounded in `L²`.  The
defects of the angles on triple intersections are whole numbers of turns, so infinitely many
members of the sequence have the same defects.  Two of those are conjugate on the whole manifold,
by a map trivial where only the distinguished member of the cover is, which moves the one-forms
boundedly.

## Main results

* `SeibergWitten.Cylinder.exists_turns_of_phaseQuat_eq`: equal phases differ by whole turns.
* `SeibergWitten.Cylinder.finite_range_turns`: bounded whole numbers of turns take finitely many
  values on a compact set.
* `SeibergWitten.Cylinder.exists_infinite_conjugate_of_cover`: patching.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix ENNReal NNReal
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

/-- Equal phases about a unit vector differ by whole turns. -/
theorem exists_turns_of_phaseQuat_eq {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {φ ψ : ℝ}
    (h : phaseQuat n φ = phaseQuat n ψ) : ∃ k : ℤ, φ - ψ = k * (2 * Real.pi) := by
  have hc : Real.cos φ = Real.cos ψ := by
    have := congrArg QuaternionAlgebra.re h
    simpa [phaseQuat, imQ_re] using this
  have hs : Real.sin φ = Real.sin ψ := by
    have h1 := congrArg (fun q => imVec q ⬝ᵥ n) h
    simp only [dotProduct, Fin.sum_univ_three] at hn
    simp [phaseQuat, imVec, dotProduct, Fin.sum_univ_three, imQ_imI, imQ_imJ, imQ_imK] at h1
    linear_combination h1 - (Real.sin φ - Real.sin ψ) * hn
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨k, by rw [hk]; ring⟩

/-- **Bounded whole numbers of turns**: continuous functions on an open set whose values are
whole numbers of turns and whose `L²` norms are bounded take finitely many values on a compact
subset, as functions. -/
theorem finite_range_turns {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure] {ι : Type*}
    {U K : Set X} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {N : ι → X → ℝ}
    (hN : ∀ i, ContinuousOn (N i) U)
    (hZ : ∀ i, ∀ x ∈ U, ∃ k : ℤ, N i x = k * (2 * Real.pi))
    {C : ℝ≥0} (hC : ∀ i, eLpNorm (N i) 2 (μ.restrict U) ≤ C) :
    (range fun i => K.domRestrict (N i)).Finite := by
  classical
  obtain ⟨t, ht, htK⟩ := hK.elim_nhds_subcover (fun x => connectedComponentIn U x) fun x hx =>
    hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn (hKU hx))
  have hconst : ∀ i, ∀ x ∈ K, ∀ y ∈ connectedComponentIn U x, N i y = N i x := by
    intro i x hx y hy
    set m : X → ℤ := fun z => round (N i z / (2 * Real.pi))
    have hm : ∀ z ∈ U, N i z / (2 * Real.pi) = m z := fun z hz => by
      obtain ⟨k, hk⟩ := hZ i z hz
      simp only [m, hk]
      rw [mul_div_assoc, div_self (by positivity), mul_one, round_intCast]
    have hmc : ContinuousOn m U := by
      rw [Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
      exact ((hN i).div_const _).congr fun z hz => (hm z hz).symm
    have h1 := isPreconnected_connectedComponentIn.constant
      (hmc.mono (connectedComponentIn_subset U x)) hy (mem_connectedComponentIn (hKU hx))
    have h2 := (hm y (connectedComponentIn_subset U x hy)).trans
      ((congrArg (fun j : ℤ => (j : ℝ)) h1).trans (hm x (hKU hx)).symm)
    exact (div_left_inj' (by positivity)).1 h2
  have hfin : ∀ x ∈ t, (range fun i => N i x).Finite := by
    intro x hx
    set V := connectedComponentIn U x
    have hV : μ V ≠ 0 := hU.connectedComponentIn.measure_ne_zero μ
      ⟨x, mem_connectedComponentIn (hKU (ht x hx))⟩
    set Q : ℝ := ((C : ℝ≥0∞) / μ V ^ (2⁻¹ : ℝ)).toReal
    have hq : μ V ^ (2⁻¹ : ℝ) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hV]
    refine ((finite_Icc (-⌈Q / (2 * Real.pi)⌉) ⌈Q / (2 * Real.pi)⌉).image
      fun k : ℤ => (k : ℝ) * (2 * Real.pi)).subset ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := hZ i x (hKU (ht x hx))
    refine ⟨k, ?_, hk.symm⟩
    have hb : ‖N i x‖ₑ * μ V ^ (2⁻¹ : ℝ) ≤ C := by
      refine le_trans (le_of_eq ?_) ((eLpNorm_mono_measure _
        (Measure.restrict_mono (connectedComponentIn_subset U x) le_rfl)).trans (hC i))
      rw [eLpNorm_congr_ae (f := N i) (g := fun _ => N i x)
        ((ae_restrict_mem hU.connectedComponentIn.measurableSet).mono fun y hy =>
          hconst i x (ht x hx) y hy), eLpNorm_const _ (by norm_num) fun h => hV
            (Measure.restrict_eq_zero.1 h)]
      simp [V]
    have hb' : |N i x| ≤ Q := by
      have h1 : ‖N i x‖ₑ ≤ (C : ℝ≥0∞) / μ V ^ (2⁻¹ : ℝ) :=
        ENNReal.le_div_iff_mul_le (.inl hq) (.inr ENNReal.coe_ne_top) |>.2 hb
      have h2 := ENNReal.toReal_mono
        (ENNReal.div_ne_top ENNReal.coe_ne_top hq) h1
      rwa [toReal_enorm, Real.norm_eq_abs] at h2
    rw [hk, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      ← le_div_iff₀ (by positivity)] at hb'
    rw [mem_Icc, ← abs_le]
    exact Int.cast_le.1 ((le_of_eq Int.cast_abs).trans (hb'.trans (Int.le_ceil _)))
  -- a function on `K` is known from its values at the centres
  let code : ι → ↥t → ℝ := fun i c => N i c
  have hcode : (range code).Finite :=
    (Set.Finite.pi fun c : ↥t => hfin c c.2).subset fun f ⟨i, hi⟩ c _ => ⟨i, congrFun hi c⟩
  have hdet : ∀ i j, code i = code j → K.domRestrict (N i) = K.domRestrict (N j) := by
    intro i j hij
    funext x
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (htK x.2)
    simp only [domRestrict_apply]
    rw [hconst i c (ht c hc) x hxc, hconst j c (ht c hc) x hxc]
    exact congrFun hij ⟨c, hc⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [range_eq_empty]
  refine (hcode.image fun f => K.domRestrict (N (Function.invFun code f))).subset ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨code i, mem_range_self i, hdet _ _ (Function.invFun_eq ⟨i, rfl⟩)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- A bound on the norm of a triple in terms of its entries. -/
private theorem pi_norm_le_sum (v : Fin 3 → ℝ) : ‖v‖ ≤ ∑ i, |v i| :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i =>
    (Real.norm_eq_abs _).trans_le
      (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- The one-form of the inverse of a conjugation. -/
private theorem conjugationForm_star {u v : (x : M) → TangentSpace I x} {g : M → ℍ[ℝ]}
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ y, normSq (g y) = 1) {x : M}
    (hv : imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x) :
    conjugationForm he v (fun y => star (g y)) x = -conjugationForm he u g x := by
  have h := conjugationForm_mul (he := he) (u := u) (u' := v) (hg.mdifferentiableAt (x := x)
    (by simp)) ((contMDiff_star_quaternion hg).mdifferentiableAt (by simp))
      (by rw [Quaternion.normSq_star, hg1]) hv
  rw [show (fun y => g y * star (g y)) = fun _ => (1 : ℍ[ℝ]) from funext fun y => by
    rw [Quaternion.self_mul_star, hg1, Quaternion.coe_one], conjugationForm_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- **Patching**: with bounded local conjugations to one field and bounded transition angles,
infinitely many members of a sequence are conjugate to one of them by maps which are trivial off
a compact set and move the one-forms boundedly in `L²`. -/
theorem exists_infinite_conjugate_of_cover {κ : Type*} [Fintype κ]
    {u : ℕ → (x : M) → TangentSpace I x}
    (hu : ∀ k, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he (u k)))
    (hu1 : ∀ k x, direction he (u k) x ⬝ᵥ direction he (u k) x = 1)
    {a : ℕ → M → Fin 3 → ℝ} (ha : ∀ k, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (a k))
    (ρ : SmoothPartitionOfUnity (Option κ) I M univ) {O : Option κ → Set M}
    (hO : ∀ c, IsOpen (O c)) (hρO : ρ.IsSubordinate O)
    (hρc : ∀ c : κ, IsCompact (tsupport (ρ (some c))))
    {G : ℕ → Option κ → M → ℍ[ℝ]} (hG : ∀ k c, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (G k c))
    (hG1 : ∀ k c x, normSq (G k c x) = 1) (hGn : ∀ k x, G k none x = 1)
    (hGu : ∀ k c, ∀ x ∈ O c,
      imQ (direction he (u 0) x) = star (G k c x) * imQ (direction he (u k) x) * G k c x)
    {φ : ℕ → Option κ → Option κ → M → ℝ} (hφ : ∀ k c d, ContMDiff I 𝓘(ℝ) ∞ (φ k c d))
    (hφn : ∀ k x, φ k none none x = 0)
    (hφG : ∀ k c d, ∀ x ∈ O c ∩ O d,
      G k d x = G k c x * phaseQuat (direction he (u 0) x) (φ k c d x))
    {C : ℝ≥0}
    (hCG : ∀ k c, eLpNorm (fun x i => a k x i + conjugationForm he (u k) (G k c) x i - a 0 x i) 2
      ((frameVolume e).restrict (O c)) ≤ C)
    (hCφ : ∀ k c d, eLpNorm (φ k c d) 2 ((frameVolume e).restrict (O c ∩ O d)) ≤ C) :
    ∃ (S : Set ℕ) (j : ℕ) (C' : ℝ≥0), S.Infinite ∧ j ∈ S ∧ ∀ k ∈ S, ∃ g : M → ℍ[ℝ],
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ (∀ x, normSq (g x) = 1) ∧
      (∀ x, (∀ c : κ, x ∉ tsupport (ρ (some c))) → g x = 1) ∧
      (∀ x, imQ (direction he (u j) x) = star (g x) * imQ (direction he (u k) x) * g x) ∧
      eLpNorm (fun x i => a k x i + conjugationForm he (u k) g x i - a j x i) 2
        (frameVolume e) ≤ C' := by
  classical
  have := isOpenPosMeasure_frameVolume he
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  set μ := frameVolume e
  set n₀ := direction he (u 0)
  -- equal defects
  set N : Option κ × Option κ × Option κ → ℕ → M → ℝ := fun q k x =>
    φ k q.1 q.2.1 x + φ k q.2.1 q.2.2 x - φ k q.1 q.2.2 x
  set K : Option κ × Option κ × Option κ → Set M := fun q =>
    tsupport (ρ q.1) ∩ tsupport (ρ q.2.1) ∩ tsupport (ρ q.2.2)
  set U : Option κ × Option κ × Option κ → Set M := fun q => O q.1 ∩ O q.2.1 ∩ O q.2.2
  have hN : ∀ q, (range fun k => (K q).domRestrict (N q k)).Finite := by
    intro q
    by_cases hq : q = (none, none, none)
    · subst hq
      refine (finite_singleton (fun _ => (0 : ℝ))).subset ?_
      rintro _ ⟨k, rfl⟩
      exact funext fun x => by simp [N, hφn]
    have hKc : IsCompact (K q) := by
      obtain ⟨q₁, q₂, q₃⟩ := q
      rcases q₁ with _ | c
      · rcases q₂ with _ | c
        · rcases q₃ with _ | c
          · exact absurd rfl hq
          · exact (hρc c).inter_left ((isClosed_tsupport _).inter (isClosed_tsupport _))
        · exact ((hρc c).inter_left (isClosed_tsupport _)).inter_right (isClosed_tsupport _)
      · exact ((hρc c).inter_right (isClosed_tsupport _)).inter_right (isClosed_tsupport _)
    refine finite_range_turns μ (((hO _).inter (hO _)).inter (hO _)) hKc
      (fun x hx => ⟨⟨hρO _ hx.1.1, hρO _ hx.1.2⟩, hρO _ hx.2⟩) (C := C + C + C)
      (fun k => (((hφ k _ _).continuous.add (hφ k _ _).continuous).sub
        (hφ k _ _).continuous).continuousOn) (fun k x hx => ?_) fun k => ?_
    · refine exists_turns_of_phaseQuat_eq (hu1 0 x) ?_
      have h12 := hφG k q.1 q.2.1 x ⟨hx.1.1, hx.1.2⟩
      have h23 := hφG k q.2.1 q.2.2 x ⟨hx.1.2, hx.2⟩
      have h13 := hφG k q.1 q.2.2 x ⟨hx.1.1, hx.2⟩
      rw [h12, mul_assoc, ← phaseQuat_add (hu1 0 x)] at h23
      exact mul_left_cancel₀ (fun h0 => by simpa [h0] using hG1 k q.1 x) (h23.symm.trans h13)
    · have m1 : ∀ c d, AEStronglyMeasurable (φ k c d) (μ.restrict (U q)) := fun c d =>
        (hφ k c d).continuous.aestronglyMeasurable
      refine ((eLpNorm_sub_le ((m1 _ _).add (m1 _ _)) (m1 _ _) (by norm_num)).trans
        (add_le_add (eLpNorm_add_le (m1 _ _) (m1 _ _) (by norm_num)) le_rfl)).trans ?_
      rw [ENNReal.coe_add, ENNReal.coe_add]
      refine add_le_add (add_le_add ?_ ?_) ?_ <;>
        refine (eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)).trans (hCφ k _ _)
      · exact fun x hx => hx.1
      · exact fun x hx => ⟨hx.1.2, hx.2⟩
      · exact fun x hx => ⟨hx.1.1, hx.2⟩
  obtain ⟨f, -, hS⟩ : ∃ f : ∀ q, ↥(K q) → ℝ, f ∈ pi univ (fun q =>
      range fun k => (K q).domRestrict (N q k)) ∧
      {k | ∀ q, (K q).domRestrict (N q k) = f q}.Infinite := by
    by_contra hcon
    push Not at hcon
    refine infinite_univ (α := ℕ) (((Set.Finite.pi hN).biUnion fun f hf =>
      hcon f hf).subset fun k _ => mem_iUnion₂.2
        ⟨fun q => (K q).domRestrict (N q k), fun q _ => mem_range_self k, fun q => rfl⟩)
  obtain ⟨j, hj⟩ := hS.nonempty
  -- a dominating function
  set B : ℕ → Option κ → M → Fin 3 → ℝ := fun k c x i =>
    a k x i + conjugationForm he (u k) (G k c) x i - a 0 x i
  have hB : ∀ k c, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (B k c) := fun k c =>
    ((ha k).add (contMDiff_conjugationForm (hu k) (hG k c))).sub (ha 0)
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ c i x, |frameDeriv e i (ρ c) x| ≤ D := by
    have hd : ∀ (c : Option κ) (i : Fin 3), ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e i (ρ c)) :=
      fun c i => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (ρ c).contMDiff
    set L := ⋃ c : κ, tsupport (ρ (some c))
    have hL : IsCompact L := isCompact_iUnion hρc
    have hout : ∀ c i, ∀ x ∉ L, frameDeriv e i (ρ c) x = 0 := fun c i x hx => by
      rcases c with _ | c
      · have hev : (ρ none : M → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hx] with y hy
          have h1 := ρ.sum_eq_one (mem_univ y)
          rwa [finsum_eq_sum_of_fintype, Fintype.sum_option, Finset.sum_eq_zero fun d _ =>
            image_eq_zero_of_notMem_tsupport fun h => hy (mem_iUnion.2 ⟨d, h⟩), add_zero] at h1
        unfold frameDeriv
        rw [hev.mfderiv_eq, mfderiv_const]
        rfl
      · exact frameDeriv_eq_zero_of_notMem_tsupport e i fun h => hx (mem_iUnion.2 ⟨c, h⟩)
    obtain ⟨D, hD⟩ := hL.exists_bound_of_continuousOn (continuous_pi fun c : Option κ =>
      continuous_pi fun i => (hd c i).continuous).continuousOn
    refine ⟨max D 0, le_max_right _ _, fun c i x => ?_⟩
    by_cases hx : x ∈ L
    · exact ((Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm
        (fun i => frameDeriv e i (ρ c) x) i).trans ((norm_le_pi_norm
          (fun c i => frameDeriv e i (ρ c) x) c).trans (hD x hx)))).trans (le_max_left _ _)
    · rw [hout c i x hx, abs_zero]
      exact le_max_right _ _
  set P : ℕ → M → ℝ := fun k x => (∑ c, (O c).indicator (fun y => ‖B k c y‖) x) +
    ∑ c, ∑ d, (O c ∩ O d).indicator (fun y => ‖φ k c d y‖) x
  set cardR : ℝ := (Fintype.card (Option κ) : ℝ)
  set J : ℝ := 3 * (3 + 2 * D * cardR)
  have hPm : ∀ k, AEStronglyMeasurable (P k) μ := fun k =>
    (Finset.aestronglyMeasurable_fun_sum _ fun c _ => (((hB k c).continuous.norm).aestronglyMeasurable
      |>.indicator (hO c).measurableSet)).add
      (Finset.aestronglyMeasurable_fun_sum _ fun c _ => Finset.aestronglyMeasurable_fun_sum _
        fun d _ => ((hφ k c d).continuous.norm).aestronglyMeasurable.indicator
          ((hO c).inter (hO d)).measurableSet)
  have hP : ∀ k, eLpNorm (P k) 2 μ ≤
      ((∑ _c : Option κ, C) + ∑ _c : Option κ, ∑ _d : Option κ, C : ℝ≥0) := by
    intro k
    have m1 : ∀ c, AEStronglyMeasurable ((O c).indicator fun y => ‖B k c y‖) μ := fun c =>
      ((hB k c).continuous.norm).aestronglyMeasurable.indicator (hO c).measurableSet
    have m2 : ∀ c d, AEStronglyMeasurable ((O c ∩ O d).indicator fun y => ‖φ k c d y‖) μ :=
      fun c d => ((hφ k c d).continuous.norm).aestronglyMeasurable.indicator
        ((hO c).inter (hO d)).measurableSet
    refine (eLpNorm_add_le (Finset.aestronglyMeasurable_fun_sum _ fun c _ => m1 c)
      (Finset.aestronglyMeasurable_fun_sum _ fun c _ => Finset.aestronglyMeasurable_fun_sum _
        fun d _ => m2 c d) (by norm_num)).trans ?_
    push_cast
    refine add_le_add ?_ ?_
    · refine (le_of_eq (congrArg (eLpNorm · 2 μ) (funext fun x => (Finset.sum_apply x _ _).symm))
        ).trans ((eLpNorm_sum_le (fun c _ => m1 c) (by norm_num)).trans
          (Finset.sum_le_sum fun c _ => ?_))
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (hO c).measurableSet, eLpNorm_norm]
      exact hCG k c
    · refine (le_of_eq (congrArg (eLpNorm · 2 μ) (funext fun x => ?_))).trans
        ((eLpNorm_sum_le (fun c _ => Finset.aestronglyMeasurable_sum _ fun d _ => m2 c d)
          (by norm_num)).trans (Finset.sum_le_sum fun c _ =>
            (eLpNorm_sum_le (fun d _ => m2 c d) (by norm_num)).trans
              (Finset.sum_le_sum fun d _ => ?_)))
      · simp only [Finset.sum_apply]
      · rw [eLpNorm_indicator_eq_eLpNorm_restrict ((hO c).inter (hO d)).measurableSet, eLpNorm_norm]
        exact hCφ k c d
  refine ⟨_, j, J.toNNReal * (2 * ((∑ _c : Option κ, C) + ∑ _c : Option κ, ∑ _d : Option κ, C)),
    hS, hj, fun k hk => ?_⟩
  -- the conjugation
  set δ : Option κ → Option κ → M → ℝ := fun c d x => φ k c d x - φ j c d x
  set ψ : Option κ → M → ℝ := fun c x => ∑ d, ρ d x * δ c d x
  have hδ : ∀ c d, ContMDiff I 𝓘(ℝ) ∞ (δ c d) := fun c d => (hφ k c d).sub (hφ j c d)
  have hψ : ∀ c, ContMDiff I 𝓘(ℝ) ∞ (ψ c) := fun c =>
    contMDiff_finsetSum fun d _ => (ρ d).contMDiff.mul (hδ c d)
  set h : Option κ → M → ℍ[ℝ] := fun c x =>
    G k c x * phaseQuat (n₀ x) (ψ c x) * star (G j c x)
  have hsum : ∀ x, ∑ d, ρ d x = 1 := fun x =>
    (finsum_eq_sum_of_fintype _).symm.trans (ρ.sum_eq_one (mem_univ x))
  have hne : ∀ x, ∃ c, ρ c x ≠ 0 := fun x => by
    by_contra hcon
    push Not at hcon
    simpa [hcon] using hsum x
  have hmem : ∀ {c x}, ρ c x ≠ 0 → x ∈ tsupport (ρ c) := fun h =>
    subset_tsupport _ (Function.mem_support.2 h)
  have hagree : ∀ c d x, ρ c x ≠ 0 → ρ d x ≠ 0 → h c x = h d x := by
    intro c d x hc hd
    have hco : x ∈ O c := hρO c (hmem hc)
    have hdo : x ∈ O d := hρO d (hmem hd)
    have hd1 : ψ c x - ψ d x = δ c d x := by
      simp only [ψ, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [Finset.sum_congr rfl (g := fun b => ρ b x * δ c d x) fun b _ => ?_, ← Finset.sum_mul,
        hsum, one_mul]
      by_cases hb : ρ b x = 0
      · simp [hb]
      have hxK : x ∈ K (c, d, b) := ⟨⟨hmem hc, hmem hd⟩, hmem hb⟩
      have e1 := congrFun (hk (c, d, b)) ⟨x, hxK⟩
      have e2 := congrFun (hj (c, d, b)) ⟨x, hxK⟩
      simp only [domRestrict_apply, N] at e1 e2
      congr 1
      simp only [δ]
      linarith
    simp only [h, hφG k c d x ⟨hco, hdo⟩, hφG j c d x ⟨hco, hdo⟩, star_mul]
    have e3 : phaseQuat (n₀ x) (φ k c d x) * phaseQuat (n₀ x) (ψ d x) =
        phaseQuat (n₀ x) (ψ c x) * phaseQuat (n₀ x) (φ j c d x) := by
      rw [← phaseQuat_add (hu1 0 x), ← phaseQuat_add (hu1 0 x)]
      congr 1
      simp only [δ] at hd1
      linarith
    calc G k c x * phaseQuat (n₀ x) (ψ c x) * star (G j c x)
        = G k c x * (phaseQuat (n₀ x) (ψ c x) * phaseQuat (n₀ x) (φ j c d x)) *
            star (phaseQuat (n₀ x) (φ j c d x)) * star (G j c x) := by
          rw [← mul_assoc, mul_assoc _ _ (star (phaseQuat _ _)), Quaternion.self_mul_star,
            normSq_phaseQuat (hu1 0 x), Quaternion.coe_one, mul_one]
      _ = _ := by rw [← e3]; simp only [mul_assoc]
  choose sel hsel using hne
  set g : M → ℍ[ℝ] := fun x => h (sel x) x
  have hev : ∀ c x, ρ c x ≠ 0 → g =ᶠ[𝓝 x] h c := fun c x hc => by
    filter_upwards [((ρ c).contMDiff.continuous.continuousAt).eventually_ne hc] with y hy
      using hagree _ _ y (hsel y) hy
  have hmul : ∀ {f g : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => f x * g x := fun hf hg =>
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf hg
  have hh : ∀ c, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (h c) := fun c =>
    hmul (hmul (hG k c) (contMDiff_phaseQuat (hu 0) (hψ c))) (contMDiff_star_quaternion (hG j c))
  refine ⟨g, fun x => (hh (sel x) x).congr_of_eventuallyEq (hev _ x (hsel x)), fun x => ?_,
    fun x hx => ?_, fun x => ?_, ?_⟩
  · simp only [g, h, map_mul, Quaternion.normSq_star, hG1, n₀, normSq_phaseQuat (hu1 0 x), mul_one]
  · have hz : ∀ d : κ, ρ (some d) x = 0 := fun d => image_eq_zero_of_notMem_tsupport (hx d)
    have hsn : sel x = none := by
      rcases hs : sel x with _ | d
      · rfl
      · exact absurd (hz d) (hs ▸ hsel x)
    simp only [g, h, hsn, hGn, ψ, Fintype.sum_option, hz, δ, hφn, sub_self, mul_zero,
      zero_mul, Finset.sum_const_zero, add_zero, phaseQuat_zero, star_one, mul_one]
  · set c := sel x
    have hco : x ∈ O c := hρO c (hmem (hsel x))
    have hP1 := star_phaseQuat_mul_imQ_mul (hu1 0 x) (ψ c x)
    have hj1 : G j c x * star (G j c x) = 1 := by
      rw [Quaternion.self_mul_star, hG1, Quaternion.coe_one]
    simp only [g, h, star_mul, star_star]
    calc imQ (direction he (u j) x)
        = G j c x * (star (G j c x) * imQ (direction he (u j) x) * G j c x) * star (G j c x) := by
          simp only [← mul_assoc, hj1, one_mul]
          simp only [mul_assoc, hj1, mul_one]
      _ = G j c x * (star (phaseQuat (n₀ x) (ψ c x)) * imQ (n₀ x) * phaseQuat (n₀ x) (ψ c x)) *
          star (G j c x) := by rw [hP1, ← hGu j c x hco]
      _ = _ := by rw [hGu k c x hco]; simp only [mul_assoc]; rfl
  · refine (eLpNorm_mono_real (g := fun x => J * (P k x + P j x)) fun x => ?_).trans ?_
    · set c := sel x
      have hco : x ∈ O c := hρO c (hmem (hsel x))
      have hmP := (contMDiff_phaseQuat (hu 0) (hψ c)).mdifferentiableAt (x := x)
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have hform : ∀ i, a k x i + conjugationForm he (u k) g x i - a j x i =
          B k c x i - B j c x i + 2 * frameDeriv e i (ψ c) x := by
        intro i
        have hu' : imQ (direction he (u j) x) = star (star (G j c x)) *
            imQ (direction he (u 0) x) * star (G j c x) := by
          have hj1 : G j c x * star (G j c x) = 1 := by
            rw [Quaternion.self_mul_star, hG1, Quaternion.coe_one]
          rw [star_star, hGu j c x hco]
          simp only [← mul_assoc, hj1, one_mul]
          simp only [mul_assoc, hj1, mul_one]
        have hkP : imQ (direction he (u 0) x) =
            star (G k c x * phaseQuat (n₀ x) (ψ c x)) * imQ (direction he (u k) x) *
              (G k c x * phaseQuat (n₀ x) (ψ c x)) := by
          conv_lhs => rw [← star_phaseQuat_mul_imQ_mul (hu1 0 x) (ψ c x), hGu k c x hco]
          simp only [star_mul, mul_assoc, n₀]
        rw [conjugationForm_congr (hev c x (hsel x)),
          conjugationForm_mul ((hmul (hG k c) (contMDiff_phaseQuat (hu 0) (hψ c))).mdifferentiableAt
            (by simp)) ((contMDiff_star_quaternion (hG j c)).mdifferentiableAt (by simp))
            (by rw [Quaternion.normSq_star, hG1]) hkP,
          conjugationForm_mul ((hG k c).mdifferentiableAt (by simp)) hmP
            (normSq_phaseQuat (hu1 0 x) _) (hGu k c x hco),
          conjugationForm_phaseQuat (hu 0) (hu1 0) ((hψ c).mdifferentiableAt (by simp)),
          conjugationForm_star (hG j c) (hG1 j c) (hGu j c x hco)]
        simp only [Pi.add_apply, Pi.neg_apply, B]
        ring
      have hP0 : ∀ l, 0 ≤ P l x := fun l => add_nonneg
        (Finset.sum_nonneg fun d _ => indicator_nonneg (fun y _ => norm_nonneg _) x)
        (Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun d' _ =>
          indicator_nonneg (fun y _ => norm_nonneg _) x)
      have hB1 : ∀ l d i, x ∈ O d → |B l d x i| ≤ P l x := fun l d i hd => by
        refine (((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ i)).trans ?_).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun d' _ =>
            indicator_nonneg (fun y _ => norm_nonneg _) x))
        exact (le_of_eq (indicator_of_mem hd fun y => ‖B l d y‖).symm).trans
          (Finset.single_le_sum (f := fun d => (O d).indicator (fun y => ‖B l d y‖) x)
            (fun d _ => indicator_nonneg (fun y _ => norm_nonneg _) x) (Finset.mem_univ d))
      have hφ1 : ∀ l d, x ∈ O d → |φ l c d x| ≤ P l x := fun l d hd => by
        refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun d _ =>
          indicator_nonneg (fun y _ => norm_nonneg _) x))
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun c' => ∑ d', (O c' ∩ O d').indicator (fun y => ‖φ l c' d' y‖) x)
          (fun _ _ => Finset.sum_nonneg fun _ _ => indicator_nonneg (fun y _ => norm_nonneg _) x)
          (Finset.mem_univ c))
        exact ((Real.norm_eq_abs _).symm.trans_le (le_of_eq (indicator_of_mem
          (show x ∈ O c ∩ O d from ⟨hco, hd⟩) fun y => ‖φ l c d y‖).symm)).trans
            (Finset.single_le_sum (f := fun d' => (O c ∩ O d').indicator
              (fun y => ‖φ l c d' y‖) x)
              (fun d' _ => indicator_nonneg (fun y _ => norm_nonneg _) x) (Finset.mem_univ d))
      have hdφ : ∀ l d i, x ∈ O d →
          2 * frameDeriv e i (φ l c d) x = B l d x i - B l c x i := by
        intro l d i hd
        have hev' : G l d =ᶠ[𝓝 x] fun y => G l c y * phaseQuat (n₀ y) (φ l c d y) := by
          filter_upwards [((hO c).inter (hO d)).mem_nhds ⟨hco, hd⟩] with y hy
            using hφG l c d y hy
        simp only [B]
        rw [conjugationForm_congr hev', conjugationForm_mul ((hG l c).mdifferentiableAt (by simp))
          ((contMDiff_phaseQuat (hu 0) (hφ l c d)).mdifferentiableAt (by simp))
          (normSq_phaseQuat (hu1 0 x) _) (hGu l c x hco),
          conjugationForm_phaseQuat (hu 0) (hu1 0) ((hφ l c d).mdifferentiableAt (by simp))]
        simp only [Pi.add_apply]
        ring
      refine (pi_norm_le_sum _).trans ?_
      have hi : ∀ i, |a k x i + conjugationForm he (u k) g x i - a j x i| ≤
          (3 + 2 * D * cardR) * (P k x + P j x) := by
        intro i
        have hterm : ∀ d, |2 * (ρ d x * frameDeriv e i (δ c d) x
            + frameDeriv e i (ρ d) x * δ c d x)| ≤
              ρ d x * (2 * (P k x + P j x)) + 2 * D * (P k x + P j x) := by
          intro d
          by_cases hd : x ∈ tsupport (ρ d)
          · have hdo := hρO d hd
            have h1 : frameDeriv e i (δ c d) x =
                frameDeriv e i (φ k c d) x - frameDeriv e i (φ j c d) x := by
              have := frameDeriv_fun_add e i ((hδ c d).mdifferentiableAt (x := x) (by simp))
                ((hφ j c d).mdifferentiableAt (by simp))
              simp only [δ, sub_add_cancel] at this
              linarith
            have h2 := hdφ k d i hdo
            have h3 := hdφ j d i hdo
            have h4 : |2 * frameDeriv e i (δ c d) x| ≤ 2 * (P k x + P j x) := by
              rw [h1, mul_sub, h2, h3]
              refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_)
              linarith [hB1 k d i hdo, hB1 k c i hco, hB1 j d i hdo, hB1 j c i hco]
            have h5 : |δ c d x| ≤ P k x + P j x :=
              (abs_sub _ _).trans (add_le_add (hφ1 k d hdo) (hφ1 j d hdo))
            calc |2 * (ρ d x * frameDeriv e i (δ c d) x + frameDeriv e i (ρ d) x * δ c d x)|
                ≤ |ρ d x * (2 * frameDeriv e i (δ c d) x)| +
                    |2 * (frameDeriv e i (ρ d) x * δ c d x)| := by
                  rw [mul_add, mul_left_comm]
                  exact abs_add_le _ _
              _ ≤ _ := by
                  refine add_le_add ?_ ?_
                  · rw [abs_mul, abs_of_nonneg (ρ.nonneg d x)]
                    exact mul_le_mul_of_nonneg_left h4 (ρ.nonneg d x)
                  · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_assoc]
                    exact mul_le_mul (mul_le_mul_of_nonneg_left (hD d i x) (by norm_num)) h5
                      (abs_nonneg _) (by positivity)
          · rw [image_eq_zero_of_notMem_tsupport hd,
              frameDeriv_eq_zero_of_notMem_tsupport e i hd]
            simp only [zero_mul, add_zero, mul_zero, abs_zero, zero_add]
            exact mul_nonneg (by positivity) (add_nonneg (hP0 k) (hP0 j))
        have hdψ : frameDeriv e i (ψ c) x = ∑ d, (ρ d x * frameDeriv e i (δ c d) x
            + frameDeriv e i (ρ d) x * δ c d x) := by
          rw [show ψ c = fun y => ∑ d, ρ d y * δ c d y from rfl,
            frameDeriv_finsetSum e i _ (f := fun d y => ρ d y * δ c d y)
              fun d _ => ((ρ d).contMDiff.mul (hδ c d)).mdifferentiableAt (by simp)]
          refine Finset.sum_congr rfl fun d _ => ?_
          exact frameDeriv_fun_smul e i ((ρ d).contMDiff.mdifferentiableAt (by simp))
            ((hδ c d).mdifferentiableAt (by simp))
        rw [hform i, hdψ, Finset.mul_sum]
        refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
          (add_le_add (hB1 k c i hco) (hB1 j c i hco))) ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun d _ => hterm d))).trans (le_of_eq ?_))
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ]
        simp only [cardR]
        ring
      refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
      simp only [J, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    · rw [show (fun x => J * (P k x + P j x)) = J • (P k + P j) from rfl, eLpNorm_const_smul,
        ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat, two_mul]
      refine mul_le_mul' (le_of_eq ?_) ((eLpNorm_add_le (hPm k) (hPm j) (by norm_num)).trans
        (add_le_add (hP k) (hP j)))
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ J)]
      rfl

end SeibergWitten.Cylinder

end
