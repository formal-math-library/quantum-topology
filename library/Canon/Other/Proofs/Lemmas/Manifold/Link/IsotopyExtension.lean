import Canon.Other.Proofs.Lemmas.Manifold.Interior.Window
import Canon.Other.Proofs.Lemmas.Manifold.Link.WindowPush
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Isotopy extension for proper links in a manifold

A smooth family of links with arcs that does not move near the ends of the arcs is realised by a
motion of the manifold: some motion carries the link at one time, parameter by parameter, to the
link at any other time. Near a given time the motion is a composite of small motions in windows.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.ProperLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}

/-- A periodic cut-off that is `1` near `t₀` and zero off the translates of `(t₀ - w, t₀ + w)`. -/
lemma exists_periodic_cutoff (t₀ : ℝ) {w : ℝ} (hw : 0 < w) (hw2 : w < 1 / 2) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, ψ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t, ψ (t + 1) = ψ t) ∧
      ψ =ᶠ[𝓝 t₀] 1 ∧ ∀ t, ψ t ≠ 0 → ∃ k : ℤ, |t + k - t₀| < w := by
  have hπ := Real.pi_pos
  have hc : 0 < 1 - Real.cos (2 * Real.pi * w) := sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one _)
    fun h => by
      have := Real.strictAntiOn_cos ⟨le_refl (0 : ℝ), hπ.le⟩
        (⟨by positivity, by nlinarith⟩ : 2 * Real.pi * w ∈ Icc 0 Real.pi) (by positivity)
      simp [h] at this)
  set q : ℝ → ℝ := fun t =>
    2 * (Real.cos (2 * Real.pi * (t - t₀)) - Real.cos (2 * Real.pi * w)) /
      (1 - Real.cos (2 * Real.pi * w)) with hq
  refine ⟨fun t => Real.smoothTransition (q t), Real.smoothTransition.contDiff.comp (by fun_prop),
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun t => ?_, ?_,
    fun t ht => ?_⟩
  · simp only [hq]
    rw [show 2 * Real.pi * (t + 1 - t₀) = 2 * Real.pi * (t - t₀) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  · have hc' : Continuous q := by fun_prop
    have h1 : 1 < q t₀ := by
      simp only [hq, sub_self, mul_zero, Real.cos_zero]
      rw [lt_div_iff₀ hc]
      linarith
    filter_upwards [hc'.continuousAt.eventually (lt_mem_nhds h1)] with t ht
    simpa using Real.smoothTransition.one_of_one_le ht.le
  · refine ⟨-round (t - t₀), ?_⟩
    have hq0 : 0 < q t := lt_of_not_ge fun h => ht (Real.smoothTransition.zero_of_nonpos h)
    set r : ℝ := t - t₀ - round (t - t₀) with hr
    have hr2 : |r| ≤ 1 / 2 := abs_sub_round (t - t₀)
    have hcos : Real.cos (2 * Real.pi * w) < Real.cos (2 * Real.pi * |r|) := by
      have h1 : Real.cos (2 * Real.pi * r) = Real.cos (2 * Real.pi * (t - t₀)) := by
        rw [show 2 * Real.pi * r =
          2 * Real.pi * (t - t₀) - (round (t - t₀) : ℤ) * (2 * Real.pi) by rw [hr]; ring]
        exact Real.cos_sub_int_mul_two_pi _ _
      have h2 : Real.cos (2 * Real.pi * |r|) = Real.cos (2 * Real.pi * r) := by
        rcases abs_choice r with h | h <;> rw [h]
        rw [mul_neg, Real.cos_neg]
      rw [h2, h1]
      by_contra h
      exact absurd hq0 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le))
    have hlt : 2 * Real.pi * |r| < 2 * Real.pi * w := (Real.strictAntiOn_cos.lt_iff_gt
      ⟨by positivity, by nlinarith⟩ ⟨by positivity, by nlinarith [abs_nonneg r]⟩).1 hcos
    rw [show t + ((-round (t - t₀) : ℤ) : ℝ) - t₀ = r by rw [hr]; push_cast; ring]
    exact lt_of_mul_lt_mul_left hlt (by positivity)

section Family

variable {Φ : Fin c → ℝ × ℝ → M} {Ψ : Fin a → ℝ × ℝ → M}

variable (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (Φ i))
  (hΨ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (Ψ i) (univ ×ˢ Icc 0 1))
  (hfam : ∀ u, IsProperLinkFamily J (fun i t => Φ i (u, t)) fun i t => Ψ i (u, t))

include hΦ hΨ in
omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] in
/-- Along parameters that stay inside the component the family is continuous. -/
lemma continuous_component (j : Fin c ⊕ Fin a) {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f)
    (hj : ∀ i, j = Sum.inr i → ∀ q, (f q).2 ∈ Icc (0 : ℝ) 1) :
    Continuous fun q => Sum.elim Φ Ψ j (f q) := by
  rcases j with i | i
  · exact (hΦ i).continuous.comp hf
  · exact (hΨ i).continuousOn.comp_continuous hf fun q => ⟨mem_univ _, hj i rfl q⟩

include hΦ hΨ in
omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] in
/-- At parameters inside the component the family is smooth. -/
lemma contMDiffAt_component (j : Fin c ⊕ Fin a) {q : ℝ × ℝ}
    (hj : ∀ i, j = Sum.inr i → q.2 ∈ Ioo (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) J ∞ (Sum.elim Φ Ψ j) q := by
  rcases j with i | i
  · exact hΦ i q
  · exact (hΨ i).contMDiffAt (prod_mem_nhds univ_mem (Icc_mem_nhds (hj i rfl).1 (hj i rfl).2))

include hfam in
/-- Equal points of one link have one component and parameters that differ by an integer, and
are equal on an arc. -/
lemma component_injective {u : ℝ} {j j' : Fin c ⊕ Fin a} {s t : ℝ}
    (hs : ∀ i, j = Sum.inr i → s ∈ Icc (0 : ℝ) 1) (ht : ∀ i, j' = Sum.inr i → t ∈ Icc (0 : ℝ) 1)
    (h : Sum.elim Φ Ψ j (u, s) = Sum.elim Φ Ψ j' (u, t)) :
    j = j' ∧ ∃ k : ℤ, t = s + k ∧ ∀ i, j = Sum.inr i → k = 0 := by
  rcases j with i | i <;> rcases j' with i' | i'
  · obtain ⟨rfl, k, hk⟩ := (hfam u).circle_injective i i' s t h
    exact ⟨rfl, k, hk, fun _ h => by simp at h⟩
  · exact absurd h ((hfam u).disjoint i i' s t (ht i' rfl))
  · exact absurd h.symm ((hfam u).disjoint i' i t s (hs i rfl))
  · obtain ⟨rfl, hst⟩ := (hfam u).arc_injective i i' s (hs i rfl) t (ht i' rfl) h
    exact ⟨rfl, 0, by simp [hst], fun _ _ => rfl⟩

include hΦ hΨ hfam in
/-- Near a parameter inside a component, coefficients that differ only under a cut-off there give
points carried onto each other by a motion, at times near the given one. -/
theorem exists_pushable (u₀ : ℝ) (i : Fin c ⊕ Fin a) {t₀ : ℝ}
    (ht₀ : ∀ i', i = Sum.inr i' → t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, ψ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t, ψ (t + 1) = ψ t) ∧
      ψ =ᶠ[𝓝 t₀] 1 ∧
      ∀ α β : Fin c ⊕ Fin a → ℝ × ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (α j)) → (∀ j, ContDiff ℝ ∞ (β j)) →
        (∀ j u t, α j (u, t + 1) = α j (u, t)) → (∀ j u t, β j (u, t + 1) = β j (u, t)) →
        (∀ j t, α j (u₀, t) = u₀) → (∀ j t, β j (u₀, t) = u₀) →
        (∀ j u t, j ≠ i ∨ ψ t = 0 → β j (u, t) = α j (u, t)) →
        ∀ᶠ u in 𝓝 u₀, ∃ T : LinkMotion J M, ∀ j t, (∀ i', j = Sum.inr i' → t ∈ Icc (0 : ℝ) 1) →
          T.toFun 1 (Sum.elim Φ Ψ j (α j (u, t), t)) = Sum.elim Φ Ψ j (β j (u, t), t) := by
  classical
  set F := EuclideanSpace ℝ (Fin (finrank ℝ E))
  set dom : Set ℝ := if i.isLeft then univ else Ioo 0 1 with hdom
  have hdomO : IsOpen dom := by rw [hdom]; split_ifs <;> simp [isOpen_Ioo]
  have hdomt : t₀ ∈ dom := by
    rcases i with i | i
    · simp [hdom]
    · simpa [hdom] using ht₀ i rfl
  have hdomj : ∀ t ∈ dom, ∀ i', i = Sum.inr i' → t ∈ Ioo (0 : ℝ) 1 := fun t ht i' hi => by
    simpa [hdom, hi] using ht
  have hsmooth : ∀ u, ∀ t ∈ dom, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) J ∞ (Sum.elim Φ Ψ i) (u, t) :=
    fun u t ht =>
    contMDiffAt_component hΦ hΨ i (q := (u, t)) (hdomj t ht)
  -- the point and its velocity
  set curve : ℝ → M := fun t => Sum.elim Φ Ψ i (u₀, t) with hcurve
  have hint : J.IsInteriorPoint (curve t₀) := by
    rcases i with i | i
    · exact (hfam u₀).toIsProperImmersionFamily.2.2.2.1 i t₀
    · rw [J.isInteriorPoint_iff_not_isBoundaryPoint]
      intro hb
      have := ((hfam u₀).toIsProperImmersionFamily.2.2.2.2.2.2.1 i t₀
        (Ioo_subset_Icc_self (ht₀ i rfl))).1 hb
      rcases this with h | h <;> simp [h] at ht₀
  have hcurve_s : ∀ t ∈ dom, ContMDiffAt 𝓘(ℝ) J ∞ curve t := fun t ht =>
    (hsmooth u₀ t ht).comp t (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have hvel : curveVelocity J curve t₀ ≠ 0 := by
    rcases i with i | i
    · exact (hfam u₀).toIsProperImmersionFamily.2.2.1 i t₀
    · have h := (hfam u₀).toIsProperImmersionFamily.2.2.2.2.2.1 i t₀
        (Ioo_subset_Icc_self (ht₀ i rfl))
      rwa [mfderivWithin_of_mem_nhds (Icc_mem_nhds (ht₀ i rfl).1 (ht₀ i rfl).2)] at h
  obtain ⟨φ, hφ, hφe, hφb, hφ0, -, hφi⟩ := exists_window hint (U := univ) univ_mem
  set ι := invFun φ
  have hιφ : ∀ y, ι (φ y) = y := leftInverse_invFun hφe.injective
  have hφι : ∀ x ∈ range φ, φ (ι x) = x := fun x hx => invFun_eq hx
  have hιs : ∀ x ∈ range φ, ContMDiffAt J 𝓘(ℝ, F) ∞ ι x := by
    rintro _ ⟨y, rfl⟩
    exact contMDiffAt_invFun hφ hφe (hφb y)
  set c₀ : ℝ → F := fun t => ι (curve (t₀ + t)) with hc₀
  set S : Set ℝ := {t | t₀ + t ∈ dom ∧ curve (t₀ + t) ∈ range φ} with hSdef
  have hS : IsOpen S := by
    have hco : ContinuousOn curve dom := fun t ht => (hcurve_s t ht).continuousAt.continuousWithinAt
    exact ((hco.isOpen_inter_preimage hdomO hφe.isOpen_range).preimage (continuous_const_add t₀))
  have hS0 : (0 : ℝ) ∈ S := ⟨by simpa using hdomt, ⟨0, by simpa using hφ0⟩⟩
  have hc₀s : ContDiffOn ℝ ∞ c₀ S := fun t ht =>
    (((hιs (curve (t₀ + t)) ht.2).comp t (f := fun t => curve (t₀ + t))
      ((hcurve_s _ ht.1).comp t (f := fun t => t₀ + t)
      (contDiff_const.add contDiff_id).contMDiff.contMDiffAt)).contDiffAt).contDiffWithinAt
  have hne : deriv c₀ 0 ≠ 0 := fun h => by
    refine hvel ?_
    have hd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, F) (fun t => c₀ (t - t₀)) t₀ := by
      refine DifferentiableAt.mdifferentiableAt ?_
      refine DifferentiableAt.comp t₀ (g := c₀) ?_ (differentiableAt_fun_id.sub_const t₀)
      rw [sub_self]
      exact (hc₀s.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hS0)
    have hev : curve =ᶠ[𝓝 t₀] φ ∘ fun t => c₀ (t - t₀) := by
      filter_upwards [(hcurve_s t₀ hdomt).continuousAt.eventually_mem
        (hφe.isOpen_range.mem_nhds ⟨0, hφ0⟩)] with t ht
      simp [c₀, hφι _ ht]
    show mfderiv 𝓘(ℝ) J curve t₀ (1 : ℝ) = 0
    rw [hev.mfderiv_eq, mfderiv_comp t₀ (hφ.mdifferentiableAt (by simp)) hd]
    have h0 : mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun t => c₀ (t - t₀)) t₀ (1 : ℝ) = 0 := by
      have hd0 : HasDerivAt c₀ 0 (t₀ - t₀) := by
        rw [sub_self, ← h]
        exact ((hc₀s.differentiableOn (by simp)).differentiableAt
          (hS.mem_nhds hS0)).hasDerivAt
      have hf : HasDerivAt (fun t => c₀ (t - t₀)) 0 t₀ := hd0.comp_sub_const t₀ t₀
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ (fun t => c₀ (t - t₀)) t₀ (1 : ℝ) = (0 : F)
      rw [hf.hasFDerivAt.fderiv]
      simp
    show mfderiv 𝓘(ℝ, F) J φ _ (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun t => c₀ (t - t₀)) t₀ (1 : ℝ)) = 0
    rw [h0, map_zero]
  obtain ⟨w₀, hw₀, hpush⟩ := exists_width_of_deriv_ne_zero hS hS0 hc₀s hne
  -- the width
  obtain ⟨ρ, hρ, hρS⟩ := Metric.isOpen_iff.1 hS 0 hS0
  obtain ⟨w, hw, hww₀, hw8, hwI⟩ : ∃ w, 0 < w ∧ w ≤ w₀ ∧ w < 1 / 8 ∧
      Icc (-(3 * w)) (3 * w) ⊆ S := by
    refine ⟨min w₀ (min (1 / 9) (ρ / 4)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num)), fun t ht => hρS ?_⟩
    have : min w₀ (min (1 / 9) (ρ / 4)) ≤ ρ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (abs_le.2 ⟨ht.1, ht.2⟩) (by linarith)
  obtain ⟨ψ, hψs, hψI, hψp, hψ1, hψ0⟩ := exists_periodic_cutoff t₀ hw (by linarith)
  refine ⟨ψ, hψs, hψI, hψp, hψ1, fun α β hα hβ hαp hβp hα0 hβ0 hagree => ?_⟩
  -- parameters away from the window
  set far : Fin c ⊕ Fin a → Set ℝ := fun j => if j = i then
      (if i.isLeft then Icc (t₀ + 2 * w) (t₀ + 1 - 2 * w)
        else Icc 0 (t₀ - 2 * w) ∪ Icc (t₀ + 2 * w) 1)
    else Icc 0 1 with hfar
  have hfarc : ∀ j, IsCompact (far j) := fun j => by
    simp only [hfar]
    split_ifs
    exacts [isCompact_Icc, isCompact_Icc.union isCompact_Icc, isCompact_Icc]
  have hwt : ∀ i', i = Sum.inr i' → 3 * w < t₀ ∧ 3 * w < 1 - t₀ := fun i' hi => by
    have h₁ := hdomj _ (hwI ⟨le_rfl, by linarith⟩).1 i' hi
    have h₂ := hdomj _ (hwI ⟨by linarith, le_rfl⟩).1 i' hi
    exact ⟨by linarith [h₁.1], by linarith [h₂.2]⟩
  have hfarv : ∀ (j : Fin c ⊕ Fin a), ∀ t ∈ far j, ∀ i', j = Sum.inr i' → t ∈ Icc (0 : ℝ) 1 := by
    rintro _ t ht i' rfl
    simp only [hfar] at ht
    split_ifs at ht with h₁ h₂
    · simp [← h₁] at h₂
    · obtain ⟨k₁, k₂⟩ := hwt i' h₁.symm
      rcases ht with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> constructor <;> linarith
    · exact ht
  set cl : Fin c ⊕ Fin a → ℝ → ℝ := fun j t => Sum.elim (fun _ => t) (fun _ => max 0 (min 1 t)) j
    with hcl
  have hclc : ∀ j, Continuous (cl j) := fun j => by
    rcases j with j | j <;> simp [hcl] <;> fun_prop
  have hclv : ∀ j, ∀ t ∈ far j, cl j t = t := fun j t ht => by
    rcases j with j | j
    · rfl
    · have := hfarv _ t ht j rfl
      simp [hcl, this.1, this.2]
  -- the cut-off
  set K : Set F := c₀ '' Icc (-w) w with hK
  have hwsub : Icc (-w) w ⊆ Icc (-(3 * w)) (3 * w) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hKc : IsCompact K :=
    isCompact_Icc.image_of_continuousOn (hc₀s.continuousOn.mono (hwsub.trans hwI))
  set out : Set M := ⋃ j, (fun t => Sum.elim Φ Ψ j (u₀, cl j t)) '' far j with hout
  have houtc : IsCompact out := isCompact_iUnion fun j => (hfarc j).image <|
    (continuous_component hΦ hΨ j (f := fun q => (u₀, cl j q.2))
      (continuous_const.prodMk ((hclc j).comp continuous_snd)) (fun i' hj q => by
        subst hj; simp [hcl])).comp (Continuous.prodMk continuous_const continuous_id : Continuous
        fun t : ℝ => ((0 : ℝ), t))
  have hKout : K ⊆ φ ⁻¹' outᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hmem
    obtain ⟨j, t, ht, he⟩ := mem_iUnion.1 hmem
    dsimp only at he
    rw [hφι _ (hwI (hwsub hs)).2, hclv j t ht] at he
    have hvs : ∀ i', i = Sum.inr i' → t₀ + s ∈ Icc (0 : ℝ) 1 := fun i' hi =>
      Ioo_subset_Icc_self (hdomj _ (hwI (hwsub hs)).1 i' hi)
    obtain ⟨rfl, k, hk, hk0⟩ := component_injective hfam (hfarv j t ht) hvs he
    rcases j with j | j
    · simp only [hfar, Sum.isLeft_inl, if_true] at ht
      rcases le_or_gt (0 : ℤ) k with h0 | h0
      · have : (0 : ℝ) ≤ k := by exact_mod_cast h0
        linarith [hs.2, ht.1]
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        linarith [hs.1, ht.2]
    · obtain rfl := hk0 j rfl
      simp only [hfar, Sum.isLeft_inr, if_true, Bool.false_eq_true, if_false] at ht
      simp only [Int.cast_zero, add_zero] at hk
      rcases ht with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> linarith [hs.1, hs.2]
  obtain ⟨Lc, hLc, hKL, hLsub⟩ :=
    exists_compact_between hKc (houtc.isClosed.isOpen_compl.preimage hφ.continuous) hKout
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    𝓘(ℝ, F) hKc.isClosed hKL
  have hχs : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have hχc : HasCompactSupport χ := HasCompactSupport.intro hLc hχ0
  have hχK : ∀ t ∈ Icc (-w) w, (χ : F → ℝ) =ᶠ[𝓝 (c₀ t)] 1 := fun t ht =>
    nhds_le_nhdsSet (mem_image_of_mem c₀ ht) hχ1
  -- the curves in the window
  set A : ℝ × ℝ → M := fun q => Sum.elim Φ Ψ i (α i (q.1, t₀ + q.2), t₀ + q.2) with hA
  set B : ℝ × ℝ → M := fun q => Sum.elim Φ Ψ i (β i (q.1, t₀ + q.2), t₀ + q.2) with hB
  set W : Set (ℝ × ℝ) := {q | t₀ + q.2 ∈ dom} with hW
  have hWo : IsOpen W := hdomO.preimage (by fun_prop)
  have hABs : ∀ {f : Fin c ⊕ Fin a → ℝ × ℝ → ℝ}, (∀ j, ContDiff ℝ ∞ (f j)) → ∀ q ∈ W,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) J ∞
        (fun q : ℝ × ℝ => Sum.elim Φ Ψ i (f i (q.1, t₀ + q.2), t₀ + q.2)) q :=
    fun {f} hf q hq => by
    have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ => (f i (q.1, t₀ + q.2), t₀ + q.2) :=
      (((hf i).comp (by fun_prop)).prodMk (by fun_prop))
    exact (hsmooth _ _ hq).comp q (f := fun q : ℝ × ℝ => (f i (q.1, t₀ + q.2), t₀ + q.2))
      hin.contMDiff.contMDiffAt
  set O : Set (ℝ × ℝ) := (W ∩ A ⁻¹' range φ) ∩ (W ∩ B ⁻¹' range φ) with hO
  have hOo : IsOpen O :=
    ((show ContinuousOn A W from fun q hq => (hABs hα q hq).continuousAt.continuousWithinAt
      ).isOpen_inter_preimage hWo hφe.isOpen_range).inter
    ((show ContinuousOn B W from fun q hq => (hABs hβ q hq).continuousAt.continuousWithinAt
      ).isOpen_inter_preimage hWo hφe.isOpen_range)
  have hA0 : ∀ t, A (u₀, t) = curve (t₀ + t) := fun t => by simp [hA, hα0, hcurve]
  have hB0 : ∀ t, B (u₀, t) = curve (t₀ + t) := fun t => by simp [hB, hβ0, hcurve]
  have hno : ∀ t, w ≤ |t| → |t| ≤ 3 * w → ψ (t₀ + t) = 0 := fun t h₁ h₂ => by
    by_contra h
    obtain ⟨k, hk⟩ := hψ0 _ h
    rw [show t₀ + t + (k : ℝ) - t₀ = t + k by ring] at hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at hk; linarith
    · have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have := abs_add_le (t + k) (-t)
      rw [show t + (k : ℝ) + -t = k by ring, abs_neg] at this
      linarith
  have hev := hpush w ⟨hw, hww₀⟩ χ hχs hχc hχK u₀ (ι ∘ A) (ι ∘ B) O hOo ?_ ?_ ?_
    (fun t _ => by simp [hA0, hc₀]) (fun t => by simp [hA0, hB0]) (fun u t ht h => ?_)
  rotate_left
  · rintro ⟨u, t⟩ ⟨hu, ht⟩
    obtain rfl : u = u₀ := hu
    exact ⟨⟨(hwI ht).1, by simpa [hA0] using (hwI ht).2⟩,
      ⟨(hwI ht).1, by simpa [hB0] using (hwI ht).2⟩⟩
  · exact fun q hq => ((hιs _ hq.1.2).comp q (hABs hα q hq.1.1)).contDiffAt.contDiffWithinAt
  · exact fun q hq => ((hιs _ hq.2.2).comp q (hABs hβ q hq.1.1)).contDiffAt.contDiffWithinAt
  · simp [hA, hB, hagree i u (t₀ + t) (Or.inr (hno t h (abs_le.2 ⟨ht.1, ht.2⟩)))]
  -- the points away from the window stay out of the support
  have hfarev : ∀ j, ∀ᶠ u in 𝓝 u₀, ∀ t ∈ far j,
      Sum.elim Φ Ψ j (α j (u, t), t) ∉ φ '' Lc := fun j => by
    have hg : Continuous fun q : ℝ × ℝ => Sum.elim Φ Ψ j (α j q, cl j q.2) :=
      continuous_component hΦ hΨ j ((hα j).continuous.prodMk ((hclc j).comp continuous_snd))
        fun i' hj q => by subst hj; simp [hcl]
    suffices h : ∀ᶠ u in 𝓝 u₀, ∀ t ∈ far j, Sum.elim Φ Ψ j (α j (u, t), cl j t) ∈ (φ '' Lc)ᶜ from
      h.mono fun u hu t ht => by simpa [hclv j t ht] using hu t ht
    refine (hfarc j).eventually_forall_of_forall_eventually fun t ht => ?_
    have h0 : Sum.elim Φ Ψ j (α j (u₀, t), cl j t) ∈ (φ '' Lc)ᶜ := fun ⟨y, hy, he⟩ => by
      refine hLsub hy (mem_iUnion.2 ⟨j, t, ht, ?_⟩)
      rw [he, hα0]
    exact hg.continuousAt.eventually_mem
      ((hLc.image hφ.continuous).isClosed.isOpen_compl.mem_nhds h0)
  have hinO : ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Icc (-(2 * w)) (2 * w), (u, t) ∈ O :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => by
      have htI : t ∈ Icc (-(3 * w)) (3 * w) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine hOo.mem_nhds ⟨⟨(hwI htI).1, ?_⟩, ⟨(hwI htI).1, ?_⟩⟩
      · simpa [hA0] using (hwI htI).2
      · simpa [hB0] using (hwI htI).2
  filter_upwards [hev, eventually_all.2 hfarev, hinO] with u ⟨X, hX, hsmall, hX0, hexact⟩ hfaru hOu
  obtain ⟨T, U, hT, hU, hUT, hTU, hT0, hT1, hfix⟩ := exists_isotopy_of_small hX hsmall
  have hTC : ∀ s q, q ∉ Lc → T s q = q := fun s q hq => hfix s q (hX0 q (hχ0 q hq))
  have hUC : ∀ s q, q ∉ Lc → U s q = q := fun s q hq => by
    conv_lhs => rw [← hTC s q hq, hUT]
  have hinvE : ∀ {P Q : ℝ → F → F}, (∀ s q, P s (Q s q) = q) → ∀ s x,
      extendById φ (P s) (extendById φ (Q s) x) = x := fun {P Q} h s x => by
    by_cases hx : x ∈ range φ
    · obtain ⟨q, rfl⟩ := hx
      rw [extendById_apply hφe.injective, extendById_apply hφe.injective, h]
    · simp only [extendById, extend_apply' _ _ _ hx, id]
  let Tm : LinkMotion J M :=
    { toFun := fun s => extendById φ (T s)
      invFun := fun s => extendById φ (U s)
      contMDiff_toFun := contMDiff_extendById hφ hφe hφb hT hLc hTC
      contMDiff_invFun := contMDiff_extendById hφ hφe hφb hU hLc hUC
      left_inv := hinvE hUT
      right_inv := hinvE hTU
      zero := fun x => by
        by_cases hx : x ∈ range φ
        · obtain ⟨q, rfl⟩ := hx
          rw [extendById_apply hφe.injective, hT0]
        · exact extend_apply' _ _ _ hx
      boundary := fun s x hx => by
        have hnot : x ∉ φ '' Lc := fun ⟨y, _, hy⟩ =>
          (J.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx (hy ▸ hφi y)
        filter_upwards [(hLc.image hφ.continuous).isClosed.isOpen_compl.mem_nhds hnot] with y hy
        exact extendById_of_notMem hφe hTC hy }
  refine ⟨Tm, ?_⟩
  have hfix' : ∀ j t, t ∈ far j → β j (u, t) = α j (u, t) →
      Tm.toFun 1 (Sum.elim Φ Ψ j (α j (u, t), t)) = Sum.elim Φ Ψ j (β j (u, t), t) :=
    fun j t ht he => by
    rw [he]
    exact extendById_of_notMem hφe hTC (hfaru j t ht)
  have hwin : ∀ t ∈ Icc (-(2 * w)) (2 * w), Tm.toFun 1 (A (u, t)) = B (u, t) := fun t ht => by
    obtain ⟨⟨-, hAr⟩, -, hBr⟩ := hOu t ht
    have := hexact t ht
    simp only [comp_apply] at this
    show extendById φ (T 1) (A (u, t)) = _
    rw [← hφι _ hAr, extendById_apply hφe.injective, hT1, this, hφι _ hBr]
  have hvanish : ∀ t, (∀ k : ℤ, w ≤ |t + k - t₀|) → ψ t = 0 := fun t h => by
    by_contra hne
    obtain ⟨k, hk⟩ := hψ0 t hne
    exact absurd (h k) (not_le.2 hk)
  intro j t hv
  have hper : ∀ {f : Fin c ⊕ Fin a → ℝ × ℝ → ℝ}, (∀ j u t, f j (u, t + 1) = f j (u, t)) →
      ∀ i', Function.Periodic (fun s => Sum.elim Φ Ψ (Sum.inl i') (f (Sum.inl i') (u, s), s)) 1 :=
    fun {f} hf i' s => by
      simp only [hf]
      exact (hfam _).toIsProperImmersionFamily.2.1 i' s
  by_cases hji : j = i
  swap
  · -- another component
    rcases j with j | j
    · have hred : ∀ {f : Fin c ⊕ Fin a → ℝ × ℝ → ℝ}, (∀ j u t, f j (u, t + 1) = f j (u, t)) →
          Sum.elim Φ Ψ (Sum.inl j) (f (Sum.inl j) (u, t), t) =
            Sum.elim Φ Ψ (Sum.inl j) (f (Sum.inl j) (u, Int.fract t), Int.fract t) :=
        fun {f} hf => by
        have h := (hper hf j).sub_int_mul_eq (x := t) ⌊t⌋
        rw [mul_one] at h
        exact h.symm
      rw [hred hαp, hred hβp]
      exact hfix' _ _ (by simp only [hfar, if_neg hji];
                          exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
        (hagree _ _ _ (Or.inl hji))
    · exact hfix' _ _ (by simpa [hfar, hji] using hv j rfl) (hagree _ _ _ (Or.inl hji))
  subst hji
  rcases j with j | j
  · set k : ℤ := ⌊t - (t₀ - 2 * w)⌋
    set t' : ℝ := t - k with ht'
    have h₁ : t₀ - 2 * w ≤ t' := by linarith [Int.floor_le (t - (t₀ - 2 * w))]
    have h₂ : t' < t₀ - 2 * w + 1 := by linarith [Int.lt_floor_add_one (t - (t₀ - 2 * w))]
    have hred : ∀ {f : Fin c ⊕ Fin a → ℝ × ℝ → ℝ}, (∀ j u t, f j (u, t + 1) = f j (u, t)) →
        Sum.elim Φ Ψ (Sum.inl j) (f (Sum.inl j) (u, t), t) =
          Sum.elim Φ Ψ (Sum.inl j) (f (Sum.inl j) (u, t'), t') :=
      fun {f} hf => by
        have h := (hper hf j).sub_int_mul_eq (x := t) k
        rw [mul_one] at h
        exact h.symm
    rw [hred hαp, hred hβp]
    by_cases h₃ : t' ≤ t₀ + 2 * w
    · have := hwin (t' - t₀) ⟨by linarith, by linarith⟩
      simpa [hA, hB] using this
    · refine hfix' _ t' (by simp [hfar]; constructor <;> linarith) (hagree _ _ _ (Or.inr
        (hvanish _ fun l => ?_)))
      rcases le_or_gt (0 : ℤ) l with h0 | h0
      · have : (0 : ℝ) ≤ l := by exact_mod_cast h0
        exact le_abs.2 (Or.inl (by linarith))
      · have : (l : ℝ) ≤ -1 := by exact_mod_cast (show l ≤ -1 by omega)
        exact le_abs.2 (Or.inr (by linarith))
  · obtain ⟨hw₁, hw₂⟩ := hwt j rfl
    by_cases h₃ : |t - t₀| ≤ 2 * w
    · have := hwin (t - t₀) ⟨(abs_le.1 h₃).1, (abs_le.1 h₃).2⟩
      simpa [hA, hB] using this
    · have hmem : t ∈ Icc (0 : ℝ) 1 := hv j rfl
      refine hfix' _ t ?_ (hagree _ _ _ (Or.inr (hvanish _ fun l => ?_)))
      · simp only [hfar, Sum.isLeft_inr, if_true, Bool.false_eq_true, if_false]
        rcases lt_abs.1 (not_le.1 h₃) with h | h
        · exact Or.inr ⟨by linarith, hmem.2⟩
        · exact Or.inl ⟨hmem.1, by linarith⟩
      · rcases eq_or_ne l 0 with rfl | hl
        · simp only [Int.cast_zero, add_zero]
          linarith [not_le.1 h₃]
        · have h1 : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hl
          have hb : |t - t₀| ≤ 1 - 3 * w := abs_le.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
          have := abs_add_le (t + l - t₀) (-(t - t₀))
          rw [show t + (l : ℝ) - t₀ + -(t - t₀) = l by ring, abs_neg] at this
          linarith

include hΦ hΨ hfam in
/-- A family that does not move within `δ` of the ends of the arcs is, between any two times,
the effect of a motion. -/
theorem exists_motion_of_family {δ : ℝ} (hδ : 0 < δ)
    (hstat : ∀ i u v, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo δ (1 - δ) → Ψ i (u, t) = Ψ i (v, t))
    (u v : ℝ) : ∃ T : LinkMotion J M, (∀ i t, T.toFun 1 (Φ i (u, t)) = Φ i (v, t)) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.toFun 1 (Ψ i (u, t)) = Ψ i (v, t) := by
  suffices h : ∃ T : LinkMotion J M, ∀ j t, (∀ i', j = Sum.inr i' → t ∈ Icc (0 : ℝ) 1) →
      T.toFun 1 (Sum.elim Φ Ψ j (u, t)) = Sum.elim Φ Ψ j (v, t) by
    obtain ⟨T, hT⟩ := h
    exact ⟨T, fun i t => hT (Sum.inl i) t (by simp),
      fun i t ht => hT (Sum.inr i) t fun _ _ => ht⟩
  refine isPreconnected_univ.induction₂ (fun u v => ∃ T : LinkMotion J M, ∀ j t,
    (∀ i', j = Sum.inr i' → t ∈ Icc (0 : ℝ) 1) → T.toFun 1 (Sum.elim Φ Ψ j (u, t)) =
      Sum.elim Φ Ψ j (v, t))
    (fun u₀ _ => ?_) ?_ ?_ (mem_univ u) (mem_univ v)
  rotate_left
  · rintro x y z - - - ⟨T, hT⟩ ⟨S, hS⟩
    exact ⟨T.trans S, fun j t hp => (congrArg (S.toFun 1) (hT j t hp)).trans (hS j t hp)⟩
  · rintro x y - - ⟨T, hT⟩
    exact ⟨T.symm, fun j t hp => by rw [← hT j t hp]; exact T.left_inv 1 _⟩
  rw [nhdsWithin_univ]
  classical
  set core : Fin c ⊕ Fin a → Set ℝ := Sum.elim (fun _ => Icc 0 1) fun _ => Icc δ (1 - δ) with hcore
  have hcv : ∀ j, ∀ t ∈ core j, ∀ i', j = Sum.inr i' → t ∈ Ioo (0 : ℝ) 1 := by
    rintro _ t ht i' rfl
    exact ⟨lt_of_lt_of_le hδ ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩
  choose ψ hψs hψI hψp hψ1 hψT using fun (j : Fin c ⊕ Fin a) (t : core j) =>
    exists_pushable hΦ hΨ hfam u₀ j (hcv j t t.2)
  have hsub : ∀ j, ∃ s : Finset (core j), ∀ t ∈ core j, ∃ x ∈ s, ψ j x t = 1 := fun j => by
    have hcc : IsCompact (core j) := by rcases j with j | j <;> exact isCompact_Icc
    obtain ⟨s, hs⟩ := hcc.elim_nhds_subcover' (fun t ht => {r | ψ j ⟨t, ht⟩ r = 1})
      fun t ht => hψ1 j ⟨t, ht⟩
    exact ⟨s, fun t ht => by simpa using hs ht⟩
  choose s hs using hsub
  -- one window after another
  let step : (Σ j, core j) → (Fin c ⊕ Fin a → ℝ → ℝ) → Fin c ⊕ Fin a → ℝ → ℝ :=
    fun z f j t => if j = z.1 then f j t + (1 - f j t) * ψ z.1 z.2 t else f j t
  have key : ∀ (l : List (Σ j, core j)) (f : Fin c ⊕ Fin a → ℝ → ℝ),
      (∀ j, ContDiff ℝ ∞ (f j)) → (∀ j t, f j (t + 1) = f j t) →
      (∀ᶠ w in 𝓝 u₀, ∃ T : LinkMotion J M, ∀ j t,
        (∀ i', j = Sum.inr i' → t ∈ Icc (0 : ℝ) 1) →
        T.toFun 1 (Sum.elim Φ Ψ j (u₀ + f j t * (w - u₀), t)) =
          Sum.elim Φ Ψ j (u₀ + l.foldr step f j t * (w - u₀), t)) ∧
      (∀ j, ContDiff ℝ ∞ (l.foldr step f j)) ∧
      (∀ j t, l.foldr step f j (t + 1) = l.foldr step f j t) ∧ ∀ z ∈ l, ∀ t,
        ψ z.1 z.2 t = 1 → l.foldr step f z.1 t = 1 := by
    intro l
    induction l with
    | nil => exact fun f h₁ h₂ => ⟨Eventually.of_forall fun w => ⟨LinkMotion.refl (J := J) (M := M),
        fun _ _ _ => rfl⟩, h₁, h₂, fun z hz => absurd hz (List.not_mem_nil)⟩
    | cons z l ih =>
      intro f h₁ h₂
      obtain ⟨hT, hs', hp', h1'⟩ := ih f h₁ h₂
      set g := l.foldr step f with hg
      have hns : ∀ j, ContDiff ℝ ∞ (step z g j) := fun j => by
        by_cases h : j = z.1 <;> simp only [step, h, if_true, if_false]
        · exact (hs' _).add ((contDiff_const.sub (hs' _)).mul (hψs _ _))
        · exact hs' j
      have hnp : ∀ j t, step z g j (t + 1) = step z g j t := fun j t => by
        simp only [step, hp', hψp]
      refine ⟨?_, hns, hnp, ?_⟩
      · have hco : ∀ (k : Fin c ⊕ Fin a → ℝ → ℝ), (∀ j, ContDiff ℝ ∞ (k j)) → ∀ j,
            ContDiff ℝ ∞ fun q : ℝ × ℝ => u₀ + k j q.2 * (q.1 - u₀) := fun k hk j =>
          contDiff_const.add (((hk j).comp contDiff_snd).mul (contDiff_fst.sub contDiff_const))
        have hp := hψT z.1 z.2 (fun j q => u₀ + g j q.2 * (q.1 - u₀))
          (fun j q => u₀ + step z g j q.2 * (q.1 - u₀)) (hco g hs') (hco _ hns)
          (fun j w t => by simp only [hp']) (fun j w t => by simp only [hnp])
          (fun j t => by simp) (fun j t => by simp) (fun j w t h => by
            rcases h with h | h
            · simp [step, h]
            · by_cases hj : j = z.1 <;> simp [step, hj, h])
        filter_upwards [hT, hp] with w ⟨T, hT⟩ ⟨S, hS⟩
        exact ⟨T.trans S, fun j t hp => (congrArg (S.toFun 1) (hT j t hp)).trans (hS j t hp)⟩
      · intro y hy t ht
        show step z g y.1 t = 1
        rcases List.mem_cons.1 hy with rfl | hy
        · simp [step, ht]
        · simp only [step]
          split_ifs
          · rw [h1' y hy t ht]; ring
          · exact h1' y hy t ht
  obtain ⟨hT, -, hper, h1⟩ := key ((Finset.univ.sigma s).toList) (fun _ _ => 0)
    (fun _ => contDiff_const) fun _ _ => rfl
  filter_upwards [hT] with w ⟨T, hT⟩
  refine ⟨T, fun j t hp => ?_⟩
  have := hT j t hp
  simp only [zero_mul, add_zero] at this
  rw [this]
  have hone : ∀ (j : Fin c ⊕ Fin a), ∀ t ∈ core j,
      (Finset.univ.sigma s).toList.foldr step (fun _ _ => 0) j t = 1 := fun j t ht => by
    obtain ⟨x, hx, hx1⟩ := hs j t ht
    exact h1 ⟨j, x⟩ (by simp [hx]) t hx1
  rcases j with i | i
  · have hf : (Finset.univ.sigma s).toList.foldr step (fun _ _ => 0) (Sum.inl i) t = 1 := by
      have := Function.Periodic.sub_int_mul_eq (c := (1 : ℝ))
        (f := (Finset.univ.sigma s).toList.foldr step (fun _ _ => 0) (Sum.inl i))
        (fun t => hper _ t) (x := t) ⌊t⌋
      rw [← this, mul_one]
      exact hone _ _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    simp [hf]
  · by_cases ht : t ∈ Ioo δ (1 - δ)
    · simp [hone (Sum.inr i) t (Ioo_subset_Icc_self ht)]
    · exact hstat i _ _ t (hp i rfl) ht

end Family

end Canon.ProperLink
