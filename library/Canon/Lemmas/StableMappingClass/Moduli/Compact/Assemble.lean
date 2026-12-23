/-
Curves nearly within nodal data, from exact necks and marked discs.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Coordinates
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfLe
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PuncturedCover

/-!
# Nearly within, from exact necks

Suppose that an almost conformal map carries the nodal data, outside closed coordinate discs of
one radius, into a smooth curve `D`, and that near each pair of circles it is given exactly by one
holomorphic round annulus of `D`, `u` on one side and `t / u` on the other, and near each mark by
one holomorphic disc round that mark.  Then the map extends across the collars, and `D` is nearly
within the data outside every small disc whose radius is large against the moduli `t`.

## Main results

* `StableMappingClass.Moduli.isNearlyWithin_of_necks`
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

omit [RiemannSurface X] in
/-- A chart of the maximal atlas is a local diffeomorphism at the points of its source. -/
theorem isLocalDiffeomorphAt_of_mem_maximalAtlas {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {x : X} (hx : x ∈ e.source) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω e x :=
  ⟨{ toPartialEquiv := e.toPartialEquiv
     open_source := e.open_source
     open_target := e.open_target
     contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
     contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he }, hx, fun _ _ => rfl⟩

/-- A holomorphic local diffeomorphism is `C¹` and conformal, as a map of real surfaces. -/
theorem contMDiffOn_and_hasDilatationLE_zero {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω f x) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f U ∧ HasDilatationLE f U 0 := by
  have hd : ∀ x ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := fun x hx =>
    (hf x hx).mdifferentiableAt (by simp)
  refine ⟨(contMDiffOn_real_of_mdifferentiableOn hU
    fun x hx => (hd x hx).mdifferentiableWithinAt).of_le (by exact_mod_cast le_top),
    hasDilatationLE_zero_of_bijective hd fun x hx => ?_⟩
  rw [← (hf x hx).mfderivToContinuousLinearEquiv_coe (by simp)]
  exact ((hf x hx).mfderivToContinuousLinearEquiv (by simp)).bijective

/-- The inversion `v ↦ c / v` is a local diffeomorphism of the punctured plane. -/
theorem isLocalDiffeomorphAt_const_div {c u : ℂ} (hc : c ≠ 0) (hu : u ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun v => c / v) u := by
  have h : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (fun v => c / v) {0}ᶜ :=
    (contDiffOn_const.div contDiffOn_id fun v hv => hv).contMDiffOn
  exact ⟨{ toFun := fun v => c / v
           invFun := fun v => c / v
           source := {0}ᶜ
           target := {0}ᶜ
           map_source' := fun v hv => div_ne_zero hc hv
           map_target' := fun v hv => div_ne_zero hc hv
           left_inv' := fun v _ => div_div_cancel₀ hc
           right_inv' := fun v _ => div_div_cancel₀ hc
           open_source := isOpen_compl_singleton
           open_target := isOpen_compl_singleton
           contMDiffOn_toFun := h
           contMDiffOn_invFun := h }, hu, fun _ _ => rfl⟩

/-- The image of a closed ring under an injective map is a cylinder with the two circles as
ends. -/
theorem exists_cylinder_image {Y : Type*} [TopologicalSpace Y] {f : ℂ → Y} {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hc : ContinuousOn f {u | a ≤ ‖u‖ ∧ ‖u‖ ≤ b})
    (hf : InjOn f {u | a ≤ ‖u‖ ∧ ‖u‖ ≤ b}) :
    ∃ c : C(Circle × unitInterval, Y), Injective c ∧ range c = f '' {u | a ≤ ‖u‖ ∧ ‖u‖ ≤ b} ∧
      c '' {w | w.2 = 0} = f '' sphere 0 b ∧ c '' {w | w.2 = 1} = f '' sphere 0 a := by
  let ρ : Circle × unitInterval → ℝ := fun w => b + (a - b) * (w.2 : ℝ)
  let q : Circle × unitInterval → ℂ := fun w => (ρ w : ℂ) * (w.1 : ℂ)
  have hρ : ∀ w, a ≤ ρ w ∧ ρ w ≤ b := fun w => by
    have h0 := w.2.2.1
    have h1 := w.2.2.2
    constructor <;> nlinarith
  have hn : ∀ w, ‖q w‖ = ρ w := fun w => by
    simp [q, Circle.norm_coe, abs_of_pos (ha.trans_le (hρ w).1)]
  have hq : ∀ w, q w ∈ {u : ℂ | a ≤ ‖u‖ ∧ ‖u‖ ≤ b} := fun w => by
    rw [mem_ofPred, hn]
    exact hρ w
  let c : C(Circle × unitInterval, Y) :=
    ⟨fun w => f (q w), hc.comp_continuous (by fun_prop) hq⟩
  have hlift : ∀ u : ℂ, ∀ τ : unitInterval, ‖u‖ = b + (a - b) * (τ : ℝ) →
      ∃ w, w.2 = τ ∧ c w = f u := fun u τ hu => by
    have hu0 : (0 : ℝ) < ‖u‖ := hu ▸ ha.trans_le (hρ (1, τ)).1
    refine ⟨(⟨u / (‖u‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hu0.ne'])⟩, τ), rfl,
      congrArg f ?_⟩
    have hu' : u ≠ 0 := norm_pos_iff.1 hu0
    simp only [q, ρ, ← hu]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hu0.ne')]
  refine ⟨c, fun v w hvw => ?_, ?_, ?_, ?_⟩
  · have h1 : q v = q w := hf (hq v) (hq w) hvw
    have h2 : ρ v = ρ w := by rw [← hn, ← hn, h1]
    refine Prod.ext (Circle.ext ?_) (Subtype.ext ?_)
    · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (ha.trans_le (hρ v).1).ne')
        (h1.trans (by simp only [q, h2]))
    · exact mul_left_cancel₀ (sub_ne_zero.2 hab.ne) (add_left_cancel h2)
  · refine Subset.antisymm (range_subset_iff.2 fun w => mem_image_of_mem f (hq w)) ?_
    rintro _ ⟨u, ⟨hua, hub⟩, rfl⟩
    obtain ⟨w, -, hw⟩ := hlift u ⟨(b - ‖u‖) / (b - a), div_nonneg (by linarith) (by linarith),
      (div_le_one (sub_pos.2 hab)).2 (by linarith)⟩ (by
        have : b - a ≠ 0 := (sub_pos.2 hab).ne'
        field_simp
        ring)
    exact ⟨w, hw⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨q w, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
      rw [hn]
      simp [ρ, show w.2 = 0 from hw]
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨w, h0, hw⟩ := hlift u 0 (by simpa using hu)
      exact ⟨w, h0, hw⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨q w, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
      rw [hn]
      simp [ρ, show w.2 = 1 from hw]
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨w, h0, hw⟩ := hlift u 1 (by simpa using hu)
      exact ⟨w, h0, hw⟩

variable {κ : Type*} [Finite κ] {g n : ℕ}

/-- **Nearly within, from exact necks.**  The map `h` is almost conformal and injective on what
is left of the data outside the closed discs of radius `ρ`; near the two circles of the pair `k`
it is `u ↦ A k u` and `u ↦ A k (t k / u)`, near the mark `i` it is `B i`, and these annuli and
discs fill the rest of the smooth curve `D`.  Then `D` is nearly within the data outside the
discs of radius `r` as soon as all `t k < r ^ 4`, by a map holomorphic on the collars. -/
theorem isNearlyWithin_of_necks {p : (κ × Bool) ⊕ Fin n → X}
    {z : (κ × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} (hz : IsCoordinateSystem p z)
    {D : StableNodalCurve g n} (hD : D.nodes = 0) {ρ r ε : ℝ} (hρ : ρ < 1) (hr : 0 < r)
    (hrρ : r ≤ ρ) (hε : 0 ≤ ε) {h : X → D.carrier}
    (hh : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h {x | ∀ s, x ∉ (z s).symm '' closedBall 0 ρ})
    (hinj : InjOn h {x | ∀ s, x ∉ (z s).symm '' closedBall 0 ρ})
    (hdil : HasDilatationLE h {x | ∀ s, x ∉ (z s).symm '' closedBall 0 ρ} ε)
    (A : κ → ℂ → D.carrier) (t : κ → ℝ) (ht : ∀ k, 0 < t k ∧ t k < r ^ 4)
    (hA : ∀ k, ∀ u ∈ ring (t k) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (A k) u)
    (hAi : ∀ k, InjOn (A k) (ring (t k) 1))
    (hA₀ : ∀ k, ∀ u ∈ ring ρ 1, h ((z (.inl (k, false))).symm u) = A k u)
    (hA₁ : ∀ k, ∀ u ∈ ring ρ 1, h ((z (.inl (k, true))).symm u) = A k ((t k : ℂ) / u))
    (B : Fin n → ℂ → D.carrier)
    (hB : ∀ i, ∀ u ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (B i) u)
    (hBi : ∀ i, InjOn (B i) (ball 0 1)) (hB₀ : ∀ i, B i 0 = D.mark i)
    (hBh : ∀ i, ∀ u ∈ ring ρ 1, h ((z (.inr i)).symm u) = B i u)
    (hdisj : Pairwise (Disjoint on Sum.elim (fun k => A k '' ring (t k) 1)
      fun i => B i '' ball 0 1))
    (houtA : ∀ k, ∀ u ∈ ring (t k) 1, A k u ∈ h '' {x | ∀ s, x ∉ (z s).symm '' closedBall 0 ρ} →
      ρ < ‖u‖ ∨ ‖u‖ * ρ < t k)
    (houtB : ∀ i, ∀ u ∈ ball (0 : ℂ) 1,
      B i u ∈ h '' {x | ∀ s, x ∉ (z s).symm '' closedBall 0 ρ} → ρ < ‖u‖)
    (hcover : h '' {x | ∀ s, x ∉ (z s).symm '' closedBall 0 ρ} ∪ (⋃ k, A k '' ring (t k) 1) ∪
      (⋃ i, B i '' ball 0 1) = univ) :
    ∃ h' : X → D.carrier, IsNearlyWithinBy z r ε D h' ∧
      ∀ s, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h' ((z s).symm '' ring r (1 / 2)) := by
  classical
  set O := {x | ∀ s, x ∉ (z s).symm '' closedBall 0 ρ}
  have hb : D.branchSet = ∅ := by
    have : IsEmpty (Fin D.nodes) := ⟨fun k => (Fin.cast hD k).elim0⟩
    simp only [StableNodalCurve.branchSet, range_eq_empty, union_empty]
  have hρ0 : 0 < ρ := hr.trans_le hrρ
  have hr1 : r < 1 := hrρ.trans_lt hρ
  have hr2 : r ^ 2 < r := by nlinarith
  have hr4 : r ^ 4 < r ^ 2 := by nlinarith
  -- the exact maps on the coordinate discs
  let G : (κ × Bool) ⊕ Fin n → ℂ → D.carrier :=
    Sum.elim (fun kb => if kb.2 then fun u => A kb.1 ((t kb.1 : ℂ) / u) else A kb.1) B
  have hG : ∀ s, ∀ u ∈ ring ρ 1, h ((z s).symm u) = G s u := by
    rintro (⟨k, _ | _⟩ | i) u hu
    exacts [hA₀ k u hu, hA₁ k u hu, hBh i u hu]
  have hdivmem : ∀ k, ∀ u ∈ ring (r ^ 2) 1, (t k : ℂ) / u ∈ ring (t k) 1 := fun k u hu => by
    have hu0 : 0 < ‖u‖ := lt_trans (pow_pos hr 2) hu.1
    simp only [ring, mem_ofPred, norm_div, Complex.norm_real, Real.norm_of_nonneg (ht k).1.le]
    exact ⟨(lt_div_iff₀ hu0).2 (mul_lt_of_lt_one_right (ht k).1 hu.2),
      (div_lt_one hu0).2 ((ht k).2.trans (hr4.trans hu.1))⟩
  have hringA : ∀ k, ring (r ^ 2) 1 ⊆ ring (t k) 1 := fun k u hu =>
    ⟨(ht k).2.trans (hr4.trans hu.1), hu.2⟩
  have hGd : ∀ s, ∀ u ∈ ring (r ^ 2) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (G s) u := by
    rintro (⟨k, _ | _⟩ | i) u hu
    · exact hA k u (hringA k hu)
    · exact IsLocalDiffeomorphAt.comp 𝓘(ℂ) D.carrier
        (isLocalDiffeomorphAt_const_div (Complex.ofReal_ne_zero.2 (ht k).1.ne')
          (norm_pos_iff.1 ((pow_pos hr 2).trans hu.1))) (hA k _ (hdivmem k u hu))
    · exact hB i u (mem_ball_zero_iff.2 hu.2)
  have hGimg : ∀ s, ∀ u ∈ ring (r ^ 2) 1,
      G s u ∈ Sum.elim (fun k => A k '' ring (t k) 1) (fun i => B i '' ball 0 1)
        (Sum.map Prod.fst id s) := by
    rintro (⟨k, _ | _⟩ | i) u hu
    · exact mem_image_of_mem _ (hringA k hu)
    · exact mem_image_of_mem _ (hdivmem k u hu)
    · exact mem_image_of_mem _ (mem_ball_zero_iff.2 hu.2)
  have hprod : ∀ k, ∀ u ∈ ring (r ^ 2) 1, ∀ v ∈ ring (r ^ 2) 1, u ≠ (t k : ℂ) / v := by
    intro k u hu v hv he
    have hv0 : 0 < ‖v‖ := (pow_pos hr 2).trans hv.1
    have h1 := congrArg norm he
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (ht k).1.le, eq_div_iff hv0.ne'] at h1
    nlinarith [(ht k).2, mul_lt_mul'' hu.1 hv.1 (sq_nonneg r) (sq_nonneg r)]
  have hGi : ∀ s s' u v, u ∈ ring (r ^ 2) 1 → v ∈ ring (r ^ 2) 1 → G s u = G s' v →
      s = s' ∧ u = v := by
    intro s s' u v hu hv he
    have hidx : Sum.map Prod.fst id s = Sum.map Prod.fst id s' := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) (hGimg s u hu) (he ▸ hGimg s' v hv)
    rcases s with ⟨k, _ | _⟩ | i <;> rcases s' with ⟨k', _ | _⟩ | i' <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, id] at hidx
      <;> subst hidx
    · exact ⟨rfl, hAi k (hringA k hu) (hringA k hv) he⟩
    · exact absurd (hAi k (hringA k hu) (hdivmem k v hv) he) (hprod k u hu v hv)
    · exact absurd (hAi k (hringA k hv) (hdivmem k u hu) he.symm) (hprod k v hv u hu)
    · have := hAi k (hdivmem k u hu) (hdivmem k v hv) he
      exact ⟨rfl, inv_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (ht k).1.ne')
        (by simpa [div_eq_mul_inv] using this))⟩
    · exact ⟨rfl, hBi i (mem_ball_zero_iff.2 hu.2) (mem_ball_zero_iff.2 hv.2) he⟩
  have hout : ∀ s, ∀ u ∈ ring (r ^ 2) 1, G s u ∈ h '' O → ρ < ‖u‖ := by
    rintro (⟨k, _ | _⟩ | i) u hu hmem
    · refine (houtA k u (hringA k hu) hmem).resolve_right fun hlt => ?_
      nlinarith [hu.1, (ht k).2, hrρ, sq_nonneg r]
    · rcases houtA k _ (hdivmem k u hu) hmem with hlt | hlt
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (ht k).1.le,
          lt_div_iff₀ ((pow_pos hr 2).trans hu.1)] at hlt
        nlinarith [hu.1, (ht k).2, hrρ, sq_nonneg r]
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (ht k).1.le, div_mul_eq_mul_div,
          div_lt_iff₀ ((pow_pos hr 2).trans hu.1)] at hlt
        exact lt_of_mul_lt_mul_left hlt (ht k).1.le
    · exact houtB i u (mem_ball_zero_iff.2 hu.2) hmem
  -- coordinates of the points of the unit discs
  have hT : ∀ s (u : ℂ), ‖u‖ ≤ 1 → u ∈ (z s).target := fun s u hu =>
    (hz.1 s).2.2.2 (mem_closedBall_zero_iff.2 hu)
  have hmemiff : ∀ (c : ℝ), c ≤ 1 → ∀ s (u : ℂ), ‖u‖ < 1 →
      ((∀ s', (z s).symm u ∉ (z s').symm '' closedBall 0 c) ↔ c < ‖u‖) := by
    intro c hc s u hu
    refine ⟨fun H => not_le.1 fun hle => H s ⟨u, mem_closedBall_zero_iff.2 hle, rfl⟩, ?_⟩
    rintro H s' ⟨v, hv, he⟩
    rw [mem_closedBall_zero_iff] at hv
    obtain ⟨-, rfl⟩ := hz.eq_of_symm_eq (hv.trans hc) hu.le he
    linarith
  let h' : X → D.carrier := fun x =>
    if hx : ∃ s u, ‖u‖ < 1 ∧ (z s).symm u = x then G hx.choose hx.choose_spec.choose else h x
  have hh'in : ∀ s u, ‖u‖ < 1 → h' ((z s).symm u) = G s u := fun s u hu => by
    have hx : ∃ s' u', ‖u'‖ < 1 ∧ (z s').symm u' = (z s).symm u := ⟨s, u, hu, rfl⟩
    simp only [h', dif_pos hx]
    obtain ⟨h1, h2⟩ := hx.choose_spec.choose_spec
    obtain ⟨h3, h4⟩ := hz.eq_of_symm_eq h1.le hu.le h2
    rw [h4]
    exact congrFun (congrArg G h3) u
  have hh'O : EqOn h' h O := fun x hx => by
    by_cases hb : ∃ s u, ‖u‖ < 1 ∧ (z s).symm u = x
    · obtain ⟨s, u, hu, rfl⟩ := hb
      rw [hh'in s u hu, hG s u ⟨(hmemiff ρ hρ.le s u hu).1 hx, hu⟩]
    · simp only [h', dif_neg hb]
  have hOo : IsOpen O := by
    simp only [O, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun s => (((isCompact_closedBall _ _).image_of_continuousOn
      ((z s).continuousOn_symm.mono fun u hu =>
        hT s u ((mem_closedBall_zero_iff.1 hu).trans hρ.le))).isClosed).isOpen_compl
  let W : (κ × Bool) ⊕ Fin n → Set X := fun s => (z s).symm '' ring (r ^ 2) 1
  have hWo : ∀ s, IsOpen (W s) := fun s =>
    (z s).isOpen_image_symm_of_subset_target (isOpen_ring _ _) fun u hu => hT s u hu.2.le
  have hU : ∀ x, (x ∈ O ∪ ⋃ s, W s) ↔ ∀ s, x ∉ (z s).symm '' closedBall 0 (r ^ 2) := by
    intro x
    constructor
    · rintro (hx | hx)
      · exact fun s hs => hx s (image_mono (closedBall_subset_closedBall (by linarith)) hs)
      · obtain ⟨s, u, hu, rfl⟩ := mem_iUnion.1 hx
        exact (hmemiff _ (hr2.le.trans hr1.le) s u hu.2).2 hu.1
    · intro hx
      by_cases hxO : x ∈ O
      · exact Or.inl hxO
      · obtain ⟨s, hs⟩ := not_forall_not.1 hxO
        obtain ⟨u, hu, rfl⟩ := hs
        have hu1 : ‖u‖ < 1 := (mem_closedBall_zero_iff.1 hu).trans_lt hρ
        exact Or.inr (mem_iUnion.2 ⟨s, u, ⟨(hmemiff _ (hr2.le.trans hr1.le) s u hu1).1 hx, hu1⟩,
          rfl⟩)
  have hcore : core z r ⊆ O ∪ ⋃ s, W s := fun x hx => (hU x).2 fun s hs =>
    hx s (image_mono (closedBall_subset_ball hr2) hs)
  have hWd : ∀ s, ∀ x ∈ W s, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω h' x := fun s x hx => by
    obtain ⟨u, hu, rfl⟩ := hx
    have hu' := hT s u hu.2.le
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp 𝓘(ℂ) D.carrier
        (isLocalDiffeomorphAt_of_mem_maximalAtlas (hz.1 s).1 ((z s).map_target hu'))
        (by rw [(z s).right_inv hu']; exact hGd s u hu)) ?_
    filter_upwards [(hWo s).mem_nhds ⟨u, hu, rfl⟩] with y hy
    obtain ⟨v, hv, rfl⟩ := hy
    rw [comp_apply, (z s).right_inv (hT s v hv.2.le), hh'in s v hv.2]
  have hW : ∀ s, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h' (W s) ∧ HasDilatationLE h' (W s) 0 := fun s =>
    contMDiffOn_and_hasDilatationLE_zero (hWo s) (hWd s)
  have hdil' : HasDilatationLE h' (O ∪ ⋃ s, W s) ε := by
    rintro x (hx | hx) L hL
    · refine hdil x hx L (hL.trans ?_)
      exact Filter.EventuallyEq.mfderiv_eq (hh'O.eventuallyEq_of_mem (hOo.mem_nhds hx))
    · obtain ⟨s, hs⟩ := mem_iUnion.1 hx
      exact ((hW s).2.mono subset_rfl hε) x hs L hL
  have hinj' : InjOn h' (O ∪ ⋃ s, W s) := by
    have key : ∀ x ∈ O, ∀ s, ∀ v ∈ ring (r ^ 2) 1, h' x = h' ((z s).symm v) →
        x = (z s).symm v := fun x hx s v hv he => by
      rw [hh'O hx, hh'in s v hv.2] at he
      have hρv : ρ < ‖v‖ := hout s v hv ⟨x, hx, he⟩
      exact hinj hx ((hmemiff ρ hρ.le s v hv.2).2 hρv) (he.trans (hG s v ⟨hρv, hv.2⟩).symm)
    rintro x (hx | hx) y (hy | hy) he
    · rw [hh'O hx, hh'O hy] at he
      exact hinj hx hy he
    · obtain ⟨s, v, hv, rfl⟩ := mem_iUnion.1 hy
      exact key x hx s v hv he
    · obtain ⟨s, v, hv, rfl⟩ := mem_iUnion.1 hx
      exact (key y hy s v hv he.symm).symm
    · obtain ⟨s, u, hu, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨s', v, hv, rfl⟩ := mem_iUnion.1 hy
      rw [hh'in s u hu.2, hh'in s' v hv.2] at he
      obtain ⟨rfl, rfl⟩ := hGi s s' u v hu hv he
      rfl
  -- the points of the pieces that lie in the image of the core
  have hpiece : ∀ (k : κ ⊕ Fin n) (y : D.carrier), y ∈ h' '' core z r →
      y ∈ Sum.elim (fun k => A k '' ring (t k) 1) (fun i => B i '' ball 0 1) k →
      y ∈ h '' O ∨ ∃ s u, Sum.map Prod.fst id s = k ∧ r ≤ ‖u‖ ∧ ‖u‖ < 1 ∧ y = G s u ∧
        (z s).symm u ∈ core z r := by
    rintro k y ⟨x, hx, rfl⟩ hk
    rcases hcore hx with hxO | hxW
    · exact Or.inl ⟨x, hxO, (hh'O hxO).symm⟩
    · obtain ⟨s, u, hu, rfl⟩ := mem_iUnion.1 hxW
      rw [hh'in s u hu.2] at hk ⊢
      refine Or.inr ⟨s, u, ?_, (hz.symm_mem_core_iff hr1.le hu.2.le).1 hx, hu.2, rfl, hx⟩
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) (hGimg s u hu) hk
  have hrim : ∀ s, h' '' rim (z s) r = G s '' sphere 0 r := fun s => by
    rw [rim, image_image]
    exact image_congr fun u hu => hh'in s u ((mem_sphere_zero_iff_norm.1 hu).trans_lt hr1)
  refine ⟨h', ⟨O ∪ ⋃ s, W s, fun k => A k '' {u | t k / r ≤ ‖u‖ ∧ ‖u‖ ≤ r},
    fun i => B i '' closedBall 0 r, hOo.union (isOpen_iUnion hWo), hcore, ?_, hinj',
    hdil'.mono hcore le_rfl, ?_, fun k => ?_, fun i => ?_, ?_, ?_⟩, fun s x hx =>
      ((hWd s x (image_mono (show ring r (1 / 2) ⊆ ring (r ^ 2) 1 from
        fun u hu => ⟨hr2.trans hu.1, hu.2.trans (by norm_num)⟩) hx)
        ).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  · intro x hx
    rcases hx with hx | hx
    · refine (((hh x hx).contMDiffAt (hOo.mem_nhds hx)).congr_of_eventuallyEq
        (hh'O.eventuallyEq_of_mem (hOo.mem_nhds hx))).contMDiffWithinAt
    · obtain ⟨s, hs⟩ := mem_iUnion.1 hx
      exact (((hW s).1 x hs).contMDiffAt ((hWo s).mem_nhds hs)).contMDiffWithinAt
  · rw [hb, empty_union, Set.disjoint_left]
    rintro y hy ⟨i, rfl⟩
    rw [← hB₀ i] at hy
    rcases hpiece (.inr i) _ hy ⟨0, mem_ball_self one_pos, rfl⟩ with hy | ⟨s, u, hs, hru, hu, he, -⟩
    · have := houtB i 0 (mem_ball_self one_pos) hy
      simp only [norm_zero] at this
      linarith
    · rcases s with kb | i' <;>
        simp only [Sum.map_inl, Sum.map_inr, id_eq, Sum.inr.injEq, reduceCtorEq] at hs
      subst hs
      rw [← hBi i' (mem_ball_self one_pos) (mem_ball_zero_iff.2 hu) he, norm_zero] at hru
      linarith
  · have hlt : t k / r < r := by rw [div_lt_iff₀ hr]; nlinarith [(ht k).2]
    have hN : {u : ℂ | t k / r ≤ ‖u‖ ∧ ‖u‖ ≤ r} ⊆ ring (t k) 1 := fun u hu =>
      ⟨lt_of_lt_of_le (by rw [lt_div_iff₀ hr]; exact mul_lt_of_lt_one_right (ht k).1 hr1) hu.1,
        hu.2.trans_lt hr1⟩
    have hsph : G (.inl (k, true)) '' sphere 0 r = A k '' sphere 0 (t k / r) := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(t k : ℂ) / u, mem_sphere_zero_iff_norm.2 (by
          simp [mem_sphere_zero_iff_norm.1 hu, abs_of_pos (ht k).1]), rfl⟩
      · rintro ⟨v, hv, rfl⟩
        refine ⟨(t k : ℂ) / v, mem_sphere_zero_iff_norm.2 ?_, ?_⟩
        · simp [mem_sphere_zero_iff_norm.1 hv, abs_of_pos (ht k).1, div_div_cancel₀ (ht k).1.ne']
        · have ht0 : (t k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ht k).1.ne'
          simp only [G, Sum.elim_inl, if_true]
          rw [div_div_cancel₀ ht0]
    obtain ⟨c, hc, hcr, hc0, hc1⟩ := exists_cylinder_image (div_pos (ht k).1 hr) hlt
      (fun u hu => (hA k u (hN hu)).contMDiffAt.continuousAt.continuousWithinAt)
      ((hAi k).mono hN)
    refine ⟨Or.inl ⟨c, hc, hcr, hc0.trans (hrim (.inl (k, false))).symm,
      hc1.trans (hsph.symm.trans (hrim _).symm), ?_⟩, ?_⟩
    · rw [hb, empty_union, Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨i, hi⟩
      exact Set.disjoint_left.1 (hdisj (show Sum.inl k ≠ Sum.inr i by simp))
        (mem_image_of_mem _ (hN hu)) ⟨0, mem_ball_self one_pos, (hB₀ i).trans hi⟩
    · refine Subset.antisymm ?_ ?_
      · rintro y ⟨⟨u, hu, rfl⟩, hy⟩
        rcases hpiece (.inl k) _ hy (mem_image_of_mem _ (hN hu)) with
          hy | ⟨s, v, hs, hrv, hv, he, -⟩
        · rcases houtA k u (hN hu) hy with h1 | h1
          · linarith [hu.2]
          · have h2 := hu.1
            rw [div_le_iff₀ hr] at h2
            nlinarith [mul_le_mul_of_nonneg_left hrρ (norm_nonneg u)]
        · rcases s with ⟨k', b⟩ | i' <;>
        simp only [Sum.map_inl, Sum.map_inr, id_eq, Sum.inl.injEq, reduceCtorEq] at hs
          subst hs
          have hv' : v ∈ ring (r ^ 2) 1 := ⟨hr2.trans_le hrv, hv⟩
          rw [hrim, hrim, hsph]
          cases b with
          | false =>
            have := hAi k' (hN hu) (hringA k' hv') he
            subst this
            exact Or.inl ⟨u, mem_sphere_zero_iff_norm.2 (le_antisymm hu.2 hrv), rfl⟩
          | true =>
            have := hAi k' (hN hu) (hdivmem k' v hv') he
            subst this
            refine Or.inr ⟨_, mem_sphere_zero_iff_norm.2 (le_antisymm ?_ hu.1), rfl⟩
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (ht k').1.le]
            exact div_le_div_of_nonneg_left (ht k').1.le hr hrv
      · refine union_subset ?_ ?_ <;>
          refine subset_inter ?_ (image_mono (hz.rim_subset_core hr1.le _))
        · rw [hrim]
          rintro _ ⟨u, hu, rfl⟩
          rw [mem_sphere_zero_iff_norm] at hu
          exact ⟨u, ⟨hu ▸ hlt.le, hu.le⟩, rfl⟩
        · rw [hrim, hsph]
          exact image_mono fun u hu => by
            rw [mem_sphere_zero_iff_norm] at hu
            exact ⟨hu.ge, hu ▸ hlt.le⟩
  · have hcb : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
    refine ⟨?_, Subset.antisymm ?_ ?_⟩
    · let a : C(closedBall (0 : ℂ) 1, D.carrier) :=
        ⟨fun w => B i ((r : ℂ) * w), ContinuousOn.comp_continuous
          (fun u hu => (hB i u hu).contMDiffAt.continuousAt.continuousWithinAt) (by fun_prop)
          fun w => mem_ball_zero_iff.2 (by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
            nlinarith [mem_closedBall_zero_iff.1 w.2, norm_nonneg (w : ℂ)])⟩
      have himg : ∀ S : Set ℂ, a '' {w | (w : ℂ) ∈ S} =
          B i '' ((fun w => (r : ℂ) * w) '' (closedBall 0 1 ∩ S)) := fun S => by
        ext y
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨_, ⟨w, ⟨w.2, hw⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨w, ⟨hw, hwS⟩, rfl⟩, rfl⟩
          exact ⟨⟨w, hw⟩, hwS, rfl⟩
      have hscale : (fun w => (r : ℂ) * w) '' closedBall 0 1 = closedBall 0 r := by
        simpa [← image_smul, Real.norm_of_nonneg hr.le] using
          smul_closedBall (r : ℂ) (0 : ℂ) zero_le_one
      have hscale' : (fun w => (r : ℂ) * w) '' sphere 0 1 = sphere 0 r := by
        simpa [← image_smul, Real.norm_of_nonneg hr.le] using
          smul_sphere (r : ℂ) (0 : ℂ) zero_le_one
      refine ⟨a, fun v w he => ?_, ?_, ?_, ?_, ?_⟩
      · have h1 : ∀ w : closedBall (0 : ℂ) 1, (r : ℂ) * w ∈ ball (0 : ℂ) 1 := fun w =>
          hcb (hscale.subset ⟨w, w.2, rfl⟩)
        exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')
          (hBi i (h1 v) (h1 w) he))
      · refine image_univ.symm.trans (((congrArg (a '' ·)
          (eq_univ_of_forall fun w : closedBall (0 : ℂ) 1 => mem_univ (w : ℂ))).symm.trans
          (himg univ)).trans ?_)
        rw [inter_univ, hscale]
      · have hS : ({w | ‖(w : ℂ)‖ = 1} : Set (closedBall (0 : ℂ) 1)) =
            {w : closedBall (0 : ℂ) 1 | (w : ℂ) ∈ sphere (0 : ℂ) 1} :=
          Set.ext fun w => mem_sphere_zero_iff_norm.symm
        refine ((congrArg (a '' ·) hS).trans (himg _)).trans ?_
        rw [inter_eq_self_of_subset_right sphere_subset_closedBall, hscale', hrim]
        rfl
      · simp [a, hB₀]
      · rw [hb, empty_union]
        refine Subset.antisymm ?_ (singleton_subset_iff.2
          ⟨⟨0, mem_closedBall_self hr.le, hB₀ i⟩, mem_range_self i⟩)
        rintro y ⟨⟨u, hu, rfl⟩, j, hj⟩
        by_cases hji : j = i
        · rw [mem_singleton_iff, ← hj, hji]
        · exact absurd ⟨0, mem_ball_self one_pos, (hB₀ j).trans hj⟩ (Set.disjoint_left.1
            (hdisj (show Sum.inr i ≠ Sum.inr j by simpa [eq_comm] using hji))
            (mem_image_of_mem _ (hcb hu)))
    · rintro y ⟨⟨u, hu, rfl⟩, hy⟩
      rcases hpiece (.inr i) _ hy (mem_image_of_mem _ (hcb hu)) with
        hy | ⟨s, v, hs, hrv, hv, he, -⟩
      · linarith [houtB i u (hcb hu) hy, mem_closedBall_zero_iff.1 hu]
      · rcases s with kb | i' <;>
        simp only [Sum.map_inl, Sum.map_inr, id_eq, Sum.inr.injEq, reduceCtorEq] at hs
        subst hs
        have := hBi i' (hcb hu) (mem_ball_zero_iff.2 hv) he
        subst this
        rw [hrim]
        exact ⟨u, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hu) hrv), rfl⟩
    · refine subset_inter ?_ (image_mono (hz.rim_subset_core hr1.le _))
      rw [hrim]
      exact image_mono sphere_subset_closedBall
  · have hsub : ∀ a : κ ⊕ Fin n,
        Sum.elim (fun k => A k '' {u | t k / r ≤ ‖u‖ ∧ ‖u‖ ≤ r})
            (fun i => B i '' closedBall 0 r) a ⊆
          Sum.elim (fun k => A k '' ring (t k) 1) (fun i => B i '' ball 0 1) a := by
      rintro (k | i)
      · exact image_mono fun u hu => ⟨lt_of_lt_of_le
          (by rw [lt_div_iff₀ hr]; exact mul_lt_of_lt_one_right (ht k).1 hr1) hu.1,
          hu.2.trans_lt hr1⟩
      · exact image_mono (closedBall_subset_ball hr1)
    exact fun a b hab => (hdisj hab).mono (hsub a) (hsub b)
  · refine eq_univ_of_forall fun y => ?_
    rcases hcover.symm.subset (mem_univ y) with (hy | hy) | hy
    · obtain ⟨x, hx, rfl⟩ := hy
      exact Or.inl (Or.inl ⟨x, fun s hs => hx s (image_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall hrρ)) hs), hh'O hx⟩)
    · obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hy
      by_cases h1 : r < ‖u‖
      · refine Or.inl (Or.inl ⟨(z (.inl (k, false))).symm u,
          (hz.symm_mem_core_iff hr1.le hu.2.le).2 h1.le, ?_⟩)
        rw [hh'in _ _ hu.2]
        rfl
      by_cases h2 : t k / r ≤ ‖u‖
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨k, u, ⟨h2, not_lt.1 h1⟩, rfl⟩))
      have hu0 : 0 < ‖u‖ := (ht k).1.trans hu.1
      have hv : ‖(t k : ℂ) / u‖ = t k / ‖u‖ := by simp [abs_of_pos (ht k).1]
      have hv1 : t k / ‖u‖ < 1 := (div_lt_one hu0).2 hu.1
      have hv2 : r ≤ t k / ‖u‖ := by
        rw [le_div_iff₀ hu0]
        rw [not_le, lt_div_iff₀ hr] at h2
        linarith
      refine Or.inl (Or.inl ⟨(z (.inl (k, true))).symm ((t k : ℂ) / u),
        (hz.symm_mem_core_iff hr1.le (hv ▸ hv1.le)).2 (hv ▸ hv2), ?_⟩)
      rw [hh'in _ _ (hv ▸ hv1)]
      simp only [G, Sum.elim_inl, if_true]
      rw [div_div_cancel₀ (Complex.ofReal_ne_zero.2 (ht k).1.ne')]
    · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hy
      rw [mem_ball_zero_iff] at hu
      by_cases h1 : r < ‖u‖
      · exact Or.inl (Or.inl ⟨(z (.inr i)).symm u, (hz.symm_mem_core_iff hr1.le hu.le).2 h1.le,
          hh'in _ _ hu⟩)
      · exact Or.inr (mem_iUnion.2 ⟨i, u, mem_closedBall_zero_iff.2 (not_lt.1 h1), rfl⟩)

end StableMappingClass.Moduli
