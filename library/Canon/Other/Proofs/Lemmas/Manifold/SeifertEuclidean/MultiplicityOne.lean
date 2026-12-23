import Canon.Other.Proofs.Lemmas.Manifold.SeifertEuclidean.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred.Winding

/-!
# Seifert fibrations of open sets of space have no exceptional fibre

Let `U` be a connected open set of `ℝ³` with a Seifert fibration that has fibres arbitrarily far
away. The function cutting out the core of a fibred solid torus does not wind along a fibre far
away, hence along no fibre, and along a fibre near the core it winds `k * m - p` times. So the
torus has `k = 1`.

## Main results

* `Canon.SeifertEuclidean.isSeifertFibration_restrict`
* `Canon.SeifertEuclidean.multiplicity_eq_one`
-/

noncomputable section

open Set Topology Filter Metric

namespace Canon.SeifertEuclidean

variable {U S : Set Space} {F : Set (Set U)}

/-- A Seifert fibration of a manifold without boundary pulls back along an open embedding onto a
union of fibres. -/
theorem isSeifertFibration_preimage {M N : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace N] (hM : manifoldInterior 3 M = univ) {F : Set (Set M)}
    (hF : IsSeifertFibration F) {ι : N → M} (hι : IsOpenEmbedding ι)
    (hsat : ∀ C ∈ F, (C ∩ range ι).Nonempty → C ⊆ range ι) :
    IsSeifertFibration {D : Set N | D.Nonempty ∧ ∃ C ∈ F, ι ⁻¹' C = D} := by
  refine isSeifertFibration_of_charts ⟨fun h => h.1.ne_empty rfl, fun x => ?_⟩ ?_
  · obtain ⟨C, ⟨hC, hxC⟩, huniq⟩ := hF.1.2 (ι x)
    refine ⟨ι ⁻¹' C, ⟨⟨⟨x, hxC⟩, C, hC, rfl⟩, hxC⟩, ?_⟩
    rintro _ ⟨⟨-, C', hC', rfl⟩, hx'⟩
    rw [huniq C' ⟨hC', hx'⟩]
  · rintro _ ⟨⟨x, hx⟩, C, hC, rfl⟩
    obtain ⟨p, k, φ, hk, hpk, hφ, hrange, hcore, hfib⟩ := exists_tube_of_manifoldInterior hM hF hC
      hι.isOpen_range (hsat C hC ⟨ι x, hx, mem_range_self x⟩)
    choose φ' hφ' using fun t => hrange (mem_range_self t)
    have hcomp : ι ∘ φ' = φ := funext hφ'
    have hc : Continuous φ' := hι.isInducing.continuous_iff.2 (hcomp ▸ hφ.continuous)
    refine ⟨p, k, φ', hk, hpk, IsEmbedding.of_comp hc hι.continuous (hcomp ▸ hφ),
      mem_nhdsSet_iff_forall.2 fun y hy => ?_, fun t => ⟨⟨φ' t, mem_image_of_mem _
        (self_mem_fibredSolidTorusFiber t)⟩, _, hfib t, ?_⟩⟩
    · obtain ⟨z, hz⟩ : ι y ∈ range (φ ∘ SolidTorus.core) := hcore ▸ hy
      have hn : range φ ∈ 𝓝 (ι y) := mem_of_superset
        ((isOpen_image_openPart_of_manifoldInterior hM hφ.continuous hφ.injective.injOn).mem_nhds
          ⟨SolidTorus.core z, by simp [SolidTorus.core, SolidTorus.openPart], hz⟩)
        (image_subset_range _ _)
      filter_upwards [hι.continuous.continuousAt.preimage_mem_nhds hn] with w hw
      obtain ⟨t, ht⟩ := hw
      exact ⟨t, hι.injective ((hφ' t).trans ht)⟩
    · ext y
      constructor
      · rintro ⟨s, hs, hsy⟩
        exact ⟨s, hs, hι.injective ((hφ' s).trans hsy)⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s, hs, (hφ' s).symm⟩

/-- A Seifert fibration of an open set of space restricts to an open union of fibres. -/
theorem isSeifertFibration_restrict (hU : IsOpen U) (hF : IsSeifertFibration F) (hS : IsOpen S)
    (hSU : S ⊆ U) (hsat : ∀ C ∈ F, ∀ x ∈ C, (x : Space) ∈ S → ∀ y ∈ C, (y : Space) ∈ S) :
    IsSeifertFibration {D : Set S | D.Nonempty ∧ ∃ C ∈ F, inclusion hSU ⁻¹' C = D} :=
  isSeifertFibration_preimage (manifoldInterior_eq_univ hU) hF
    (.inclusion hSU (hS.preimage continuous_subtype_val)) fun C hC ⟨_, hx, z, hz⟩ y hy =>
      ⟨⟨y, hsat C hC _ hx (hz ▸ z.2) y hy⟩, rfl⟩

/-- A connected open set of space stays connected on removing the core of a solid torus in it. -/
theorem isPreconnected_diff_core (hU : IsPreconnected U) {φ : SolidTorus → Space}
    (hφ : IsEmbedding φ) (hφU : range φ ⊆ U) (hopen : IsOpen U) :
    IsPreconnected (U \ range (φ ∘ SolidTorus.core)) := by
  set K := range (φ ∘ SolidTorus.core)
  set O := φ '' SolidTorus.openPart
  have hO : IsOpen O := isOpen_image_openPart hφ.continuous hφ.injective.injOn
  have hK : IsClosed K :=
    (isCompact_range (hφ.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  have hA : IsPreconnected (O \ K) := by
    let h : Circle × Circle × Ioo (0 : ℝ) 1 → Space := fun q => φ (q.1,
      ⟨((q.2.2 : ℝ) : ℂ) * (q.2.1 : ℂ), by
        rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos q.2.2.2.1]
        exact q.2.2.2.2.le⟩)
    have : PreconnectedSpace (Ioo (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
    have hh : range h = O \ K := by
      ext x
      constructor
      · rintro ⟨⟨z, u, r, hr⟩, rfl⟩
        refine ⟨mem_image_of_mem φ ?_, fun ⟨z', hz'⟩ => ?_⟩
        · show ‖((r : ℂ) * u)‖ < 1
          rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
            abs_of_pos hr.1]
          exact hr.2
        · have := congrArg (fun t : SolidTorus => (t.2 : ℂ)) (hφ.injective hz')
          simp only [SolidTorus.core] at this
          exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Circle.coe_ne_zero u) this.symm
      · rintro ⟨⟨t, ht, rfl⟩, htK⟩
        have hw : (t.2 : ℂ) ≠ 0 := fun h0 => htK
          ⟨t.1, congrArg φ (Prod.ext rfl (Subtype.ext (by simp [SolidTorus.core, h0])))⟩
        refine ⟨(t.1, Circle.exp (t.2 : ℂ).arg, ⟨‖(t.2 : ℂ)‖, norm_pos_iff.2 hw, ht⟩),
          congrArg φ (Prod.ext rfl (Subtype.ext ?_))⟩
        simp [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    rw [← hh]
    exact isPreconnected_range (hφ.continuous.comp (continuous_fst.prodMk
      (Continuous.subtype_mk (by fun_prop) _)))
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hdisj => ?_
  -- one of the two sides takes in all of the punctured tube, hence extends over the core
  have hAS : O \ K ⊆ U \ K := sdiff_subset_sdiff_left ((image_subset_range _ _).trans hφU)
  wlog hAu : O \ K ⊆ u generalizing u v
  · refine (this v u hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hdisj) ?_).symm
    exact ((isPreconnected_iff_subset_of_disjoint.1 hA u v hu hv (hAS.trans huv)
      (subset_empty_iff.1 (hdisj ▸ inter_subset_inter_left _ hAS))).resolve_left hAu)
  obtain ⟨z⟩ := (inferInstance : Nonempty Circle)
  have hKO : ∀ x ∈ K, x ∈ O := by
    rintro _ ⟨z, rfl⟩
    exact mem_image_of_mem φ (by simp [SolidTorus.core, SolidTorus.openPart])
  have key := hU.subset_left_of_subset_union (u := u ∩ (U \ K) ∪ O) (v := v ∩ (U \ K))
    ((hu.inter (hopen.sdiff hK)).union hO) (hv.inter (hopen.sdiff hK)) ?_ ?_
    ⟨φ (SolidTorus.core z), hφU (mem_range_self _), Or.inr (hKO _ ⟨z, rfl⟩)⟩
  · refine Or.inl fun x hx => ?_
    rcases key hx.1 with h | h
    exacts [h.1, hAu ⟨h, hx.2⟩]
  · rw [disjoint_left]
    rintro x (⟨hxu, hxS⟩ | hxO) ⟨hxv, hxS'⟩
    · exact (eq_empty_iff_forall_notMem.1 hdisj x) ⟨hxS, hxu, hxv⟩
    · exact (eq_empty_iff_forall_notMem.1 hdisj x) ⟨hxS', hAu ⟨hxO, hxS'.2⟩, hxv⟩
  · intro x hx
    by_cases hxK : x ∈ K
    · exact Or.inl (Or.inr (hKO x hxK))
    · rcases huv ⟨hx, hxK⟩ with h | h
      exacts [Or.inl (Or.inl ⟨h, hx, hxK⟩), Or.inr ⟨h, hx, hxK⟩]

/-- The projection of a nonzero number to the circle, of an exponential. -/
theorem exp_div_norm (z : ℂ) : Complex.exp z / ‖Complex.exp z‖ = Circle.exp z.im := by
  rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub, Circle.coe_exp]
  congr 1
  apply Complex.ext <;> simp

/-- A loop along a fibre near the core of a torus on which two functions have the disc coordinate
as their ratio: the first turns `k * m - p` times, `m` the turns of the second along the core. -/
theorem exists_loop_winding {ψ : SolidTorus → Space} (hψ : Continuous ψ) {s₁ s₂ : C(Space, ℂ)}
    (hnear : ∀ t : SolidTorus, ‖(t.2 : ℂ)‖ < 1 / 2 → s₂ (ψ t) ≠ 0 ∧
      s₁ (ψ t) * ((1 / 2 - ‖(t.2 : ℂ)‖ : ℝ) : ℂ) = (t.2 : ℂ) * s₂ (ψ t)) (p : ℤ) (k : ℕ) :
    ∃ (m : ℤ) (β : C(ℝ, SolidTorus)) (l : C(ℝ, ℝ)), Function.Periodic β (2 * Real.pi) ∧
      (∀ a, β a ∈ fibredSolidTorusFiber p k (β 0)) ∧ (∀ a, ((β a).2 : ℂ) ≠ 0) ∧
      (∀ a, (Circle.exp (l a) : ℂ) = s₁ (ψ (β a)) / ‖s₁ (ψ (β a))‖) ∧
      l (2 * Real.pi) = l 0 + ((k * m - p : ℤ) : ℝ) * (2 * Real.pi) := by
  let quarter : ℝ × ClosedDisc → SolidTorus := fun v =>
    SeifertCovering.torusCover (v.1, (thin (1 / 4) (by norm_num) (by norm_num) (1, v.2)).2)
  have hquarter : Continuous quarter := SeifertCovering.continuous_torusCover.comp
    (continuous_fst.prodMk (by unfold thin; fun_prop))
  have hsmall : ∀ v, ‖((quarter v).2 : ℂ)‖ ≤ 1 / 4 := fun v => by
    simp only [quarter, SeifertCovering.torusCover, thin, norm_mul, Complex.norm_real]
    norm_num
    linarith [mem_closedBall_zero_iff.1 v.2.2]
  have : SimplyConnectedSpace (ℝ × ClosedDisc) := inferInstance
  obtain ⟨g, hgc, hg⟩ := exists_continuous_log (f := fun v => s₂ (ψ (quarter v)))
    (s₂.continuous.comp (hψ.comp hquarter))
    fun v => (hnear _ ((hsmall v).trans_lt (by norm_num))).1
  let turn : ℝ × ClosedDisc → ℝ × ClosedDisc := fun v => (v.1 + 2 * Real.pi, v.2)
  have hturn : ∀ v, quarter (turn v) = quarter v := fun v => by
    simp [quarter, turn, SeifertCovering.torusCover]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ v, (g (turn v)).im = (g v).im + m * (2 * Real.pi) := by
    have he : ∀ v, Circle.exp (g (turn v)).im = Circle.exp (g v).im := fun v => by
      apply Circle.ext
      rw [← exp_div_norm, ← exp_div_norm, hg, hg, hturn]
    let v₀ : ℝ × ClosedDisc := (0, ⟨0, by simp⟩)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (he v₀)
    refine ⟨m, fun v => ?_⟩
    have := SeifertWinding.lifts_sub_eq (l := fun v => (g (turn v)).im) (l' := fun v => (g v).im)
      (Complex.continuous_im.comp
        (hgc.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)))
      (Complex.continuous_im.comp hgc) he v v₀
    linarith
  have hiter : ∀ (j : ℕ) s w, (g (s + j * (2 * Real.pi), w)).im =
      (g (s, w)).im + j * m * (2 * Real.pi) := by
    intro j
    induction j with
    | zero => simp
    | succ i ih =>
      intro s w
      have h : (g (s + i * (2 * Real.pi) + 2 * Real.pi, w)).im = _ :=
        hm (s + i * (2 * Real.pi), w)
      push_cast
      rw [show s + ((i : ℝ) + 1) * (2 * Real.pi) = s + i * (2 * Real.pi) + 2 * Real.pi by ring, h,
        ih]
      ring
  -- a fibre near the core
  let one : ClosedDisc := ⟨1, by simp⟩
  let line : ℝ → ℝ × ClosedDisc := fun a => (k * a, rotateDisc (Circle.exp a ^ (-p)) one)
  have hline : Continuous line := (continuous_const.mul continuous_id).prodMk
    (continuous_rotateDisc.comp
      (((continuous_zpow (-p)).comp Circle.exp.continuous).prodMk continuous_const))
  have hnorm : ∀ a, ((quarter (line a)).2 : ℂ) = (Circle.exp a ^ (-p) : Circle) / 4 := fun a => by
    simp [quarter, line, one, thin, SeifertCovering.torusCover, coe_rotateDisc]
    ring
  refine ⟨m, ⟨fun a => quarter (line a), hquarter.comp hline⟩,
    ⟨fun a => (g (line a)).im - p * a, (Complex.continuous_im.comp
      (hgc.comp hline)).sub (continuous_const.mul continuous_id)⟩, fun a => ?_, fun a => ?_,
    fun a => ?_, fun a => ?_, ?_⟩
  · have h : Circle.exp (k * (a + 2 * Real.pi)) = Circle.exp (k * a) :=
      Circle.exp_eq_exp.2 ⟨k, by push_cast; ring⟩
    simp [quarter, line, SeifertCovering.torusCover, thin]
  · refine mem_fibredSolidTorusFiber.2 ⟨Circle.exp a, ?_, ?_⟩
    · simp only [ContinuousMap.coe_mk, quarter, line, SeifertCovering.torusCover, mul_zero,
        Circle.exp_zero, mul_one]
      rw [← Circle.exp_nsmul, nsmul_eq_mul]
    · refine Subtype.ext ?_
      simp [quarter, line, one, thin, SeifertCovering.torusCover, coe_rotateDisc]
      ring
  · show ((quarter (line a)).2 : ℂ) ≠ 0
    rw [hnorm]
    exact div_ne_zero (Circle.coe_ne_zero _) (by norm_num)
  · have hlt : ‖((quarter (line a)).2 : ℂ)‖ < 1 / 2 := (hsmall _).trans_lt (by norm_num)
    have h := (hnear _ hlt).2
    rw [hnorm, norm_div, Circle.norm_coe, ← hg, ← Circle.exp_intCast_mul, Circle.coe_exp] at h
    norm_num at h
    have h' : s₁ (ψ (quarter (line a))) =
        Complex.exp (g (line a) + ((-p : ℤ) * a : ℝ) * Complex.I) := by
      rw [Complex.exp_add]
      push_cast
      simp only [neg_mul]
      linear_combination 4 * h
    show (Circle.exp ((g (line a)).im - p * a) : ℂ) =
      s₁ (ψ (quarter (line a))) / (‖s₁ (ψ (quarter (line a)))‖ : ℂ)
    rw [h', exp_div_norm]
    congr 2
    simp [sub_eq_add_neg]
  · have e1 : line (2 * Real.pi) = (0 + (k : ℝ) * (2 * Real.pi), one) := by
      simp [line, rotateDisc_one]
    have e0 : line 0 = (0, one) := by simp [line, rotateDisc_one]
    simp only [ContinuousMap.coe_mk, e0, e1, hiter]
    push_cast
    ring

/-- A fibred solid torus in a connected open set of space fibred with fibres arbitrarily far away
has multiplicity one. -/
theorem multiplicity_eq_one (hU : IsOpen U) (hUc : IsPreconnected U) (hF : IsSeifertFibration F)
    (hfar : ∀ R : ℝ, ∃ C ∈ F, ∀ x ∈ C, R ≤ ‖(x : Space)‖) {p : ℤ} {k : ℕ} {φ : SolidTorus → U}
    (hk : 0 < k) (hpk : IsCoprime p (k : ℤ)) (hφ : IsEmbedding φ)
    (hfib : ∀ t, φ '' fibredSolidTorusFiber p k t ∈ F) : k = 1 := by
  set ψ : SolidTorus → Space := Subtype.val ∘ φ
  have hψ : IsEmbedding ψ := IsEmbedding.subtypeVal.comp hφ
  obtain ⟨s₁, s₂, R, θ, hs₁, hθ, hnear⟩ := exists_coordinates hψ
  set K := range (ψ ∘ SolidTorus.core)
  have hKc : IsCompact K :=
    isCompact_range (hψ.continuous.comp (continuous_id.prodMk continuous_const))
  have hψU : range ψ ⊆ U := by
    rintro _ ⟨t, rfl⟩
    exact (φ t).2
  have : PreconnectedSpace (U \ K : Set Space) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_diff_core hUc hψ hψU hU)
  set C₀ := φ '' fibredSolidTorusFiber p k (SolidTorus.core 1) with hC₀
  have hC₀K : ∀ x : U, x ∈ C₀ ↔ (x : Space) ∈ K := fun x => by
    rw [hC₀, fibredSolidTorusFiber_core hk, ← range_comp]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, Subtype.ext hz⟩
  have hF' := isSeifertFibration_restrict hU hF (hU.sdiff hKc.isClosed) sdiff_subset
    fun C hC x hx hxS y hy => ⟨y.2, fun hyK => hxS.2 ((hC₀K x).1 (by
      have h : C = C₀ := (hF.1.2 y).unique ⟨hC, hy⟩ ⟨hfib _, (hC₀K y).2 hyK⟩
      exact h ▸ hx))⟩
  let f : Unit → C((U \ K : Set Space), Circle) := fun _ =>
    ⟨fun x => ⟨s₁ x / (‖s₁ x‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.2 (hs₁ x x.2.2)))⟩,
      Continuous.subtype_mk ((s₁.continuous.comp continuous_subtype_val).div
        (Complex.continuous_ofReal.comp (s₁.continuous.comp continuous_subtype_val).norm)
        fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hs₁ x x.2.2))) _⟩
  obtain ⟨m, β₀, l, hper, hmemfib, hoff, hl, hl₁⟩ :=
    exists_loop_winding hψ.continuous hnear p k
  have hnotK : ∀ a, ψ (β₀ a) ∈ U \ K := fun a => by
    refine ⟨hψU (mem_range_self _), fun ⟨z, hz⟩ => hoff a ?_⟩
    rw [← hψ.injective hz]
    rfl
  let β : C(ℝ, (U \ K : Set Space)) := ⟨fun a => ⟨ψ (β₀ a), hnotK a⟩,
    (hψ.continuous.comp β₀.continuous).subtype_mk _⟩
  have hmem : (fun _ => k * m - p : Unit → ℤ) ∈ SeifertWinding.fibreWindings f
      {D : Set (U \ K : Set Space) | D.Nonempty ∧
        ∃ C ∈ F, inclusion sdiff_subset ⁻¹' C = D} (β 0) := by
    refine ⟨1, one_pos, inclusion sdiff_subset ⁻¹' (φ '' fibredSolidTorusFiber p k (β₀ 0)),
      ⟨⟨β 0, β₀ 0, self_mem_fibredSolidTorusFiber _, Subtype.ext rfl⟩, _, hfib _, rfl⟩,
      ⟨β₀ 0, self_mem_fibredSolidTorusFiber _, Subtype.ext rfl⟩, β,
      fun a => ⟨β₀ a, hmemfib a, Subtype.ext rfl⟩,
      fun a => Subtype.ext (congrArg ψ (hper a)), fun _ => ⟨l, fun a => Circle.ext (hl a), ?_⟩⟩
    simpa using hl₁
  -- a fibre far away
  obtain ⟨R', hR'⟩ := hKc.isBounded.subset_closedBall (0 : Space)
  obtain ⟨D, hD, hDfar⟩ := hfar (max (max R (R' + 1)) 1)
  obtain ⟨x, hx⟩ := Setoid.nonempty_of_mem_partition hF.1 hD
  have hxK : ∀ y ∈ D, (y : Space) ∉ K := fun y hy h => by
    have := mem_closedBall_zero_iff.1 (hR' h)
    linarith [hDfar y hy, le_max_right R (R' + 1), le_max_left (max R (R' + 1)) 1]
  rw [SeifertWinding.fibreWindings_eq f hF' (β 0) ⟨x, x.2, hxK x hx⟩] at hmem
  obtain ⟨n, hn, _, ⟨-, D', hD', rfl⟩, hxD', γ, hγ, hwγ⟩ := hmem
  obtain rfl : D' = D := (hF.1.2 x).unique ⟨hD', hxD'⟩ ⟨hD, hx⟩
  have hfarγ : ∀ a, max (max R (R' + 1)) 1 ≤ ‖(γ a : Space)‖ := fun a =>
    hDfar (inclusion sdiff_subset (γ a)) (mem_preimage.1 (hγ a))
  let γ' : C(ℝ, {y : Space // y ≠ 0}) := ⟨fun a => ⟨γ a, fun h0 => by
    have := hfarγ a
    rw [h0, norm_zero] at this
    linarith [le_max_right (max R (R' + 1)) 1]⟩,
    (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  have hzero : SeifertWinding.HasWinding f γ 0 := by
    refine ⟨hwγ.1, fun _ => ⟨⟨fun a => (θ (γ' a)).im,
      Complex.continuous_im.comp (θ.continuous.comp γ'.continuous)⟩, fun a => ?_, ?_⟩⟩
    · refine Circle.ext ?_
      simp only [ContinuousMap.coe_mk]
      rw [← exp_div_norm, hθ (γ' a) (((le_max_left _ _).trans (le_max_left _ _)).trans (hfarγ a))]
      rfl
    · simp only [ContinuousMap.coe_mk, Pi.zero_apply, Int.cast_zero, zero_mul, add_zero]
      have h : γ' (2 * Real.pi) = γ' 0 := Subtype.ext (congrArg Subtype.val hwγ.1.eq :)
      rw [h]
  have hkm : (n : ℤ) * (k * m - p) = 0 := congrFun (hwγ.unique hzero) ()
  have hp : p = k * m := by
    have := (mul_eq_zero.1 hkm).resolve_left (by exact_mod_cast hn.ne')
    linarith
  have : IsUnit (k : ℤ) := hpk.isUnit_of_dvd' ⟨m, hp⟩ dvd_rfl
  exact_mod_cast (Int.isUnit_iff.1 this).resolve_right (by omega)

end Canon.SeifertEuclidean

end
