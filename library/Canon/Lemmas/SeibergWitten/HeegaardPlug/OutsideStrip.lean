/-
The limits of solutions that leave a generator of a Heegaard diagram outside the strip.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscBoundaries
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EmptyPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelPolynomials
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripLimit

/-!
# No sheets outside the strip

The pages at the times after the upper and before the lower handles are joined to pages without
zeros. So the limits of solutions for thinner and thinner handles contain no sheets there, only
whole pages.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_eq_zero_or_eq_top`
-/

open Complex EmbeddedContact Filter FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily Manifold
open MeasureTheory Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

/-- An open set is the union of compact sets that contain each compact part in the end. -/
theorem IsOpen.exists_compact_exhaustion {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] {Ω : Set X} (hΩ : IsOpen Ω) :
    ∃ K : ℕ → Set X, (∀ m, IsCompact (K m)) ∧ (∀ m, K m ⊆ Ω) ∧
      ∀ C, IsCompact C → C ⊆ Ω → ∀ᶠ m in atTop, C ⊆ K m := by
  have := hΩ.locallyCompactSpace
  let e := CompactExhaustion.choice Ω
  refine ⟨fun m => Subtype.val '' e m, fun m => (e.isCompact m).image continuous_subtype_val,
    fun m => Subtype.coe_image_subset _ _, fun C hC hCΩ => ?_⟩
  have hC' : IsCompact (Subtype.val ⁻¹' C : Set Ω) := Subtype.isCompact_iff.2 (by
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hCΩ])
  obtain ⟨m, hm⟩ := e.exists_superset_of_isCompact hC'
  filter_upwards [eventually_ge_atTop m] with n hn p hp
  exact ⟨⟨p, hCΩ hp⟩, e.subset hn (hm hp), rfl⟩

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

/-- The closed pages outside the strip do not meet thin handles. -/
theorem IsThinning.eventually_disjoint_slice (hT : 0 < T) (hF : IsThinning F)
    (hAt : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A n, ∃ t : ℝ, (|t - 1| < ε ∨ |t - 2| < ε) ∧
      (F 0).winding x = exp (2 * π / T * (t * I))) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (2 + ε) (T + 1 - ε), Disjoint (A n) ((F n).slice t) := by
  filter_upwards [hAt ε hε] with n hn t ht
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨t', ht', hw⟩ := hn x hx
  obtain ⟨s, hs, hw'⟩ := hx'
  have h1 (t : ℝ) : (2 * π / T * (t * I) : ℂ) = ((2 * π / T * t : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [hF.winding_eq, hw] at hw'
  have h2 := congrArg norm hw'
  rw [norm_mul, h1, h1, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg hs] at h2
  rw [← h2, ofReal_one, one_mul] at hw'
  have h3 : t' = t := eq_of_exp_eq hT (h := 0) (h' := 0) (by
    rw [abs_lt]
    simp only [abs_lt] at ht'
    obtain ht' | ht' := ht' <;> constructor <;> linarith [ht.1, ht.2]) (by simpa using hw')
  simp only [abs_lt] at ht'
  obtain ht' | ht' := ht' <;> linarith [ht.1, ht.2]

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]

/-- The mass over some closed pages outside the plug is bounded. -/
theorem IsLevelSequence.exists_mass_slab_le {D : ℝ} {P : PathSequence o} {ε : ℝ}
    {x : SymmetricProductSpace S g} {k : ℕ} (hD : IsPlugDiagram a b c T)
    (h : IsLevelSequence F A D P ε x k) :
    ∃ C, ∀ᶠ n in atTop, P.mass n 1 ((F 0).slab (11 / 4) (13 / 4)) ≤ C := by
  have hs : (F 0).short (0, 0) ∈ (F 0).visible :=
    Or.inr ⟨(0, 0), by simpa using (F 0).short.radius_pos, rfl⟩
  refine PathSequence.exists_mass_le ((F 0).isCompact_slab _ _) (fun y hy => ?_) ?_ zero_le_one
  · refine h.isBoundedAt hD ?_
    by_cases h0 : (F 0).winding y = 0
    · obtain ⟨t, rfl⟩ := ((F 0).winding_eq_zero_iff y).1 h0
      exact Or.inr ⟨(t, 0), by simpa using (F 0).short.radius_pos, rfl⟩
    · obtain ⟨q, hq, -, rfl⟩ := (F 0).exists_back_eq hD.lt (by norm_num) (by linarith [hD.lt]) hy h0
      exact Or.inl (Or.inr ((F 0).back.map_source hq))
  · filter_upwards [(h.eventually_notMem _ hs).curry] with n hn
    exact ((h.isPathOn n 1).isPathAt 0 (by simp) _ hn.self_of_nhds).smooth

/-- **No sheets outside the strip**: if the perturbations are strong enough for the thin handles,
the limit has only whole pages there. -/
theorem exists_forall_eq_zero_or_eq_top [CompactSpace S] (hD : IsPlugDiagram a b c T)
    (hF : IsThinning F) (hA : ∀ n, IsClosed (A n)) (hAF : ∀ n, (F n).handles ⊆ A n)
    (hAt : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A n, ∃ t : ℝ, (|t - 1| < ε ∨ |t - 2| < ε) ∧
      (F 0).winding x = exp (2 * π / T * (t * I))) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1) (D : ℝ) :
    ∃ R : ℕ → ℝ, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (P : PathSequence o) (ε : ℝ) x (k : ℕ) N B E,
      P.direction = d → (∀ n, R (φ n) ≤ P.strength n) →
        IsLevelSequence (fun n => F (φ n)) (fun n => A (φ n)) D P ε x k →
          HasLimit P (F (φ 0)) N B E → ∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source →
            ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤ := by
  have hT : 0 < T := by linarith [hD.lt]
  -- finitely many charts, and compact sets in them
  obtain ⟨t, ht⟩ : ∃ t : Finset S, ∀ p, ∃ i ∈ t, p ∈ (chartAt ℂ i).source := by
    obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun p : S => (chartAt ℂ p).source)
      fun p _ => (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)
    exact ⟨t, fun p => by simpa using ht (mem_univ p)⟩
  have hΩ (i : S) : IsOpen {x : ℂ × ℂ | x.2 ∈ (chartAt ℂ i).target ∧
      ((chartAt ℂ i).symm x.2, 2 - x.1.re) ∈ (F 0).page.source} := by
    refine ContinuousOn.isOpen_inter_preimage (s := {x : ℂ × ℂ | x.2 ∈ (chartAt ℂ i).target})
      (f := fun x => ((chartAt ℂ i).symm x.2, 2 - x.1.re)) ?_
        ((chartAt ℂ i).open_target.preimage continuous_snd) (F 0).page.open_source
    exact ((chartAt ℂ i).continuousOn_symm.comp continuousOn_snd fun x hx => hx).prodMk
      (by fun_prop)
  choose K hK hKΩ hKe using fun i => (hΩ i).exists_compact_exhaustion
  let Good (n m : ℕ) : Prop :=
    (∀ t ∈ Icc (2 + 1 / (m + 2) : ℝ) (T + 1 - 1 / (m + 2)), Disjoint (A n) ((F n).slice t)) ∧
      ∀ x, ‖(F n).winding x‖ ≤ Real.exp (-(2 * π * m / T)) →
        x ∈ (F n).short.image ((F n).short.radius / 2)
  have hm (m : ℕ) : 0 < (1 / (m + 2) : ℝ) ∧ (1 / (m + 2) : ℝ) ≤ 1 / 2 :=
    ⟨by positivity, one_div_le_one_div_of_le two_pos (by linarith [m.cast_nonneg (α := ℝ)])⟩
  have key (n : ℕ) (q : S × ℕ × ℕ) (h : Good n q.2.1) := exists_forall_integral_le (F n) hD.lt
    hD.irrational (hA n) (hAF n) (by linarith [hm q.2.1]) (by linarith [hm q.2.1])
    (by linarith [hm q.2.1, hD.lt]) (by linarith [hm q.2.1]) h.1 hd hd1 h.2 (2 * q.2.1) q.2.1 q.2.1
    (1 / (q.2.1 + 1)) (by positivity)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q.1) (B₀ := K q.1 q.2.1)
    (fun x hx => by rw [hF.page_eq]; exact hKΩ _ _ hx) q.2.2
  choose! R hR using key
  refine ⟨fun n => ∑ q ∈ t ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1), |R n q|, ?_⟩
  rintro φ hφ P ε x k N B E rfl hRP h hL
  obtain ⟨δ, η, k₀, f, hf⟩ := h.exists_hasPolynomials hD hL
  have hpage : (F (φ 0)).page = (F 0).page := hF.page_eq _
  have hP := h.toIsPlugSequence
  -- the pages where the polynomial at the origin is not zero
  have claim (ζ : ℂ) (p : S) (hp : (p, 2 - ζ.re) ∈ (F 0).page.source) (j : ℕ)
      (hj : (I * (2 - ζ) + j * T * I).im ∈ Ioo 2 (T + 1))
      (h0 : (f 0).eval (exp (2 * π * (I * (2 - ζ) + j * T * I) / T)) ≠ 0) :
      N ζ p = 0 ∨ N ζ p = ⊤ := by
    by_contra! hN
    obtain ⟨i, hi, hpi⟩ := ht p
    have hκ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) i
    set κ := chartAt ℂ i
    obtain ⟨Q, hQ, hQc, hQp, hQi, hQn⟩ := h.exists_forall_boundary_notMem hD hL hf hj h0
    have hp' : (p, 2 - ζ.re) ∈ (F (φ 0)).page.source := by rwa [hpage]
    have hbox := hP.isBoxAt_pageMap (q := (ζ, p)) hp'
    have hvis : ((F (φ 0)).pageMap (ζ, p)).2 ∈ (F (φ 0)).visible :=
      Or.inl (Or.inl ((F (φ 0)).page.map_source hp'))
    have hb := h.isBoundedAt hD hvis
    -- a small compact neighbourhood of the point
    obtain ⟨V, hV, hqV, -, hVn⟩ := hbox.exists_isBox hκ hpi
    obtain ⟨n₀, hn₀⟩ := hVn.exists
    have hc : ContinuousAt (fun x : ℂ × ℂ => ((F (φ 0)).pageMap (x.1, κ.symm x.2)).1) (ζ, κ p) :=
      (hn₀.contMDiffOn.continuousOn.continuousAt (hV.mem_nhds hqV)).fst
    obtain ⟨s₁, hs₁⟩ := exists_gt ((F (φ 0)).pageMap (ζ, κ.symm (κ p))).1
    have hσc : Continuous fun x : ℂ × ℂ => I * (2 - x.1) + j * T * I := by fun_prop
    obtain ⟨C₁, hC₁, hC₁O, hC₁c⟩ := local_compact_nhds (inter_mem ((hΩ i).mem_nhds
      ⟨κ.map_source hpi, by rwa [κ.left_inv hpi]⟩) (inter_mem (hσc.continuousAt (x := (ζ, κ p)) hQ)
        (hc.eventually_lt_const hs₁)))
    obtain ⟨B₁, hB₁, hB₁m, c₁, hc₁, hB₁n⟩ := (hL.page (ζ, p) hp').exists_forall_le_setIntegral hbox
      (hP.isSteadyAt hvis) hb hκ hpi hN.1 hN.2 hC₁
    obtain ⟨C, hC⟩ := h.exists_mass_slab_le hD
    -- the parameters
    obtain ⟨r, hr⟩ := hQc.exists_bound_of_continuousOn continuous_re.continuousOn
    obtain ⟨a', ha', ha⟩ := hQc.exists_forall_le' continuous_im.continuousOn fun σ hσ => (hQi hσ).1
    obtain ⟨b', hb', hb⟩ := hQc.exists_forall_le' (f := fun σ => -σ.im)
      continuous_im.neg.continuousOn fun σ hσ => neg_lt_neg (hQi hσ).2
    have hm0 (k : ℕ) : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hm2 : Tendsto (fun m : ℕ => 2 * (m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
    have hme : Tendsto (fun m : ℕ => Real.exp (-(2 * π * m / T))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_div_const hT)
    have hmge (r : ℝ) : ∀ᶠ m : ℕ in atTop, r ≤ m :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop r
    obtain ⟨m, hma, hmb, hmc, hmr, hmD, hmC, hmS, hmε, hmK, hmQ⟩ := (((hm0 2).eventually_lt_const
      (sub_pos.2 ha')).and (((hm0 2).eventually_lt_const (sub_pos.2 hb')).and
      (((hm0 1).eventually_lt_const hc₁).and ((hmge r).and ((hmge D).and ((hmge C).and
      ((hm2.eventually_ge_atTop s₁).and ((hme.eventually_le_const h.isFine.pos).and
      ((hKe i C₁ hC₁c fun x hx => (hC₁O hx).1).and (hm2.eventually hQn)))))))))).exists
    obtain ⟨n, hnQ, hnA, hnC, hnB, hnm, hnj, hnr⟩ := (hmQ.and ((hφ.tendsto_atTop.eventually
      (hF.eventually_disjoint_slice hT hAt (hm m).1 (by linarith [hm m]))).and (hC.and (hB₁n.and
        ((eventually_ge_atTop m).and ((eventually_ge_atTop j).and
          (P.tendsto_strength.eventually_ge_atTop 0))))))).exists
    have hw : (F (φ n)).winding = (F (φ 0)).winding := h.isThinning.winding_eq n
    have hgood : Good (φ n) m := by
      refine ⟨hnA, fun y hy => ?_⟩
      obtain ⟨w, hw, hwy⟩ := h.isFine.mem_short y (by rw [← hw]; exact hy.trans hmε)
      obtain ⟨h2, h3⟩ := h.isThinning.short_eq n
      have h4 := (F (φ 0)).short.radius_pos
      refine ⟨w, lt_trans (b := (F (φ 0)).short.radius / 4) hw ?_, (h3 w).trans hwy⟩
      rw [h2]
      linarith
    have hle : R (φ n) (i, m, j) ≤ P.strength n := by
      refine ((le_abs_self _).trans (Finset.single_le_sum (f := fun q => |R (φ n) q|)
        (fun _ _ => abs_nonneg _) ?_)).trans (hRP n)
      have h1 := hφ.le_apply (x := n)
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨hi, by lia, by lia⟩
    have hfield : P.field n = (F (φ n)).toExactField := h.field_eq n
    have hslab : (F (φ n)).slab (11 / 4) (13 / 4) = (F (φ 0)).slab (11 / 4) (13 / 4) := by
      simp only [PlugField.slab, PlugField.slice, hw]
    have hmap : (F (φ n)).pageMap = (F (φ 0)).pageMap := by
      rw [PlugField.pageMap, PlugField.pageMap, h.isThinning.page_eq n, h.isThinning.height_eq n]
    have h1 := hR (φ n) (i, m, j) hgood (P.strength n) hle (P.path n) (P.form n) (fun s => by
        have h2 := (h.isPathOn n (max s 1)).mono hnr hmD subset_rfl (le_max_left _ _)
          (by positivity)
        rwa [hfield] at h2) (by
        have h2 := P.isWindingForm n
        rwa [hfield] at h2) (by
        have h2 := hnC.trans hmC
        rwa [P.mass_eq hfield, ← hslab] at h2) Q hQp
    rw [← P.smallSet_eq hfield, hw, hmap] at h1
    have h2 : 1 / ((m : ℝ) + 1) < c₁ := by simpa using hmc
    refine absurd (h1 (fun σ hσ => ?_) hnQ.1 hnQ.2 B₁ (hB₁.trans hmK) hB₁m fun y hy => ?_)
      (not_le.2 (h2.trans_le hnB))
    · have h3 := abs_le.1 (hr σ hσ)
      have h4 := ha σ hσ
      have h5 := hb σ hσ
      push_cast at hma hmb
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨-, h3, h4⟩ := hC₁O (hB₁ hy)
      exact ⟨h3, (le_of_lt h4).trans hmS⟩
  -- all pages
  intro ζ p hp hζ
  have : Nonempty S := ⟨p⟩
  let u (j : ℕ) (ζ : ℂ) : ℂ := I * (2 - ζ) + j * T * I
  have hu (j : ℕ) (ζ : ℂ) : (u j ζ).im = 2 - ζ.re + j * T := by simp [u]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (u j ζ).im ∈ Ioo 2 (T + 1) := by
    have h1 := (F 0).page_source ▸ hp
    have h2 : 2 - ζ.re ∈ Ioo (3 / 4 : ℝ) (9 / 4) := h1.2.1
    rcases hζ with hζ | hζ
    · refine ⟨0, ?_⟩
      rw [hu]
      constructor <;> simp <;> linarith [h2.2, hD.lt]
    · refine ⟨1, ?_⟩
      rw [hu]
      constructor <;> simp <;> linarith [h2.1, hD.lt]
  have huc : Continuous (u j) := by fun_prop
  have hui : Function.Injective (u j) := fun ζ ζ' h => by simpa [u] using h
  have hfin := (finite_eval_exp_eq_zero (hf.monic 0 (mem_ball_self one_pos)).1.ne_zero hT (a := 2)
    (b := T + 1) (by linarith)).preimage hui.injOn
  have hsource : {x : ℂ × S | (x.2, 2 - x.1.re) ∈ (F 0).page.source} ∈ 𝓝 (ζ, p) :=
    ((F 0).page.open_source.preimage (by fun_prop)).mem_nhds hp
  obtain ⟨U, hU, O, hO, hUO⟩ := mem_nhds_prod_iff.1 hsource
  have hcurve := (hL.page (ζ, p) (by rwa [hpage])).isSheetCurveAt
  obtain ⟨V, hV, -, hVN⟩ := hcurve.exists_forall_eq_zero hO (Eventually.frequently (by
      filter_upwards [nhdsWithin_le_nhds hU, nhdsNE_le_cofinite ζ hfin.compl_mem_cofinite,
        nhdsWithin_le_nhds (huc.continuousAt (isOpen_Ioo.preimage continuous_im |>.mem_nhds hj))]
        with ζ' h1 h2 h3 q hq
      have h4 := hUO (mk_mem_prod h1 hq)
      exact claim ζ' q h4 j h3 fun h5 => h2 ⟨h3, h5⟩))
  exact hVN p (mem_of_mem_nhds hV)

end SeibergWitten.HeegaardPlug
