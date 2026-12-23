/-
The limits of solutions that leave a generator of a Heegaard diagram, at the basepoint.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitOrders
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearTuple
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PolynomialPlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortOrbit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripLimit

/-!
# The curve at the basepoint

The zeros of solutions that leave a generator of the Floer complex of a Heegaard diagram tend to a
holomorphic curve over the pages. These are copies of the Heegaard surface without the basepoint. At
this point the curve is given by a polynomial, so it is a curve in the product with the closed
surface. Far up it has a point near each crossing of the generator, and no others.

## Main result

* `SeibergWitten.HeegaardPlug.IsLevelSequence.exists_meetsPlaneAt`
-/

open Complex Filter FloerAnalysis HeegaardFloer Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞}
  {P : PathSequence o}

/-- Far up the exponential of the complex time is large. -/
theorem tendsto_exp_time (hT : 0 < T) :
    Tendsto (fun s : ℝ => Real.exp (2 * π * s / T)) atTop atTop :=
  Real.tendsto_exp_atTop.comp
    ((tendsto_id.const_mul_atTop (by positivity : 0 < 2 * π)).atTop_div_const hT)

/-- Near the basepoint the coordinates of the pages and those outside the plug are the same. -/
theorem PlugField.pageMap_symm {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L) (hT : 6 < T)
    {ζ q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hζ : (c.symm q, 2 - ζ.re) ∈ F.page.source) :
    F.pageMap (ζ, c.symm q) = F.backMap (ζ, q⁻¹) := by
  simp only [pageMap, backMap, discMap, F.height_symm hT hq0 hq hζ,
    F.page_eq_back q hq0 hq _ (F.page_source ▸ hζ).2.1]

/-- The disc about the basepoint lies in the pages over the strip and near it. -/
theorem IsPlugDiagram.symm_mem_page_source (hD : IsPlugDiagram a b c T) {thin : Set (S × ℝ)}
    (F : PlugField o ι a b c thin T L) {ζ q : ℂ} (hζ : ζ.re ∈ Ioo (-1 / 4) (5 / 4)) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) : (c.symm q, 2 - ζ.re) ∈ F.page.source := by
  have h1 : q ∈ closedBall 0 2 := mem_closedBall_zero_iff.2 (hq.le.trans one_le_two)
  have h2 : (0 : ℂ) ∈ closedBall 0 2 := mem_closedBall_self zero_le_two
  refine F.mem_page_source.2 ⟨fun h => hq0 (c.symm.injOn (hD.closedBall_subset h1)
    (hD.closedBall_subset h2) h), hζ, fun _ h => ?_, fun _ h => ?_⟩ <;>
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exacts [disjoint_left.1 (hD.disjoint_lower i) hi ⟨q, h1, rfl⟩,
    disjoint_left.1 (hD.disjoint_upper i) hi ⟨q, h1, rfl⟩]

/-- Near the basepoint the limit over the pages is the limit outside the plug. -/
theorem PathSequence.TendstoAt.page_symm_eq (hD : IsPlugDiagram a b c T) {thin : Set (S × ℝ)}
    {F : PlugField o ι a b c thin T L} {ζ q : ℂ} (h : P.TendstoAt F.pageMap N (ζ, c.symm q))
    (h' : P.TendstoAt F.backMap B (ζ, q⁻¹)) (hζ : ζ.re ∈ Ioo (-1 / 4) (5 / 4)) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) : N ζ (c.symm q) = B ζ q⁻¹ := by
  have h1 : q ∈ c.target :=
    hD.closedBall_subset (mem_closedBall_zero_iff.2 (hq.le.trans one_le_two))
  have h2 : P.TendstoAt (fun x : ℂ × ℂ => F.pageMap (x.1, c.symm x.2)) (fun ζ q => N ζ (c.symm q))
      (ζ, q) := by
    obtain ⟨W, f, hW, hqW, -, h3⟩ := h.exists_tendstoZeros hD.mem_maximalAtlas (c.map_target h1)
    rw [c.right_inv h1] at hqW
    exact ⟨.refl ℂ, IsManifold.subset_maximalAtlas (mem_singleton _), mem_univ _, W, f, hW, hqW,
      fun _ _ => ⟨mem_univ _, mem_univ _⟩, h3⟩
  have h3 : HasFDerivAt (fun x : ℂ × ℂ => (x.1, x.2⁻¹)) ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod
      (-(q ^ 2)⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ)) (ζ, q) :=
    hasFDerivAt_fst.prodMk ((hasDerivAt_inv hq0).comp_hasFDerivAt (ζ, q) hasFDerivAt_snd)
  have h4 : ∀ᶠ x in 𝓝 (ζ, q), x.1.re ∈ Ioo (-1 / 4) (5 / 4) ∧ x.2 ≠ 0 ∧ ‖x.2‖ < 1 :=
    ((by fun_prop : Continuous fun x : ℂ × ℂ => x.1.re).continuousAt.eventually
      (Ioo_mem_nhds hζ.1 hζ.2)).and ((continuous_snd.continuousAt.eventually_ne hq0).and
        ((by fun_prop : Continuous fun x : ℂ × ℂ => ‖x.2‖).continuousAt.eventually
          (gt_mem_nhds hq)))
  obtain ⟨f, hf, -, hB, hN⟩ := h2.exists_eventually_eq_comp (Φ' := F.backMap) (N' := B)
    (Θ := fun x => (x.1, x.2⁻¹)) h' (analyticAt_fst.prod (analyticAt_snd.inv hq0)) (by
      rw [h3.fderiv, injective_iff_map_eq_zero]
      rintro ⟨v, w⟩ hv
      simpa [hq0] using hv) (h4.mono fun x hx =>
        F.pageMap_symm hD.lt hx.2.1 hx.2.2 (hD.symm_mem_page_source F hx.1 hx.2.1 hx.2.2))
  refine hN.self_of_nhds.trans (Eq.trans ?_ hB.self_of_nhds.symm)
  exact analyticOrderAt_comp_of_deriv_ne_zero (f := fun w => f (ζ, w)) (g := fun w => w⁻¹)
    (analyticAt_inv hq0) (by simp [hq0])

variable {k : ℕ} {δ : ℝ} {η : ℂ → ℂ} {k₀ : ℂ} {f : ℂ → Polynomial ℂ}

/-- The limit over the pages is a curve in the product with the closed surface. -/
theorem HasPolynomials.exists_meetsPlaneAt [RiemannSurface S] (hD : IsPlugDiagram a b c T)
    {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} (hf : HasPolynomials F B E k δ η k₀ f)
    {J : Set ℝ} (hJ : IsOpen J) (hJ1 : J ⊆ Ioo (-1 / 4) (5 / 4))
    (hN : ∀ q : ℂ × S, (q.2, 2 - q.1.re) ∈ F.page.source → q.1.re ∈ J → P.TendstoAt F.pageMap N q)
    (hB : ∀ q : ℂ × ℂ, (q.2, 2 - q.1.re) ∈ F.back.source → P.TendstoAt F.backMap B q) :
    ∃ N' : ℂ → S → ℕ∞, (∀ ζ, ∀ p ≠ c.symm 0, N' ζ p = N ζ p) ∧
      ∀ ζ : ℂ, ζ.re ∈ J → MeetsPlaneAt N' (ζ, c.symm 0)
        ((f 0).rootMultiplicity (exp (2 * π * (I * (2 - ζ)) / T))) := by
  classical
  have h0 : (0 : ℂ) ∈ c.target := hD.closedBall_subset (mem_closedBall_self zero_le_two)
  let G (ζ q : ℂ) : ℕ∞ := analyticOrderAt (fun q =>
    (f (exp (-(2 * π * (I * (2 - ζ)))) * η q)).eval (exp (2 * π * (I * (2 - ζ)) / T))) q
  refine ⟨fun ζ => Function.update (N ζ) (c.symm 0) (G ζ 0),
    fun ζ p hp => Function.update_of_ne hp _ _,
    fun ζ hζ => hf.meetsPlaneAt (by linarith [hD.lt]) hD.mem_maximalAtlas h0 ?_⟩
  have h1 : ContinuousAt (fun x : ℂ × ℂ => ‖exp (-(2 * π * (I * (2 - x.1)))) * η x.2‖) (ζ, 0) :=
    (ContinuousAt.mul (by fun_prop) ((hf.analyticOnNhd 0
      (mem_ball_self hf.pos)).continuousAt.comp_of_eq continuousAt_snd rfl)).norm
  have h2 : ∀ᶠ x in 𝓝 (ζ, (0 : ℂ)), x.1.re ∈ J ∧ ‖x.2‖ < min δ 1 :=
    ((by fun_prop : Continuous fun x : ℂ × ℂ => x.1.re).continuousAt.eventually
      (hJ.mem_nhds hζ)).and ((by fun_prop : Continuous fun x : ℂ × ℂ =>
        ‖x.2‖).continuousAt.eventually (gt_mem_nhds (by simpa using hf.pos)))
  filter_upwards [h1.eventually (gt_mem_nhds (by simp [hf.map_zero] : _ < (1 : ℝ))), h2]
    with x hx1 ⟨hxJ, hxδ⟩
  have hx := hJ1 hxJ
  by_cases hx0 : x.2 = 0
  · rw [hx0, Function.update_self]
  · have h3 := hxδ.trans_le (min_le_right _ _)
    have h4 := hD.symm_mem_page_source F hx hx0 h3
    have h5 : 2 + I * (I * (2 - x.1)) = x.1 := by
      rw [← mul_assoc, I_mul_I]
      ring
    have h6 := hf.back_eq (I * (2 - x.1)) x.2 (by
      simp only [I_mul_im, sub_re, re_ofNat]
      constructor <;> linarith [hx.1, hx.2, hD.lt]) hx0 (hxδ.trans_le (min_le_left _ _)) hx1
    have h7 := hB (x.1, x.2⁻¹) (F.mem_back_source hx0 h3
      ⟨by linarith [hx.2], by linarith [hx.1, hD.lt]⟩)
    rw [Function.update_of_ne (F.mem_page_source.1 h4).1,
      (hN (x.1, c.symm x.2) h4 hxJ).page_symm_eq hD h7 hx hx0 h3, ← h6, h5]

variable {ε : ℝ} {x : SymmetricProductSpace S g}

/-- The points of a tuple of crossings. -/
theorem IsPlugDiagram.exists_mk_eq (hD : IsPlugDiagram a b c T)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) :
    ∃ p : Fin g → S, Function.Injective p ∧
      (∀ i, p i ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b) ∧
        SymmetricProductSpace.mk p = x := by
  obtain ⟨⟨p, hp, rfl⟩, q, hq, hpq⟩ := hx
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff q p).1 hpq
  refine ⟨_, fun i j h => ?_, fun i => ⟨mem_iUnion.2 ⟨i, hp i⟩, mem_iUnion.2 ⟨_, hq _⟩⟩, rfl⟩
  by_contra hij
  exact disjoint_left.1 (hD.isCurveFamily_lower.disjoint hij) (hp i) (h ▸ hp j)

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S] {D : ℝ}

open Classical in
/-- **Far up** the limit has one point near each crossing of the generator, and no others. -/
theorem HasPolynomials.eventually_exists_tuple (hD : IsPlugDiagram a b c T) {thin : Set (S × ℝ)}
    {F : PlugField o ι a b c thin T L} (hf : HasPolynomials F B E k δ η k₀ f) (hε : F.IsFine ε)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hN : ∀ q : ℂ × S, (q.2, 2 - q.1.re) ∈ F.page.source → q.1.re = 1 / 2 →
      P.IsSteadyAt D (F.pageMap q).2 ∧ P.IsBoxAt F.pageMap q ∧ P.TendstoAt F.pageMap N q)
    (hE : ∀ q : ℂ × ℂ, ‖q.2‖ < F.short.radius → P.IsSteadyAt D (F.tubeMap q).2 ∧
      P.IsBoxAt F.tubeMap q ∧ P.TendstoAt F.tubeMap E q)
    (hn : ∀ s₁, ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 s₁, IsNearLabel P F ε x k n s)
    (h0 : ∀ ζ : ℂ, ζ.re = 1 / 2 → MeetsPlaneAt N (ζ, c.symm 0)
      ((f 0).rootMultiplicity (exp (2 * π * (I * (2 - ζ)) / T)))) :
    ∀ᶠ s : ℝ in atTop, ∃ w : SymmetricProductSpace S g,
      ∀ p, N (1 / 2 + s * I) p = (points w).count p := by
  have hT : 0 < T := by linarith [hD.lt]
  obtain ⟨p, hpi, hp, rfl⟩ := hD.exists_mk_eq hx
  obtain ⟨s₀, hs₀⟩ := hf.exists_forall_eventually_notMem hε hT hE hn
  obtain ⟨R, hR⟩ := hf.exists_forall_eval_ne_zero isCompact_singleton
    (singleton_subset_iff.2 (mem_ball_self one_pos))
  filter_upwards [(tendsto_exp_time hT).eventually_ge_atTop s₀,
    (tendsto_exp_time hT).eventually_ge_atTop R, eventually_gt_atTop 0] with s h1 h2 hs
  set ζ : ℂ := 1 / 2 + s * I with hζ
  have hζr : ζ.re = 1 / 2 := by simp [hζ]
  have hζi : ζ.im = s := by simp [hζ]
  have hsource {y : S} (hy : y ≠ c.symm 0) : (y, 2 - ζ.re) ∈ F.page.source :=
    F.mk_mem_source hy (by norm_num [hζr])
  obtain ⟨w, -, hw⟩ := PathSequence.exists_tuple hε (fun y hy => hN _ (hsource hy) hζr) hp hpi
    ((hn (s + 1)).mono fun n h => h s ⟨hs, lt_add_one s⟩) fun y hy => by
      -- no points near the basepoint
      by_cases hy0 : y = c.symm 0
      · rw [hy0]
        refine (h0 ζ hζr).eq_zero (Polynomial.rootMultiplicity_eq_zero (hR 0 rfl _ ?_))
        rw [norm_exp, div_ofReal_re]
        refine h2.trans_eq (congrArg _ ?_)
        simp [hζi]
      obtain ⟨h3, h4, h5⟩ := hN (ζ, y) (hsource hy0) hζr
      refine (h5.eq_zero_iff h3 h4.map_nhds).2 (hs₀ _ _ ?_ ?_)
      · change s₀ ≤ Real.exp (2 * π * (ζ.im - F.height y) / T) * ‖F.winding (F.page (y, 2 - ζ.re))‖
        rw [F.winding_page _ (hsource hy0), norm_exp_time, ← Real.exp_add, hζi]
        refine h1.trans_eq (congrArg _ ?_)
        ring
      · change ∀ᶠ y in 𝓝 (F.page (y, 2 - ζ.re)), _
        rw [← F.page.map_nhds_eq (hsource hy0), eventually_map]
        have h6 : ∀ᶠ y' in 𝓝 y, ∀ i,
            y' ∉ (chartAt ℂ (p i)).symm '' closedBall (chartAt ℂ (p i) (p i)) ε := by
          refine eventually_all.2 fun i => ?_
          have h7 := closedBall_subset_ball (x := chartAt ℂ (p i) (p i))
            (by linarith [hε.pos] : ε < 3 * ε)
          exact ((isCompact_closedBall _ _).image_of_continuousOn
            ((chartAt ℂ (p i)).continuousOn_symm.mono (h7.trans
              (hε.ball_subset _ (hp i))))).isClosed.isOpen_compl.mem_nhds fun h8 =>
                disjoint_left.1 (hε.disjoint_basepoint _ (hp i)) (image_mono h7 h8) hy
        filter_upwards [F.page.open_source.mem_nhds (hsource hy0), continuousAt_fst.eventually h6,
          continuousAt_snd.eventually (Icc_mem_nhds (by norm_num [hζr] : 11 / 8 < 2 - ζ.re)
            (by norm_num [hζr] : 2 - ζ.re < 13 / 8))] with q hq hqp hqt
        refine ⟨.inl (.inl (F.mem_slab hqt (F.winding_page q hq))),
          fun q' hq' q'' hq'' t ht he => ?_⟩
        obtain ⟨i, rfl⟩ := mem_points_mk.1 hq'
        have h8 := F.mk_mem_source (fun h9 => hε.notMem_basepoint (hp i)
          (image_mono (ball_subset_ball (by linarith [hε.pos])) hq'') ⟨0, by simp, h9.symm⟩) ht
        exact hqp i ((F.page.injOn hq h8 he) ▸ image_mono ball_subset_closedBall hq'')
  exact ⟨w, hw⟩

/-- **The curve at the basepoint**: the limit is a curve in the product with the closed surface. -/
theorem IsLevelSequence.exists_meetsPlaneAt (hD : IsPlugDiagram a b c T) {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
    (h : IsLevelSequence F A D P ε x k) (hL : HasLimit P (F 0) N B E)
    (hf : HasPolynomials (F 0) B E k δ η k₀ f) :
    ∃ N' : ℂ → S → ℕ∞, HasLimit P (F 0) N' B E ∧
      (∀ ζ : ℂ, ζ.re ∈ Ioo (-1 / 4) (5 / 4) → MeetsPlaneAt N' (ζ, c.symm 0)
        ((f 0).rootMultiplicity (exp (2 * π * (I * (2 - ζ)) / T)))) ∧
      ∀ᶠ s : ℝ in atTop, (∀ p, N' (1 / 2 + s * I) p ≠ ⊤) ∧
        ∑ᶠ p, (N' (1 / 2 + s * I) p).toNat = g := by
  classical
  obtain ⟨N', hN, hN'⟩ := hf.exists_meetsPlaneAt hD isOpen_Ioo subset_rfl
    (fun q hq _ => hL.page q hq) hL.back
  have hL' (q : ℂ × S) (hq : (q.2, 2 - q.1.re) ∈ (F 0).page.source) :
      P.TendstoAt (F 0).pageMap N' q := by
    refine (hL.page q hq).congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually_ne ((F 0).mem_page_source.1 hq).1]
      with y hy using (hN _ _ hy).symm
  refine ⟨N', ⟨hL', hL.back, hL.short⟩, hN', ?_⟩
  filter_upwards [hf.eventually_exists_tuple hD h.isFine h.mem_torus (fun q hq _ =>
    ⟨h.isSteadyAt (.inl (.inl ((F 0).page.map_source hq))), h.isBoxAt_pageMap hq, hL' q hq⟩)
    (fun q hq => ⟨h.isSteadyAt_tubeMap hq, h.isBoxAt_tubeMap hq, hL.short q hq⟩)
    h.eventually_forall_isNearLabel fun ζ hζ => hN' ζ (by norm_num [hζ])] with s ⟨w, hw⟩
  refine ⟨fun p => hw p ▸ ENat.natCast_ne_top _, ?_⟩
  simp only [hw, ENat.toNat_natCast]
  refine (finsum_eq_sum_of_support_subset _ fun p hp => ?_).trans
    ((Multiset.toFinset_sum_count_eq (points w)).trans (card_points w))
  simpa using hp

end SeibergWitten.HeegaardPlug
