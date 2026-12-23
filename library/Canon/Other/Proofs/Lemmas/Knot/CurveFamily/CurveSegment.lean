import Canon.Other.Proofs.Knot.Framed.Basic
import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Analysis.PeriodicGluing
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.Framing.Reparam

/-!
# Segments of embedded closed curves

An embedded arc lying on an embedded closed curve is a segment of it, in a parameter that changes
monotonically. Changes of parameter of the circle may be prescribed on a segment. Framed links
with the same components, framed alike, are isotopic up to directions.

## Main results

* `Canon.exists_param_of_mem_range`, `Canon.exists_increasing_param`
* `Canon.CircleReparam.exists_eqOn`, `Canon.exists_degreeOne_eqOn`
* `Canon.SpatialFramedLink.isIsotopicUnoriented_of_range_eq`
* `Canon.SpatialFramedLink.isIsotopicUnoriented_of_range_eq_of_ne_smul`
* `Canon.exists_deriv_eq_smul_of_reparam`
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An embedded arc on an embedded closed curve is a segment of it of less than one period, in a
parameter whose derivative keeps its sign. -/
theorem exists_param_of_mem_range {γ σ : ℝ → E3} (hγ : ContDiff ℝ ∞ γ) (hp : Periodic γ 1)
    (hd : ∀ t, deriv γ t ≠ 0) (hi : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k)
    (hσ : ContDiff ℝ ∞ σ) {a b : ℝ} (hab : a < b) (hσd : ∀ u ∈ Icc a b, deriv σ u ≠ 0)
    (hσi : InjOn σ (Icc a b)) (hmem : ∀ u ∈ Icc a b, σ u ∈ range γ) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ ((∀ u, 0 < deriv τ u) ∨ ∀ u, deriv τ u < 0) ∧
      (∀ u ∈ Icc a b, γ (τ u) = σ u) ∧ |τ b - τ a| < 1 := by
  set G : AddCircle (1 : ℝ) → E3 := hp.lift with hG
  have hGc : Continuous G := hγ.continuous.quotient_liftOn' _
  have hGi : Injective G := fun x y => by
    induction x using QuotientAddGroup.induction_on with
    | H x =>
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      intro h
      obtain ⟨k, hk⟩ := hi x y h
      exact QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2
        ⟨k, by rw [hk, zsmul_one]; ring⟩)
  have hemb := (hGc.isClosedEmbedding hGi).isEmbedding
  set c : ℝ → ℝ := fun u => max a (min b u)
  have hcI : ∀ u, c u ∈ Icc a b := fun u =>
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hc : ∀ u ∈ Icc a b, c u = u := fun u hu => by simp [c, hu.1, hu.2]
  have hmem' : ∀ u, σ (c u) ∈ range G := fun u => by
    obtain ⟨w, hw⟩ := hmem _ (hcI u)
    exact ⟨(w : AddCircle (1 : ℝ)), hw⟩
  choose f hf using hmem'
  have hfc : Continuous f := hemb.continuous_iff.2 (by
    rw [show G ∘ f = fun u => σ (c u) from funext hf]
    exact hσ.continuous.comp (continuous_const.max (continuous_const.min continuous_id)))
  obtain ⟨w₀, hw₀⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨f, hfc⟩ 0 w₀ hw₀
  have hu : ∀ u ∈ Icc a b, γ (F u) = σ u := fun u hu => by
    have h1 := hf u
    rw [hc u hu, show f u = ((F u : ℝ) : AddCircle (1 : ℝ)) from (congrFun hF u).symm] at h1
    exact h1
  have hFi : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ∀ k : ℤ, F v = F u + k → v = u :=
    fun u hu' v hv k hk => hσi hv hu' (by
      rw [← hu u hu', ← hu v hv, hk, show F u + (k : ℝ) = F u + k * 1 by ring,
        hp.int_mul k (F u)])
  have hFinj : InjOn F (Icc a b) := fun u hu' v hv h =>
    (hFi u hu' v hv 0 (by simp [h])).symm
  have hFc : ContinuousOn F (Icc a b) := F.continuous.continuousOn
  -- less than one turn
  have hlen : |F b - F a| < 1 := by
    by_contra hge
    rw [not_lt] at hge
    have haI := left_mem_Icc.2 hab.le
    rcases le_abs.1 hge with h | h
    · obtain ⟨v, hv, e⟩ := intermediate_value_Icc hab.le hFc
        (show F a + 1 ∈ Icc (F a) (F b) from ⟨by linarith, by linarith⟩)
      have := hFi a haI v hv 1 (by rw [e]; norm_num)
      rw [this] at e
      linarith
    · obtain ⟨v, hv, e⟩ := intermediate_value_Icc' hab.le hFc
        (show F a - 1 ∈ Icc (F b) (F a) from ⟨by linarith, by linarith⟩)
      have := hFi a haI v hv (-1) (by rw [e]; push_cast; ring)
      rw [this] at e
      linarith
  -- the two arcs in the unit interval
  set A : ℝ → ℝ := fun s => a + s * (b - a)
  set B : ℝ → ℝ := fun s => F a + s * (F b - F a)
  have hne : F b - F a ≠ 0 := sub_ne_zero.2 fun h =>
    hab.ne' (hFinj (right_mem_Icc.2 hab.le) (left_mem_Icc.2 hab.le) h)
  have hAI : ∀ s ∈ Icc (0 : ℝ) 1, A s ∈ Icc a b := fun s hs => by
    constructor <;> simp only [A] <;> nlinarith [hs.1, hs.2]
  have hAd : ∀ {g : ℝ → E3}, ContDiff ℝ ∞ g → ∀ (p q s : ℝ),
      HasDerivAt (fun x => g (p + x * q)) (q • deriv g (p + s * q)) s := fun hg p q s =>
    (hg.differentiable (by simp) _).hasDerivAt.scomp s
      (by simpa using ((hasDerivAt_id s).mul_const q).const_add p)
  have him : (fun s => σ (A s)) '' Icc 0 1 = (fun s => γ (B s)) '' Icc 0 1 := by
    rcases hFc.strictMonoOn_of_injOn_Icc' hab.le hFinj with hm | hm
    · have hlt : F a < F b := hm (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
      ext x
      constructor
      · rintro ⟨s, hs, rfl⟩
        have h1 := hm.monotoneOn (left_mem_Icc.2 hab.le) (hAI s hs) (hAI s hs).1
        have h2 := hm.monotoneOn (hAI s hs) (right_mem_Icc.2 hab.le) (hAI s hs).2
        refine ⟨(F (A s) - F a) / (F b - F a), ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
        simp only [B, div_mul_cancel₀ _ hne, add_sub_cancel, hu _ (hAI s hs)]
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨v, hv, e⟩ := intermediate_value_Icc hab.le hFc (show B s ∈ Icc (F a) (F b) from
          ⟨by simp only [B]; nlinarith [hs.1], by simp only [B]; nlinarith [hs.2]⟩)
        refine ⟨(v - a) / (b - a), ⟨div_nonneg (by linarith [hv.1]) (by linarith),
          (div_le_one (by linarith)).2 (by linarith [hv.2])⟩, ?_⟩
        simp only [A, div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne'), add_sub_cancel, ← e, hu v hv]
    · have hlt : F b < F a := hm (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
      ext x
      constructor
      · rintro ⟨s, hs, rfl⟩
        have h1 := hm.antitoneOn (left_mem_Icc.2 hab.le) (hAI s hs) (hAI s hs).1
        have h2 := hm.antitoneOn (hAI s hs) (right_mem_Icc.2 hab.le) (hAI s hs).2
        refine ⟨(F (A s) - F a) / (F b - F a), ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
          (div_le_one_of_neg (by linarith)).2 (by linarith)⟩, ?_⟩
        simp only [B, div_mul_cancel₀ _ hne, add_sub_cancel, hu _ (hAI s hs)]
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨v, hv, e⟩ := intermediate_value_Icc' hab.le hFc (show B s ∈ Icc (F b) (F a) from
          ⟨by simp only [B]; nlinarith [hs.2], by simp only [B]; nlinarith [hs.1]⟩)
        refine ⟨(v - a) / (b - a), ⟨div_nonneg (by linarith [hv.1]) (by linarith),
          (div_le_one (by linarith)).2 (by linarith [hv.2])⟩, ?_⟩
        simp only [A, div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne'), add_sub_cancel, ← e, hu v hv]
  have hBi : InjOn (fun s => γ (B s)) (Icc 0 1) := fun s hs t ht h => by
    obtain ⟨k, hk⟩ := hi _ _ h
    have hk' : (t - s) * (F b - F a) = k := by simp only [B] at hk; linarith
    have h1 : |(k : ℝ)| < 1 := by
      rw [← hk', abs_mul]
      have : |t - s| ≤ 1 := abs_le.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
      nlinarith [abs_nonneg (t - s), abs_nonneg (F b - F a)]
    have hk0 : k = 0 := by
      rwa [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h1
    rw [hk0, Int.cast_zero] at hk'
    linarith [(mul_eq_zero.1 hk').resolve_right hne]
  obtain ⟨r, g, hg⟩ := exists_intervalReparam (γ := fun s => σ (A s)) (γ' := fun s => γ (B s))
    (hσ.comp (contDiff_const.add (contDiff_id.mul contDiff_const)))
    (hγ.comp (contDiff_const.add (contDiff_id.mul contDiff_const)))
    (fun s hs => by
      rw [(hAd hσ a (b - a) s).deriv]
      exact smul_ne_zero (sub_ne_zero.2 hab.ne') (hσd _ (hAI s hs)))
    (fun s _ => by rw [(hAd hγ (F a) (F b - F a) s).deriv]; exact smul_ne_zero hne (hd _))
    hBi him
  have hr : r = false := by
    cases r
    · rfl
    · have h0 := hg 0 (left_mem_Icc.2 zero_le_one)
      simp only [if_true, sub_zero, g.map_zero, A, B, one_mul, zero_mul, add_zero,
        add_sub_cancel] at h0
      rw [hu a (left_mem_Icc.2 hab.le)] at h0
      exact absurd (hσi (right_mem_Icc.2 hab.le) (left_mem_Icc.2 hab.le) h0) hab.ne'
  subst hr
  have hτd : ∀ u, HasDerivAt (fun u => B (g.toFun ((u - a) / (b - a))))
      (deriv g.toFun ((u - a) / (b - a)) / (b - a) * (F b - F a)) u := fun u => by
    have h1 : HasDerivAt (fun u => (u - a) / (b - a)) (1 / (b - a)) u :=
      ((hasDerivAt_id u).sub_const a).div_const _
    simpa [B, div_eq_mul_inv] using
      ((((g.smooth.differentiable (by simp) _).hasDerivAt.comp u h1).mul_const
        (F b - F a)).const_add (F a))
  refine ⟨fun u => B (g.toFun ((u - a) / (b - a))), contDiff_const.add ((g.smooth.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul contDiff_const), ?_, fun u hu' => ?_, ?_⟩
  · rcases hne.lt_or_gt with h | h
    · exact .inr fun u => (hτd u).deriv ▸
        mul_neg_of_pos_of_neg (div_pos (g.deriv_pos _) (by linarith)) h
    · exact .inl fun u => (hτd u).deriv ▸ mul_pos (div_pos (g.deriv_pos _) (by linarith)) h
  · have hs : (u - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hu'.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hu'.2])⟩
    refine ((hg _ hs).symm.trans ?_)
    simp [A, div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]
  · simpa [B, div_self (sub_ne_zero.2 hab.ne'), g.map_zero, g.map_one] using hlen

/-- An embedded arc in the part of a closed curve between the parameters `x` and `y < x + 1`, with
its end at the parameter `y`, follows the curve in an increasing parameter. -/
theorem exists_increasing_param {γ σ : ℝ → E3} (hγ : ContDiff ℝ ∞ γ) (hp : Periodic γ 1)
    (hd : ∀ t, deriv γ t ≠ 0) (hi : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k)
    (hσ : ContDiff ℝ ∞ σ) {a b : ℝ} (hab : a < b) (hσd : ∀ u ∈ Icc a b, deriv σ u ≠ 0)
    (hσi : InjOn σ (Icc a b)) {x y : ℝ} (hyx : y < x + 1) (hb : σ b = γ y)
    (hmem : ∀ u ∈ Ico a b, σ u ∈ γ '' Ioo x y) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ u, 0 < deriv ρ u) ∧ ρ b = y ∧ x < ρ a ∧
      ∀ u ∈ Icc a b, γ (ρ u) = σ u := by
  have hI : ∀ u ∈ Icc a b, σ u ∈ range γ := fun u hu => by
    rcases hu.2.eq_or_lt with rfl | h
    · exact ⟨y, hb.symm⟩
    · exact image_subset_range _ _ (hmem u ⟨hu.1, h⟩)
  obtain ⟨τ, hτ, hsign, hτσ, hlen⟩ := exists_param_of_mem_range hγ hp hd hi hσ hab hσd hσi hI
  obtain ⟨k, hk⟩ := hi _ _ ((hτσ b (right_mem_Icc.2 hab.le)).trans hb)
  set ρ : ℝ → ℝ := fun u => τ u + k
  have hρσ : ∀ u ∈ Icc a b, γ (ρ u) = σ u := fun u hu => by
    rw [← hτσ u hu]
    simpa [ρ] using hp.int_mul k (τ u)
  have hρb : ρ b = y := hk.symm
  have hρd : ∀ u, deriv ρ u = deriv τ u := fun u => deriv_add_const _
  have hlen' : |y - ρ a| < 1 := by simpa [← hρb, ρ] using hlen
  -- a parameter of a point before the end
  have hshift : ∀ u ∈ Ico a b, ∃ n : ℤ, ρ u + n ∈ Ioo x y := fun u hu => by
    obtain ⟨t, ht, e⟩ := hmem u hu
    obtain ⟨n, hn⟩ := hi _ _ ((hρσ u ⟨hu.1, hu.2.le⟩).trans e.symm)
    exact ⟨n, hn ▸ ht⟩
  rcases hsign with hpos | hneg
  · refine ⟨ρ, hτ.add contDiff_const, fun u => by rw [hρd]; exact hpos u, hρb, ?_, hρσ⟩
    obtain ⟨n, h0, h1⟩ := hshift a (left_mem_Ico.2 hab)
    have hlt : ρ a < y := by simpa [← hρb, ρ] using strictMono_of_deriv_pos hpos hab
    obtain ⟨e0, e1⟩ := abs_lt.1 hlen'
    have hn0 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
    have hn1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    rw [show n = 0 by omega, Int.cast_zero, add_zero] at h0
    exact h0
  · -- a decreasing parameter would leave the part from the wrong side
    exfalso
    have hlt : y < ρ a := by simpa [← hρb, ρ] using strictAnti_of_deriv_neg hneg hab
    obtain ⟨v, hv0, hv1⟩ := exists_between (lt_min hlt hyx)
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hv1
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc' hab.le
      (hτ.continuous.add continuous_const).continuousOn
      (show v ∈ Icc (ρ b) (ρ a) from ⟨hρb.le.trans hv0.le, h1.le⟩)
    replace e : ρ u = v := e
    have hub : u ≠ b := fun e' => hv0.ne' (by rw [← e, e', hρb])
    obtain ⟨n, h0, h0'⟩ := hshift u ⟨hu.1, lt_of_le_of_ne hu.2 hub⟩
    rw [e] at h0 h0'
    obtain ⟨e0, e1⟩ := abs_lt.1 hlen'
    have hn0 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
    have hn1 : n < 0 := by exact_mod_cast (show (n : ℝ) < 0 by linarith)
    omega

/-- An increasing smooth function that rises by less than one on `[0, a]`, `a < 1`, is there a
change of parameter of the circle. -/
theorem CircleReparam.exists_eqOn {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ t, 0 < deriv f t)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) (hlt : f a < f 0 + 1) :
    ∃ θ : CircleReparam, EqOn θ.toFun f (Icc 0 a) := by
  have hshift : ∀ t, HasDerivAt (fun t => f (t - 1) + 1) (deriv f (t - 1)) t := fun t => by
    simpa using ((hf.differentiable (by simp) _).hasDerivAt.comp_sub_const t 1).add_const (1 : ℝ)
  have hfs : ContDiff ℝ ∞ fun t => f (t - 1) + 1 :=
    (hf.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  obtain ⟨h, hh, hha, hh1, hhpos⟩ := exists_increasing_germs (f := f) (g := fun t => f (t - 1) + 1)
    ha' isOpen_univ (mem_univ a) hf.contDiffOn isOpen_univ (mem_univ 1) hfs.contDiffOn (hf' a)
    (by rw [(hshift 1).deriv]; exact hf' _) (by simpa using hlt)
  set k : ℝ → ℝ := fun t => if t ≤ a then f t else h t
  have hk : ContDiff ℝ ∞ k := contDiff_ite_le hf hh hha.symm
  have hk0 : k =ᶠ[𝓝 0] f := by
    filter_upwards [Iio_mem_nhds ha] with t ht
    simp [k, (show t ≤ a from le_of_lt ht)]
  have hk1 : k =ᶠ[𝓝 1] fun t => f (t - 1) + 1 := by
    filter_upwards [Ioi_mem_nhds ha', hh1] with t ht ht'
    simp [k, not_le.2 (show a < t from ht), ht']
  have hjoin : ∀ᶠ t in 𝓝 (0 : ℝ), k (t + 1) - (t + 1) = k t - t := by
    have h1 : Tendsto (fun t : ℝ => t + 1) (𝓝 0) (𝓝 1) := by
      simpa using (continuous_id.add continuous_const).tendsto (0 : ℝ) (f := fun t : ℝ => t + 1)
    filter_upwards [hk0, h1.eventually hk1] with t e0 e1
    rw [e0, e1]
    ring_nf
  set p := periodicContinuation one_pos fun t => k t - t
  have hp : ContDiff ℝ ∞ p := contDiff_periodicContinuation one_pos (hk.sub contDiff_id) hjoin
  have hper : Periodic p 1 := periodicContinuation_periodic one_pos _
  refine ⟨⟨fun t => t + p t, contDiff_id.add hp, fun t => ?_, fun t => by
    rw [hper t]; ring⟩, fun t ht => ?_⟩
  · rw [((hasDerivAt_id' t).fun_add (hp.differentiable (by simp) t).hasDerivAt).deriv]
    obtain ⟨u, hu, e⟩ := (show Periodic (deriv p) 1 from fun u => by
      rw [← deriv_comp_add_const]
      exact congrArg (fun q => deriv q u) (funext hper)).exists_mem_Ico₀ one_pos t
    rw [e, (periodicContinuation_eventuallyEq one_pos hjoin hu).deriv_eq,
      ((hk.differentiable (by simp) u).hasDerivAt.fun_sub (hasDerivAt_id' u)).deriv]
    have : 0 < deriv k u := by
      rcases lt_or_ge u a with hua | hua
      · have : k =ᶠ[𝓝 u] f := by
          filter_upwards [Iio_mem_nhds hua] with s hs
          simp [k, (show s ≤ a from le_of_lt hs)]
        rw [this.deriv_eq]
        exact hf' u
      · have : k =ᶠ[𝓝 u] h := by
          rcases hua.eq_or_lt with rfl | hlt'
          · filter_upwards [hha] with s hs
            simp only [k]
            split_ifs
            exacts [hs.symm, rfl]
          · filter_upwards [Ioi_mem_nhds hlt'] with s hs
            simp [k, not_le.2 (show a < s from hs)]
        rw [this.deriv_eq]
        exact hhpos u ⟨hua, hu.2.le⟩
    linarith
  · show t + p t = f t
    rw [show p t = k t - t from periodicContinuation_eq one_pos _ ⟨ht.1, by linarith [ht.2]⟩]
    simp [k, ht.2]

/-- Framed links whose corresponding components have the same points, with framings whose
combinations with non-negative weights are transversal to the components, are isotopic component
by component once the components that run the other way are reversed. -/
theorem SpatialFramedLink.exists_isIsotopicVia_of_range_eq_of_ne_smul {F G : SpatialFramedLink}
    (e : Fin F.numComponents ≃ Fin G.numComponents)
    (hc : ∀ k, range (F.curve k) ⊆ range (G.curve (e k)))
    (hv : ∀ k s t, F.curve k s = G.curve (e k) t → ∀ u ∈ Icc (0 : ℝ) 1, ∀ d : ℝ,
      (1 - u) • F.framing k s + u • G.framing (e k) t ≠ d • deriv (G.curve (e k)) t) :
    ∃ r : Fin F.numComponents → Bool, (F.reverseComponents r).IsIsotopicVia G e ∧
      ∀ k, ∃ g : CircleReparam,
        ∀ t, F.curve k (if r k then -t else t) = G.curve (e k) (g.toFun t) := by
  choose r g hg using fun k => exists_circleReparam (F.smooth k) (G.smooth (e k)) (F.periodic k)
    (G.periodic (e k)) (F.deriv_ne_zero k) (G.deriv_ne_zero (e k))
    (fun s t h => (F.eq_imp k k s t h).2) (fun s t h => (G.eq_imp _ _ s t h).2) (hc k)
  set R := F.reverseComponents r
  have hR : ∀ (k : Fin F.numComponents) (t : ℝ),
      R.curve k t = F.curve k (if r k then -t else t) ∧
        R.framing k t = F.framing k (if r k then -t else t) := fun k t => by
    show (if r k then F.curve k (-t) else F.curve k t) = _ ∧
      (if r k then F.framing k (-t) else F.framing k t) = _
    cases r k <;> simp
  refine ⟨r, ⟨.refl, g, fun (k : Fin F.numComponents) t => ?_,
    fun (k : Fin F.numComponents) => ?_⟩, fun k => ⟨g k, hg k⟩⟩
  · exact ((hR k t).1.trans (hg k t))
  set v : ℝ → E3 := R.framing k
  set w : ℝ → E3 := fun t => G.framing (e k) ((g k).toFun t)
  have hRG : ∀ t, G.curve (e k) ((g k).toFun t) = R.curve k t := fun t =>
    ((hR k t).1.trans (hg k t)).symm
  have hvf : IsFraming (R.curve k) v := R.isFraming k
  have hws : ContDiff ℝ ∞ w := (G.isFraming (e k)).smooth.comp (g k).smooth
  have hd : ∀ t,
      deriv (R.curve k) t = deriv (g k).toFun t • deriv (G.curve (e k)) ((g k).toFun t) :=
    fun t => by
      rw [← funext hRG]
      exact (((G.smooth (e k)).differentiable (by simp) _).hasDerivAt.scomp t
        ((g k).differentiable t).hasDerivAt).deriv
  have hrefl : (fun t => fderiv ℝ (AmbientIsotopy.refl.toFun 1) (R.curve k t) (R.framing k t)) =
      v := by
    funext t
    simp [AmbientIsotopy.refl, v]
  show AreFramingsHomotopic (fun t => G.curve (e k) ((g k).toFun t))
    (fun t => fderiv ℝ (AmbientIsotopy.refl.toFun 1) (R.curve k t) (R.framing k t)) w
  rw [hrefl, funext hRG]
  refine ⟨fun u t => (1 - Real.smoothTransition u) • v t + Real.smoothTransition u • w t,
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
      (hvf.smooth.comp contDiff_snd)).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).smul (hws.comp contDiff_snd)),
    fun u => ⟨(hvf.smooth.const_smul _).add (hws.const_smul _), fun t => ?_, fun t d he => ?_⟩,
    funext fun t => by simp, funext fun t => by simp⟩
  · simp only [w, (g k).map_add_one, hvf.periodic t, (G.isFraming (e k)).periodic _]
  · refine hv k _ _ (hg k t) (Real.smoothTransition u)
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
      (d * deriv (g k).toFun t) ?_
    rw [mul_smul, ← hd, ← (hR k t).2]
    exact he

/-- Framed links whose corresponding components have the same points, with framings whose
combinations with non-negative weights are transversal to the components, are isotopic up to
directions. -/
theorem SpatialFramedLink.isIsotopicUnoriented_of_range_eq_of_ne_smul {F G : SpatialFramedLink}
    (e : Fin F.numComponents ≃ Fin G.numComponents)
    (hc : ∀ k, range (F.curve k) ⊆ range (G.curve (e k)))
    (hv : ∀ k s t, F.curve k s = G.curve (e k) t → ∀ u ∈ Icc (0 : ℝ) 1, ∀ d : ℝ,
      (1 - u) • F.framing k s + u • G.framing (e k) t ≠ d • deriv (G.curve (e k)) t) :
    F.IsIsotopicUnoriented G :=
  let ⟨r, h, _⟩ := exists_isIsotopicVia_of_range_eq_of_ne_smul e hc hv
  ⟨r, e, h⟩

/-- An embedded closed curve that is another one in a new parameter, reversed when `rv` holds, has
at common points velocities whose ratio is negative exactly when it is reversed. -/
theorem exists_deriv_eq_smul_of_reparam {γ γ' : ℝ → E3} (hγ' : Differentiable ℝ γ')
    (hp : Periodic γ' 1)
    (hi : ∀ s t, γ' s = γ' t → ∃ k : ℤ, t = s + k) {rv : Bool} {g : CircleReparam}
    (h : ∀ x, γ (if rv then -x else x) = γ' (g.toFun x)) {t s : ℝ} (hts : γ t = γ' s) :
    ∃ c : ℝ, c ≠ 0 ∧ (c < 0 ↔ rv = true) ∧ deriv γ' s = c • deriv γ t := by
  obtain ⟨x, hx⟩ : ∃ x, x = if rv then -t else t := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := hi s (g.toFun x) (hts.symm.trans (by rw [← h, hx]; cases rv <;> simp))
  have hper : deriv γ' (g.toFun x) = deriv γ' s := by
    have e := deriv_comp_add_const (f := γ') (a := (k : ℝ)) (x := s)
    rw [hk, ← e]
    exact congrArg (fun f => deriv f s) (funext fun u => by simpa using (hp.int_mul k) u)
  have hd : deriv (fun y => γ (if rv then -y else y)) x = deriv g.toFun x • deriv γ' s := by
    rw [show (fun y => γ (if rv then -y else y)) = fun y => γ' (g.toFun y) from funext h, ← hper]
    exact ((hγ' _).hasDerivAt.scomp x (g.differentiable x).hasDerivAt).deriv
  have hg := inv_pos.2 (g.deriv_pos x)
  cases rv
  · refine ⟨(deriv g.toFun x)⁻¹, hg.ne', iff_of_false (not_lt.2 hg.le) (by simp), ?_⟩
    simp only [Bool.false_eq_true, if_false] at hx hd
    rw [← hx, hd, inv_smul_smul₀ (g.deriv_pos x).ne']
  · refine ⟨-(deriv g.toFun x)⁻¹, (neg_lt_zero.2 hg).ne, iff_of_true (neg_lt_zero.2 hg) rfl, ?_⟩
    simp only [if_true, deriv_comp_neg] at hx hd
    rw [show t = -x by linarith, neg_smul, ← smul_neg, hd, inv_smul_smul₀ (g.deriv_pos x).ne']

/-- A monotone smooth function that moves by less than one on `[0, a]`, `a < 1`, is there a map of
degree one or minus one of the circle onto itself without critical points. -/
theorem exists_degreeOne_eqOn {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsign : (∀ t, 0 < deriv f t) ∨ ∀ t, deriv f t < 0) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hlt : |f a - f 0| < 1) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t, deriv σ t ≠ 0) ∧ Surjective σ ∧
      (∀ s t, (∃ n : ℤ, σ t = σ s + n) ↔ ∃ n : ℤ, t = s + n) ∧ EqOn σ f (Icc 0 a) := by
  obtain ⟨hl, hl'⟩ := abs_lt.1 hlt
  rcases hsign with hp | hn
  · obtain ⟨θ, hθ⟩ := CircleReparam.exists_eqOn hf hp ha ha' (by linarith)
    refine ⟨θ.toFun, θ.smooth, fun t => (θ.deriv_pos t).ne', θ.surjective, fun s t =>
      ⟨fun ⟨n, h⟩ => ⟨n, θ.strictMono.injective (h.trans (θ.map_add_int s n).symm)⟩, ?_⟩, hθ⟩
    rintro ⟨n, rfl⟩
    exact ⟨n, θ.map_add_int s n⟩
  · obtain ⟨θ, hθ⟩ := CircleReparam.exists_eqOn (f := fun t => -f t) hf.neg
      (fun t => by rw [deriv.fun_neg]; exact neg_pos.2 (hn t)) ha ha' (by linarith)
    refine ⟨fun t => -θ.toFun t, θ.smooth.neg,
      fun t => by rw [deriv.fun_neg]; exact neg_ne_zero.2 (θ.deriv_pos t).ne',
      fun x => (θ.surjective (-x)).imp fun t ht => by simp [ht],
      fun s t => ⟨fun ⟨n, h⟩ => ⟨-n, θ.strictMono.injective ?_⟩, ?_⟩,
      fun t ht => by simp [hθ ht]⟩
    · rw [θ.map_add_int]
      push_cast
      linarith
    · rintro ⟨n, rfl⟩
      exact ⟨-n, by simp only [θ.map_add_int]; push_cast; ring⟩

/-- The parameters modulo one not reached by a segment of less than one period fill an interval
that misses the inner part of the segment. -/
theorem exists_rest_interval {τ : ℝ → ℝ} (hc : Continuous τ)
    (hsign : (∀ t, 0 < deriv τ t) ∨ ∀ t, deriv τ t < 0) {Y : ℝ} (hY : 0 < Y)
    (hlt : |τ Y - τ (-Y)| < 1) :
    ∃ p q : ℝ, (∀ t, (∃ n : ℤ, t + (n : ℝ) ∈ Icc p q) ∨
        ∃ n : ℤ, ∃ y ∈ Icc (-Y) Y, τ y = t + (n : ℝ)) ∧
      ∀ y ∈ Ioo (-Y) Y, ∀ n : ℤ, τ y + (n : ℝ) ∉ Icc p q := by
  set lo := min (τ (-Y)) (τ Y)
  set hi := max (τ (-Y)) (τ Y)
  have hspan : hi < lo + 1 := by
    obtain ⟨e0, e1⟩ := abs_lt.1 hlt
    rcases le_total (τ (-Y)) (τ Y) with h | h <;> simp [hi, lo, h] <;> linarith
  refine ⟨hi, lo + 1, fun t => ?_, fun y hy n hn => ?_⟩
  · have h0 := Int.floor_le (t - lo)
    have h1 := Int.lt_floor_add_one (t - lo)
    set n : ℤ := -⌊t - lo⌋ with hn
    have hm : lo ≤ t + n ∧ t + n < lo + 1 := by simp [hn]; constructor <;> linarith
    rcases le_or_gt hi (t + n) with h | h
    · exact .inl ⟨n, h, hm.2.le⟩
    · refine .inr ⟨n, ?_⟩
      obtain ⟨y, hy, e⟩ := intermediate_value_uIcc hc.continuousOn
        (show t + n ∈ uIcc (τ (-Y)) (τ Y) from ⟨hm.1, h.le⟩)
      exact ⟨y, by rwa [uIcc_of_le (by linarith)] at hy, e⟩
  · have hy' : lo < τ y ∧ τ y < hi := by
      rcases hsign with h | h
      · have := strictMono_of_deriv_pos h
        exact ⟨(min_le_left _ _).trans_lt (this hy.1), (this hy.2).trans_le (le_max_right _ _)⟩
      · have := strictAnti_of_deriv_neg h
        exact ⟨(min_le_right _ _).trans_lt (this hy.2), (this hy.1).trans_le (le_max_left _ _)⟩
    have h0 : (0 : ℝ) < n := by linarith [hn.1]
    have h1 : (n : ℝ) < 1 := by linarith [hn.2]
    have h0' : 0 < n := Int.cast_pos.1 h0
    have h1' : n < 1 := by exact_mod_cast h1
    omega

/-- Framed links whose corresponding components have the same points, with framings that differ
by positive factors, are isotopic component by component once the components that run the other
way are reversed. -/
theorem SpatialFramedLink.exists_isIsotopicVia_of_range_eq {F G : SpatialFramedLink}
    (e : Fin F.numComponents ≃ Fin G.numComponents)
    (hc : ∀ k, range (F.curve k) ⊆ range (G.curve (e k)))
    (hv : ∀ k s t, F.curve k s = G.curve (e k) t →
      ∃ c : ℝ, 0 < c ∧ G.framing (e k) t = c • F.framing k s) :
    ∃ r : Fin F.numComponents → Bool, (F.reverseComponents r).IsIsotopicVia G e ∧
      ∀ k, ∃ g : CircleReparam,
        ∀ t, F.curve k (if r k then -t else t) = G.curve (e k) (g.toFun t) :=
  exists_isIsotopicVia_of_range_eq_of_ne_smul e hc fun k s t h u hu d he => by
    obtain ⟨c, hc, hcv⟩ := hv k s t h
    have hne : 1 - u + u * c ≠ 0 := by
      rcases hu.2.lt_or_eq with h | h
      · nlinarith [mul_nonneg hu.1 hc.le]
      · rw [h]; simpa using hc.ne'
    refine (G.isFraming (e k)).ne_smul_deriv t (c * ((1 - u + u * c)⁻¹ * d)) ?_
    rw [mul_smul, mul_smul, ← he, hcv, smul_smul u, ← add_smul, inv_smul_smul₀ hne]

/-- Framed links whose corresponding components have the same points, with framings that differ
by positive factors, are isotopic up to directions. -/
theorem SpatialFramedLink.isIsotopicUnoriented_of_range_eq {F G : SpatialFramedLink}
    (e : Fin F.numComponents ≃ Fin G.numComponents)
    (hc : ∀ k, range (F.curve k) ⊆ range (G.curve (e k)))
    (hv : ∀ k s t, F.curve k s = G.curve (e k) t →
      ∃ c : ℝ, 0 < c ∧ G.framing (e k) t = c • F.framing k s) :
    F.IsIsotopicUnoriented G :=
  let ⟨r, h, _⟩ := exists_isIsotopicVia_of_range_eq e hc hv
  ⟨r, e, h⟩

end Canon

end
