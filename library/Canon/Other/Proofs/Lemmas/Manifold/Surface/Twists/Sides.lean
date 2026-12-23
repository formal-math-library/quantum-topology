import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height

/-!
# The two sides of a curve

The sides of a curve in a band are connected. A curve which separates an open set has them in
different parts, so it is crossed an even number of times by every transverse curve of the set.

## Main results

* `Canon.even_ncard_inter_of_sides`, `Canon.isPreconnected_diff_of_odd`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- A two-valued function of period one which is locally constant off a closed discrete set and
changes at every point of the set has an even number of such points in a period. -/
theorem even_ncard_of_flips {S : Set ℝ} {p : ℝ → Bool} (hper : Periodic p 1) {a : ℝ} (ha : a ∉ S)
    (ha' : a + 1 ∉ S) (hfin : (S ∩ Icc a (a + 1)).Finite)
    (hconst : ∀ t ∉ S, ∀ᶠ u in 𝓝 t, p u = p t)
    (hflip : ∀ t ∈ S, ∃ b : Bool, (∀ᶠ u in 𝓝[<] t, p u = b) ∧ ∀ᶠ u in 𝓝[>] t, p u = !b) :
    Even (S ∩ Icc a (a + 1)).ncard := by
  have hgap : ∀ x y, x ≤ y → (∀ u ∈ Icc x y, u ∉ S) → p x = p y := fun x y hxy h =>
    isPreconnected_Icc.constant (fun u hu => (continuousAt_const.congr
      ((hconst u (h u hu)).mono fun _ hv => hv.symm)).continuousWithinAt)
      (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy)
  suffices h : ∀ n b, a ≤ b → b ≤ a + 1 → b ∉ S → (S ∩ Icc a b).ncard = n →
      (p b = p a ↔ Even n) from
    (h _ _ (by linarith) le_rfl ha' rfl).1 (hper a)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b hab hb1 hb hn
    have hfb : (S ∩ Icc a b).Finite :=
      hfin.subset (inter_subset_inter_right _ (Icc_subset_Icc_right hb1))
    rcases (S ∩ Icc a b).eq_empty_or_nonempty with he | hne
    · rw [he, ncard_empty] at hn
      rw [← hn, ← hgap a b hab fun u hu hS => (he ▸ ⟨hS, hu⟩ : u ∈ (∅ : Set ℝ))]
      simp
    · obtain ⟨m, hm, hmax⟩ := hfb.exists_maximalFor id _ hne
      have hmax' : ∀ u ∈ S ∩ Icc a b, u ≤ m := fun u hu =>
        le_of_not_gt fun h => not_le.2 h (hmax hu h.le)
      obtain ⟨c, hcb, hca⟩ : ∃ c : Bool, (∀ᶠ u in 𝓝[<] m, p u = c) ∧ ∀ᶠ u in 𝓝[>] m, p u = !c :=
        hflip m hm.1
      have hma : a < m := lt_of_le_of_ne hm.2.1 fun h => ha (h ▸ hm.1)
      have hmb : m < b := lt_of_le_of_ne hm.2.2 fun h => hb (h ▸ hm.1)
      have hclose : ∀ᶠ u in 𝓝 m, u ∉ (S ∩ Icc a b) \ {m} :=
        (hfb.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 hclose
      have hr' : ∀ u, |u - m| < r → u ∈ S ∩ Icc a b → u = m := fun u h hu =>
        by_contra fun hne' => hrb (show dist u m < r from h) ⟨hu, hne'⟩
      obtain ⟨x, hxc, hxl, hxm⟩ := (hcb.and (Ioo_mem_nhdsLT (show max (m - r) a < m from
        max_lt (by linarith) hma))).exists
      obtain ⟨hxr, hxa⟩ := max_lt_iff.1 hxl
      obtain ⟨y, hyc, hym, hyb⟩ := (hca.and (Ioo_mem_nhdsGT hmb)).exists
      have hxS : x ∉ S := fun h => hxm.ne (hr' x (by rw [abs_lt]; constructor <;> linarith)
        ⟨h, hxa.le, by linarith⟩)
      have hy : p b = !c := by
        rw [← hyc]
        exact (hgap y b hyb.le fun u hu hS =>
          absurd (hmax' u ⟨hS, by linarith [hu.1], hu.2⟩) (by linarith [hu.1])).symm
      have hset : S ∩ Icc a x = (S ∩ Icc a b) \ {m} := by
        ext u
        refine ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂, by linarith⟩, fun h => by
          rw [mem_singleton_iff] at h; linarith⟩, fun ⟨⟨h₁, h₂, h₃⟩, hum⟩ => ⟨h₁, h₂, ?_⟩⟩
        by_contra hux
        refine hum (hr' u ?_ ⟨h₁, h₂, h₃⟩)
        have := hmax' u ⟨h₁, h₂, h₃⟩
        rw [abs_lt]
        constructor <;> linarith
      have hcard : (S ∩ Icc a x).ncard + 1 = n := by
        rw [hset, ncard_sdiff_singleton_of_mem hm, hn]
        have : 0 < n := hn ▸ (ncard_pos hfb).2 hne
        omega
      have hrec := ih _ (by omega) x hxa.le (by linarith) hxS rfl
      rw [← hcard, Nat.even_add_one, ← hrec, hy, hxc]
      cases c <;> cases p a <;> simp

variable {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {U : Set F}

omit [IsManifold (𝓡 2) ∞ F] in
/-- If the sides of some circles lie in two disjoint open sets, the positive ones in the first,
and a transverse curve is in these sets off the circles, then it crosses them an even number of
times. -/
theorem even_ncard_inter_of_sides {ι : Type*} [Finite ι] {γ : ι → SimpleClosedCurve (𝓡 2) F}
    {e : ι → ℝ × ℝ → F} (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hcore : ∀ i t, e i (t, 0) = γ i t)
    {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) {a b : Set F} (ha : IsOpen a) (hb : IsOpen b)
    (hab : Disjoint a b) (hpos : ∀ i, e i '' (univ ×ˢ Ioo 0 (δ i)) ⊆ a)
    (hneg : ∀ i, e i '' (univ ×ˢ Ioo (-δ i) 0) ⊆ b) {g : SimpleClosedCurve (𝓡 2) F}
    (hoff : Disjoint (a ∪ b) (⋃ i, (γ i).range))
    (hg : g.range \ ⋃ i, (γ i).range ⊆ a ∪ b) (ht : ∀ i, (γ i).IsTransverse g) :
    Even ((⋃ i, (γ i).range) ∩ g.range).ncard := by
  classical
  have hr0 : ∀ i, ((he i).parallel 0).range = (γ i).range := fun i =>
    congrArg range (funext (hcore i))
  have ht0 : ∀ i, ((he i).parallel 0).IsTransverse g := fun i s t hst => by
    have hγ0 : (γ i).toFun = ((he i).parallel 0).toFun := (funext (hcore i)).symm
    have hv : ((he i).parallel 0).velocity s = (γ i).velocity s := by
      rw [SimpleClosedCurve.velocity, ← hγ0, SimpleClosedCurve.velocity]
    rw [hv]
    exact ht i s t (by rw [hγ0]; exact hst)
  have hcl : IsClosed (⋃ i, (γ i).range) := isClosed_iUnion_of_finite fun i => by
    rw [SimpleClosedCurve.range, ← (γ i).periodic.image_Icc one_pos 0]
    exact (isCompact_Icc.image (γ i).contMDiff_toFun.continuous).isClosed
  set p : ℝ → Bool := fun t => decide (g t ∈ a) with hp
  set Z := g.toFun ⁻¹' ⋃ i, (γ i).range with hZ
  have hper : ∀ t, g (t + 1) = g t := g.periodic
  have hcol : ∀ t ∉ Z, ∀ᶠ s in 𝓝 t, p s = p t := fun t ht' => by
    rcases hg ⟨⟨t, rfl⟩, ht'⟩ with h | h
    · filter_upwards [g.contMDiff_toFun.continuous.continuousAt.eventually (ha.mem_nhds h)]
        with s hs
      simp [hp, h, show g s ∈ a from hs]
    · filter_upwards [g.contMDiff_toFun.continuous.continuousAt.eventually (hb.mem_nhds h)]
        with s hs
      simp [hp, disjoint_right.1 hab h, disjoint_right.1 hab (show g s ∈ b from hs)]
  -- near a crossing the curve is on the positive side just where the height is positive
  have hloc : ∀ t ∈ Z, ∃ d ≠ 0, ∀ᶠ s in 𝓝[≠] t,
      (0 < d * (s - t) → g s ∈ a) ∧ (d * (s - t) < 0 → g s ∈ b) := by
    intro t ht'
    obtain ⟨i, hi⟩ := mem_iUnion.1 (show g t ∈ ⋃ i, (γ i).range from ht')
    obtain ⟨⟨q, hq⟩, hy0⟩ := (he i).mem_range_parallel_iff.1 (hr0 i ▸ hi)
    set y := fun t => bandHeight (e i) (g t)
    have hd := (((he i).contDiffAt_height_comp g ⟨q, hq⟩).differentiableAt (by simp)).hasDerivAt
    have hne : deriv y t ≠ 0 := ((he i).isTransverse_parallel_iff g 0).1 (ht0 i) t ⟨q, hq⟩ hy0
    have hin : ∀ᶠ s in 𝓝 t, g s ∈ range (e i) ∧ |y s| < δ i :=
      (g.contMDiff_toFun.continuous.continuousAt.eventually
        ((he i).isOpen_range.mem_nhds ⟨q, hq⟩)).and
        (((he i).contDiffAt_height_comp g ⟨q, hq⟩).continuousAt.abs.eventually
          (gt_mem_nhds (by change |y t| < δ i; simp only [y, hy0, abs_zero]; exact hδ i)))
    refine ⟨deriv y t, hne, ?_⟩
    filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hd).const_mul (deriv y t)).eventually
      (lt_mem_nhds (mul_self_pos.2 hne)), self_mem_nhdsWithin, nhdsWithin_le_nhds hin]
      with s hs hst hs'
    rw [slope_def_field, show bandHeight (e i) (g t) = 0 from hy0, sub_zero] at hs
    have h2 : 0 < deriv y t * (s - t) * y s := by
      calc (0 : ℝ) < deriv y t * (y s / (s - t)) * (s - t) ^ 2 :=
            mul_pos hs (sq_pos_of_ne_zero (sub_ne_zero.2 hst))
        _ = deriv y t * (s - t) * y s := by
          field_simp [sub_ne_zero.2 hst]
    obtain ⟨⟨r, hr⟩, habs⟩ := hs'
    have hys : y s = r.2 := by simp [y, ← hr, (he i).bandHeight_apply]
    refine ⟨fun h => hpos i ⟨r, ⟨trivial, hys ▸ ?_, hys ▸ (abs_lt.1 habs).2⟩, hr⟩,
      fun h => hneg i ⟨r, ⟨trivial, hys ▸ (abs_lt.1 habs).1, hys ▸ ?_⟩, hr⟩⟩
    · exact pos_of_mul_pos_right h2 h.le
    · exact neg_of_mul_pos_right h2 h.le
  have hnb : ∀ {x}, x ∈ b → x ∉ a := fun h => disjoint_right.1 hab h
  have hflip : ∀ t ∈ Z, ∃ c : Bool, (∀ᶠ s in 𝓝[<] t, p s = c) ∧ ∀ᶠ s in 𝓝[>] t, p s = !c := by
    intro t ht'
    obtain ⟨d, hd, hs⟩ := hloc t ht'
    refine ⟨decide (d < 0), ?_, ?_⟩
    · filter_upwards [nhdsWithin_mono t (fun s (hs : s < t) => hs.ne) hs, self_mem_nhdsWithin]
        with s hs hlt
      have hst : s - t < 0 := sub_neg.2 hlt
      rcases hd.lt_or_gt with h | h
      · simp [hp, h, hs.1 (mul_pos_of_neg_of_neg h hst)]
      · simp [hp, h.le, hnb (hs.2 (mul_neg_of_pos_of_neg h hst))]
    · filter_upwards [nhdsWithin_mono t (fun s (hs : t < s) => hs.ne') hs, self_mem_nhdsWithin]
        with s hs hlt
      have hst : 0 < s - t := sub_pos.2 hlt
      rcases hd.lt_or_gt with h | h
      · simp [hp, h, hnb (hs.2 (mul_neg_of_neg_of_pos h hst))]
      · simp [hp, h.le, hs.1 (mul_pos h hst)]
  have hdisc : ∀ t ∈ Z, ∀ᶠ s in 𝓝[≠] t, s ∉ Z := fun t ht' => by
    obtain ⟨d, hd, hs⟩ := hloc t ht'
    filter_upwards [hs, self_mem_nhdsWithin] with s hs hst hsZ
    refine disjoint_left.1 hoff ?_ hsZ
    rcases (mul_ne_zero hd (sub_ne_zero.2 hst)).lt_or_gt with h | h
    exacts [.inr (hs.2 h), .inl (hs.1 h)]
  have hfinI : ∀ a' b', (Z ∩ Icc a' b').Finite := fun a' b' => by
    refine (isCompact_Icc.inter_left (hcl.preimage g.contMDiff_toFun.continuous)).finite
      ⟨discreteTopology_subtype_iff.2 fun t ht' => ?_⟩
    rw [← disjoint_iff, disjoint_principal_right]
    exact (hdisc t ht'.1).mono fun s hs hs' => hs hs'.1
  obtain ⟨a₀, ha₀I, ha₀'⟩ := (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite
    (hfinI 0 1)
  have ha₀ : a₀ ∉ Z := fun h => ha₀' ⟨h, Ioo_subset_Icc_self ha₀I⟩
  have hev := even_ncard_of_flips (p := p) (S := Z) (fun t => by simp [hp, hper]) ha₀
    (fun h => ha₀ (by change g a₀ ∈ ⋃ i, (γ i).range; rw [← hper]; exact h)) (hfinI _ _) hcol hflip
  have himg : g.toFun '' (Z ∩ Icc a₀ (a₀ + 1)) = (⋃ i, (γ i).range) ∩ g.range := by
    refine subset_antisymm (fun _ ⟨t, ht', h⟩ => h ▸ ⟨ht'.1, t, rfl⟩) fun x ⟨hx, t, hxt⟩ => ?_
    obtain ⟨s, hs, hst⟩ := g.periodic.exists_mem_Ico one_pos t a₀
    exact ⟨s, ⟨show g s ∈ ⋃ i, (γ i).range by rw [← hst, hxt]; exact hx, Ico_subset_Icc_self hs⟩,
      hst.symm.trans hxt⟩
  have hinj : InjOn g.toFun (Z ∩ Icc a₀ (a₀ + 1)) := fun s hs t ht' h => by
    obtain ⟨m, hm⟩ := g.injective_mod s t h
    have hne' : ∀ r ∈ Z ∩ Icc a₀ (a₀ + 1), a₀ < r ∧ r < a₀ + 1 := fun r hr => by
      refine ⟨lt_of_le_of_ne hr.2.1 fun h' => ha₀ (h' ▸ hr.1),
        lt_of_le_of_ne hr.2.2 fun h' => ha₀ ?_⟩
      change g a₀ ∈ ⋃ i, (γ i).range
      rw [← hper, ← h']
      exact hr.1
    have := hne' s hs
    have := hne' t ht'
    rw [int_eq_zero_of_abs_lt (m := m) (abs_lt.2 ⟨by linarith, by linarith⟩)] at hm
    simpa using hm.symm
  rw [← hinj.ncard_image, himg] at hev
  exact hev

/-- A curve crossed an odd number of times by a transverse curve of an open set does not separate
the set. -/
theorem isPreconnected_diff_of_odd (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U)
    (hc : IsPreconnected U) {γ g : SimpleClosedCurve (𝓡 2) F} (hγ : γ.range ⊆ U)
    (hg : g.range ⊆ U) (ht : γ.IsTransverse g) (hodd : Odd (γ.range ∩ g.range).ncard) :
    IsPreconnected (U \ γ.range) := by
  obtain ⟨e, he, hcore⟩ := exists_annularBand o γ
  have hr0 : (he.parallel 0).range = γ.range := congrArg range (funext hcore)
  obtain ⟨δ, hδ, -, hδU⟩ := (he.isBandOn (w := 1) one_pos).exists_image_subset hU
    fun x => hγ ⟨x, (hcore x).symm⟩
  have hcl : IsClosed γ.range := by
    rw [SimpleClosedCurve.range, ← γ.periodic.image_Icc one_pos 0]
    exact (isCompact_Icc.image γ.contMDiff_toFun.continuous).isClosed
  have hside : ∀ V : Set ℝ, V ⊆ Ioo (-δ) δ → (0 : ℝ) ∉ V →
      e '' (univ ×ˢ V) ⊆ U \ γ.range := fun V hV h0 => by
    rintro - ⟨q, ⟨-, hq⟩, rfl⟩
    refine ⟨hδU ⟨q, abs_lt.2 (hV hq), rfl⟩, fun hmem => h0 ?_⟩
    rw [← hr0] at hmem
    rwa [← (he.mem_range_parallel_iff.1 hmem).2, he.bandHeight_apply]
  have hpos := hside (Ioo 0 δ) (Ioo_subset_Ioo_left (by linarith)) (by simp)
  have hneg := hside (Ioo (-δ) 0) (Ioo_subset_Ioo_right hδ.le) (by simp)
  have hconn : ∀ V : Set ℝ, IsPreconnected V → IsPreconnected (e '' (univ ×ˢ V)) := fun V hV =>
    (isPreconnected_univ.prod hV).image e he.contMDiff.continuous.continuousOn
  intro u v hu hv hcov ⟨xu, hxu⟩ ⟨xv, hxv⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hex : ∀ {x}, x ∈ U \ γ.range → x ∈ u → x ∈ v → False := fun hx h₁ h₂ =>
    (eq_empty_iff_forall_notMem.1 hne) _ ⟨hx, h₁, h₂⟩
  have hwhich : ∀ V : Set ℝ, IsPreconnected V → e '' (univ ×ˢ V) ⊆ U \ γ.range →
      e '' (univ ×ˢ V) ⊆ u ∨ e '' (univ ×ˢ V) ⊆ v := fun V hV hsub => by
    refine or_iff_not_imp_left.2 fun hnu => ?_
    obtain ⟨x, hx, hxu'⟩ := not_subset.1 hnu
    intro y hy
    refine ((hcov (hsub hy)).resolve_left fun hyu => ?_)
    obtain ⟨z, hz, hzu, hzv⟩ := hconn V hV u v hu hv (hsub.trans hcov) ⟨y, hy, hyu⟩
      ⟨x, hx, (hcov (hsub hx)).resolve_left hxu'⟩
    exact hex (hsub hz) hzu hzv
  -- both sides in one part contradict connectedness
  have hsame : ∀ a b : Set F, IsOpen a → IsOpen b → U \ γ.range ⊆ a ∪ b →
      (∀ {x}, x ∈ U \ γ.range → x ∈ a → x ∈ b → False) → e '' (univ ×ˢ Ioo 0 δ) ⊆ a →
      e '' (univ ×ˢ Ioo (-δ) 0) ⊆ a → ∀ x, x ∈ U \ γ.range → x ∈ b → False := by
    intro a b ha hb hab hex' hp hn x hx hxb
    obtain ⟨z, hzU, hzb, hza⟩ := hc ((U \ γ.range) ∩ b) (a ∪ e '' strip δ)
      ((hU.sdiff hcl).inter hb) (ha.union ((he.isBandOn hδ).isOpen_image (isOpen_strip δ) le_rfl))
      (fun y hy => by
        by_cases hyc : y ∈ γ.range
        · obtain ⟨t, rfl⟩ := hyc
          exact .inr (.inr ⟨(t, 0), mk_zero_mem_strip hδ t, hcore t⟩)
        · exact (hab ⟨hy, hyc⟩).elim (fun h => .inr (.inl h)) fun h => .inl ⟨⟨hy, hyc⟩, h⟩)
      ⟨x, hx.1, hx, hxb⟩ ⟨_, hγ ⟨0, rfl⟩, .inr ⟨(0, 0), mk_zero_mem_strip hδ 0, hcore 0⟩⟩
    refine hex' hzb.1 (hza.elim id fun ⟨q, hq, hqz⟩ => hqz ▸ ?_) hzb.2
    rcases lt_trichotomy q.2 0 with h | h | h
    · exact hn ⟨q, ⟨trivial, (abs_lt.1 hq).1, h⟩, rfl⟩
    · refine absurd (hr0 ▸ he.mem_range_parallel_iff.2 ⟨⟨q, rfl⟩, ?_⟩) (hqz ▸ hzb.1.2)
      rw [he.bandHeight_apply, h]
    · exact hp ⟨q, ⟨trivial, h, (abs_lt.1 hq).2⟩, rfl⟩
  obtain ⟨a, b, ha, hb, hab, hexab, hP, hN⟩ : ∃ a b : Set F, IsOpen a ∧ IsOpen b ∧
      U \ γ.range ⊆ a ∪ b ∧ (∀ {x}, x ∈ U \ γ.range → x ∈ a → x ∈ b → False) ∧
      e '' (univ ×ˢ Ioo 0 δ) ⊆ a ∧ e '' (univ ×ˢ Ioo (-δ) 0) ⊆ b := by
    rcases hwhich _ isPreconnected_Ioo hpos with hp | hp <;>
      rcases hwhich _ isPreconnected_Ioo hneg with hn | hn
    · exact (hsame u v hu hv hcov hex hp hn xv hxv.1 hxv.2).elim
    · exact ⟨u, v, hu, hv, hcov, hex, hp, hn⟩
    · exact ⟨v, u, hv, hu, union_comm u v ▸ hcov, fun h h₁ h₂ => hex h h₂ h₁, hp, hn⟩
    · exact (hsame v u hv hu (union_comm u v ▸ hcov) (fun h h₁ h₂ => hex h h₂ h₁) hp hn xu hxu.1
        hxu.2).elim
  have hsub : ∀ V, IsOpen V → IsOpen (V ∩ (U \ γ.range)) := fun V hV => hV.inter (hU.sdiff hcl)
  have hev := even_ncard_inter_of_sides (ι := Unit) (γ := fun _ => γ) (e := fun _ => e)
    (fun _ => he) (fun _ => hcore) (δ := fun _ => δ) (fun _ => hδ) (hsub a ha) (hsub b hb)
    (disjoint_left.2 fun _ hxa hxb => hexab hxa.2 hxa.1 hxb.1)
    (fun _ => subset_inter hP hpos) (fun _ => subset_inter hN hneg)
    (g := g) (disjoint_left.2 fun _ hx hxγ => (hx.elim And.right And.right).2 (by simpa using hxγ))
    (fun x ⟨hxg, hxγ⟩ => (hab ⟨hg hxg, by simpa using hxγ⟩).imp
      (fun h => ⟨h, hg hxg, by simpa using hxγ⟩) fun h => ⟨h, hg hxg, by simpa using hxγ⟩)
    fun _ => ht
  rw [iUnion_const] at hev
  exact Nat.not_even_iff_odd.2 hodd hev

end Canon
