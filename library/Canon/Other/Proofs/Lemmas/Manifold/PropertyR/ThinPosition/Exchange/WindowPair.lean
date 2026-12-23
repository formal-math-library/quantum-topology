import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.RimArc
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.Window

/-!
# The windows of a high and a low disc

The arc in the level of a disc is a smooth arc of the chart plane. Two arcs of the curve on the two
sides of the level with no common end have windows that do not meet, even after a whole number of
turns; with one common end they share one window, in which the height is monotone.

## Main results

* `Canon.ThinPosition.LevelDisc.exists_chartArc`
* `Canon.ThinPosition.exists_splice_pair`, `Canon.ThinPosition.exists_splice_joined`
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon.ThinPosition

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The arc in the level of a disc, read in the chart plane from one given end to the other. -/
theorem LevelDisc.exists_chartArc {K : Knot} {r y₀ : ℝ} (D : LevelDisc K r) {R : E3 ≃ₗᵢ[ℝ] E3}
    (hy : levelHeight y₀ = r) (htarget : ∀ x ∈ Icc (-1 : ℝ) 1, D.arc x ∈ (levelChart R).target)
    {p q : ℂ} (hends : D.ends = {chartMap R (p, y₀), chartMap R (q, y₀)}) :
    ∃ (A : ℝ → ℂ) (U : Set ℝ), IsOpen U ∧ Icc (-1) 1 ⊆ U ∧ ContDiffOn ℝ ∞ A U ∧
      InjOn A (Icc (-1) 1) ∧ A (-1) = p ∧ A 1 = q ∧
      (fun z => chartMap R (z, y₀)) '' (A '' Icc (-1) 1) = D.alpha := by
  set U : Set ℝ := D.arc ⁻¹' (levelChart R).target
  have hU : IsOpen U := (levelChart R).open_target.preimage D.contDiff_arc.continuous
  set A₀ : ℝ → ℂ := fun x => ((levelChart R).symm (D.arc x)).1
  have hA₀ : ContDiffOn ℝ ∞ A₀ U :=
    contDiff_fst.comp_contDiffOn
      ((contDiffOn_levelChart_symm R).comp D.contDiff_arc.contDiffOn fun x hx => hx)
  have hchart : ∀ x ∈ Icc (-1 : ℝ) 1, chartMap R (A₀ x, y₀) = toSphereThree (D.arc x) := by
    intro x hx
    obtain ⟨u, hu, hue⟩ := D.image_arc.subset (mem_image_of_mem _ (mem_image_of_mem _ hx))
    have hq : chartMap R ((levelChart R).symm (D.arc x)) = toSphereThree (D.arc x) :=
      congrArg toSphereThree ((levelChart R).right_inv (htarget x hx))
    have h2 : ((levelChart R).symm (D.arc x)).2 = y₀ := strictMono_levelHeight.injective (by
      rw [← height_chartMap R, hq, ← hue, D.height_diameter u hu, hy])
    rw [← hq, ← h2]
  have hinj : InjOn A₀ (Icc (-1) 1) := fun x hx x' hx' h => by
    have := hchart x hx
    rw [h, hchart x' hx'] at this
    exact D.injOn_arc hx hx' (toSphereThree_injective this).symm
  have himg : (fun z => chartMap R (z, y₀)) '' (A₀ '' Icc (-1) 1) = D.alpha := by
    rw [alpha, ← D.image_arc, image_image, image_image]
    exact image_congr hchart
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hpair : ({chartMap R (A₀ (-1), y₀), chartMap R (A₀ 1, y₀)} : Set SphereThree) =
      {chartMap R (p, y₀), chartMap R (q, y₀)} := by
    rw [hchart _ hm1, hchart _ h1, D.arc_neg_one, D.arc_one, ← hends, LevelDisc.ends]
  have hinjc : ∀ z z' : ℂ, chartMap R (z, y₀) = chartMap R (z', y₀) → z = z' := fun z z' h =>
    congrArg Prod.fst ((isOpenEmbedding_chartMap R).injective h)
  rcases pair_eq_pair_iff.1 hpair with ⟨e, e'⟩ | ⟨e, e'⟩
  · exact ⟨A₀, U, hU, htarget, hA₀, hinj, hinjc _ _ e, hinjc _ _ e', himg⟩
  · have hneg : ∀ x ∈ Icc (-1 : ℝ) 1, -x ∈ Icc (-1 : ℝ) 1 := fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    refine ⟨fun x => A₀ (-x), (fun x => -x) ⁻¹' U, hU.preimage continuous_neg,
      fun x hx => htarget _ (hneg x hx), hA₀.comp contDiff_neg.contDiffOn fun x hx => hx,
      fun x hx x' hx' h => neg_injective (hinj (hneg x hx) (hneg x' hx') h),
      by simpa using hinjc _ _ e', by simpa using hinjc _ _ e, ?_⟩
    rw [← himg, show (fun x => A₀ (-x)) '' Icc (-1) 1 = A₀ '' ((fun x => -x) '' Icc (-1) 1) from
      (image_image A₀ _ _).symm, image_neg_eq_neg, Set.neg_Icc, neg_neg]

variable {c : ℝ → ℂ} {L : ℝ → ℝ} {y₀ δ : ℝ}

/-- A function with non-zero derivative where it is in the band is injective on an interval that
it maps into the band. -/
lemma injOn_of_band (hL : ContDiff ℝ ∞ L)
    (hvert : ∀ t, |L t - y₀| ≤ δ → deriv L t ≠ 0 ∧ deriv c t = 0) {u v : ℝ}
    (h : ∀ t ∈ Icc u v, |L t - y₀| ≤ δ) : InjOn L (Icc u v) := fun x hx y hy hxy => by
  by_contra hne
  wlog hlt : x < y generalizing x y
  · exact this y hy x hx hxy.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero hlt hL.continuous.continuousOn hxy
  exact (hvert z (h z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩)).1 hz0

/-- An arc above the level and one below it without common end get windows that do not meet. -/
theorem exists_splice_pair (hc : ContDiff ℝ ∞ c) (hL : ContDiff ℝ ∞ L) (hLp : Periodic L 1)
    (hδ : 0 < δ) (hvert : ∀ t, |L t - y₀| ≤ δ → deriv L t ≠ 0 ∧ deriv c t = 0)
    {a b a' b' : ℝ} (hab : a < b) (hba' : b < a') (hab' : a' < b') (hb' : b' < a + 1)
    (ha : L a = y₀) (hb : L b = y₀) (ha' : L a' = y₀) (hb'' : L b' = y₀)
    (hhigh : ∀ t ∈ Ioo a b, y₀ < L t) (hlow : ∀ t ∈ Ioo a' b', L t < y₀)
    {A A' : ℝ → ℂ} {U U' : Set ℝ} (hU : IsOpen U) (hAU : Icc (-1) 1 ⊆ U)
    (hA : ContDiffOn ℝ ∞ A U) (hinj : InjOn A (Icc (-1) 1)) (hA0 : A (-1) = c a)
    (hA1 : A 1 = c b) (hU' : IsOpen U') (hAU' : Icc (-1) 1 ⊆ U')
    (hA' : ContDiffOn ℝ ∞ A' U') (hinj' : InjOn A' (Icc (-1) 1)) (hA0' : A' (-1) = c a')
    (hA1' : A' 1 = c b') :
    ∃ W W' : Splice c L y₀ δ,
      (W.fst = a ∧ W.snd = b ∧ W.mid = A '' Icc (-1) 1 ∧
        L W.lo = y₀ - δ ∧ L W.hi = y₀ - δ ∧ L '' Icc W.lo a = Icc (y₀ - δ) y₀ ∧
        L '' Icc b W.hi = Icc (y₀ - δ) y₀ ∧ (∀ t ∈ Icc W.lo W.hi, W.profile t < y₀) ∧
        ∃ m ∈ Ioo W.lo W.hi, deriv W.profile m = 0 ∧ deriv (deriv W.profile) m ≠ 0 ∧
          ∀ t ∈ Icc W.lo W.hi, t ≠ m → deriv W.profile t ≠ 0) ∧
      (W'.fst = a' ∧ W'.snd = b' ∧ W'.mid = A' '' Icc (-1) 1 ∧
        L W'.lo = y₀ + δ ∧ L W'.hi = y₀ + δ ∧ L '' Icc W'.lo a' = Icc y₀ (y₀ + δ) ∧
        L '' Icc b' W'.hi = Icc y₀ (y₀ + δ) ∧ (∀ t ∈ Icc W'.lo W'.hi, y₀ < W'.profile t) ∧
        ∃ m ∈ Ioo W'.lo W'.hi, deriv W'.profile m = 0 ∧ deriv (deriv W'.profile) m ≠ 0 ∧
          ∀ t ∈ Icc W'.lo W'.hi, t ≠ m → deriv W'.profile t ≠ 0) ∧
      ∀ (k : ℤ), ∀ t ∈ Icc W.lo W.hi, t + k ∉ Icc W'.lo W'.hi := by
  obtain ⟨W, hW⟩ := exists_splice_peak hc hL hLp hδ hvert hab (by linarith) ha hb hhigh
    hU hAU hA hinj hA0 hA1
  obtain ⟨W', hW'⟩ := exists_splice_valley hc hL hLp hδ hvert hab' (by linarith) ha' hb'' hlow
    hU' hAU' hA' hinj' hA0' hA1'
  refine ⟨W, W', hW, hW', fun k t ht ht' => ?_⟩
  obtain ⟨hfst, hsnd, -, hlo, hhi, himgl, himgr, -⟩ := hW
  obtain ⟨hfst', hsnd', -, hlo', hhi', himgl', himgr', -⟩ := hW'
  have hLk : ∀ x : ℝ, L (x + k) = L x := fun x => by simpa using hLp.int_mul k x
  have hband : ∀ {u v : ℝ} {S : Set ℝ}, L '' S = Icc u v → y₀ - δ ≤ u → v ≤ y₀ + δ →
      ∀ x ∈ S, |L x - y₀| ≤ δ := fun {u v S} h hu hv x hx => by
    have := h.subset (mem_image_of_mem L hx)
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  rcases le_total W.lo (W'.lo - k) with hle | hle
  · -- the second window starts inside the first
    have hx : W'.lo - k ∈ Icc W.lo W.hi := ⟨hle, by linarith [ht.2, ht'.1]⟩
    have hLx : L (W'.lo - k) = y₀ + δ := by rw [← hLk, sub_add_cancel, hlo']
    have hax : a < W'.lo - k := by
      by_contra! h
      have := himgl.subset (mem_image_of_mem L ⟨hx.1, h⟩)
      linarith [this.2]
    have hxb : W'.lo - k < b := by
      by_contra! h
      have := himgr.subset (mem_image_of_mem L ⟨h, hx.2⟩)
      linarith [this.2]
    have hlt' : W'.lo < a' := hfst' ▸ W'.lo_lt_fst
    rcases lt_or_ge (a' - k) b with h | h
    · have := hhigh (a' - k) ⟨by linarith, h⟩
      rw [← hLk, sub_add_cancel, ha'] at this
      exact lt_irrefl _ this
    · have hmem : b + k ∈ Icc W'.lo a' := ⟨by linarith, by linarith⟩
      have he := injOn_of_band hL hvert (hband himgl' (by linarith) le_rfl) hmem
        (right_mem_Icc.2 hlt'.le) (by rw [hLk, hb, ha'])
      have e1 : ((0 : ℤ) : ℝ) < k := by push_cast; linarith
      have e2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 e1
      have := Int.cast_lt.1 e2
      omega
  · -- the first window starts inside the second
    have hx : W.lo + k ∈ Icc W'.lo W'.hi := ⟨by linarith, by linarith [ht.1, ht'.2]⟩
    have hLx : L (W.lo + k) = y₀ - δ := by rw [hLk, hlo]
    have hax : a' < W.lo + k := by
      by_contra! h
      have := himgl'.subset (mem_image_of_mem L ⟨hx.1, h⟩)
      linarith [this.1]
    have hxb : W.lo + k < b' := by
      by_contra! h
      have := himgr'.subset (mem_image_of_mem L ⟨h, hx.2⟩)
      linarith [this.1]
    have hlt : W.lo < a := hfst ▸ W.lo_lt_fst
    rcases lt_or_ge (a + k) b' with h | h
    · have := hlow (a + k) ⟨by linarith, h⟩
      rw [hLk, ha] at this
      exact lt_irrefl _ this
    · have hmem : b' - k ∈ Icc W.lo a := ⟨by linarith, by linarith⟩
      have he := injOn_of_band hL hvert (hband himgl le_rfl (by linarith)) hmem
        (right_mem_Icc.2 hlt.le) (by rw [← hLk, sub_add_cancel, hb'', ha])
      have e1 : ((0 : ℤ) : ℝ) < k := by push_cast; linarith
      have e2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 e1
      have := Int.cast_lt.1 e2
      omega

/-- Two successive arcs on the two sides of the level share a window with monotone height, whose
arc follows the two arcs of the level. -/
theorem exists_splice_joined (hc : ContDiff ℝ ∞ c) (hL : ContDiff ℝ ∞ L) (hLp : Periodic L 1)
    (hδ : 0 < δ) (hvert : ∀ t, |L t - y₀| ≤ δ → deriv L t ≠ 0 ∧ deriv c t = 0)
    {p q s : ℝ} (hpq : p < q) (hqs : q < s) (hs : s < p + 1) (hp : L p = y₀) (hs' : L s = y₀)
    (hd : 0 < deriv L p * deriv L s) {A A' : ℝ → ℂ} {U U' : Set ℝ} (hU : IsOpen U)
    (hAU : Icc (-1) 1 ⊆ U) (hA : ContDiffOn ℝ ∞ A U) (hinj : InjOn A (Icc (-1) 1))
    (hA0 : A (-1) = c p) (hA1 : A 1 = c q) (hU' : IsOpen U') (hAU' : Icc (-1) 1 ⊆ U')
    (hA' : ContDiffOn ℝ ∞ A' U') (hinj' : InjOn A' (Icc (-1) 1)) (hA0' : A' (-1) = c q)
    (hA1' : A' 1 = c s) (hmeet : A '' Icc (-1) 1 ∩ A' '' Icc (-1) 1 ⊆ {c q}) :
    ∃ W : Splice c L y₀ δ, W.fst = p ∧ W.snd = s ∧
      W.mid = A '' Icc (-1) 1 ∪ A' '' Icc (-1) 1 ∧
      ∀ t ∈ Icc W.lo W.hi, deriv W.profile t ≠ 0 := by
  obtain ⟨z, hz, hz0, hz1, hzinj, hzimg, -⟩ :=
    exists_arcPath hU hAU hA hinj (show (-1 : ℝ) < 0 by norm_num)
  obtain ⟨z', hz', hz0', hz1', hzinj', hzimg', -⟩ :=
    exists_arcPath hU' hAU' hA' hinj' (show (0 : ℝ) < 1 by norm_num)
  set J : ℝ → ℂ := fun x => z x + z' x - c q
  have hJl : ∀ x ≤ 0, J x = z x := fun x hx => by simp [J, hz0' x hx, hA0']
  have hJr : ∀ x, 0 ≤ x → J x = z' x := fun x hx => by simp [J, hz1 x hx, hA1]
  have himg : J '' Icc (-1) 1 = A '' Icc (-1) 1 ∪ A' '' Icc (-1) 1 := by
    rw [← Icc_union_Icc_eq_Icc (show (-1 : ℝ) ≤ 0 by norm_num) zero_le_one, image_union,
      Icc_union_Icc_eq_Icc (show (-1 : ℝ) ≤ 0 by norm_num) zero_le_one,
      image_congr (fun x hx => hJl x hx.2), hzimg, image_congr (fun x hx => hJr x hx.1), hzimg']
  have hinjJ : InjOn J (Icc (-1) 1) := by
    intro x hx y hy h
    have key : ∀ u v : ℝ, u ∈ Icc (-1 : ℝ) 0 → v ∈ Icc (0 : ℝ) 1 → J u = J v → u = v := by
      intro u v hu hv h
      rw [hJl u hu.2, hJr v hv.1] at h
      have hmem : z u ∈ ({c q} : Set ℂ) :=
        hmeet ⟨hzimg ▸ mem_image_of_mem z hu, h ▸ hzimg' ▸ mem_image_of_mem z' hv⟩
      have e1 : u = 0 := hzinj hu (by norm_num)
        ((mem_singleton_iff.1 hmem).trans ((hz1 0 le_rfl).trans hA1).symm)
      have e2 : v = 0 := hzinj' hv (by norm_num)
        (h.symm.trans ((mem_singleton_iff.1 hmem).trans ((hz0' 0 le_rfl).trans hA0').symm))
      rw [e1, e2]
    rcases le_total x 0 with h1 | h1 <;> rcases le_total y 0 with h2 | h2
    · exact hzinj ⟨hx.1, h1⟩ ⟨hy.1, h2⟩ (by rwa [hJl x h1, hJl y h2] at h)
    · exact key x y ⟨hx.1, h1⟩ ⟨h2, hy.2⟩ h
    · exact (key y x ⟨hy.1, h2⟩ ⟨h1, hx.2⟩ h.symm).symm
    · exact hzinj' ⟨h1, hx.2⟩ ⟨h2, hy.2⟩ (by rwa [hJr x h1, hJr y h2] at h)
  obtain ⟨W, hfst, hsnd, hmid, hne⟩ := exists_splice_monotone hc hL hLp hδ hvert
    (hpq.trans hqs) hs hp hs' hd isOpen_univ (subset_univ _)
    ((hz.add hz').sub contDiff_const).contDiffOn hinjJ
    (by show J (-1) = _; rw [hJl _ (by norm_num), hz0 _ le_rfl, hA0])
    (by show J 1 = _; rw [hJr _ zero_le_one, hz1' _ le_rfl, hA1'])
  exact ⟨W, hfst, hsnd, hmid.trans himg, hne⟩

end Canon.ThinPosition

end
