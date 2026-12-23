/-
A curve crossed an odd number of times does not separate.
-/
import Canon.Lemmas.Surface.BandAnnulus
import Canon.Lemmas.Surface.FlipParity
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The two sides of a curve in an open set

A simple closed curve in a connected open set of an oriented surface, crossed transversally by
another curve of the set in an odd number of points, does not separate the set.

A thin band about the first curve has two connected sides.  If the set without the curve fell
apart, the two sides would lie in different parts, and the part of the moving point of the second
curve would change exactly at the crossings, hence an even number of times in a period.

## Main results

* `Surface.exists_open_subset_isPreconnected_sides`: a band neighbourhood of a curve in an open
  set, with its two sides.
* `Surface.isPreconnected_diff_range_of_odd`: the theorem.
-/

open Set Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A band is a local diffeomorphism at the points of its open strip. -/
theorem isLocalDiffeomorphAt_band (hE : finrank ℝ E = 2) {τ : ℝ × ℝ → S}
    (hτ : Skein.IsBandFamily I fun _ : Fin 1 => τ) {q : ℝ × ℝ} (hq : |q.2| ≤ 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) I ∞ τ q := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hτ.1 0 y) ?_
  have hinj := hτ.2.2.1 0 q.1 q.2 hq
  have hd : finrank ℝ (ℝ × ℝ) = finrank ℝ E := by
    rw [hE, finrank_prod, finrank_self]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hinj⟩

/-- The image of the open strip of a band is open. -/
theorem isOpen_image_band (hE : finrank ℝ E = 2) {τ : ℝ × ℝ → S}
    (hτ : Skein.IsBandFamily I fun _ : Fin 1 => τ) :
    IsOpen (τ '' (univ ×ˢ Ioo (-1 : ℝ) 1)) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨Φ, hqΦ, hΦ⟩ := isLocalDiffeomorphAt_band hE hτ (q := q) (abs_le.2 ⟨hq.2.1.le, hq.2.2.le⟩)
  refine ⟨Φ '' (Φ.source ∩ univ ×ˢ Ioo (-1) 1), ?_,
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter (isOpen_univ.prod isOpen_Ioo)) inter_subset_left,
    q, ⟨hqΦ, hq⟩, (hΦ hqΦ).symm⟩
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨r, hr.2, hΦ hr.1⟩

/-- A curve which crosses the centre line of a band transversally passes from one side of the
band to the other. -/
theorem exists_sign_of_crossing (hE : finrank ℝ E = 2) {τ : ℝ × ℝ → S}
    (hτ : Skein.IsBandFamily I fun _ : Fin 1 => τ) {γ g : ℝ → S} (hcore : ∀ s, τ (s, 0) = γ s)
    (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g) {s t : ℝ} (hst : γ s = g t)
    (ht : Skein.KCF.IsTransverseAt I γ g s t) :
    ∃ d ≠ (0 : ℝ), ∀ᶠ u in 𝓝[≠] t, (0 < d * (u - t) → g u ∈ τ '' (univ ×ˢ Ioo 0 1)) ∧
      (d * (u - t) < 0 → g u ∈ τ '' (univ ×ˢ Ioo (-1) 0)) := by
  obtain ⟨Φ, hsΦ, hΦ⟩ := isLocalDiffeomorphAt_band hE hτ (q := (s, 0)) (by simp)
  have hΦs : Φ (s, 0) = g t := by rw [← hΦ hsΦ, hcore, hst]
  have hgt : g t ∈ Φ.target := hΦs ▸ Φ.map_source hsΦ
  set c : ℝ → ℝ × ℝ := fun u => Φ.symm (g u)
  have hct : c t = (s, 0) := (congrArg Φ.symm hΦs.symm).trans (Φ.left_inv hsΦ)
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ c t :=
    (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hgt)).comp t (hg t)
  have hcd : DifferentiableAt ℝ c t := (contMDiffAt_iff_contDiffAt.1 hc).differentiableAt (by simp)
  have heq : g =ᶠ[𝓝 t] τ ∘ c := by
    filter_upwards [(hg.continuous.continuousAt).eventually (Φ.open_target.mem_nhds hgt)] with u hu
    exact ((hΦ (Φ.map_target hu)).trans (Φ.right_inv hu)).symm
  have hτd : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I τ q := fun q =>
    (hτ.1 0 q).mdifferentiableAt (by simp)
  set A : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I τ (s, 0)
  set v : ℝ × ℝ := deriv c t
  have hvg : Skein.KCF.velocity I g t = A v := by
    have h : (mfderiv 𝓘(ℝ, ℝ) I (τ ∘ c) t : ℝ →L[ℝ] E) = A.comp (fderiv ℝ c t) := by
      rw [mfderiv_comp t (hτd _) hcd.mdifferentiableAt, mfderiv_eq_fderiv, hct]
      rfl
    have h' : Skein.KCF.velocity I g t = (mfderiv 𝓘(ℝ, ℝ) I (τ ∘ c) t : ℝ →L[ℝ] E) 1 := by
      rw [Skein.KCF.velocity, heq.mfderiv_eq]
      rfl
    rw [h', h]
    exact congrArg A fderiv_apply_one_eq_deriv
  have hvγ : Skein.KCF.velocity I γ s = A (1, 0) := by
    have hline : HasFDerivAt (fun u : ℝ => ((u, 0) : ℝ × ℝ))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s :=
      (hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s)
    have hγ : γ = τ ∘ fun u : ℝ => ((u, 0) : ℝ × ℝ) := funext fun u => (hcore u).symm
    have h : (mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] E) =
        A.comp (fderiv ℝ (fun u : ℝ => ((u, 0) : ℝ × ℝ)) s) := by
      rw [hγ, mfderiv_comp s (hτd _) hline.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
      rfl
    rw [hline.fderiv] at h
    show (mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] E) 1 = _
    rw [h]
    rfl
  have hv : v.2 ≠ 0 := fun h0 => by
    have hv' : v = v.1 • ((1, 0) : ℝ × ℝ) := by ext <;> simp [h0]
    have := (ht v.1 (-1) (by rw [hvg, hvγ, hv', map_smul]; simp)).2
    norm_num at this
  have hy : HasDerivAt (fun u => (c u).2) v.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hcd.hasDerivAt
  have hy0 : (c t).2 = 0 := by rw [hct]
  have hsmall : ∀ᶠ u in 𝓝 t, |(c u).2| < 1 :=
    hy.continuousAt.abs.eventually (gt_mem_nhds (by simp [hy0]))
  refine ⟨v.2, hv, ?_⟩
  filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hy).const_mul v.2).eventually
      (lt_mem_nhds (mul_self_pos.2 hv)), self_mem_nhdsWithin, nhdsWithin_le_nhds heq,
    nhdsWithin_le_nhds hsmall] with u hu hne hgu habs
  rw [slope_def_field, hy0, sub_zero] at hu
  have h2 : 0 < v.2 * (u - t) * (c u).2 := by
    calc (0 : ℝ) < v.2 * ((c u).2 / (u - t)) * (u - t) ^ 2 :=
          mul_pos hu (sq_pos_of_ne_zero (sub_ne_zero.2 hne))
      _ = v.2 * (u - t) * (c u).2 := by
        field_simp [sub_ne_zero.2 hne]
  exact ⟨fun h => ⟨c u, ⟨mem_univ _, pos_of_mul_pos_right h2 h.le, (abs_lt.1 habs).2⟩, hgu.symm⟩,
    fun h => ⟨c u, ⟨mem_univ _, (abs_lt.1 habs).1, neg_of_mul_pos_right h2 h.le⟩, hgu.symm⟩⟩

variable [T2Space S]

/-- A curve in an open set has a band neighbourhood in the set which the curve cuts into two
connected sides. -/
theorem exists_open_subset_isPreconnected_sides (hE : finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {U : Set S} (hU : IsOpen U) {γ : ℝ → S}
    (hγ : Skein.KCF.IsLoop I γ) (hγU : range γ ⊆ U) :
    ∃ τ : ℝ × ℝ → S, Skein.IsBandFamily I (fun _ : Fin 1 => τ) ∧ (∀ s, τ (s, 0) = γ s) ∧
      IsOpen (τ '' (univ ×ˢ Ioo (-1 : ℝ) 1)) ∧ τ '' (univ ×ˢ Ioo (-1 : ℝ) 1) ⊆ U ∧
      (τ '' (univ ×ˢ Ioo (-1 : ℝ) 1)) \ range γ =
        τ '' (univ ×ˢ Ioo 0 1) ∪ τ '' (univ ×ˢ Ioo (-1) 0) ∧
      IsPreconnected (τ '' (univ ×ˢ Ioo (0 : ℝ) 1)) ∧
      IsPreconnected (τ '' (univ ×ˢ Ioo (-1 : ℝ) 0)) := by
  obtain ⟨τ, hτ, hcore, hτU⟩ := AnnulusExtension.exists_band_of_isLoop hE o hγ
    hU.isClosed_compl (fun t h => h (hγU (mem_range_self t)))
  refine ⟨τ, hτ, hcore, isOpen_image_band hE hτ, ?_, ?_,
    (isPreconnected_univ.prod isPreconnected_Ioo).image τ (hτ.1 0).continuous.continuousOn,
    (isPreconnected_univ.prod isPreconnected_Ioo).image τ (hτ.1 0).continuous.continuousOn⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact not_notMem.1 (hτU q.1 q.2 (abs_le.2 ⟨hq.2.1.le, hq.2.2.le⟩))
  · ext x
    constructor
    · rintro ⟨⟨q, ⟨-, h1, h2⟩, rfl⟩, hx⟩
      rcases lt_trichotomy q.2 0 with h | h | h
      · exact .inr ⟨q, ⟨mem_univ _, h1, h⟩, rfl⟩
      · exact absurd ⟨q.1, by rw [← hcore, ← h]⟩ hx
      · exact .inl ⟨q, ⟨mem_univ _, h, h2⟩, rfl⟩
    · have key : ∀ q : ℝ × ℝ, |q.2| < 1 → q.2 ≠ 0 → τ q ∉ range γ := fun q hq h0 ⟨u, hu⟩ =>
        h0 (hτ.2.2.2.1 0 0 u 0 q.1 q.2 (by simp) hq.le (by show τ (u, 0) = τ q; rw [hcore, hu])).2.1.symm
      rintro (⟨q, ⟨-, h1, h2⟩, rfl⟩ | ⟨q, ⟨-, h1, h2⟩, rfl⟩)
      · exact ⟨⟨q, ⟨mem_univ _, lt_of_le_of_lt (by norm_num) h1, h2⟩, rfl⟩,
          key q (abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) h1, h2⟩) h1.ne'⟩
      · exact ⟨⟨q, ⟨mem_univ _, h1, h2.trans_le zero_le_one⟩, rfl⟩,
          key q (abs_lt.2 ⟨h1, h2.trans_le zero_le_one⟩) h2.ne⟩

/-- **A curve crossed oddly is nonseparating.** A simple closed curve of a connected open set `U`
of an oriented surface, crossed transversally by a simple closed curve of `U` in an odd number of
points, leaves `U` connected. -/
theorem isPreconnected_diff_range_of_odd (hE : finrank ℝ E = 2) (o : Manifold.Orientation I S)
    {U : Set S} (hU : IsOpen U) (hc : IsPreconnected U) {γ g : ℝ → S}
    (hγ : Skein.KCF.IsLoop I γ) (hg : Skein.KCF.IsLoop I g) (hγU : range γ ⊆ U)
    (hgU : range g ⊆ U) (ht : ∀ s t, γ s = g t → Skein.KCF.IsTransverseAt I γ g s t)
    (hodd : Odd (range γ ∩ range g).ncard) : IsPreconnected (U \ range γ) := by
  classical
  obtain ⟨τ, hτ, hcore, hopen, hsub, hdiff, hpc, hnc⟩ :=
    exists_open_subset_isPreconnected_sides hE o hU hγ hγU
  set P := τ '' (univ ×ˢ Ioo (0 : ℝ) 1) with hPdef
  set N := τ '' (univ ×ˢ Ioo (-1 : ℝ) 0) with hNdef
  set O := τ '' (univ ×ˢ Ioo (-1 : ℝ) 1) with hOdef
  have hPN : P ∪ N ⊆ U \ range γ := hdiff ▸ sdiff_subset_sdiff_left hsub
  have hγO : range γ ⊆ O := fun _ ⟨s, hs⟩ =>
    ⟨(s, 0), ⟨mem_univ _, by norm_num, by norm_num⟩, (hcore s).trans hs⟩
  have hcl : IsClosed (range γ) := by
    rw [← hγ.periodic.image_Icc one_pos 0]
    exact (isCompact_Icc.image hγ.contMDiff.continuous).isClosed
  intro a b ha hb hab hxa hxb
  by_contra hne
  have hex : ∀ x ∈ U \ range γ, x ∈ a → x ∈ b → False := fun x hx h1 h2 =>
    hne ⟨x, hx, h1, h2⟩
  -- each side lies in one part
  have hwhich : ∀ V, IsPreconnected V → V ⊆ U \ range γ → V ⊆ a ∨ V ⊆ b := fun V hV hVU => by
    refine or_iff_not_imp_left.2 fun hna => ?_
    obtain ⟨x, hx, hxa'⟩ := not_subset.1 hna
    intro y hy
    refine (hab (hVU hy)).resolve_left fun hya => ?_
    obtain ⟨z, hz, hza, hzb⟩ := hV a b ha hb (hVU.trans hab) ⟨y, hy, hya⟩
      ⟨x, hx, (hab (hVU hx)).resolve_left hxa'⟩
    exact hex z (hVU hz) hza hzb
  -- both sides in one part would disconnect `U`
  have hsame : ∀ A B : Set S, IsOpen A → IsOpen B → U \ range γ ⊆ A ∪ B →
      (∀ x ∈ U \ range γ, x ∈ A → x ∈ B → False) → P ∪ N ⊆ A →
      ((U \ range γ) ∩ B).Nonempty → False := by
    intro A B hA hB hAB hexAB hsubA ⟨x, hx, hxB⟩
    obtain ⟨z, -, hzB, hz⟩ := hc ((U \ range γ) ∩ B) (A ∪ O)
      ((hU.sdiff hcl).inter hB) (hA.union hopen)
      (fun y hy => by
        by_cases hyc : y ∈ range γ
        · exact .inr (.inr (hγO hyc))
        · exact (hAB ⟨hy, hyc⟩).elim (fun h => .inr (.inl h)) fun h => .inl ⟨⟨hy, hyc⟩, h⟩)
      ⟨x, hx.1, hx, hxB⟩ ⟨γ 0, hγU (mem_range_self 0), .inr (hγO (mem_range_self 0))⟩
    exact hexAB z hzB.1 (hz.elim id fun h => hsubA (hdiff ▸ ⟨h, hzB.1.2⟩)) hzB.2
  obtain ⟨A, B, hA, hB, hAB, hexAB, hPA, hNB⟩ : ∃ A B : Set S, IsOpen A ∧ IsOpen B ∧
      U \ range γ ⊆ A ∪ B ∧ (∀ x ∈ U \ range γ, x ∈ A → x ∈ B → False) ∧ P ⊆ A ∧ N ⊆ B := by
    rcases hwhich P hpc (subset_union_left.trans hPN) with hp | hp <;>
      rcases hwhich N hnc (subset_union_right.trans hPN) with hn | hn
    · exact (hsame a b ha hb hab hex (union_subset hp hn) hxb).elim
    · exact ⟨a, b, ha, hb, hab, hex, hp, hn⟩
    · exact ⟨b, a, hb, ha, union_comm a b ▸ hab, fun x hx h h' => hex x hx h' h, hp, hn⟩
    · exact (hsame b a hb ha (union_comm a b ▸ hab) (fun x hx h h' => hex x hx h' h)
        (union_subset hp hn) hxa).elim
  -- the part of the point `g t`
  set p : ℝ → Bool := fun t => decide (g t ∈ A) with hp
  set Z := g ⁻¹' range γ with hZ
  have hgc : Continuous g := hg.contMDiff.continuous
  have hconst : ∀ t ∉ Z, ∀ᶠ u in 𝓝 t, p u = p t := fun t htZ => by
    have hev := hgc.continuousAt.eventually
      ((hU.sdiff hcl).mem_nhds (⟨hgU (mem_range_self t), htZ⟩ : g t ∈ U \ range γ))
    rcases hAB ⟨hgU (mem_range_self t), htZ⟩ with h | h
    · filter_upwards [hgc.continuousAt.eventually (hA.mem_nhds h)] with u hu
      simp [hp, h, show g u ∈ A from hu]
    · filter_upwards [hgc.continuousAt.eventually (hB.mem_nhds h), hev] with u hu hu'
      simp [hp, show g t ∉ A from fun h' => hexAB _ ⟨hgU (mem_range_self t), htZ⟩ h' h,
        show g u ∉ A from fun h' => hexAB _ hu' h' hu]
  have hnA : ∀ x ∈ N, x ∉ A := fun x hx h => hexAB x (hPN (.inr hx)) h (hNB hx)
  have hflip : ∀ t ∈ Z, ∃ c : Bool, (∀ᶠ u in 𝓝[<] t, p u = c) ∧ ∀ᶠ u in 𝓝[>] t, p u = !c := by
    intro t htZ
    obtain ⟨s, hs⟩ := htZ
    obtain ⟨d, hd, hsign⟩ := exists_sign_of_crossing hE hτ hcore hg.contMDiff hs (ht s t hs)
    refine ⟨decide (d < 0), ?_, ?_⟩
    · filter_upwards [nhdsWithin_mono t (fun u (hu : u < t) => hu.ne) hsign, self_mem_nhdsWithin]
        with u hu hlt
      have hut : u - t < 0 := sub_neg.2 hlt
      rcases hd.lt_or_gt with h | h
      · simp [hp, h, hPA (hu.1 (mul_pos_of_neg_of_neg h hut))]
      · simp [hp, h.le, hnA _ (hu.2 (mul_neg_of_pos_of_neg h hut))]
    · filter_upwards [nhdsWithin_mono t (fun u (hu : t < u) => hu.ne') hsign, self_mem_nhdsWithin]
        with u hu hlt
      have hut : 0 < u - t := sub_pos.2 hlt
      rcases hd.lt_or_gt with h | h
      · simp [hp, h, hnA _ (hu.2 (mul_neg_of_neg_of_pos h hut))]
      · simp [hp, h.le, hPA (hu.1 (mul_pos h hut))]
  -- count the crossings in one period
  have hfin : (range γ ∩ range g).Finite := finite_of_ncard_ne_zero hodd.pos.ne'
  have hinj : ∀ a₀ : ℝ, InjOn g (Ico a₀ (a₀ + 1)) := fun a₀ x hx y hy h => by
    obtain ⟨k, rfl⟩ := hg.eq_add_int x y h
    have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [hx.2, hy.1]
    have h2 : (k : ℝ) < 1 := by linarith [hx.1, hy.2]
    have h1' : -1 < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    rw [show k = 0 by omega, Int.cast_zero, add_zero]
  have hfinI : ∀ a₀ : ℝ, (Z ∩ Ico a₀ (a₀ + 1)).Finite := fun a₀ =>
    Finite.of_finite_image (hfin.subset (by rintro _ ⟨u, hu, rfl⟩; exact ⟨hu.1, mem_range_self u⟩))
      ((hinj a₀).mono inter_subset_right)
  obtain ⟨a₀, ha₀I, ha₀'⟩ :=
    (Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finite (hfinI 0)
  have ha₀ : a₀ ∉ Z := fun h => ha₀' ⟨h, ha₀I.1.le, lt_add_of_nonneg_of_lt (by norm_num) ha₀I.2⟩
  have ha₁ : a₀ + 1 ∉ Z := fun h => ha₀ (by rwa [hZ, mem_preimage, hg.periodic] at h)
  have hT : (Z ∩ Ioo a₀ (a₀ + 1)).Finite :=
    (hfinI a₀).subset (inter_subset_inter_right _ Ioo_subset_Ico_self)
  have hpar := apply_eq_iff_even_card_of_flips hconst hflip hT.toFinset (a := a₀) (b := a₀ + 1)
    (le_add_of_nonneg_right zero_le_one) ha₀ ha₁ fun t => hT.mem_toFinset
  have hev : Even hT.toFinset.card := hpar.1 (by simp only [hp, hg.periodic a₀])
  have himg : g '' (Z ∩ Ioo a₀ (a₀ + 1)) = range γ ∩ range g := by
    refine subset_antisymm (fun _ ⟨t, ht', h⟩ => h ▸ ⟨ht'.1, t, rfl⟩) fun x ⟨hx, t, hxt⟩ => ?_
    obtain ⟨u, hu, htu⟩ := hg.periodic.exists_mem_Ico one_pos t a₀
    have huZ : u ∈ Z := by rw [hZ, mem_preimage, ← htu, hxt]; exact hx
    exact ⟨u, ⟨huZ, lt_of_le_of_ne hu.1 fun h => ha₀ (h ▸ huZ), hu.2⟩, htu.symm.trans hxt⟩
  rw [← himg, ((hinj a₀).mono (inter_subset_right.trans Ioo_subset_Ico_self)).ncard_image,
    ncard_eq_toFinset_card _ hT] at hodd
  exact Nat.not_even_iff_odd.2 hodd hev

end Surface
