/-
Framed tangles of the plane that draw the same word.
-/
import Canon.Lemmas.PlaneTangle.Draws
import Canon.Lemmas.PlaneTangle.Motions
import Canon.Lemmas.PlaneTangle.Normals
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Heights

/-!
# Framed tangles that draw the same word

Two framed tangles of the plane that draw the same word of cups and caps are isotopic: a vertical
motion gives their turning points the same heights, and then a horizontal motion carries the strands
of the one to those of the other.

## Main results

* `PlaneTangle.exists_carry`: drawings of the same slices are carried to each other.
* `PlaneTangle.Draws.isIsotopic`: framed tangles that draw the same word are isotopic.
-/

open Set Filter Topology ShadedPlanar FurtherTheorems FurtherTheorems.FramedCurves Autonomous.WordCat
  FurtherNotions.PlanarIsotopy
open scoped ContDiff

noncomputable section

namespace PlaneTangle

variable {S S' : Set ℂ} {X : Empty → Colour} {v v' : Empty → ℂ} {w : List (Slice Empty)}
  {A A' B B' : Set ℝ} {r s t : ℝ}

/-- A point without legs on one side is not regular. -/
theorem not_isRegularAt_of_hasLegs {z : ℂ} {l : Filter ℝ} [NeBot l] (hl : l ≤ 𝓝 z.im)
    {x : ℕ → ℝ → ℝ} (h : HasLegs S z l 0 x) (hz : z ∈ S) : ¬IsRegularAt S z := by
  intro hr
  obtain ⟨x', hx'⟩ := hr.hasLegs hz
  have h1 := ((hx'.tendsto 0 one_pos).mono_left hl).prodMk tendsto_id
  obtain ⟨y, hy, hy'⟩ :=
    ((h1.eventually h.mem_iff).and (h1.eventually (hx'.mono hl).mem_iff)).exists
  obtain ⟨j, hj, -⟩ := hy.1 (hy'.2 ⟨0, one_pos, rfl⟩)
  omega

/-- Minima and maxima are not regular. -/
theorem not_isRegularAt_of_isEvent {g : Slice Empty} {z : ℂ} (h : IsEvent X v S g z) :
    ¬IsRegularAt S z := by
  obtain ⟨hz, -, h⟩ := h
  cases g with
  | min p =>
    exact not_isRegularAt_of_hasLegs nhdsWithin_le_nhds (h.hasLegs_below hz fun _ _ => 0) hz
  | max p =>
    exact not_isRegularAt_of_hasLegs nhdsWithin_le_nhds (h.hasLegs_above hz fun _ _ => 0) hz
  | disc p i => exact i.elim

/-- The heights of the turning points. -/
theorem turns_eq {e : List ℂ} (he : IsScan X v S w e) : turns S = {y | ∃ z ∈ e, z.im = y} := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl, h⟩
    exact ⟨q, (he.regular q hq).resolve_right h, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    have h := he.getElem (he.length_eq ▸ hk) hk
    exact ⟨_, h.1, rfl, not_isRegularAt_of_isEvent h⟩

/-- A drawing has finitely many points at the heights of its turning points. -/
theorem finite_turns (h : IsDrawing X v s t r A w B S) : {z ∈ S | z.im ∈ turns S}.Finite := by
  obtain ⟨e, he⟩ : ∃ e, IsScan X v S w e := h.events.imp fun e he => ⟨he.1, he.2.1, he.2.2⟩
  have h1 : {z ∈ S | z.im ∈ turns S} ⊆ ⋃ z ∈ {z | z ∈ e},
      (fun x : ℝ => (⟨x, z.im⟩ : ℂ)) '' {x : ℝ | (⟨x, z.im⟩ : ℂ) ∈ S} := by
    rintro z ⟨hz, hz'⟩
    rw [turns_eq he] at hz'
    obtain ⟨q, hq, hqz⟩ := hz'
    have h2 : (⟨z.re, q.im⟩ : ℂ) = z := by rw [hqz]
    exact mem_biUnion hq ⟨z.re, h2.symm ▸ hz, h2⟩
  exact ((List.finite_toSet e).biUnion fun z _ => (h.finite_level z.im).image _).subset h1

/-- Two finite sets of real numbers with equally many elements are matched by a slide. -/
theorem exists_matching (hr : 0 < r) (hA : A.Finite) (hA' : A'.Finite) (hAr : ∀ x ∈ A, |x| < r)
    (hAr' : ∀ x ∈ A', |x| < r) (h : A.ncard = A'.ncard) :
    ∃ f : ℝ → ℝ, IsSlide r (fun z => f z.re) ∧ ∀ x, x ∈ A ↔ f x ∈ A' := by
  obtain ⟨A, rfl⟩ := hA.exists_finset_coe
  obtain ⟨A', rfl⟩ := hA'.exists_finset_coe
  rw [ncard_coe_finset, ncard_coe_finset] at h
  obtain ⟨m, hm, hmA⟩ := exists_strictMonoOn_image_eq h
  obtain ⟨f, hf, hf', hfl, hfr, hfA⟩ := exists_increasing_germs (p := -r) (q := r) (by linarith) A
    (fun a x => x + (m a - a)) (fun a ha => abs_lt.1 (hAr a ha))
    (fun a _ => contDiff_id.add contDiff_const) (fun a _ x => by simp)
    (fun a ha => by simpa using abs_lt.1 (hAr' _ (hmA ▸ mem_image_of_mem m ha)))
    fun a ha b hb hab => by simpa using hm ha hb hab
  have hd : ∀ z : ℂ, HasFDerivAt (fun z : ℂ => f z.re) (deriv f z.re • Complex.reCLM) z := fun z =>
    (hf.differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  have hfm : ∀ a ∈ A, f a = m a := fun a ha => by
    rw [(hfA a ha).self_of_nhds]
    ring
  refine ⟨f, ⟨hf.comp Complex.reCLM.contDiff, fun z => ?_, fun z hz => ?_⟩, fun x =>
    ⟨fun hx => hfm x hx ▸ hmA ▸ mem_image_of_mem m hx, fun hx => ?_⟩⟩
  · rw [(hd z).fderiv]
    simpa using hf' z.re
  · exact (le_abs'.1 hz).elim (hfl _) (hfr _)
  · rw [← hmA] at hx
    obtain ⟨a, ha, h⟩ := hx
    rw [← hfm a ha] at h
    exact (strictMono_of_deriv_pos hf').injective h ▸ ha

/-- **Drawings of the same slices with equally many ends are carried to each other** by a change of
the height followed by a slide. -/
theorem exists_carry (hr : 0 < r) (hst : s < t) (h : IsDrawing X v s t r A w B S)
    (h' : IsDrawing X v' s t r A' w B' S') (hA : A.ncard = A'.ncard) {s' t' : ℝ} (hs : s' < s)
    (ht : t < t') : ∃ (H : ℝ → ℝ) (F : ℂ → ℝ), ContDiff ℝ ∞ H ∧ (∀ y, 0 < deriv H y) ∧
      (∀ y, y ≤ s → H y = y) ∧ (∀ y, t ≤ y → H y = y) ∧ H '' turns S = turns S' ∧ IsSlide r F ∧
      (∀ z : ℂ, z.im ≤ s' → F z = F ⟨z.re, s'⟩) ∧ (∀ z : ℂ, t' ≤ z.im → F z = F ⟨z.re, t'⟩) ∧
      ∀ z, z ∈ S ↔ (⟨F z, H z.im⟩ : ℂ) ∈ S' := by
  obtain ⟨e, he⟩ : ∃ e, IsScan X v S w e := h.events.imp fun e he => ⟨he.1, he.2.1, he.2.2⟩
  obtain ⟨e', he'⟩ : ∃ e, IsScan X v' S' w e := h'.events.imp fun e he => ⟨he.1, he.2.1, he.2.2⟩
  have hlen : e'.length = e.length := he'.length_eq.symm.trans he.length_eq
  obtain ⟨H, hH, hH', hHs, hHt, hHe⟩ := h.exists_heights hst h' he he'
  have hinj : Function.Injective H := (strictMono_of_deriv_pos hH').injective
  have heT := he.comap_im he' hH hinj hHe
  have hT := h'.comap_im he he' hH hinj hHs hHt hHe
  have hrow := fun y => he.sameRow heT (List.ext_getElem (by simp [hlen]) fun k hk hk' => by simp)
    (h.finite_level y) (hT.finite_level y)
  have hcard := h.ncard_eq hr hT hA hrow
  choose L hL hLm hLV using fun y => exists_isSlide_of_isLike hr h.isClosed hT.isClosed h.abs_re_lt
    hT.abs_re_lt (h.finite_level y) (hT.finite_level y) (hcard y) (hrow y).like
  have hends : ∀ y, ∃ f : ℝ → ℝ, IsSlide r (fun z => f z.re) ∧ ∀ x : ℝ, (⟨x, y⟩ : ℂ) ∈ S ↔
      (⟨f x, y⟩ : ℂ) ∈ {z | (⟨z.re, H z.im⟩ : ℂ) ∈ S'} := fun y =>
    exists_matching hr (h.finite_level y) (hT.finite_level y) (fun x hx => h.abs_re_lt _ hx)
      (fun x hx => hT.abs_re_lt _ hx) (hcard y)
  obtain ⟨f₀, hf₀, hm₀⟩ := hends s
  obtain ⟨f₁, hf₁, hm₁⟩ := hends t
  obtain ⟨F, hF, hFm, hFs, hFt, -⟩ := exists_isSlide_of_ends hf₀ hf₁ hs ht (hs.trans hst).le
    h.finite_level (fun y hy x => (h.below ⟨x, y⟩ hy).trans ((h.below ⟨x, s⟩ le_rfl).symm.trans
      ((hm₀ x).trans ((hT.below _ le_rfl).trans (hT.below ⟨f₀ x, y⟩ hy).symm))))
    (fun y hy x => (h.above ⟨x, y⟩ hy).trans ((h.above ⟨x, t⟩ le_rfl).symm.trans
      ((hm₁ x).trans ((hT.above _ le_rfl).trans (hT.above ⟨f₁ x, y⟩ hy).symm))))
    L hL hLm ∅ (by simp)
  refine ⟨H, F, hH, hH', hHs, hHt, ?_, hF, fun z hz => ?_, fun z hz => ?_, fun z => hFm z.im z.re⟩
  · rw [turns_eq he, turns_eq he']
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
      exact ⟨e'[k], List.getElem_mem _, (hHe k hk (hlen ▸ hk)).1.symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
      exact ⟨_, ⟨e[k], List.getElem_mem _, rfl⟩, (hHe k (hlen ▸ hk) hk).1⟩
  · rw [hFs z hz, hFs _ le_rfl]
  · rw [hFt z hz, hFt _ le_rfl]

/-- The matching of two drawings keeps the number of points on the left. -/
theorem leftCount_carry {F : ℂ → ℝ} {H : ℝ → ℝ} (hF : IsSlide r F)
    (h : ∀ z, z ∈ S ↔ (⟨F z, H z.im⟩ : ℂ) ∈ S') (z : ℂ) :
    leftCount S' ⟨F z, H z.im⟩ = leftCount S z := by
  rw [leftCount_mk, ← Complex.eta z, leftCount_mk]
  have h1 : {x : ℝ | (⟨x, H z.im⟩ : ℂ) ∈ S' ∧ x < F z} =
      (fun x : ℝ => F ⟨x, z.im⟩) '' {x : ℝ | (⟨x, z.im⟩ : ℂ) ∈ S ∧ x < z.re} := by
    ext x
    constructor
    · rintro ⟨hx, hxz⟩
      obtain ⟨x, rfl⟩ := hF.surjective z.im x
      exact ⟨x, ⟨(h ⟨x, z.im⟩).2 hx, (hF.strictMono z.im).lt_iff_lt.1 hxz⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxz⟩, rfl⟩
      exact ⟨(h ⟨x, z.im⟩).1 hx, hF.strictMono z.im hxz⟩
  rw [h1, ncard_image_of_injective _ (hF.strictMono z.im).injective]

variable {a b : List Bool} {χ : List (Slab strandSig)} {M N : FramedCurves 0 a b}

/-- A framed tangle has as many ends as its word has letters. -/
theorem ncard_of_hasEnds {n : ℂ → ℂ} {u : Set ℝ} (h : HasEnds S n u a) {y : ℝ} (hy : y ∈ u) :
    {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.ncard = a.length := by
  obtain ⟨l, rfl, hl, hS⟩ := h
  have h1 : {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S} = (l.map Prod.fst).toFinset := by
    ext x
    simpa [eq_comm] using (hS ⟨x, y⟩ hy).1
  have h3 : (l.map Prod.fst).Nodup := (List.pairwise_map.2 hl).imp ne_of_lt
  rw [h1, ncard_coe_finset, List.toFinset_card_of_nodup h3, List.length_map, List.length_map]

theorem ncard_bottom (h : IsDrawing X v 0 1 r A w B (pic M)) : A.ncard = a.length := by
  rw [← ncard_of_hasEnds ((isMovie_still M).bottom 0) self_mem_Iic]
  exact congrArg _ (Set.ext fun x => (h.below ⟨x, 0⟩ le_rfl).symm)

theorem ncard_top (h : IsDrawing X v 0 1 r A w B (pic M)) : B.ncard = b.length := by
  rw [← ncard_of_hasEnds ((isMovie_still M).top 0) self_mem_Ici]
  exact congrArg _ (Set.ext fun x => (h.above ⟨x, 1⟩ le_rfl).symm)

/-- A framed tangle becomes vertical near its ends by a change `H` of the height. -/
theorem exists_squeeze {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hH' : ∀ y, 0 < deriv H y)
    (h0 : ∀ y, y ≤ 0 → H y = y) (h1 : ∀ y, 1 ≤ y → H y = y) (M : FramedCurves 0 a b) :
    ∃ M' : FramedCurves 0 a b, M.IsIsotopic M' ∧
      pic M' = {z | (⟨z.re, H (2 * z.im - 1 / 2)⟩ : ℂ) ∈ pic M} ∧ ∀ z ∈ pic M', ∃ c : ℝ, 0 < c ∧
        (nor M' z).re = c * (nor M ⟨z.re, H (2 * z.im - 1 / 2)⟩).re := by
  have hd : ∀ z : ℂ, HasFDerivAt (fun z : ℂ => H (2 * z.im - 1 / 2))
      (deriv H (2 * z.im - 1 / 2) • (2 : ℝ) • Complex.imCLM) z := fun z =>
    (hH.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
      ((Complex.imCLM.hasFDerivAt.const_mul 2).sub_const _)
  obtain ⟨M', h2, h3, h4⟩ := exists_vertical (g := fun z => H (2 * z.im - 1 / 2))
    (hH.comp ((contDiff_const.mul Complex.imCLM.contDiff).sub contDiff_const)) (fun z => by
      rw [(hd z).fderiv]
      simpa using hH' _) (fun z hz => by
      rw [h0 _ (by linarith)]
      linarith) (fun z hz => by
      rw [h1 _ (by linarith)]
      linarith) M
  exact ⟨M', h2, h3, fun z hz => h4 z hz (by rw [(hd z).fderiv]; simp)⟩

/-- **Framed tangles that draw the same word are isotopic.** -/
theorem Draws.isIsotopic (hM : Draws M χ) (hN : Draws N χ) : M.IsIsotopic N := by
  obtain ⟨X, v, A, B, hMD⟩ := hM.isDrawing
  obtain ⟨X', v', A', B', hND⟩ := hN.isDrawing
  obtain rfl := Subsingleton.elim X X'
  obtain ⟨H, F, hH, hH', hH0, hH1, hHt, hF, hF0, hF1, hFm⟩ := exists_carry (by norm_num) one_pos
    hMD hND ((ncard_bottom hMD).trans (ncard_bottom hND).symm) (s' := -1 / 2) (t' := 3 / 2)
    (by norm_num) (by norm_num)
  have hHm : StrictMono H := strictMono_of_deriv_pos hH'
  -- both framed tangles become vertical near the ends, with turning points at the same heights
  obtain ⟨M', hM', hMS, hMn⟩ := exists_squeeze contDiff_id (by simp) (fun _ _ => rfl)
    (fun _ _ => rfl) M
  obtain ⟨N', hN', hNS, hNn⟩ := exists_squeeze hH hH' hH0 hH1 N
  -- a slide carries the second one to the first one
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ → ℂ, ∀ z, κ z = ⟨z.re, 2 * z.im - 1 / 2⟩ := ⟨_, fun _ => rfl⟩
  have hFκ : IsSlide (1 / 2) fun z => F (κ z) := by
    have h1 : ContDiff ℝ ∞ κ := by
      rw [funext hκ]
      exact Complex.equivRealProdCLM.symm.contDiff.comp (Complex.reCLM.contDiff.prodMk
        ((contDiff_const.mul Complex.imCLM.contDiff).sub contDiff_const))
    refine ⟨hF.contDiff.comp h1, fun z => ?_, fun z hz => ?_⟩
    · have h2 := hasDerivAt_mk_left ((hF.contDiff.comp h1).differentiable (by simp)) z.re z.im
      have h3 := hasDerivAt_mk_left (hF.contDiff.differentiable (by simp)) z.re (κ z).im
      have h4 : (fun x : ℝ => F (κ ⟨x, z.im⟩)) = fun x : ℝ => F ⟨x, (κ z).im⟩ := by
        simp only [hκ]
      exact (hF.deriv_pos _).trans_eq (h3.unique (h4 ▸ h2))
    · rw [hF.eq_re _ (by rwa [hκ]), hκ]
  obtain ⟨N'', hN'', hNS', hNn'⟩ := exists_horizontal hFκ (fun z hz => by
    simp only [hκ]
    rw [hF0 _ (by simp; linarith), hF0 ⟨z.re, 2 * 0 - 1 / 2⟩ (by norm_num)]) (fun z hz => by
    simp only [hκ]
    rw [hF1 _ (by simp; linarith), hF1 ⟨z.re, 2 * 1 - 1 / 2⟩ (by norm_num)]) N'
  have hS : pic N'' = pic M' := by
    rw [hNS', hMS, hNS]
    ext z
    simpa [hκ] using (hFm (κ z)).symm
  refine hM'.trans (IsIsotopic.trans ?_ (hN'.trans hN'').symm)
  refine isIsotopic_of_shows (shows_self M') ⟨hS, fun z hz => ?_⟩
  have hMκ : ∀ z ∈ pic M', κ z ∈ pic M := fun z hz => by
    rw [hMS] at hz
    simpa [hκ] using hz
  refine exists_nor_eq_smul (E := {z ∈ pic M' | (κ z).im ∈ turns (pic M)}) isOpen_univ
    (fun z _ => Set.ext_iff.1 hS.symm z) ?_ (fun z hz hzE => ?_) z ⟨mem_univ _, hz⟩
  · refine ((finite_turns hMD).preimage (f := κ) fun z _ z' _ h => ?_).subset
      fun z hz => ⟨hMκ z hz.1, hz.2⟩
    simp only [hκ, Complex.mk.injEq] at h
    exact Complex.ext h.1 (by linarith)
  · have h1 : (κ z).im ∉ turns (pic M) := fun h => hzE ⟨hz.2, h⟩
    have h2 := hMκ z hz.2
    have h3 := (hFm _).1 h2
    have h4 : H (κ z).im ∉ turns (pic N) := by
      rw [← hHt]
      rintro ⟨y, hy, h⟩
      exact h1 (hHm.injective h ▸ hy)
    have h5 : turns (pic N) ∩ Iio (H (κ z).im) = H '' (turns (pic M) ∩ Iio (κ z).im) := by
      rw [← hHt, image_inter hHm.injective]
      ext y
      refine and_congr_right ?_
      rintro ⟨x, -, rfl⟩
      simp [hHm.lt_iff_lt, hHm.injective.eq_iff]
    have h6 := hN.direction _ h3 h4
    rw [leftCount_carry hF hFm] at h6
    change (row a χ (turns (pic N) ∩ Iio (H (κ z).im)).ncard)[_]? = _ at h6
    rw [h5, ncard_image_of_injective _ hHm.injective, hM.direction _ h2 h1, Option.some_inj,
      decide_eq_decide] at h6
    have h7 := re_nor_ne_zero h2 (by_contra fun h => h1 ⟨_, h2, rfl, h⟩)
    have h8 := re_nor_ne_zero h3 (by_contra fun h => h4 ⟨_, h3, rfl, h⟩)
    obtain ⟨c, hc, h9⟩ := hMn z hz.2
    obtain ⟨c', hc', h10⟩ := hNn' z (hS ▸ hz.2)
    obtain ⟨c'', hc'', h11⟩ := hNn ⟨F (κ z), z.im⟩ (by
      rw [hNS]
      simpa [hκ] using h3)
    have h12 : (⟨z.re, id (2 * z.im - 1 / 2)⟩ : ℂ) = κ z := (hκ z).symm
    have h13 : H (2 * z.im - 1 / 2) = H (κ z).im := by rw [hκ]
    rw [h9, h10, h11, h12, h13]
    have h14 : 0 < (nor M (κ z)).re * (nor N ⟨F (κ z), H (κ z).im⟩).re := by
      rcases h7.lt_or_gt with h | h
      · exact mul_pos_of_neg_of_neg h (h8.lt_of_le (not_lt.1 fun h' => h.not_gt (h6.2 h')))
      · exact mul_pos h (h6.1 h)
    have h15 := mul_pos (mul_pos hc (mul_pos hc' hc'')) h14
    exact h15.trans_eq (by ring)

end PlaneTangle
