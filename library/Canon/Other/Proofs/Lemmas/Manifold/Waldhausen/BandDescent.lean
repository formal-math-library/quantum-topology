import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Basic
import Canon.Other.Proofs.Lemmas.Topology.BandInjective
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.PieceMap

/-!
# Isotopies of a space cut along a band

Squeezing the band maps the core onto the space, the two copies of the middle onto the middle and
nothing else together. So a homeomorphism that fixes the middle and keeps its two sides is carried
by one of the core that fixes the copies, and an isotopy of that relative to the copies gives one
relative to the middle. When the middle is π₁-injective and the first fixes its path classes, so
does the second for the copies.

## Main results

* `Canon.SurfaceBand.exists_core_lift`
* `Canon.SurfaceBand.isIsotopicToIdRel_of_core`
* `Canon.SurfaceBand.fixesPathClasses_edge`
-/

noncomputable section

open Set Function Topology Filter
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon.SurfaceBand

variable {M : Type*} [TopologicalSpace M] {S : Set M} (u : SurfaceBand (∅ : Set M) S)

/-- The positive heights moved to those above one, the other heights below. -/
private def spread (t : ℝ) : ℝ :=
  if 0 < t then t / 2 + 1 else t / 2 - 1

/-- The heights on the side of `a` moved out beyond `a`, for `a` plus or minus one. -/
private def spreadSide (a t : ℝ) : ℝ :=
  a * min (a * t / 2 + 1) (2 * (a * t) + 2)

private theorem spread_mem {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) : spread t ∈ Icc (-2 : ℝ) 2 := by
  unfold spread
  split_ifs <;> constructor <;> linarith [ht.1, ht.2]

private theorem one_le_abs_spread {t : ℝ} : 1 ≤ |spread t| := by
  unfold spread
  split_ifs
  · exact le_abs.2 (.inl (by linarith))
  · exact le_abs.2 (.inr (by linarith))

private theorem spreadSide_two {a : ℝ} (ha : |a| = 1) :
    spreadSide a 2 = 2 ∧ spreadSide a (-2) = -2 ∧ spreadSide a 0 = a := by
  rcases (abs_eq one_pos.le).1 ha with rfl | rfl <;> norm_num [spreadSide]

private theorem spreadSide_eq {a t : ℝ} (ha : |a| = 1) (ht : 0 < a * t) :
    spreadSide a t = spread t := by
  rw [spreadSide, min_eq_left (by linarith), spread]
  rcases (abs_eq one_pos.le).1 ha with rfl | rfl
  · rw [if_pos (by linarith)]; ring
  · rw [if_neg (by linarith)]; ring

private theorem squeeze_spread (t : ℝ) : squeeze (spread t) = t := by
  unfold spread squeeze
  split_ifs with h
  · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring

private theorem continuousAt_spread {t : ℝ} (ht : t ≠ 0) : ContinuousAt spread t := by
  rcases ht.lt_or_gt with h | h
  · exact (by fun_prop : Continuous fun s : ℝ => s / 2 - 1).continuousAt.congr
      (eventuallyEq_of_mem (Iio_mem_nhds h) fun s hs => (if_neg (not_lt.2 (le_of_lt hs))).symm)
  · exact (by fun_prop : Continuous fun s : ℝ => s / 2 + 1).continuousAt.congr
      (eventuallyEq_of_mem (Ioi_mem_nhds h) fun s hs => (if_pos hs).symm)

/-- The squeeze of the band. -/
def squeezeMap : C(M, M) :=
  ⟨fun x => u.slide squeeze (1, x), u.continuous_slide_squeeze.comp (by fun_prop)⟩

/-- The squeeze is homotopic to the identity. -/
def squeezeHomotopy : (ContinuousMap.id M).Homotopy u.squeezeMap where
  toFun := u.slide squeeze
  continuous_toFun := u.continuous_slide_squeeze
  map_zero_left x := u.slide_zero _ x
  map_one_left _ := rfl

private theorem slide_band_one {f : ℝ → ℝ} (q : S × Icc (-2 : ℝ) 2) (hf : f q.2 ∈ Icc (-2 : ℝ) 2) :
    u.slide f (1, u.band q) = u.band (q.1, ⟨f q.2, hf⟩) := by
  rw [slide_band]
  exact congrArg (fun t => u.band (q.1, t)) (Subtype.ext (by rw [coe_moveHeight hf]; simp))

theorem squeezeMap_band (q : S × Icc (-2 : ℝ) 2) :
    u.squeezeMap (u.band q) = u.band (q.1, ⟨squeeze q.2, squeeze_mem q.2.2⟩) :=
  u.slide_band_one q (squeeze_mem q.2.2)

private theorem band_mem_edge_iff (q : S × Icc (-2 : ℝ) 2) :
    u.band q ∈ u.edge ↔ |(q.2 : ℝ)| = 1 := by
  rw [edge, empty_inter, empty_union]
  exact u.isClosedEmbedding.injective.mem_set_image

/-- The copies of the middle are what the squeeze takes to it. -/
theorem squeezeMap_mem_iff {x : M} (hx : x ∈ u.core) : u.squeezeMap x ∈ S ↔ x ∈ u.edge := by
  by_cases h : x ∈ range u.band
  · obtain ⟨q, rfl⟩ := h
    rw [squeezeMap_band, band_mem_iff_mem, band_mem_edge_iff]
    have h1 := (u.band_mem_core_iff q).1 hx
    refine ⟨fun h0 => le_antisymm ?_ h1, fun h' => ?_⟩
    · by_contra hlt
      rcases lt_or_ge 1 (q.2 : ℝ) with h2 | h2
      · exact (squeeze_pos h2).ne' h0
      · have h3 : 1 < -(q.2 : ℝ) := by
          rcases le_abs'.1 h1 with h4 | h4
          · rcases h4.lt_or_eq with h5 | h5
            · linarith
            · exact absurd (by rw [h5]; norm_num) hlt
          · exact absurd (by rw [abs_of_nonneg (by linarith)]; linarith) hlt
        have := squeeze_pos h3
        rw [squeeze_neg] at this
        linarith
    · rcases (abs_eq one_pos.le).1 h' with h'' | h'' <;> simp [h'', squeeze_one, squeeze_neg_one]
  · rw [show u.squeezeMap x = x from u.slide_of_notMem _ _ h]
    refine ⟨fun hS => absurd ⟨(⟨x, hS⟩, ⟨0, by norm_num⟩), u.band_zero ⟨x, hS⟩⟩ h, fun he => ?_⟩
    rw [edge, empty_inter, empty_union] at he
    exact absurd (image_subset_range _ _ he) h

theorem squeezeMap_slide_spread (y : M) : u.squeezeMap (u.slide spread (1, y)) = y := by
  by_cases h : y ∈ range u.band
  · obtain ⟨q, rfl⟩ := h
    rw [u.slide_band_one q (spread_mem q.2.2), squeezeMap_band]
    exact congrArg u.band (Prod.ext rfl (Subtype.ext (squeeze_spread _)))
  · rw [u.slide_of_notMem spread 1 h]
    exact u.slide_of_notMem squeeze 1 h

theorem slide_spread_mem_core (y : M) : u.slide spread (1, y) ∈ u.core := by
  by_cases h : y ∈ range u.band
  · obtain ⟨q, rfl⟩ := h
    rw [u.slide_band_one q (spread_mem q.2.2), band_mem_core_iff]
    exact one_le_abs_spread
  · rw [u.slide_of_notMem spread 1 h]
    exact fun hs => h (image_subset_range _ _ hs)

/-- Off the copies of the middle the squeeze has an inverse. -/
theorem slide_spread_squeezeMap {x : M} (hx : x ∈ u.core) (he : x ∉ u.edge) :
    u.slide spread (1, u.squeezeMap x) = x := by
  by_cases h : x ∈ range u.band
  · obtain ⟨q, rfl⟩ := h
    rw [squeezeMap_band, u.slide_band_one _ (spread_mem (squeeze_mem q.2.2))]
    refine congrArg u.band (Prod.ext rfl (Subtype.ext ?_))
    show spread (squeeze q.2) = (q.2 : ℝ)
    rcases le_abs'.1 ((u.band_mem_core_iff q).1 hx) with h1 | h1
    · rw [spread, squeeze, max_eq_right (by linarith), min_eq_left (by linarith),
        if_neg (by linarith)]
      ring
    · have h2 : 1 < (q.2 : ℝ) := h1.lt_of_ne fun h2 => he ((u.band_mem_edge_iff q).2 (by
        rw [← h2, abs_one]))
      rw [spread, if_pos (squeeze_pos h2), squeeze, max_eq_left (by linarith),
        min_eq_right (by linarith)]
      ring
  · rw [show u.squeezeMap x = x from u.slide_of_notMem _ _ h]
    exact u.slide_of_notMem _ _ h

variable [T2Space M] [CompactSpace M]

/-- A homeomorphism that fixes the middle and keeps its sides is carried by one of the core that
fixes the copies of the middle. -/
theorem exists_core_lift {f : M ≃ₜ M} (hfix : EqOn f id S)
    (hside : ∀ s : S, ∀ᶠ q in 𝓝 ((s, ⟨0, by norm_num⟩) : S × Icc (-2 : ℝ) 2),
      (q.2 : ℝ) ≠ 0 →
        ∃ q' : S × Icc (-2 : ℝ) 2, f (u.band q) = u.band q' ∧ 0 < (q.2 : ℝ) * q'.2) :
    ∃ g : u.core ≃ₜ u.core, (∀ x : u.core, u.squeezeMap (g x) = f (u.squeezeMap x)) ∧
      ∀ x : u.core, (x : M) ∈ u.edge → g x = x := by
  classical
  have : CompactSpace u.core := isCompact_iff_compactSpace.1 u.isClosed_core.isCompact
  have hmemS : ∀ {z}, f z ∈ S → z ∈ S := fun {z} h =>
    f.injective (hfix h) ▸ h
  let g : u.core → u.core := fun x =>
    if (x : M) ∈ u.edge then x else ⟨u.slide spread (1, f (u.squeezeMap x)),
      u.slide_spread_mem_core _⟩
  have hg : ∀ x, u.squeezeMap (g x) = f (u.squeezeMap x) := fun x => by
    by_cases h : (x : M) ∈ u.edge
    · simp only [g, if_pos h]
      exact (hfix ((u.squeezeMap_mem_iff x.2).2 h)).symm
    · simp only [g, if_neg h]
      exact u.squeezeMap_slide_spread _
  have hge : ∀ x : u.core, (x : M) ∈ u.edge → g x = x := fun x h => if_pos h
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x => IsInducing.subtypeVal.continuousAt_iff.2 ?_
    have hO : Continuous fun y : u.core => f (u.squeezeMap y) :=
      f.continuous.comp (u.squeezeMap.continuous.comp continuous_subtype_val)
    by_cases hx : (x : M) ∈ u.edge
    · -- near a copy of the middle the side is kept
      have he := hx
      rw [edge, empty_inter, empty_union] at he
      obtain ⟨q, hq : |(q.2 : ℝ)| = 1, hqx⟩ := he
      set a : ℝ := (q.2 : ℝ) with haq
      have ha2 : a * a = 1 := by rw [← abs_mul_abs_self, hq, one_mul]
      let V : Set (S × Icc (-2 : ℝ) 2) := {z | 0 < a * (z.2 : ℝ) ∧ |(z.2 : ℝ)| < 2}
      have hh : Continuous fun z : S × Icc (-2 : ℝ) 2 => (z.2 : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      have hV : IsOpen (u.band '' V) := by
        obtain ⟨W, hW, hWV⟩ := u.isClosedEmbedding.isInducing.isOpen_iff.1
          ((isOpen_lt continuous_const (continuous_const.mul hh)).inter
            (isOpen_lt hh.abs continuous_const) : IsOpen V)
        rw [show u.band '' V = W ∩ u.band '' {z | |(z.2 : ℝ)| < 2} from ?_]
        · exact hW.inter u.isOpen_inside
        · ext w
          constructor
          · rintro ⟨z, hz, rfl⟩
            exact ⟨(hWV.ge hz : z ∈ u.band ⁻¹' W), z, hz.2, rfl⟩
          · rintro ⟨hw, z, -, rfl⟩
            exact ⟨z, (hWV.le hw : z ∈ V), rfl⟩
      obtain ⟨ha₂, ha₂', ha₀⟩ := spreadSide_two hq
      let G : u.core → M := fun y => u.slide (spreadSide a) (1, f (u.squeezeMap y))
      have hG : Continuous G :=
        continuousOn_univ.1 ((u.continuousOn_slide (Z := univ) ha₂ ha₂'
          fun _ _ => (by unfold spreadSide; fun_prop)).comp
            (continuous_const.prodMk hO).continuousOn fun y _ => ⟨trivial, trivial⟩)
      refine hG.continuousAt.congr ?_
      let w : S × Icc (-2 : ℝ) 2 → S × Icc (-2 : ℝ) 2 :=
        fun z => (z.1, ⟨squeeze z.2, squeeze_mem z.2.2⟩)
      have hw : Continuous w :=
        continuous_fst.prodMk ((continuous_squeeze.comp hh).subtype_mk _)
      have hwq : w q = (q.1, ⟨0, by norm_num⟩) := Prod.ext rfl (Subtype.ext (by
        rcases (abs_eq one_pos.le).1 hq with h | h <;>
          simp [w, ← haq, h, squeeze_one, squeeze_neg_one]))
      have hev' := hw.continuousAt.eventually (hwq.symm ▸ hside q.1)
      rw [u.isClosedEmbedding.isInducing.nhds_eq_comap, eventually_comap, hqx] at hev'
      filter_upwards [continuous_subtype_val.continuousAt.eventually hev',
        (hV.preimage continuous_subtype_val).mem_nhds
          ⟨q, ⟨by rw [← haq, ha2]; exact one_pos, by rw [← haq, hq]; exact one_lt_two⟩, hqx⟩]
        with y hy hyV
      obtain ⟨z, ⟨hz0, hz2⟩, hzy⟩ := hyV
      have hz1 : 1 ≤ |(z.2 : ℝ)| := (u.band_mem_core_iff z).1 (hzy ▸ y.2)
      have hyπ : u.squeezeMap y = u.band (w z) := by rw [← hzy, squeezeMap_band]
      show u.slide (spreadSide a) (1, f (u.squeezeMap y)) = (g y : M)
      by_cases hye : (y : M) ∈ u.edge
      · have hz' := (u.band_mem_edge_iff z).1 (hzy ▸ hye)
        have hza : (z.2 : ℝ) = a := by
          rcases (abs_eq one_pos.le).1 hz' with h | h <;>
            rcases (abs_eq one_pos.le).1 hq with h' | h' <;> rw [h, h'] at hz0 ⊢ <;> linarith
        have hs0 : squeeze (z.2 : ℝ) = 0 := by
          rcases (abs_eq one_pos.le).1 hz' with h | h <;> simp [h, squeeze_one, squeeze_neg_one]
        have hval : spreadSide a (squeeze (z.2 : ℝ)) = z.2 := by rw [hs0, ha₀, hza]
        rw [hge y hye, hfix ((u.squeezeMap_mem_iff y.2).2 hye), id, hyπ,
          u.slide_band_one _ (hval.symm ▸ z.2.2 : spreadSide a (squeeze (z.2 : ℝ)) ∈ _), ← hzy]
        exact congrArg u.band (Prod.ext rfl (Subtype.ext hval))
      · have hz' : 1 < |(z.2 : ℝ)| := hz1.lt_of_ne fun h => hye (by
          rw [← hzy, band_mem_edge_iff, ← h])
        have hsgn : 0 < a * squeeze (z.2 : ℝ) := by
          rcases (abs_eq one_pos.le).1 hq with h | h <;> rw [h] at hz0 ⊢
          · rw [one_mul] at hz0 ⊢
            exact squeeze_pos (by rwa [abs_of_pos hz0] at hz')
          · rw [neg_one_mul] at hz0 ⊢
            rw [← squeeze_neg]
            exact squeeze_pos (by rwa [← abs_neg, abs_of_pos hz0] at hz')
        obtain ⟨q', hq', hq'0⟩ := hy z hzy (right_ne_zero_of_mul hsgn.ne')
        have hq'a : 0 < a * (q'.2 : ℝ) := by
          have := mul_pos hsgn hq'0
          have h3 : (0 : ℝ) < (squeeze z.2) * squeeze z.2 :=
            mul_self_pos.2 (right_ne_zero_of_mul hsgn.ne')
          refine pos_of_mul_pos_left (b := squeeze z.2 * squeeze z.2) ?_ h3.le
          calc (0 : ℝ) < a * squeeze z.2 * (squeeze z.2 * q'.2) := this
            _ = a * q'.2 * (squeeze z.2 * squeeze z.2) := by ring
        have hup := spreadSide_eq hq hq'a
        simp only [g, if_neg hye]
        rw [hyπ, hq', u.slide_band_one q' (hup ▸ spread_mem q'.2.2),
          u.slide_band_one q' (spread_mem q'.2.2)]
        exact congrArg u.band (Prod.ext rfl (Subtype.ext hup))
    · have hns : f (u.squeezeMap x) ∈ Sᶜ := fun h => hx ((u.squeezeMap_mem_iff x.2).1 (hmemS h))
      have hec : IsClosed u.edge := by
        rw [edge, empty_inter, empty_union]
        exact u.isClosedEmbedding.isClosedMap _ (isClosed_eq (by fun_prop) continuous_const)
      refine ContinuousAt.congr (f := fun y : u.core => u.slide spread (1, f (u.squeezeMap y))) ?_
        ((hec.preimage continuous_subtype_val).isOpen_compl.eventually_mem hx |>.mono fun y hy =>
          by simp only [g, comp_apply, if_neg (show (y : M) ∉ u.edge from hy)])
      refine ((u.continuousOn_slide (Z := Sᶜ) (by norm_num [spread]) (by norm_num [spread])
        fun z hz => continuousAt_spread fun h => hz ((u.band_mem_iff_mem z).2 h)).continuousAt
          ?_).comp (f := fun y : u.core => ((1 : I), f (u.squeezeMap y)))
            (continuous_const.prodMk hO).continuousAt
      exact prod_mem_nhds univ_mem (u.isClosed_surface.isOpen_compl.mem_nhds hns)
  have hgb : Bijective g := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have h := f.injective ((hg x).symm.trans
        ((congrArg (fun w : u.core => u.squeezeMap w) hxy).trans (hg y)))
      by_cases hx : (x : M) ∈ u.edge
      · have hy : (y : M) ∈ u.edge :=
          (u.squeezeMap_mem_iff y.2).1 (h ▸ (u.squeezeMap_mem_iff x.2).2 hx)
        rwa [hge x hx, hge y hy] at hxy
      · have hy : (y : M) ∉ u.edge := fun hy =>
          hx ((u.squeezeMap_mem_iff x.2).1 (h ▸ (u.squeezeMap_mem_iff y.2).2 hy))
        exact Subtype.ext (by
          rw [← u.slide_spread_squeezeMap x.2 hx, h, u.slide_spread_squeezeMap y.2 hy])
    · by_cases hy : (y : M) ∈ u.edge
      · exact ⟨y, hge y hy⟩
      · refine ⟨⟨_, u.slide_spread_mem_core (f.symm (u.squeezeMap y))⟩, ?_⟩
        have h := hg ⟨_, u.slide_spread_mem_core (f.symm (u.squeezeMap y))⟩
        rw [u.squeezeMap_slide_spread, f.apply_symm_apply] at h
        refine Subtype.ext ?_
        have hne : ((g ⟨_, u.slide_spread_mem_core (f.symm (u.squeezeMap y))⟩ : u.core) : M) ∉
            u.edge := fun he => hy ((u.squeezeMap_mem_iff y.2).1
              (h ▸ (u.squeezeMap_mem_iff (g _).2).2 he))
        rw [← u.slide_spread_squeezeMap (g _).2 hne, h, u.slide_spread_squeezeMap y.2 hy]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb) hgc, hg, hge⟩

/-- An isotopy of the core relative to the copies of the middle descends. -/
theorem isIsotopicToIdRel_of_core {f : M ≃ₜ M} {g : u.core ≃ₜ u.core}
    (hg : ∀ x : u.core, u.squeezeMap (g x) = f (u.squeezeMap x))
    (h : IsIsotopicToIdRel {x : u.core | (x : M) ∈ u.edge} g) : IsIsotopicToIdRel S f := by
  have : CompactSpace u.core := isCompact_iff_compactSpace.1 u.isClosed_core.isCompact
  obtain ⟨G, hG, hG0, hG1, hGe⟩ := h
  let P : I × u.core → I × M := Prod.map id fun x => u.squeezeMap x
  let sec : M → u.core := fun y => ⟨_, u.slide_spread_mem_core y⟩
  have hsec : ∀ y, u.squeezeMap (sec y) = y := u.squeezeMap_slide_spread
  have hPq : IsQuotientMap P :=
    IsQuotientMap.of_surjective_continuous (fun p => ⟨(p.1, sec p.2), Prod.ext rfl (hsec p.2)⟩)
      (continuous_id.prodMap (u.squeezeMap.continuous.comp continuous_subtype_val))
  have key : ∀ (H : I × u.core ≃ₜ I × u.core), (∀ p, (H p).1 = p.1) →
      (∀ s, ∀ x : u.core, (x : M) ∈ u.edge → H (s, x) = (s, x)) →
      ∀ p, P (H (p.1, sec (P p).2)) = P (H p) := fun H _ hH p => by
    by_cases he : (p.2 : M) ∈ u.edge
    · have h' : ((sec (P p).2 : u.core) : M) ∈ u.edge := (u.squeezeMap_mem_iff (sec _).2).1
        ((hsec _).symm ▸ (u.squeezeMap_mem_iff p.2.2).2 he)
      rw [hH _ _ h', hH p.1 p.2 he]
      exact Prod.ext rfl (hsec _)
    · rw [show sec (P p).2 = p.2 from Subtype.ext (u.slide_spread_squeezeMap p.2.2 he)]
  let K : (I × u.core ≃ₜ I × u.core) → I × M → I × M := fun H p => P (H (p.1, sec p.2))
  have hK : ∀ (H : I × u.core ≃ₜ I × u.core), (∀ p, (H p).1 = p.1) →
      (∀ s, ∀ x : u.core, (x : M) ∈ u.edge → H (s, x) = (s, x)) → ∀ p, K H (P p) = P (H p) :=
    fun H h1 h2 p => key H h1 h2 p
  have hGs : ∀ p, (G.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← G.apply_symm_apply p, hG]
  have hGse : ∀ s, ∀ x : u.core, (x : M) ∈ u.edge → G.symm (s, x) = (s, x) := fun s x hx =>
    G.symm_apply_eq.2 (hGe s x hx).symm
  have hcont : ∀ (H : I × u.core ≃ₜ I × u.core), (∀ p, (H p).1 = p.1) →
      (∀ s, ∀ x : u.core, (x : M) ∈ u.edge → H (s, x) = (s, x)) → Continuous (K H) :=
    fun H h1 h2 => hPq.continuous_iff.2 <| by
      rw [show K H ∘ P = P ∘ H from funext (hK H h1 h2)]
      exact hPq.continuous.comp H.continuous
  have hinv : ∀ (H H' : I × u.core ≃ₜ I × u.core), (∀ p, (H' p).1 = p.1) →
      (∀ s, ∀ x : u.core, (x : M) ∈ u.edge → H' (s, x) = (s, x)) → (∀ p, H' (H p) = p) →
      LeftInverse (K H') (K H) := fun H H' h1 h2 h3 p => by
    rw [show K H p = P (H (p.1, sec p.2)) from rfl, hK H' h1 h2, h3]
    exact Prod.ext rfl (hsec p.2)
  let F : I × M ≃ₜ I × M :=
    { toFun := K G
      invFun := K G.symm
      left_inv := hinv G G.symm hGs hGse G.symm_apply_apply
      right_inv := hinv G.symm G hG hGe G.apply_symm_apply
      continuous_toFun := hcont G hG hGe
      continuous_invFun := hcont G.symm hGs hGse }
  refine ⟨F, fun p => hG (p.1, sec p.2), fun y => ?_, fun y => ?_, fun s y hy => ?_⟩
  · show P (G (0, sec y)) = _
    rw [hG0]
    exact Prod.ext rfl (hsec y)
  · show P (G (1, sec y)) = _
    rw [hG1]
    exact Prod.ext rfl ((hg _).trans (congrArg f (hsec y)))
  · show P (G (s, sec y)) = _
    rw [hGe s _ ((u.squeezeMap_mem_iff (sec y).2).1 ((hsec y).symm ▸ hy))]
    exact Prod.ext rfl (hsec y)

omit [T2Space M] [CompactSpace M] in
/-- The homeomorphism of the core fixes the path classes of the copies of a π₁-injective middle
when the one below fixes those of the middle. -/
theorem fixesPathClasses_edge
    (hnice : ∀ x : M, ∀ O ∈ 𝓝 x,
      ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hinj : ∀ x : S, Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) x))
    {f : M ≃ₜ M} (hf : FixesPathClasses S (f : C(M, M))) {g : u.core ≃ₜ u.core}
    (hg : ∀ x : u.core, u.squeezeMap (g x) = f (u.squeezeMap x))
    (hge : ∀ x : u.core, (x : M) ∈ u.edge → g x = x) :
    FixesPathClasses {x : u.core | (x : M) ∈ u.edge} (g : C(u.core, u.core)) := by
  intro x hx y hy γ
  refine ⟨hge x hx, hge y hy, Path.Homotopic.Quotient.eq.1 (u.injective_map_core hnice hinj x y ?_)⟩
  let ι : C(u.core, M) := ⟨Subtype.val, continuous_subtype_val⟩
  set γ' := (γ.map g.continuous).cast (hge x hx).symm (hge y hy).symm
  show (qmk γ').map ι = (qmk γ).map ι
  obtain ⟨hfx, hfy, hh⟩ := hf _ ((u.squeezeMap_mem_iff x.2).2 hx) _
    ((u.squeezeMap_mem_iff y.2).2 hy) ((γ.map ι.continuous).map u.squeezeMap.continuous)
  have heq : (γ'.map ι.continuous).map u.squeezeMap.continuous =
      (((γ.map ι.continuous).map u.squeezeMap.continuous).map f.continuous).cast hfx.symm
        hfy.symm := Path.ext (funext fun t => hg (γ t))
  have h1 := evalAt_trans_map u.squeezeHomotopy ((qmk γ').map ι)
  have h2 := evalAt_trans_map u.squeezeHomotopy ((qmk γ).map ι)
  have h3 : ((qmk γ').map ι).map u.squeezeMap = ((qmk γ).map ι).map u.squeezeMap :=
    (congrArg qmk heq).trans (Path.Homotopic.Quotient.eq.2 hh)
  rw [h3, h2] at h1
  have h4 := congrArg (fun r => Quotient.trans r
    (qmk (u.squeezeHomotopy.evalAt (ι y)) : Quotient (ι y) (u.squeezeMap (ι y))).symm) h1.symm
  simpa [Path.Homotopic.Quotient.trans_assoc] using h4

end Canon.SurfaceBand

end
