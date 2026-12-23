/-
The pieces of a family of bands that are widened, or to which a band is added.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.BandFamily

/-!
# Refining a family of bands

When the bands of a family are widened by a change of height each piece shrinks to one piece, off
the ends of the old bands.  When a band is added inside a piece, the other pieces stay and each
new piece in that one reaches the new band.

## Main definitions

* `NormalSurfaces.TorusUniqueness.Widening`: a change of height that widens the band.
* `NormalSurfaces.TorusUniqueness.BandFamily.widen`: the bands after a change of height.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_widening`: widenings as slight as we please.
* `NormalSurfaces.TorusUniqueness.BandFamily.piece_widen`: the shrunk pieces.
* `NormalSurfaces.TorusUniqueness.BandFamily.exists_end_mem_piece_snoc`: new pieces reach the new
  band.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

set_option quotPrecheck false in
/-- An odd, increasing, smooth change of height that carries `1` above `1`. -/
structure Widening where
  /-- The change of height. -/
  toFun : ℝ → ℝ
  contDiff : ContDiff ℝ ∞ toFun
  deriv_ne_zero : ∀ t, deriv toFun t ≠ 0
  strictMono : StrictMono toFun
  map_neg : ∀ t, toFun (-t) = -toFun t
  one_lt : 1 < toFun 1

namespace Widening

variable (h : Widening)

@[simp]
theorem map_zero : h.toFun 0 = 0 := by
  have := h.map_neg 0
  rw [neg_zero] at this
  linarith

theorem abs_apply (t : ℝ) : |h.toFun t| = h.toFun |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (h.map_zero ▸ h.strictMono.monotone ht)]
  · rw [abs_of_nonpos ht, h.map_neg, abs_of_nonpos (h.map_zero ▸ h.strictMono.monotone ht)]

theorem lt_abs_apply_iff {t : ℝ} : |h.toFun t| < h.toFun 1 ↔ |t| < 1 := by
  rw [h.abs_apply, h.strictMono.lt_iff_lt]

theorem exists_apply_eq {s : ℝ} (hs : |s| < h.toFun 1) : ∃ t, |t| < 1 ∧ h.toFun t = s := by
  obtain ⟨t, -, rfl⟩ := intermediate_value_Icc (neg_le_self zero_le_one)
    h.contDiff.continuous.continuousOn
    (show s ∈ Icc (h.toFun (-1)) (h.toFun 1) from
      ⟨by rw [h.map_neg]; linarith [(abs_lt.1 hs).1], (abs_lt.1 hs).2.le⟩)
  exact ⟨t, h.lt_abs_apply_iff.1 hs, rfl⟩

theorem isOpenEmbedding_prodMap : IsOpenEmbedding
    (Prod.map id h.toFun : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ) :=
  have hd : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      ∞ (Prod.map id h.toFun : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ) :=
    isLocalDiffeomorphAt_height h.contDiff h.deriv_ne_zero
  .of_continuous_injective_isOpenMap hd.contMDiff.continuous
    (injective_id.prodMap h.strictMono.injective) hd.isLocalHomeomorph.isOpenMap

end Widening

/-- There are widenings with values as near to `[-1, 1]` as we please. -/
theorem exists_widening {a : ℝ} (ha : 1 < a) : ∃ h : Widening, ∀ t, |h.toFun t| < a := by
  have hπ := Real.pi_pos
  set θ := Real.pi / (a + 1)
  have hθ0 : 0 < θ := by positivity
  have hθ : θ < Real.pi / 2 := by
    have : 2 < a + 1 := by linarith
    exact div_lt_div_of_pos_left hπ two_pos this
  set κ := Real.tan θ
  have hκ : 0 < κ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ
  have hC : 0 < 2 * a / Real.pi := by positivity
  refine ⟨
    { toFun := fun t => 2 * a / Real.pi * Real.arctan (κ * t)
      contDiff := contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id))
      deriv_ne_zero := fun t => ?_
      strictMono := fun x y hxy => mul_lt_mul_of_pos_left
        (Real.arctan_strictMono (mul_lt_mul_of_pos_left hxy hκ)) hC
      map_neg := fun t => by rw [mul_neg, Real.arctan_neg, mul_neg]
      one_lt := ?_ }, fun t => ?_⟩
  · have h : HasDerivAt (fun t => 2 * a / Real.pi * Real.arctan (κ * t))
        (2 * a / Real.pi * (1 / (1 + (κ * t) ^ 2) * (κ * 1))) t :=
      (((hasDerivAt_id t).const_mul κ).arctan).const_mul _
    rw [h.deriv]
    positivity
  · rw [mul_one, Real.arctan_tan (by linarith) hθ]
    rw [show 2 * a / Real.pi * θ = 2 * a / (a + 1) by simp only [θ]; field_simp]
    rw [one_lt_div (by linarith)]
    linarith
  · show |2 * a / Real.pi * Real.arctan (κ * t)| < a
    rw [abs_mul, abs_of_pos hC]
    refine (mul_lt_mul_of_pos_left (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _,
      Real.arctan_lt_pi_div_two _⟩) hC).trans_eq ?_
    field_simp

namespace BandFamily

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  (S : BandFamily M)

/-- The bands after a change of height. -/
def widen (h : Widening) : BandFamily M where
  n := S.n
  band i := S.band i ∘ Prod.map id h.toFun
  isOpenEmbedding i := (S.isOpenEmbedding i).comp h.isOpenEmbedding_prodMap
  isLocalDiffeomorphAt i p :=
    (isLocalDiffeomorphAt_height h.contDiff h.deriv_ne_zero p).comp (K := 𝓡∂ 3) (P := M)
      (S.isLocalDiffeomorphAt i _)
  pairwise_disjoint _ _ hij := (S.pairwise_disjoint hij).mono (range_comp_subset_range _ _)
    (range_comp_subset_range _ _)
  range_subset_interior i := (range_comp_subset_range _ _).trans (S.range_subset_interior i)
  isPi1Injective i := by simpa using S.isPi1Injective i

variable (h : Widening)

theorem mem_cut_widen_iff {y : M} :
    y ∈ (S.widen h).cut ↔ ∀ i p, S.band i p = y → h.toFun 1 ≤ |p.2| := by
  rw [(S.widen h).mem_cut_iff]
  constructor
  · intro hy i p hp
    by_contra hlt
    obtain ⟨t, ht, hts⟩ := h.exists_apply_eq (not_le.1 hlt)
    refine (hy i (p.1, t) ?_).not_gt ht
    show S.band i (p.1, h.toFun t) = y
    rw [hts, Prod.mk.eta, hp]
  · intro hy i p hp
    exact not_lt.1 fun hlt => (hy i _ hp).not_gt (h.lt_abs_apply_iff.2 hlt)

theorem cut_widen_subset : (S.widen h).cut ⊆ S.cut \ S.ends := by
  intro y hy
  rw [mem_cut_widen_iff] at hy
  refine ⟨S.mem_cut_iff.2 fun i p hp => h.one_lt.le.trans (hy i p hp), ?_⟩
  simp only [ends, mem_iUnion, mem_image]
  rintro ⟨i, p, hp, hpy⟩
  have := hy i p hpy
  have h1 : |p.2| = 1 := by rcases hp with e | e <;> simp [e]
  linarith [h.one_lt]

variable [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- A piece shrinks to one piece when the bands are widened. -/
theorem piece_widen {x : M} (hx : x ∈ (S.widen h).cut) :
    (S.widen h).piece x = S.piece x ∩ (S.widen h).cut := by
  refine Subset.antisymm (subset_inter
    (connectedComponentIn_mono x fun y hy => (S.cut_widen_subset h hy).1)
    (connectedComponentIn_subset _ _)) ?_
  obtain ⟨c, hc, -, -, hcut, -, himg⟩ := S.exists_collar
  have hcc : IsCompact (⋃₀ S.tori) := S.isCompact_union
  have : CompactSpace ↥(⋃₀ S.tori) := isCompact_iff_compactSpace.1 hcc
  set b := h.toFun 1
  have hb : (S.widen h).cut = (c '' {p | p.2 ∈ Ioo (-b) b})ᶜ := by
    ext y
    rw [mem_cut_widen_iff, himg]
    simp only [mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and, mem_ofPred_eq]
    exact ⟨fun hy i p hp hpy => (hy i p hpy).not_gt (abs_lt.2 hp),
      fun hy i p hpy => not_lt.1 fun hlt => hy i p (abs_lt.1 hlt) hpy⟩
  have hband : IsClosed (c '' {p | p.2 ∈ Icc (-b) b}) := by
    rw [show {p : ↥(⋃₀ S.tori) × ℝ | p.2 ∈ Icc (-b) b} = univ ×ˢ Icc (-b) b by ext p; simp]
    exact ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  -- the retraction onto the shrunk cut manifold
  let out : ℝ → ℝ := fun t => t * max 1 (b / |t|)
  let ρ : M → M := Function.extend c (fun p => c (p.1, out p.2)) id
  have hron : ∀ p, ρ (c p) = c (p.1, out p.2) := fun p => hc.injective.extend_apply _ _ p
  have hfix : ∀ y ∈ (S.widen h).cut, ρ y = y := fun y hy => by
    by_cases hyc : y ∈ range c
    · obtain ⟨p, rfl⟩ := hyc
      have hbp : b ≤ |p.2| := not_lt.1 fun hlt => (hb ▸ hy :) ⟨p, abs_lt.1 hlt, rfl⟩
      rw [hron, show out p.2 = p.2 by
        simp [out, max_eq_left (div_le_one_of_le₀ hbp (abs_nonneg _))]]
    · exact Function.extend_apply' _ _ y hyc
  have hone : ∀ p, c p ∈ S.cut → 1 ≤ |p.2| := fun p hp =>
    not_lt.1 fun hlt => (hcut.symm ▸ hp :) ⟨p, abs_lt.1 hlt, rfl⟩
  have hout : ∀ y ∈ S.cut, ρ y ∈ (S.widen h).cut := fun y hy => by
    by_cases hyc : y ∈ range c
    · obtain ⟨p, rfl⟩ := hyc
      rw [hron, hb]
      rintro ⟨q, hq, hqe⟩
      rw [hc.injective hqe] at hq
      have hp := zero_lt_one.trans_le (hone p hy)
      refine (abs_lt.2 hq).not_ge ?_
      show b ≤ |p.2 * max 1 (b / |p.2|)|
      rw [abs_mul, abs_of_nonneg
        (zero_le_one.trans (le_max_left _ _) : 0 ≤ max 1 (b / |p.2|))]
      calc b = |p.2| * (b / |p.2|) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hp.le
    · rw [show ρ y = y from Function.extend_apply' _ _ y hyc, hb]
      exact fun ⟨q, _, hq⟩ => hyc ⟨q, hq⟩
  have hcont : ContinuousOn ρ S.cut := fun y hy => by
    by_cases hyc : y ∈ range c
    · obtain ⟨p, rfl⟩ := hyc
      refine (hc.continuousAt_iff.1 ?_).continuousWithinAt
      rw [show ρ ∘ c = fun p => c (p.1, out p.2) from funext hron]
      refine hc.continuous.continuousAt.comp (continuousAt_fst.prodMk ?_)
      exact continuousAt_snd.mul (continuousAt_const.max (continuousAt_const.div
        continuousAt_snd.abs (zero_lt_one.trans_le (hone p hy)).ne'))
    · refine (continuousAt_id.congr (Filter.eventually_of_mem
        (hband.isOpen_compl.mem_nhds fun hy' => hyc (image_subset_range _ _ hy'))
        fun z hz => ?_)).continuousWithinAt
      by_cases hzc : z ∈ range c
      · obtain ⟨p, rfl⟩ := hzc
        have hbp : b ≤ |p.2| := not_lt.1 fun hlt => hz ⟨p, abs_le.1 hlt.le, rfl⟩
        exact (hfix _ (hb ▸ fun ⟨q, hq, hqe⟩ =>
          hz ⟨q, Ioo_subset_Icc_self hq, hqe⟩)).symm
      · exact (Function.extend_apply' _ _ z hzc).symm
  have hpiece : ∀ y ∈ S.cut, ρ y ∈ S.piece y := fun y hy => by
    by_cases hyc : y ∈ range c
    · obtain ⟨p, rfl⟩ := hyc
      rw [hron]
      have hseg : IsPreconnected ((fun l => c (p.1, p.2 * l)) '' Icc 1 (max 1 (b / |p.2|))) :=
        isPreconnected_Icc.image _ (hc.continuous.comp (by fun_prop)).continuousOn
      refine hseg.subset_connectedComponentIn ⟨1, ⟨le_rfl, le_max_left _ _⟩, by simp⟩ ?_
        ⟨_, ⟨le_max_left _ _, le_rfl⟩, rfl⟩
      rintro _ ⟨l, hl, rfl⟩
      rw [← hcut]
      rintro ⟨q, hq, hqe⟩
      rw [hc.injective hqe] at hq
      refine (abs_lt.2 hq).not_ge ?_
      show 1 ≤ |p.2 * l|
      rw [abs_mul]
      exact one_le_mul_of_one_le_of_one_le (hone p hy) (hl.1.trans (le_abs_self l))
    · rw [show ρ y = y from Function.extend_apply' _ _ y hyc]
      exact S.mem_piece hy
  have hxS : x ∈ S.cut := (S.cut_widen_subset h hx).1
  have himgP : ρ '' S.piece x = S.piece x ∩ (S.widen h).cut := by
    refine Subset.antisymm ?_ fun y hy => ⟨y, hy.1, hfix y hy.2⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨S.piece_eq hy ▸ hpiece y (S.piece_subset x hy), hout y (S.piece_subset x hy)⟩
  exact ((S.isPreconnected_piece x).image ρ (hcont.mono (S.piece_subset x))
    |>.subset_connectedComponentIn (show x ∈ ρ '' S.piece x from
      himgP ▸ ⟨S.mem_piece hxS, hx⟩) (himgP ▸ inter_subset_right)).trans' himgP.ge

variable {e : (Circle × Circle) × ℝ → M} {he : IsOpenEmbedding e}
  {hed : ∀ p, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ e p}
      {hint : range e ⊆ (𝓡∂ 3).interior M}
  {hinj : Canon.IsPi1Injective (range fun k => e (k, 0))}
  {hdisj : ∀ i, Disjoint (range (S.band i)) (range e)}

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
theorem cut_snoc :
    (S.snoc e he hed hint hinj hdisj).cut = S.cut \ e '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
  ext y
  simp only [cut, snoc, mem_compl_iff, mem_iUnion, not_exists, mem_sdiff]
  refine ⟨fun hy => ⟨fun i => ?_, ?_⟩, fun hy i => ?_⟩
  · simpa using hy i.castSucc
  · simpa using hy (Fin.last _)
  · induction i using Fin.lastCases with
    | last => simpa using hy.2
    | cast i => simpa using hy.1 i

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
theorem cut_snoc_subset : (S.snoc e he hed hint hinj hdisj).cut ⊆ S.cut :=
  S.cut_snoc.subset.trans sdiff_subset

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
theorem piece_snoc_subset (x : M) : (S.snoc e he hed hint hinj hdisj).piece x ⊆ S.piece x :=
  connectedComponentIn_mono x S.cut_snoc_subset

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
/-- A piece that misses the new band stays. -/
theorem piece_snoc_of_disjoint {x : M} (hx : x ∈ S.cut) (hd : Disjoint (range e) (S.piece x)) :
    (S.snoc e he hed hint hinj hdisj).piece x = S.piece x :=
  Subset.antisymm (S.piece_snoc_subset x) <| (S.isPreconnected_piece x).subset_connectedComponentIn
    (S.mem_piece hx) fun _ hy => S.cut_snoc.symm ▸
      ⟨S.piece_subset x hy, fun ⟨p, _, hp⟩ => disjoint_left.1 hd ⟨p, hp⟩ hy⟩

variable [SecondCountableTopology M]

/-- Each new piece inside the piece of the new band reaches that band. -/
theorem exists_end_mem_piece_snoc {x y : M} (heP : range e ⊆ S.piece x)
    (hy : y ∈ (S.snoc e he hed hint hinj hdisj).cut) (hyx : y ∈ S.piece x) :
    ∃ p : (Circle × Circle) × ℝ, (p.2 = 1 ∨ p.2 = -1) ∧ e p ∈
        (S.snoc e he hed hint hinj hdisj).piece y := by
  set T := S.snoc e he hed hint hinj hdisj
  by_contra hne
  obtain ⟨O, hO, hOQ⟩ := T.exists_isOpen_inter_cut hy
  have hK : IsClosed (e '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := by
    rw [show {p : (Circle × Circle) × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 by ext p; simp]
    exact ((isCompact_univ.prod isCompact_Icc).image he.continuous).isClosed
  have hQK : ∀ z ∈ T.piece y, z ∉ e '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
    rintro _ hz ⟨p, hp, rfl⟩
    have hp' : ¬ p.2 ∈ Ioo (-1 : ℝ) 1 := fun hp' =>
      ((S.cut_snoc (e := e)).subset (T.piece_subset y hz)).2 ⟨p, hp', rfl⟩
    refine hne ⟨p, ?_, hz⟩
    by_contra hne'
    exact hp' ⟨hp.1.lt_of_ne fun h => hne' (.inr h.symm), hp.2.lt_of_ne fun h => hne' (.inl h)⟩
  have hsub : S.piece x ∩ (O \ e '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) ⊆ T.piece y :=
    fun z hz => hOQ ▸ ⟨hz.2.1, S.cut_snoc.symm ▸ ⟨S.piece_subset x hz.1,
      fun ⟨p, hp, hpz⟩ => hz.2.2 ⟨p, Ioo_subset_Icc_self hp, hpz⟩⟩⟩
  have hyQ := T.mem_piece hy
  obtain ⟨z, hzP, hzO, hzQ⟩ := S.isPreconnected_piece x (O \ e '' {p | p.2 ∈ Icc (-1 : ℝ) 1})
    (T.piece y)ᶜ (hO.sdiff hK) (T.isClosed_piece hy).isOpen_compl
    (fun z _ => (em (z ∈ T.piece y)).imp
      (fun hz => ⟨(hOQ.symm ▸ hz :).1, hQK z hz⟩) id)
    ⟨y, hyx, (hOQ.symm ▸ hyQ :).1, hQK y hyQ⟩
    ⟨e ((1, 1), 0), heP ⟨_, rfl⟩, fun hz => hQK _ hz ⟨_, by simp, rfl⟩⟩
  exact hzQ (hsub ⟨hzP, hzO⟩)

end BandFamily

end NormalSurfaces.TorusUniqueness

end
