import Canon.Lemmas.Port.Knot.CompanionTorus.PatternBand
import Canon.Lemmas.Port.Manifold.ConvexBody
import Canon.Lemmas.Port.Manifold.Irreducible
import Canon.Lemmas.Port.Manifold.Punctured.Torus
import Canon.Lemmas.Port.Manifold.SolidTorus.Disc
import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Canon.Lemmas.Port.Manifold.SurfaceComplexity.Basic
import Canon.Lemmas.Port.Topology.CircleValuedDegree
import Canon.Lemmas.Port.Topology.DiscSquare
import Canon.Lemmas.Port.Topology.InjectiveUnion

/-!
# Cutting a region between two tori along a band

The region without the middle half of a band is a compact manifold with boundary, its corners
being straightened by reading the square as a disc, and it is injective on fundamental groups into
the region.

## Main definitions

* `Port.CompanionTorus.cutRegion`: the region cut open.
* `Port.CompanionTorus.cutBoundary`: its boundary.

## Main results

* `Port.CompanionTorus.IsTorusBand.isTopologicalManifoldWithBoundary_cutRegion`
* `Port.CompanionTorus.IsTorusBand.injective_cutRegion`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped unitInterval Real

namespace Port

namespace CompanionTorus

variable {X : Set (Circle × ℂ)} {b : C((Circle × I) × ℝ, X)} {o i : C(Torus, X)}

/-- The region without the middle half of the band. -/
def cutRegion (b : C((Circle × I) × ℝ, X)) : Set X :=
  (b '' {q | |q.2| < 1 / 4})ᶜ

/-- The parts of the two tori left in the region cut open, and the two faces of the cut. -/
def cutBoundary (b : C((Circle × I) × ℝ, X)) (o i : C(Torus, X)) : Set (cutRegion b) :=
  {y | (y : X) ∈ range o ∪ range i ∪ b '' {q | |q.2| = 1 / 4}}

namespace IsTorusBand

theorem band_mem_cutRegion_iff (h : IsTorusBand b o i) (q : (Circle × I) × ℝ) :
    b q ∈ cutRegion b ↔ 1 / 4 ≤ |q.2| := by
  rw [cutRegion, mem_compl_iff, h.isOpenEmbedding.injective.mem_set_image, mem_ofPred_eq, not_lt]

theorem isClosed_cutRegion (h : IsTorusBand b o i) : IsClosed (cutRegion b) :=
  (h.isOpenEmbedding.isOpenMap _
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)).isClosed_compl

theorem compactSpace_cutRegion (h : IsTorusBand b o i) : CompactSpace (cutRegion b) :=
  have : CompactSpace X := isCompact_iff_compactSpace.1 h.isCompact
  isCompact_iff_compactSpace.1 h.isClosed_cutRegion.isCompact

theorem isCompact_slab (h : IsTorusBand b o i) (w : ℝ) : IsCompact (b '' {q | |q.2| ≤ w}) := by
  refine IsCompact.image ?_ h.isOpenEmbedding.continuous
  convert (isCompact_univ (X := Circle × I)).prod (isCompact_Icc (a := -w) (b := w)) using 1
  ext q
  simp [abs_le]

/-- A chart at each point: into the region off the faces of the cut, into the solid torus at
them. -/
theorem isTopologicalManifoldWithBoundary_cutRegion (h : IsTorusBand b o i) :
    IsTopologicalManifoldWithBoundary 3 (cutRegion b) ∧
      manifoldBoundary 3 (cutRegion b) = cutBoundary b o i := by
  have hX := h.isTopologicalManifoldWithBoundary
  have := hX.secondCountable
  suffices key : ∀ y : cutRegion b,
      (∃ e : OpenPartialHomeomorph (cutRegion b) (EuclideanHalfSpace 3), y ∈ e.source) ∧
        (y ∈ manifoldBoundary 3 (cutRegion b) ↔ y ∈ cutBoundary b o i) from
    ⟨⟨inferInstance, inferInstance, fun y => (key y).1⟩, ext fun y => (key y).2⟩
  intro y
  by_cases hy : (y : X) ∈ b '' {q | |q.2| ≤ 1 / 4}
  · obtain ⟨⟨⟨z, r⟩, t⟩, ht, hty⟩ := hy
    have ht' : |t| = 1 / 4 :=
      le_antisymm ht ((h.band_mem_cutRegion_iff _).1 (hty.symm ▸ y.2))
    have hbd : y ∈ cutBoundary b o i := Or.inr ⟨_, ht', hty⟩
    obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℝ, |ε| = 1 ∧ t = ε / 4 :=
      ⟨4 * t, by rw [abs_mul, ht']; norm_num, by ring⟩
    have hε2 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
    -- the part of the region cut open near this face
    let O : Set (Circle × (I × I)) := {p | (p.2.2 : ℝ) < 1}
    have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
    let φ : O → (Circle × I) × ℝ := fun p =>
      ((p.1.1, p.1.2.1), ε * (1 / 4 + (p.1.2.2 : ℝ) / 2))
    have hφc : Continuous φ := by fun_prop
    have hφi : IsEmbedding φ := by
      refine .of_comp hφc (g := fun q => ((q.1.1, (q.1.2, Set.projIcc 0 1 zero_le_one
        (2 * (ε * q.2 - 1 / 4)))) : Circle × (I × I))) (by fun_prop) ?_
      convert IsEmbedding.subtypeVal (p := (· ∈ O)) using 1
      funext p
      have e : 2 * (ε * (ε * (1 / 4 + (p.1.2.2 : ℝ) / 2)) - 1 / 4) = p.1.2.2 := by
        rw [← mul_assoc ε ε, hε2]; ring
      simp only [comp_apply, φ, e, Set.projIcc_val]
    have habs : ∀ p : O, |ε * (1 / 4 + (p.1.2.2 : ℝ) / 2)| = 1 / 4 + (p.1.2.2 : ℝ) / 2 :=
      fun p => by
      rw [abs_mul, hε, one_mul, abs_of_nonneg (by linarith [p.1.2.2.2.1])]
    let Φ : O → cutRegion b := fun p => ⟨b (φ p),
      (h.band_mem_cutRegion_iff _).2 (by rw [habs]; linarith [p.1.2.2.2.1])⟩
    have hΦ : IsOpenEmbedding Φ := by
      refine ⟨.of_comp (by fun_prop) continuous_subtype_val
        (h.isOpenEmbedding.isEmbedding.comp hφi), ?_⟩
      let W : Set ((Circle × I) × ℝ) := {q | 0 < ε * q.2 ∧ ε * q.2 < 3 / 4}
      have hc : Continuous fun q : (Circle × I) × ℝ => ε * q.2 := by fun_prop
      have hW : IsOpen W := (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
      convert (h.isOpenEmbedding.isOpenMap _ hW).preimage
        (continuous_subtype_val : Continuous (Subtype.val : cutRegion b → X)) using 1
      ext w
      constructor
      · rintro ⟨p, rfl⟩
        have hu : (p.1.2.2 : ℝ) < 1 := p.2
        refine ⟨φ p, ⟨?_, ?_⟩, rfl⟩ <;> simp only [φ, ← mul_assoc ε ε, hε2, one_mul] <;>
          linarith [p.1.2.2.2.1]
      · rintro ⟨⟨⟨z', r'⟩, t'⟩, ⟨h0, h1⟩, hw⟩
        have h2 : 1 / 4 ≤ ε * t' := by
          have := (h.band_mem_cutRegion_iff _).1 (hw.symm ▸ w.2)
          rw [← abs_of_pos h0, abs_mul, hε, one_mul]
          exact this
        refine ⟨⟨(z', r', ⟨2 * (ε * t' - 1 / 4), by constructor <;> linarith⟩),
          show 2 * (ε * t' - 1 / 4) < 1 by linarith⟩, Subtype.ext ?_⟩
        have e : ε * (1 / 4 + 2 * (ε * t' - 1 / 4) / 2) = t' := by
          linear_combination t' * hε2
        show b ((z', r'), _) = _
        simp only [e]
        exact hw
    have hp : Φ ⟨(z, r, 0), show ((0 : I) : ℝ) < 1 by norm_num⟩ = y := Subtype.ext (by
      show b ((z, r), _) = _
      rw [← hty]
      norm_num [div_eq_mul_inv])
    obtain ⟨D, hD, -⟩ := exists_homeomorph_square
    let k : Circle × (I × I) ≃ₜ SolidTorus := (Homeomorph.refl Circle).prodCongr D.symm
    have : Nonempty O := ⟨⟨(z, r, 0), show ((0 : I) : ℝ) < 1 by norm_num⟩⟩
    let e := (hΦ.toOpenPartialHomeomorph Φ).symm.trans
      ((k.isOpenEmbedding.comp hO.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph
        (k ∘ Subtype.val))
    have hye : y ∈ e.source := by simp [e, ← hp]
    have hey : e y = k (z, r, 0) := by
      show k (Subtype.val ((hΦ.toOpenPartialHomeomorph Φ).symm y)) = _
      rw [← hp, hΦ.toOpenPartialHomeomorph_left_inv]
    obtain ⟨c, hc⟩ := isTopologicalManifoldWithBoundary_solidTorus.exists_chart (e y)
    refine ⟨⟨e.trans c, hye, hc⟩, iff_of_true ?_ hbd⟩
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e hye, hey,
      mem_manifoldBoundary_solidTorus_iff]
    show ‖(D.symm (r, 0) : ℂ)‖ = 1
    rw [hD, D.apply_symm_apply]
    exact Or.inr (Or.inl rfl)
  · set W : Set X := (b '' {q | |q.2| ≤ 1 / 4})ᶜ
    have hW : IsOpen W := (h.isCompact_slab _).isClosed.isOpen_compl
    have hWY : W ⊆ cutRegion b := compl_subset_compl.2
      (image_mono fun q (hq : |q.2| < 1 / 4) => (le_of_lt hq : |q.2| ≤ 1 / 4))
    let jY : W → cutRegion b := inclusion hWY
    have hjY : IsOpenEmbedding jY := ⟨IsEmbedding.inclusion hWY, by
      rw [range_inclusion]; exact hW.preimage continuous_subtype_val⟩
    have : Nonempty W := ⟨⟨y, hy⟩⟩
    let e := (hjY.toOpenPartialHomeomorph jY).symm.trans
      (hW.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)
    have hye : y ∈ e.source := by
      simp only [e, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        IsOpenEmbedding.toOpenPartialHomeomorph_target,
        IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
      exact ⟨⟨y, hy⟩, rfl⟩
    have hey : e y = (y : X) := by
      show Subtype.val ((hjY.toOpenPartialHomeomorph jY).symm (jY ⟨y, hy⟩)) = _
      rw [hjY.toOpenPartialHomeomorph_left_inv]
    obtain ⟨c, hc⟩ := hX.exists_chart (e y)
    refine ⟨⟨e.trans c, hye, hc⟩, ?_⟩
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e hye, hey, h.manifoldBoundary_eq]
    exact (or_iff_left fun ⟨q, (hq : |q.2| = _), hqy⟩ => hy ⟨q, hq.le, hqy⟩).symm

/-- Off its boundary the region cut open is open in `S¹ × ℂ`. -/
theorem isOpen_image_cutRegion_diff (h : IsTorusBand b o i) :
    IsOpen ((fun y : cutRegion b => ((y : X) : Circle × ℂ)) '' (cutBoundary b o i)ᶜ) := by
  convert (isOpen_interior (s := X)).sdiff
    ((h.isCompact_slab (1 / 4)).image continuous_subtype_val).isClosed using 1
  rw [h.interior_eq, ← image_sdiff Subtype.val_injective]
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, ⟨fun h' => hy (Or.inl h'), fun ⟨q, hq, hqy⟩ => hy (Or.inr ⟨q, ?_, hqy⟩)⟩, rfl⟩
    exact le_antisymm hq ((h.band_mem_cutRegion_iff q).1 (hqy.symm ▸ y.2))
  · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
    refine ⟨⟨x, fun ⟨q, hq, hqx⟩ => hxs ⟨q, le_of_lt (show |q.2| < 1 / 4 from hq), hqx⟩⟩, ?_, rfl⟩
    rintro (h' | ⟨q, hq, hqx⟩)
    · exact hx h'
    · exact hxs ⟨q, le_of_eq hq, hqx⟩

/-- **The region cut open injects** on fundamental groups. -/
theorem injective_cutRegion (h : IsTorusBand b o i) (y : cutRegion b) :
    Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(cutRegion b, X)) y) := by
  classical
  have hb := h.isOpenEmbedding
  let C₀ : Set X := b '' {q | |q.2| ≤ 0}
  let A : Set X := C₀ᶜ
  have hA : IsOpen A := (h.isCompact_slab 0).isClosed.isOpen_compl
  have hbA : ∀ q, b q ∈ A ↔ q.2 ≠ 0 := fun q => by
    simp only [A, C₀, mem_compl_iff, hb.injective.mem_set_image, mem_ofPred_eq, abs_nonpos_iff]
  have hAB : A ∪ range b = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ C₀
    · exact Or.inr (image_subset_range _ _ hx)
    · exact Or.inl hx
  let E : (Circle × I) × ℝ ≃ₜ range b := hb.isEmbedding.toHomeomorph
  have hE : ∀ q, E.symm ⟨b q, mem_range_self q⟩ = q := fun q => E.symm_apply_apply q
  let incl : C((A ∩ range b : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hI : ∀ e, Injective (FundamentalGroup.map incl e) := by
    rintro ⟨_, hA', ⟨⟨a, s⟩, rfl⟩⟩
    have hs : s ≠ 0 := (hbA _).1 hA'
    let L : C(Circle × I, (A ∩ range b : Set X)) :=
      ⟨fun w => ⟨b (w, s), (hbA _).2 hs, mem_range_self _⟩, by fun_prop⟩
    have hL : Injective (FundamentalGroup.map (incl.comp L) a) := by
      refine fundamentalGroup_map_injective_of_homotopic ?_ (h.injective_core a)
      exact ⟨⟨⟨fun q => b (q.2, (q.1 : ℝ) * s), by fun_prop⟩, fun w => by simp,
        fun w => by simp [incl, L]⟩⟩
    rw [fundamentalGroup_map_injective_iff]
    intro q hq
    induction q using Path.Homotopic.Quotient.ind with | mk γ => ?_
    let lev : C(I, (Circle × I) × ℝ) := ⟨fun u => E.symm ⟨γ u, (γ u).2.2⟩, by fun_prop⟩
    have hlev : ∀ u, b (lev u) = γ u := fun u =>
      congrArg Subtype.val (E.apply_symm_apply ⟨γ u, (γ u).2.2⟩)
    have hne : ∀ u, (lev u).2 ≠ 0 := fun u => (hbA _).1 ((hlev u).symm ▸ (γ u).2.1)
    have h0 : lev 0 = (a, s) := hb.injective ((hlev 0).trans (by rw [γ.source]))
    have h1 : lev 1 = (a, s) := hb.injective ((hlev 1).trans (by rw [γ.target]))
    have hsign : ∀ u, 0 < s * (lev u).2 := fun u => by
      have hc : Continuous fun v => s * (lev v).2 := by fun_prop
      by_contra hu
      obtain ⟨v, hv⟩ := intermediate_value_univ u 0 hc
        ⟨not_lt.1 hu, by rw [h0]; exact mul_self_nonneg s⟩
      exact mul_ne_zero hs (hne v) hv
    have hmix : ∀ v u : I, (1 - (v : ℝ)) * s + v * (lev u).2 ≠ 0 := fun v u h' => by
      have e : (1 - (v : ℝ)) * (s * s) + v * (s * (lev u).2) = 0 := by
        linear_combination s * h'
      rcases eq_or_lt_of_le v.2.1 with hv | hv
      · simp [← hv, hs] at e
      · nlinarith [mul_pos hv (hsign u), mul_self_nonneg s,
          mul_nonneg (sub_nonneg.2 v.2.2) (mul_self_nonneg s)]
    let δ : Path a a :=
      { toFun := fun u => (lev u).1
        source' := by simp [h0]
        target' := by simp [h1] }
    have hmk : (Path.Homotopic.Quotient.mk δ).map L = Path.Homotopic.Quotient.mk γ :=
      Path.Homotopic.Quotient.eq.2
        ⟨{ toFun := fun p => ⟨b ((lev p.2).1, (1 - (p.1 : ℝ)) * s + p.1 * (lev p.2).2),
              (hbA _).2 (hmix _ _), mem_range_self _⟩
           continuous_toFun := Continuous.subtype_mk (by fun_prop) _
           map_zero_left := fun u => Subtype.ext (by simp [δ, L])
           map_one_left := fun u => Subtype.ext (by simp [hlev])
           prop' := fun v u hu => Subtype.ext (by
             rcases hu with rfl | rfl <;> simp [δ, L, h0, h1] <;> ring_nf) }⟩
    rw [← hmk, ← Path.Homotopic.Quotient.map_comp] at hq
    rw [← hmk, (fundamentalGroup_map_injective_iff _ _).1 hL _ hq]
    rfl
  have hnice : ∀ x : X, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := fun x O hO => by
    obtain ⟨U, hUO, hU, hxU, hUs⟩ :=
      h.isTopologicalManifoldWithBoundary.exists_isSimplyConnected_nhds x O hO
    exact ⟨U, hU, hxU, hUO, hUs.simplyConnectedSpace⟩
  have hinj := fundamentalGroup_map_injective_of_union hA hb.isOpen_range hAB hnice
    (fun e => fundamentalGroup_map_injective_of_comp
      (g := ⟨Subtype.val, continuous_subtype_val⟩) (hI e))
    (fun e => fundamentalGroup_map_injective_of_comp
      (g := ⟨Subtype.val, continuous_subtype_val⟩) (hI e))
  -- push the rest of the slab to the two faces
  let ψ : ℝ → ℝ := fun t => if 0 < t then max t (1 / 4) else min t (-(1 / 4))
  have hψ : ∀ t, 1 / 4 ≤ |ψ t| := fun t => by
    simp only [ψ]
    split_ifs
    · exact (le_max_right _ _).trans (le_abs_self _)
    · exact le_trans (by linarith [min_le_right t (-(1 / 4 : ℝ))]) (neg_le_abs _)
  have hψid : ∀ t, 1 / 4 ≤ |t| → ψ t = t := fun t ht => by
    simp only [ψ]
    split_ifs with h'
    · rw [abs_of_pos h'] at ht
      exact max_eq_left ht
    · rw [abs_of_nonpos (not_lt.1 h')] at ht
      exact min_eq_left (by linarith)
  let R : A → cutRegion b := fun x =>
    if hx : (x : X) ∈ range b then
      ⟨b ((E.symm ⟨x, hx⟩).1, ψ (E.symm ⟨x, hx⟩).2), (h.band_mem_cutRegion_iff _).2 (hψ _)⟩
    else ⟨x, fun h' => hx (image_subset_range _ _ h')⟩
  have hRid : ∀ x : A, (x : X) ∈ cutRegion b → (R x : X) = x := fun x hxY => by
    by_cases hx : (x : X) ∈ range b
    · obtain ⟨q, hq⟩ := id hx
      have e : (⟨x, hx⟩ : range b) = ⟨b q, mem_range_self q⟩ := Subtype.ext hq.symm
      simp only [R, dif_pos hx, e, hE]
      rw [hψid _ ((h.band_mem_cutRegion_iff q).1 (hq.symm ▸ hxY)), hq]
    · simp only [R, dif_neg hx]
  have hRc : Continuous R := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 (continuous_iff_continuousAt.2
      fun x => ?_)
    by_cases hx : (x : X) ∈ range b
    · let U : Set A := Subtype.val ⁻¹' range b
      have hUo : IsOpen U := hb.isOpen_range.preimage continuous_subtype_val
      refine ContinuousOn.continuousAt ?_ (hUo.mem_nhds hx)
      rw [continuousOn_iff_continuous_domRestrict]
      let g : U → (Circle × I) × ℝ := fun w => E.symm ⟨w.1.1, w.2⟩
      have hg : Continuous g := E.symm.continuous.comp (by fun_prop)
      have hg0 : ∀ w, (g w).2 ≠ 0 := fun w => (hbA _).1 (by
        rw [show b (g w) = w.1.1 from congrArg Subtype.val (E.apply_symm_apply _)]
        exact w.1.2)
      have hψc : ContinuousOn ψ {0}ᶜ := by
        intro t ht
        rcases lt_or_gt_of_ne (ht : t ≠ 0) with h' | h'
        · refine (ContinuousAt.congr (f := fun u => min u (-(1 / 4))) (by fun_prop)
            ?_).continuousWithinAt
          filter_upwards [Iio_mem_nhds h'] with u hu
          exact (if_neg (not_lt.2 (le_of_lt hu))).symm
        · refine (ContinuousAt.congr (f := fun u => max u (1 / 4)) (by fun_prop)
            ?_).continuousWithinAt
          filter_upwards [Ioi_mem_nhds h'] with u hu
          exact (if_pos hu).symm
      convert b.continuous.comp (hg.fst.prodMk (hψc.comp_continuous hg.snd hg0)) using 1
      funext w
      simp only [Set.domRestrict_apply, comp_apply, R, g]
      rw [dif_pos (show (w.1 : X) ∈ range b from w.2)]
    · have hxW : (x : X) ∉ b '' {q | |q.2| ≤ 1 / 4} := fun h' => hx (image_subset_range _ _ h')
      refine ContinuousAt.congr continuous_subtype_val.continuousAt ?_
      filter_upwards [((h.isCompact_slab (1 / 4)).isClosed.isOpen_compl.preimage
        continuous_subtype_val).mem_nhds hxW] with w hw
      exact (hRid w fun ⟨q, hq, hqw⟩ => hw ⟨q, le_of_lt (show |q.2| < _ from hq), hqw⟩).symm
  have hYA : cutRegion b ⊆ A := compl_subset_compl.2
    (image_mono fun q (hq : |q.2| ≤ 0) => lt_of_le_of_lt hq (by norm_num))
  let j : C(cutRegion b, A) := ⟨inclusion hYA, continuous_inclusion _⟩
  have hj : Injective (FundamentalGroup.map j y) := by
    refine fundamentalGroup_map_injective_of_comp (g := ⟨R, hRc⟩) ?_
    rw [show (⟨R, hRc⟩ : C(A, cutRegion b)).comp j = ContinuousMap.id _ from
      ContinuousMap.ext fun w => Subtype.ext (hRid (j w) w.2)]
    exact fundamentalGroup_map_id_injective y
  intro p p' hpp
  refine hj (hinj (j y) ?_)
  rwa [← fundamentalGroup_map_comp_apply, ← fundamentalGroup_map_comp_apply]

end IsTorusBand

end CompanionTorus

end Port

end
