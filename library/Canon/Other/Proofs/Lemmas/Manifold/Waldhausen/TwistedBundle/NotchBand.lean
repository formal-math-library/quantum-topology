import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabTransport
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.BandBend
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.NotchSurface
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# The band bent through a notch

The band about the arc of a notch and the slab of the notch are one frame in the manifold, the
interval times a section. Bending the two ends up through the slab gives the band of the cut
surface. Its open part is the open band and the open slab less the interval times the notch.

## Main definitions

* `Canon.Carving.Notch.frameMap`, `Canon.Carving.Notch.cutBand`

## Main results

* `Canon.Carving.Notch.isEmbedding_cutBand`
* `Canon.Carving.Notch.cutBand_mem_boundary_iff`, `Canon.Carving.Notch.injective_cutCore`
* `Canon.Carving.Notch.image_cutBand_open`, `Canon.Carving.Notch.image_cutBand_sides`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

/-- The interval times the section of a band with a slab. -/
def notchFrame : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ BandBend.frame

namespace Carving.Notch

variable {W : Type} [TopologicalSpace W] {K : Carving W} (n : K.Notch)

/-- A height of the section as a height in the band, upwards to the side of the slab. -/
def bandLevel (h : ℝ) : Icc (-1 : ℝ) 1 :=
  projIcc (-1) 1 (by norm_num) ((faceLevel n.side : ℝ) * h)

/-- The frame in the manifold, by the place along the arc and in the section. -/
def frameMap (p : ℝ × ℝ × ℝ) : W :=
  if p.2.2 ≤ 1 then K.band (n.arc (p.1, p.2.1), n.bandLevel p.2.2)
  else n.slab (n.disc (p.1, p.2.2), projIcc (-1) 1 (by norm_num) (p.2.1 / 2))

theorem bandLevel_one : n.bandLevel 1 = faceLevel n.side := by
  rw [bandLevel, mul_one, projIcc_val]

theorem coe_bandLevel {h : ℝ} (hh : |h| ≤ 1) :
    (n.bandLevel h : ℝ) = (faceLevel n.side : ℝ) * h := by
  rw [bandLevel, projIcc_of_mem _ (abs_le.1 (by rwa [abs_mul, abs_faceLevel, one_mul]))]

theorem abs_bandLevel {h : ℝ} (hh : |h| ≤ 1) : |(n.bandLevel h : ℝ)| = |h| := by
  rw [n.coe_bandLevel hh, abs_mul, abs_faceLevel, one_mul]

theorem bandLevel_mul (v : Icc (-1 : ℝ) 1) :
    n.bandLevel ((faceLevel n.side : ℝ) * v) = v := by
  rw [bandLevel, ← mul_assoc, faceLevel_mul_self, one_mul, projIcc_val]

theorem bandLevel_injOn : InjOn n.bandLevel (Icc (-1) 1) := fun h hh h' hh' he => by
  have := congrArg Subtype.val he
  rw [n.coe_bandLevel (abs_le.2 hh), n.coe_bandLevel (abs_le.2 hh')] at this
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (faceLevel_mul_self n.side)) this

theorem frameMap_band {p : ℝ × ℝ × ℝ} (h : p.2.2 ≤ 1) :
    n.frameMap p = K.band (n.arc (p.1, p.2.1), n.bandLevel p.2.2) := if_pos h

theorem frameMap_slab {p : ℝ × ℝ × ℝ} (ht : p.1 ∈ Icc (0 : ℝ) 1) (hx : |p.2.1| ≤ 2)
    (h : 1 ≤ p.2.2) : n.frameMap p =
      n.slab (n.disc (p.1, p.2.2), ⟨p.2.1 / 2, abs_le.1 (by rw [abs_div, abs_two]; linarith)⟩) := by
  rcases h.lt_or_eq with h | h
  · rw [frameMap, if_neg (not_le.2 h)]
    exact congrArg (fun r => n.slab (_, r)) (projIcc_of_mem _ _)
  · rw [n.frameMap_band h.ge, ← h, bandLevel_one]
    exact (n.slab_disc_lower _ ht _ _).symm

theorem mem_arcDomain_of_band {p : ℝ × ℝ × ℝ} (hp : p ∈ notchFrame) :
    (p.1, p.2.1) ∈ arcDomain :=
  ⟨hp.1, abs_le.1 (hp.2.elim (·.1) fun h => h.1.trans (by norm_num))⟩

theorem band_or_slab {p : ℝ × ℝ × ℝ} (hp : p ∈ notchFrame) :
    (p.2.2 ≤ 1 ∧ |p.2.2| ≤ 1) ∨ (1 < p.2.2 ∧ |p.2.1| ≤ 2 ∧ (p.1, p.2.2) ∈ discSquare) := by
  rcases le_or_gt p.2.2 1 with h | h
  · exact .inl ⟨h, hp.2.elim (·.2) fun h' => by rw [abs_of_nonneg (by linarith [h'.2.1])]; exact h⟩
  · rcases hp.2 with h' | h'
    · exact absurd ((le_abs_self _).trans h'.2) (not_le.2 h)
    · exact .inr ⟨h, h'.1, hp.1, h.le, h'.2.2⟩

theorem isEmbedding_slab : IsEmbedding n.slab := by
  simpa using n.slabsInBody_cons.isEmbedding 0

theorem range_slab_subset_body : range n.slab ⊆ K.body := by
  simpa using n.slabsInBody_cons.range_subset 0

theorem slab_mem_paint_iff (w : Slab) : n.slab w ∈ K.paint ↔ ‖(w.1 : E2)‖ = 1 := by
  simpa using n.slabsInBody_cons.mem_iff 0 w

theorem continuousOn_frameMap : ContinuousOn n.frameMap notchFrame := by
  have h1 : ContinuousOn n.frameMap (notchFrame ∩ {p | p.2.2 ≤ 1}) := by
    refine ContinuousOn.congr ?_ fun p hp => n.frameMap_band hp.2
    exact K.isEmbedding_band.continuous.comp_continuousOn
      ((n.continuousOn_arc.comp (by fun_prop) fun p hp => mem_arcDomain_of_band hp.1).prodMk
        (continuous_projIcc.comp (by fun_prop)).continuousOn)
  have h2 : ContinuousOn n.frameMap (notchFrame ∩ {p | 1 ≤ p.2.2 ∧ |p.2.1| ≤ 2}) := by
    refine ContinuousOn.congr (f := fun p => n.slab (n.disc (p.1, p.2.2),
      projIcc (-1) 1 (by norm_num) (p.2.1 / 2))) ?_ fun p hp => ?_
    · refine n.isEmbedding_slab.continuous.comp_continuousOn
        ((n.continuousOn_disc.comp (by fun_prop) fun p hp => ⟨hp.1.1, hp.2.1, ?_⟩).prodMk
          (continuous_projIcc.comp (by fun_prop)).continuousOn)
      exact hp.1.2.elim (fun h => (abs_le.1 h.2).2.trans one_le_two) (·.2.2)
    · rw [n.frameMap_slab hp.1.1 hp.2.2 hp.2.1]
      exact congrArg (fun r => n.slab (_, r)) (projIcc_of_mem _ _).symm
  have hx : Continuous fun p : ℝ × ℝ => |p.1| := by fun_prop
  have hh : Continuous fun p : ℝ × ℝ => |p.2| := by fun_prop
  have hc : IsClosed notchFrame := isClosed_Icc.prod
    (((isClosed_le hx continuous_const).inter (isClosed_le hh continuous_const)).union
      ((isClosed_le hx continuous_const).inter (isClosed_Icc.preimage continuous_snd)))
  have hz : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := by fun_prop
  have hy : Continuous fun p : ℝ × ℝ × ℝ => |p.2.1| := by fun_prop
  refine (h1.union_of_isClosed h2 (hc.inter (isClosed_le hz continuous_const))
    (hc.inter ((isClosed_le continuous_const hz).inter
      (isClosed_le hy continuous_const)))).mono fun p hp => ?_
  rcases band_or_slab hp with h | h
  exacts [.inl ⟨hp, h.1⟩, .inr ⟨hp, h.1.le, h.2.1⟩]

/-- Where the frame comes to the body: on the sides of the band and in the slab. -/
theorem frameMap_mem_body_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ notchFrame) :
    n.frameMap p ∈ K.body ↔ |p.2.2| = 1 ∨ 1 ≤ p.2.2 := by
  rcases band_or_slab hp with ⟨h, h'⟩ | ⟨h, hx, -⟩
  · rw [n.frameMap_band h, band_mem_body_iff, n.abs_bandLevel h']
    exact ⟨.inl, fun hh => hh.elim id fun hh => by rw [le_antisymm h hh, abs_one]⟩
  · exact iff_of_true (by
      rw [n.frameMap_slab hp.1 hx h.le]
      exact n.range_slab_subset_body (mem_range_self _)) (.inr h.le)

/-- A point of the upper part of the frame is on the sides of the band only low down. -/
theorem frameMap_notMem_bandSides {p : ℝ × ℝ × ℝ} (hp : p ∈ notchFrame) (h : 1 < p.2.2) :
    n.frameMap p ∉ K.bandSides := fun hb => by
  obtain ⟨hl, -⟩ | ⟨-, hx, hq⟩ := band_or_slab hp
  · linarith
  rw [n.frameMap_slab hp.1 hx h.le] at hb
  obtain ⟨t, ht, he⟩ := n.eq_disc_lower_of_mem_bandSides _ hb
  have := n.bijOn_disc.injOn hq
    (show (t, (1 : ℝ)) ∈ discSquare from ⟨ht, by norm_num⟩) he
  exact h.ne' (Prod.ext_iff.1 this).2

theorem injOn_frameMap : InjOn n.frameMap notchFrame := by
  have hmixed : ∀ p ∈ notchFrame, ∀ q ∈ notchFrame, p.2.2 ≤ 1 → 1 < q.2.2 →
      n.frameMap p ≠ n.frameMap q := fun p hp q hq h h' he => by
    refine n.frameMap_notMem_bandSides hq h' ?_
    have hb := (n.frameMap_mem_body_iff hp).1 (he ▸ (n.frameMap_mem_body_iff hq).2 (.inr h'.le))
    rw [← he, n.frameMap_band h]
    refine mem_image_of_mem K.band ?_
    have h1 : |p.2.2| = 1 := hb.elim id fun hb => by rw [le_antisymm h hb, abs_one]
    exact (n.abs_bandLevel h1.le).trans h1
  intro p hp q hq he
  rcases band_or_slab hp with ⟨h, ha⟩ | ⟨h, hx, hd⟩ <;>
    rcases band_or_slab hq with ⟨h', ha'⟩ | ⟨h', hx', hd'⟩
  · rw [n.frameMap_band h, n.frameMap_band h'] at he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (K.isEmbedding_band.injective he)
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1
      (n.injOn_arc (mem_arcDomain_of_band hp) (mem_arcDomain_of_band hq) h1)
    exact Prod.ext h3 (Prod.ext h4 (n.bandLevel_injOn (abs_le.1 ha) (abs_le.1 ha') h2))
  · exact absurd he (hmixed p hp q hq h h')
  · exact absurd he.symm (hmixed q hq p hp h' h)
  · rw [n.frameMap_slab hp.1 hx h.le, n.frameMap_slab hq.1 hx' h'.le] at he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (n.isEmbedding_slab.injective he)
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (n.bijOn_disc.injOn hd hd' h1)
    refine Prod.ext h3 (Prod.ext ?_ h4)
    have := congrArg Subtype.val h2
    simp only at this
    linarith

/-- The frame meets the boundary over the ends of the arc and along the top of the slab. -/
theorem frameMap_mem_boundary_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ notchFrame) :
    n.frameMap p ∈ manifoldBoundary 3 W ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2.2 = 2 := by
  rcases band_or_slab hp with ⟨h, -⟩ | ⟨h, hx, hd⟩
  · rw [n.frameMap_band h, K.band_mem_boundary_iff,
      n.arc_mem_boundary_iff _ (mem_arcDomain_of_band hp)]
    exact ⟨fun h' => h'.elim .inl (.inr ∘ .inl), fun h' => h'.elim .inl fun h' =>
      h'.elim .inr fun h' => absurd h' (by linarith)⟩
  · rw [n.frameMap_slab hp.1 hx h.le]
    constructor
    · intro hb
      have hn := (n.slab_mem_paint_iff _).1 (.inl ⟨hb, n.range_slab_subset_body (mem_range_self _)⟩)
      obtain ⟨-, h1 | h1 | h1 | h1⟩ :=
        mem_frontier_discSquare.1 ((n.norm_disc_eq_one_iff _ hd).1 hn)
      exacts [.inl h1, .inr (.inl h1), absurd h1 h.ne', .inr (.inr h1)]
    · intro hc
      refine n.slab_disc_upper _ (mem_frontier_discSquare.2 ⟨hd, ?_⟩) hc _
      exact hc.elim .inl fun h' => .inr (h'.elim .inl fun h'' => .inr (.inr h''))

/-- The places of the cut that are bent. -/
def endPart : Set K.surface := n.arc '' (Icc 0 1 ×ˢ {x | |x| ∈ Icc 2 3})

open Classical in
/-- The band of the cut surface. -/
def cutBand (q : n.cut × Icc (-1 : ℝ) 1) : W :=
  if h : (q.1 : K.surface) ∈ n.endPart then
    n.frameMap (h.choose.1, BandBend.bend (h.choose.2, (faceLevel n.side : ℝ) * q.2))
  else K.band (q.1, q.2)

theorem ends_dom {x : ℝ} (hx : |x| ∈ Icc (2 : ℝ) 3) (v : Icc (-1 : ℝ) 1) :
    (x, (faceLevel n.side : ℝ) * v) ∈ BandBend.ends :=
  ⟨hx, by rw [abs_mul, abs_faceLevel, one_mul]; exact abs_le.2 v.2⟩

theorem bend_mem_notchFrame {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : |x| ∈ Icc (2 : ℝ) 3)
    (v : Icc (-1 : ℝ) 1) :
    (t, BandBend.bend (x, (faceLevel n.side : ℝ) * v)) ∈ notchFrame :=
  ⟨ht, BandBend.mapsTo_bend (n.ends_dom hx v)⟩

theorem cutBand_arc {g : n.cut} {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : |x| ∈ Icc (2 : ℝ) 3)
    (hg : (g : K.surface) = n.arc (t, x)) (v : Icc (-1 : ℝ) 1) :
    n.cutBand (g, v) = n.frameMap (t, BandBend.bend (x, (faceLevel n.side : ℝ) * v)) := by
  have h : (g : K.surface) ∈ n.endPart := ⟨(t, x), ⟨ht, hx⟩, hg.symm⟩
  rw [cutBand, dif_pos h]
  have he : h.choose = (t, x) := n.injOn_arc ⟨h.choose_spec.1.1, abs_le.1 h.choose_spec.1.2.2⟩
    ⟨ht, abs_le.1 hx.2⟩ (h.choose_spec.2.trans hg)
  show n.frameMap (h.choose.1, BandBend.bend (h.choose.2, _)) = _
  rw [he]

theorem cutBand_off {g : n.cut} (hg : (g : K.surface) ∉ n.endPart) (v : Icc (-1 : ℝ) 1) :
    n.cutBand (g, v) = K.band (g, v) := dif_neg hg

theorem endPart_subset : n.endPart ⊆ n.arc '' arcDomain :=
  image_mono (prod_mono subset_rfl fun _ hx => abs_le.1 hx.2)

theorem mem_cut_of_notMem {g : K.surface} (hg : g ∉ n.arc '' arcDomain) : g ∈ n.cut := fun h =>
  hg (image_mono (prod_mono subset_rfl
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num)))) h)

theorem cut_cases_endPart (g : n.cut) :
    (∃ t x : ℝ, t ∈ Icc (0 : ℝ) 1 ∧ |x| ∈ Icc (2 : ℝ) 3 ∧ (g : K.surface) = n.arc (t, x)) ∨
      (g : K.surface) ∉ n.endPart ∧ (g : K.surface) ∉ n.arc '' arcDomain := by
  by_cases h : (g : K.surface) ∈ n.arc '' arcDomain
  · obtain ⟨⟨t, x⟩, hp, he⟩ := h
    exact .inl ⟨t, x, hp.1, ⟨(n.arc_mem_cut_iff hp).1 (he ▸ g.2), abs_le.2 hp.2⟩, he.symm⟩
  · exact .inr ⟨fun he => h (n.endPart_subset he), h⟩

variable [T2Space W]

theorem isEmbedding_cutBand : IsEmbedding n.cutBand := by
  have := K.isSurface.t2Space
  have : CompactSpace n.cut := isCompact_iff_compactSpace.1 n.isClosed_cut.isCompact
  set P : Set (ℝ × ℝ) := Icc 0 1 ×ˢ {x | |x| ∈ Icc 2 3}
  have hPd : P ⊆ arcDomain := prod_mono subset_rfl fun x hx => abs_le.1 hx.2
  have hPc : IsCompact P := isCompact_Icc.prod (isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.preimage continuous_abs) fun x hx => abs_le.1 hx.2)
  obtain ⟨φ, hφ⟩ := exists_homeomorph_image_of_injOn hPc (n.continuousOn_arc.mono hPd)
    (n.injOn_arc.mono hPd)
  set A : Set (n.cut × Icc (-1 : ℝ) 1) := {q | (q.1 : K.surface) ∈ n.endPart}
  set B : Set (n.cut × Icc (-1 : ℝ) 1) :=
    {q | (q.1 : K.surface) ∉ n.arc '' (Icc 0 1 ×ˢ Ioo (-3) 3)}
  have hcl : IsClosed n.endPart :=
    n.isClosed_arc_image (isClosed_Icc.preimage continuous_abs) fun x hx => abs_le.1 hx.2
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · rw [← continuousOn_univ]
    refine (ContinuousOn.union_of_isClosed (s := A) (t := B) ?_ ?_
      (hcl.preimage (by fun_prop)) (n.isOpen_arc.isClosed_compl.preimage (by fun_prop))).mono ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      let r : A → P := fun q => φ.symm ⟨q.1.1, q.2⟩
      have hr : Continuous r := φ.symm.continuous.comp
        (((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).subtype_mk _)
      refine (n.continuousOn_frameMap.comp_continuous (f := fun q : A =>
        ((r q : ℝ × ℝ).1, BandBend.bend ((r q : ℝ × ℝ).2, (faceLevel n.side : ℝ) * q.1.2))) ?_
        fun q => n.bend_mem_notchFrame (r q).2.1 (r q).2.2 _).congr fun q => ?_
      · exact (by fun_prop : Continuous fun q : A => (r q : ℝ × ℝ).1).prodMk
          (BandBend.continuousOn_bend.comp_continuous (by fun_prop)
            fun q => n.ends_dom (r q).2.2 _)
      · refine (n.cutBand_arc (r q).2.1 (r q).2.2 ?_ q.1.2).symm
        rw [← hφ, φ.apply_symm_apply]
    · refine ((K.isEmbedding_band.continuous.comp (by fun_prop :
        Continuous fun q : n.cut × Icc (-1 : ℝ) 1 => ((q.1 : K.surface), q.2))).continuousOn).congr
        fun q hq => ?_
      rcases n.cut_cases_endPart q.1 with ⟨t, x, ht, hx, he⟩ | ⟨he, -⟩
      · have h3 : |x| = 3 := le_antisymm hx.2 (not_lt.1 fun hlt => hq
          (he ▸ mem_image_of_mem _ ⟨ht, abs_lt.1 hlt⟩))
        rw [show q = (q.1, q.2) from rfl, n.cutBand_arc ht hx he, BandBend.bend_of_abs_eq_three h3,
          n.frameMap_band (by
            show (faceLevel n.side : ℝ) * (q.2 : ℝ) ≤ 1
            exact (le_abs_self _).trans (n.ends_dom hx q.2).2), n.bandLevel_mul, ← he]
        rfl
      · exact n.cutBand_off he _
    · intro q _
      by_cases h : (q.1 : K.surface) ∈ n.arc '' (Icc 0 1 ×ˢ Ioo (-3) 3)
      · obtain ⟨p, hp, he⟩ := h
        have hd : p ∈ arcDomain := ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
        exact .inl ⟨p, ⟨hp.1, (n.arc_mem_cut_iff hd).1 (he ▸ q.1.2), (abs_lt.2 hp.2).le⟩, he⟩
      · exact .inr h
  · rintro ⟨g, v⟩ ⟨g', v'⟩ he
    have hmixed : ∀ (g g' : n.cut) v v' (t x : ℝ), t ∈ Icc (0 : ℝ) 1 → |x| ∈ Icc (2 : ℝ) 3 →
        (g : K.surface) = n.arc (t, x) → (g' : K.surface) ∉ n.arc '' arcDomain →
        (g' : K.surface) ∉ n.endPart → n.cutBand (g, v) ≠ n.cutBand (g', v') := by
      intro g g' v v' t x ht hx hg hg' hge he
      rw [n.cutBand_arc ht hx hg, n.cutBand_off hge] at he
      have hF := n.bend_mem_notchFrame ht hx v
      set p := BandBend.bend (x, (faceLevel n.side : ℝ) * v)
      rcases le_or_gt p.2 1 with h | h
      · rw [n.frameMap_band h] at he
        exact hg' ⟨_, mem_arcDomain_of_band hF, (Prod.ext_iff.1 (K.isEmbedding_band.injective he)).1⟩
      · refine n.frameMap_notMem_bandSides hF h (he ▸ mem_image_of_mem K.band ?_)
        exact band_mem_body_iff.1 (he ▸ (n.frameMap_mem_body_iff hF).2 (.inr h.le))
    rcases n.cut_cases_endPart g with ⟨t, x, ht, hx, hg⟩ | ⟨hg, hg₀⟩ <;>
      rcases n.cut_cases_endPart g' with ⟨t', x', ht', hx', hg'⟩ | ⟨hg', hg₀'⟩
    · rw [n.cutBand_arc ht hx hg, n.cutBand_arc ht' hx' hg'] at he
      obtain ⟨rfl, h2⟩ := Prod.ext_iff.1
        (n.injOn_frameMap (n.bend_mem_notchFrame ht hx v) (n.bend_mem_notchFrame ht' hx' v') he)
      obtain ⟨rfl, h4⟩ := Prod.ext_iff.1
        (BandBend.injOn_bend (n.ends_dom hx v) (n.ends_dom hx' v') h2)
      exact Prod.ext (Subtype.ext (hg.trans hg'.symm))
        (Subtype.ext (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (faceLevel_mul_self n.side)) h4))
    · exact absurd he (hmixed g g' v v' t x ht hx hg hg₀' hg')
    · exact absurd he.symm (hmixed g' g v' v t' x' ht' hx' hg' hg₀ hg)
    · rw [n.cutBand_off hg, n.cutBand_off hg'] at he
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (K.isEmbedding_band.injective he)
      exact Prod.ext (Subtype.ext h1) h2

omit [T2Space W] in
/-- The band of the cut meets the boundary just over the boundary of the cut. -/
theorem cutBand_mem_boundary_iff [T2Space K.surface] (q : n.cut × Icc (-1 : ℝ) 1) :
    n.cutBand q ∈ manifoldBoundary 3 W ↔ q.1 ∈ manifoldBoundary 2 n.cut := by
  obtain ⟨g, v⟩ := q
  rw [n.mem_manifoldBoundary_cut_iff]
  rcases n.cut_cases_endPart g with ⟨t, x, ht, hx, hg⟩ | ⟨hg, hg₀⟩
  · have hd : (t, x) ∈ arcDomain := ⟨ht, abs_le.1 hx.2⟩
    rw [n.cutBand_arc ht hx hg, n.frameMap_mem_boundary_iff (n.bend_mem_notchFrame ht hx v),
      BandBend.bend_snd_eq_two_iff (n.ends_dom hx v)]
    show t = 0 ∨ t = 1 ∨ |x| = 2 ↔ _
    rw [hg, n.arc_mem_boundary_iff _ hd, ← or_assoc]
    refine or_congr Iff.rfl ⟨fun h => ?_, ?_⟩
    · rcases (abs_eq (two_pos.le (α := ℝ))).1 h with rfl | rfl
      · exact ⟨true, mem_image_of_mem _ ⟨ht, by simp [faceLevel]⟩⟩
      · exact ⟨false, mem_image_of_mem _ ⟨ht, by simp [faceLevel]⟩⟩
    · rintro ⟨b, ⟨t', s⟩, ⟨ht', rfl⟩, he⟩
      have := n.injOn_arc ⟨ht', by cases b <;> norm_num [faceLevel]⟩ hd he
      obtain rfl : 2 * (faceLevel b : ℝ) = x := (Prod.ext_iff.1 this).2
      rw [abs_mul, abs_faceLevel, abs_two, mul_one]
  · rw [n.cutBand_off hg, K.band_mem_boundary_iff]
    refine ⟨.inl, fun h => h.resolve_right ?_⟩
    rintro ⟨b, ⟨t', s⟩, ⟨ht', rfl⟩, he⟩
    exact hg₀ ⟨_, ⟨ht', by cases b <;> norm_num [faceLevel]⟩, he⟩

/-- The groups of the cut inject along the middle of its band. -/
theorem injective_cutCore (g : n.cut) : Injective (FundamentalGroup.map
    (⟨fun g => n.cutBand (g, ⟨0, by norm_num⟩), n.isEmbedding_cutBand.continuous.comp
      (continuous_id.prodMk continuous_const)⟩ : C(n.cut, W)) g) := by
  have := K.isSurface.t2Space
  set z₀ : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  set j : C(n.cut, W) := ⟨fun g => K.band (g, z₀),
    K.isEmbedding_band.continuous.comp (continuous_subtype_val.prodMk continuous_const)⟩
  set k : C(n.cut, W) := ⟨fun g => n.cutBand (g, z₀),
    n.isEmbedding_cutBand.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hz : (faceLevel n.side : ℝ) * (z₀ : ℝ) = 0 := mul_zero _
  -- the slide
  set P : Set (ℝ × ℝ) := Icc 0 1 ×ˢ {x | |x| ∈ Icc 2 3}
  have hPd : P ⊆ arcDomain := prod_mono subset_rfl fun x hx => abs_le.1 hx.2
  have hPc : IsCompact P := isCompact_Icc.prod (isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.preimage continuous_abs) fun x hx => abs_le.1 hx.2)
  obtain ⟨φ, hφ⟩ := exists_homeomorph_image_of_injOn hPc (n.continuousOn_arc.mono hPd)
    (n.injOn_arc.mono hPd)
  classical
  let H : I × n.cut → W := fun q => if h : (q.2 : K.surface) ∈ n.endPart then
      n.frameMap ((φ.symm ⟨_, h⟩ : ℝ × ℝ).1, (1 - (q.1 : ℝ)) •
        BandBend.bend ((φ.symm ⟨_, h⟩ : ℝ × ℝ).2, 0) +
          (q.1 : ℝ) • ((φ.symm ⟨_, h⟩ : ℝ × ℝ).2, (0 : ℝ)))
    else j q.2
  have hφe : ∀ {t x : ℝ} (hp : (t, x) ∈ P), φ.symm ⟨n.arc (t, x), mem_image_of_mem _ hp⟩ =
      ⟨(t, x), hp⟩ := fun {t x} hp => φ.symm_apply_eq.2 (Subtype.ext (hφ ⟨(t, x), hp⟩).symm)
  have hH : ∀ (l : I) (g : n.cut) (t x : ℝ), (t, x) ∈ P → (g : K.surface) = n.arc (t, x) →
      H (l, g) = n.frameMap (t, (1 - (l : ℝ)) • BandBend.bend (x, 0) + (l : ℝ) • (x, (0 : ℝ))) := by
    intro l g t x hp hg
    have h : (g : K.surface) ∈ n.endPart := hg ▸ mem_image_of_mem _ hp
    simp only [H, dif_pos h]
    have : φ.symm ⟨(g : K.surface), h⟩ = ⟨(t, x), hp⟩ := by
      rw [← hφe hp]
      exact congrArg _ (Subtype.ext hg)
    rw [this]
  have hHc : Continuous H := by
    have hcl : IsClosed n.endPart :=
      n.isClosed_arc_image (isClosed_Icc.preimage continuous_abs) fun x hx => abs_le.1 hx.2
    rw [← continuousOn_univ]
    refine (ContinuousOn.union_of_isClosed (s := {q : I × n.cut | (q.2 : K.surface) ∈ n.endPart})
      (t := {q : I × n.cut | (q.2 : K.surface) ∉ n.arc '' (Icc 0 1 ×ˢ Ioo (-3) 3)}) ?_ ?_
      (hcl.preimage (by fun_prop)) (n.isOpen_arc.isClosed_compl.preimage (by fun_prop))).mono ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      let r : {q : I × n.cut | (q.2 : K.surface) ∈ n.endPart} → P := fun q =>
        φ.symm ⟨q.1.2, q.2⟩
      have hr : Continuous r := φ.symm.continuous.comp
        (((continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val).subtype_mk _)
      refine (n.continuousOn_frameMap.comp_continuous (f := fun q => ((r q : ℝ × ℝ).1,
        (1 - (q.1.1 : ℝ)) • BandBend.bend ((r q : ℝ × ℝ).2, 0) +
          (q.1.1 : ℝ) • ((r q : ℝ × ℝ).2, (0 : ℝ)))) ?_ fun q => ⟨(r q).2.1, ?_⟩).congr
        fun q => by
          show _ = H q.1
          simp only [H]
          rw [dif_pos (show (q.1.2 : K.surface) ∈ n.endPart from q.2)]
          rfl
      · have hb : Continuous fun q => BandBend.bend ((r q : ℝ × ℝ).2, 0) :=
          BandBend.continuousOn_bend.comp_continuous (by fun_prop)
            fun q => ⟨(r q).2.2, by simp⟩
        fun_prop
      · exact BandBend.segment_mem_frame (q := ((r q : ℝ × ℝ).2, 0)) ⟨(r q).2.2, by simp⟩ rfl q.1.1.2
    · refine (j.continuous.comp continuous_snd).continuousOn.congr fun q hq => ?_
      rcases n.cut_cases_endPart q.2 with ⟨t, x, ht, hx, he⟩ | ⟨he, -⟩
      · have h3 : |x| = 3 := le_antisymm hx.2 (not_lt.1 fun hlt => hq
          (he ▸ mem_image_of_mem _ ⟨ht, abs_lt.1 hlt⟩))
        rw [show q = (q.1, q.2) from rfl, hH _ _ t x ⟨ht, hx⟩ he,
          BandBend.bend_of_abs_eq_three (q := (x, 0)) h3, ← add_smul, sub_add_cancel, one_smul,
          n.frameMap_band zero_le_one]
        show _ = K.band (q.2, z₀)
        rw [he]
        exact congrArg (fun l => K.band (_, l)) (by rw [← hz, n.bandLevel_mul])
      · exact dif_neg he
    · intro q _
      rcases n.cut_cases_endPart q.2 with ⟨t, x, ht, hx, he⟩ | ⟨-, he⟩
      · exact .inl ⟨(t, x), ⟨ht, hx⟩, he.symm⟩
      · exact .inr fun h => he (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) h)
  have F : k.Homotopic j := ⟨{
    toContinuousMap := ⟨H, hHc⟩
    map_zero_left := fun g => by
      rcases n.cut_cases_endPart g with ⟨t, x, ht, hx, he⟩ | ⟨he, -⟩
      · show H (0, g) = n.cutBand (g, z₀)
        rw [hH _ _ t x ⟨ht, hx⟩ he, n.cutBand_arc ht hx he, hz]
        simp
      · show H (0, g) = n.cutBand (g, z₀)
        rw [n.cutBand_off he]
        exact dif_neg he
    map_one_left := fun g => by
      rcases n.cut_cases_endPart g with ⟨t, x, ht, hx, he⟩ | ⟨he, -⟩
      · show H (1, g) = K.band (g, z₀)
        rw [hH _ _ t x ⟨ht, hx⟩ he, he]
        simp only [Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul]
        rw [n.frameMap_band zero_le_one]
        exact congrArg (fun l => K.band (_, l)) (by rw [← hz, n.bandLevel_mul])
      · show H (1, g) = K.band (g, z₀)
        exact dif_neg he }⟩
  refine fundamentalGroup_map_injective_of_homotopic F.symm ?_
  intro a b h
  refine n.injective_map_cut g (K.injective_core _ ?_)
  induction a using Path.Homotopic.Quotient.ind with | mk γ =>
  induction b using Path.Homotopic.Quotient.ind with | mk δ =>
  exact h

omit [T2Space W] in
/-- Where the frame is in the open band or the open slab. -/
theorem frameMap_mem_open_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ notchFrame) :
    n.frameMap p ∈ K.band '' {q | |(q.2 : ℝ)| < 1} ∪ n.slab '' {w | |(w.2 : ℝ)| < 1} ↔
      |p.2.2| < 1 ∨ 1 ≤ p.2.2 ∧ |p.2.1| < 2 := by
  constructor
  · rintro (⟨q, hq, he⟩ | ⟨⟨z, r⟩, hr, he⟩)
    · have hnb : n.frameMap p ∉ K.body := fun hb =>
        (show |(q.2 : ℝ)| < 1 from hq).ne (band_mem_body_iff.1 (he ▸ hb))
      rw [n.frameMap_mem_body_iff hp, not_or, not_le] at hnb
      rcases band_or_slab hp with h | h
      · exact .inl (lt_of_le_of_ne h.2 hnb.1)
      · exact absurd h.1 hnb.2.not_gt
    · have hr' : |(r : ℝ)| < 1 := hr
      have hb := (n.frameMap_mem_body_iff hp).1 (he ▸ n.range_slab_subset_body (mem_range_self _))
      obtain ⟨⟨t, u⟩, hq, rfl⟩ := n.bijOn_disc.surjOn (mem_univ z)
      have hx2 : |2 * (r : ℝ)| < 2 := by rw [abs_mul, abs_two]; linarith
      have hq' : (t, (2 * (r : ℝ), u)) ∈ notchFrame := ⟨hq.1, .inr ⟨hx2.le, hq.2⟩⟩
      have heq : n.frameMap (t, (2 * (r : ℝ), u)) = n.slab (n.disc (t, u), r) := by
        rw [n.frameMap_slab hq.1 hx2.le hq.2.1]
        exact congrArg (fun l => n.slab (_, l)) (Subtype.ext (by simp))
      rw [← n.injOn_frameMap hq' hp (heq.trans he)]
      exact .inr ⟨hq.2.1, hx2⟩
  · rintro (h | ⟨h, hx⟩)
    · refine .inl ?_
      rw [n.frameMap_band (abs_lt.1 h).2.le]
      exact mem_image_of_mem _ (by rw [mem_ofPred_eq, n.abs_bandLevel h.le]; exact h)
    · refine .inr ?_
      rw [n.frameMap_slab hp.1 hx.le h]
      refine mem_image_of_mem _ ?_
      show |p.2.1 / 2| < 1
      rw [abs_div, abs_two]
      linarith

omit [T2Space W] in
theorem notch_subset_frame : BandBend.notch ⊆ BandBend.frame := fun p ⟨h, hx⟩ => by
  rcases le_or_gt p.2 1 with h1 | h1
  · exact .inl ⟨by linarith [h.1], abs_le.2 ⟨h.1, h1⟩⟩
  · exact .inr ⟨by linarith [h.1], h1.le, h.2⟩

omit [T2Space W] in
/-- A point of the frame over the notch is not over a place of the cut off the ends. -/
theorem band_ne_frameMap_notch {g : n.cut} (hg : (g : K.surface) ∉ n.arc '' arcDomain)
    (v : Icc (-1 : ℝ) 1) {p : ℝ × ℝ × ℝ} (hp : p ∈ notchFrame) (h : p.2.2 ≤ 1) :
    n.frameMap p ≠ K.band (g, v) := fun he => by
  rw [n.frameMap_band h] at he
  exact hg ⟨_, mem_arcDomain_of_band hp, (Prod.ext_iff.1 (K.isEmbedding_band.injective he)).1⟩

omit [T2Space W] in
/-- The open part of the band of the cut: the open band and slab less the notch. -/
theorem image_cutBand_open :
    n.cutBand '' {q | |(q.2 : ℝ)| < 1} =
      (K.band '' {q | |(q.2 : ℝ)| < 1} ∪ n.slab '' {w | |(w.2 : ℝ)| < 1}) \
        n.frameMap '' (Icc (0 : ℝ) 1 ×ˢ BandBend.notch) := by
  have hframe : ∀ {p}, p ∈ notchFrame →
      n.frameMap p ∈ K.band '' {q | |(q.2 : ℝ)| < 1} ∪ n.slab '' {w | |(w.2 : ℝ)| < 1} →
      n.frameMap p ∉ n.frameMap '' (Icc (0 : ℝ) 1 ×ˢ BandBend.notch) →
      n.frameMap p ∈ n.cutBand '' {q | |(q.2 : ℝ)| < 1} := fun {p} hp h h' => by
    obtain ⟨⟨x, v'⟩, ⟨hq, hv⟩, he⟩ := BandBend.image_bend_open.ge
      ⟨hp.2, fun hn => h' (mem_image_of_mem _ ⟨hp.1, hn⟩), (n.frameMap_mem_open_iff hp).1 h⟩
    have hd : (p.1, x) ∈ arcDomain := ⟨hp.1, abs_le.1 hq.1.2⟩
    refine ⟨(⟨n.arc (p.1, x), (n.arc_mem_cut_iff hd).2 hq.1.1⟩, n.bandLevel v'),
      (n.abs_bandLevel hq.2).trans_lt hv, ?_⟩
    rw [n.cutBand_arc hp.1 hq.1 rfl, n.coe_bandLevel hq.2, ← mul_assoc, faceLevel_mul_self,
      one_mul, he]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨g, v⟩, hv, rfl⟩
    rcases n.cut_cases_endPart g with ⟨t, x, ht, hx, hg⟩ | ⟨hg, hg₀⟩
    · have hmem : BandBend.bend (x, (faceLevel n.side : ℝ) * v) ∈
          BandBend.bend '' (BandBend.ends ∩ {q | |q.2| < 1}) :=
        mem_image_of_mem _ ⟨n.ends_dom hx v, by
          show |(faceLevel n.side : ℝ) * v| < 1
          rw [abs_mul, abs_faceLevel, one_mul]
          exact hv⟩
      rw [BandBend.image_bend_open] at hmem
      obtain ⟨-, hn, hopen⟩ := hmem
      have hF := n.bend_mem_notchFrame ht hx v
      rw [n.cutBand_arc ht hx hg]
      refine ⟨(n.frameMap_mem_open_iff hF).2 hopen, ?_⟩
      rintro ⟨p, hp, he⟩
      exact hn (n.injOn_frameMap (prod_mono subset_rfl notch_subset_frame hp) hF he ▸ hp).2
    · rw [n.cutBand_off hg]
      refine ⟨.inl (mem_image_of_mem K.band hv), ?_⟩
      rintro ⟨p, hp, he⟩
      have hpF := prod_mono subset_rfl notch_subset_frame hp
      rcases band_or_slab hpF with h | h
      · exact n.band_ne_frameMap_notch hg₀ v hpF h.1 he
      · exact (show |(v : ℝ)| < 1 from hv).ne
          (band_mem_body_iff.1 (he ▸ (n.frameMap_mem_body_iff hpF).2 (.inr h.1.le)))
  · rintro _ ⟨hy, hn⟩
    rcases hy with ⟨⟨g, v⟩, hv, rfl⟩ | ⟨⟨z, r⟩, hr, rfl⟩
    · by_cases hg : g ∈ n.arc '' arcDomain
      · obtain ⟨⟨t, x⟩, hd, rfl⟩ := hg
        have hv' := abs_lt.1 (show |(v : ℝ)| < 1 from hv)
        have hh : |(faceLevel n.side : ℝ) * v| ≤ 1 := by
          rw [abs_mul, abs_faceLevel, one_mul]
          exact abs_le.2 v.2
        have hp : (t, (x, (faceLevel n.side : ℝ) * v)) ∈ notchFrame :=
          ⟨hd.1, .inl ⟨abs_le.2 hd.2, hh⟩⟩
        have he : n.frameMap (t, (x, (faceLevel n.side : ℝ) * v)) = K.band (n.arc (t, x), v) := by
          rw [n.frameMap_band ((le_abs_self _).trans hh), n.bandLevel_mul]
        rw [← he] at hn ⊢
        exact hframe hp (.inl (he ▸ mem_image_of_mem K.band hv)) hn
      · exact ⟨(⟨g, n.mem_cut_of_notMem hg⟩, v), hv,
          n.cutBand_off (fun h => hg (n.endPart_subset h)) v⟩
    · obtain ⟨⟨t, u⟩, hq, rfl⟩ := n.bijOn_disc.surjOn (mem_univ z)
      have hx : |2 * (r : ℝ)| ≤ 2 := by
        rw [abs_mul, abs_two]
        linarith [show |(r : ℝ)| < 1 from hr]
      have hp : (t, (2 * (r : ℝ), u)) ∈ notchFrame := ⟨hq.1, .inr ⟨hx, hq.2⟩⟩
      have he : n.frameMap (t, (2 * (r : ℝ), u)) = n.slab (n.disc (t, u), r) := by
        rw [n.frameMap_slab hq.1 hx hq.2.1]
        exact congrArg (fun l => n.slab (_, l)) (Subtype.ext (by simp))
      rw [← he] at hn ⊢
      exact hframe hp (.inr (he ▸ mem_image_of_mem n.slab hr)) hn

omit [T2Space W] in
/-- The sides of the band of the cut. -/
theorem image_cutBand_sides :
    n.cutBand '' {q | |(q.2 : ℝ)| = 1} =
      K.band '' {q | |(q.2 : ℝ)| = 1 ∧ q.1 ∉ n.arc '' arcDomain} ∪
        n.frameMap '' {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ BandBend.frame ∧
          ((|p.2.2| = 1 ∧ 2 ≤ |p.2.1|) ∨ (|p.2.1| = 2 ∧ 1 ≤ p.2.2) ∨
            (p.2 ∈ BandBend.notch ∧ |p.2.1| = 2 - (p.2.2 + 1) / 3))} := by
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨⟨g, v⟩, hv, rfl⟩
    rcases n.cut_cases_endPart g with ⟨t, x, ht, hx, hg⟩ | ⟨hg, hg₀⟩
    · have hmem : BandBend.bend (x, (faceLevel n.side : ℝ) * v) ∈
          BandBend.bend '' (BandBend.ends ∩ {q | |q.2| = 1}) :=
        mem_image_of_mem _ ⟨n.ends_dom hx v, by
          show |(faceLevel n.side : ℝ) * v| = 1
          rw [abs_mul, abs_faceLevel, one_mul]
          exact hv⟩
      rw [BandBend.image_bend_sides] at hmem
      rw [n.cutBand_arc ht hx hg]
      exact .inr (mem_image_of_mem _ ⟨ht, hmem⟩)
    · rw [n.cutBand_off hg]
      exact .inl (mem_image_of_mem K.band ⟨hv, hg₀⟩)
  · rintro _ ⟨⟨g, v⟩, ⟨hv, hg⟩, rfl⟩
    exact ⟨(⟨g, n.mem_cut_of_notMem hg⟩, v), hv,
      n.cutBand_off (fun h => hg (n.endPart_subset h)) v⟩
  · rintro _ ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩
    obtain ⟨⟨x, v'⟩, ⟨hq, hv⟩, he⟩ := BandBend.image_bend_sides.ge hp
    have hd : (t, x) ∈ arcDomain := ⟨ht, abs_le.1 hq.1.2⟩
    refine ⟨(⟨n.arc (t, x), (n.arc_mem_cut_iff hd).2 hq.1.1⟩, n.bandLevel v'),
      (n.abs_bandLevel hq.2).trans hv, ?_⟩
    rw [n.cutBand_arc ht hq.1 rfl, n.coe_bandLevel hq.2, ← mul_assoc, faceLevel_mul_self,
      one_mul, he]

end Carving.Notch

end Canon

end
