import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Absorption
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CutBody
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabTransport
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.BallSphere
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.NotchBand
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.NotchModel

/-!
# The carving cut at a notch

What is left off the band of the cut surface is the body less the open slab of the notch with the
notch attached along a face in the band's side. It is carried onto by that cut body, so slabs cut
it into balls and the cut surface carves the manifold.

## Main results

* `Canon.Carving.Notch.exists_carving`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon.Carving.Notch

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A square. -/
private abbrev Face : Type := Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1

variable {W : Type} [TopologicalSpace W] {K : Carving W} (n : K.Notch)

/-- The body less the open slab. -/
private def cutBody : Set W := K.body \ n.slab '' {w | |(w.2 : ℝ)| < 1}

/-- The surface of the cut body. -/
private def cutPaint : Set W :=
  (K.paint \ n.slab '' {w | |(w.2 : ℝ)| < 1}) ∪ n.slab '' {w | |(w.2 : ℝ)| = 1}

/-- The piece of the frame that is left. -/
private def notchPart : Set W := n.frameMap '' (Icc (0 : ℝ) 1 ×ˢ BandBend.notch)

/-- The face of the notch in the band's side away from the slab. -/
private def notchFloor : Set W := n.frameMap '' (Icc (0 : ℝ) 1 ×ˢ Icc (-2) 2 ×ˢ {-1})

/-- The rest of the surface of the notch. -/
private def notchTop : Set W :=
  n.frameMap '' {q ∈ Icc (0 : ℝ) 1 ×ˢ BandBend.notch |
    q.1 = 0 ∨ q.1 = 1 ∨ q.2.2 = 2 ∨ |q.2.1| = 2 - (q.2.2 + 1) / 3}

private theorem mem_notchFrame_of_notch {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ BandBend.notch) : q ∈ notchFrame :=
  prod_mono subset_rfl notch_subset_frame hq

private theorem compl_image_cutBand_open :
    (n.cutBand '' {q | |(q.2 : ℝ)| < 1})ᶜ = n.cutBody ∪ n.notchPart := by
  rw [n.image_cutBand_open, compl_sdiff, compl_union, union_comm]
  rfl

/-- Of the notch, just the floor is in the cut body. -/
private theorem frameMap_notch_mem_iff {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ BandBend.notch) :
    n.frameMap q ∈ n.cutBody ↔ q.2.2 = -1 := by
  have hF := mem_notchFrame_of_notch hq
  obtain ⟨-, ⟨h1, h2⟩, hx⟩ := hq
  constructor
  · rintro ⟨hb, hs⟩
    by_contra hne
    rcases (n.frameMap_mem_body_iff hF).1 hb with h | h
    · rcases (abs_eq zero_le_one).1 h with h | h
      · rcases (n.frameMap_mem_open_iff hF).2 (.inr ⟨h.ge, by rw [h] at hx; linarith⟩) with ho | ho
        · exact hb ho
        · exact hs ho
      · exact hne h
    · rcases (n.frameMap_mem_open_iff hF).2 (.inr ⟨h, by linarith⟩) with ho | ho
      · exact hb ho
      · exact hs ho
  · intro h
    refine ⟨(n.frameMap_mem_body_iff hF).2 (.inl (by rw [h]; simp)), fun hs => ?_⟩
    have := (n.frameMap_mem_open_iff hF).1 (.inr hs)
    rw [h] at this
    norm_num at this

/-- The sides of the band in the frame. -/
private theorem frameMap_mem_bandSides {p : ℝ × ℝ × ℝ} (h : |p.2.2| = 1) :
    n.frameMap p ∈ K.bandSides := by
  rw [n.frameMap_band ((le_abs_self _).trans h.le)]
  exact mem_image_of_mem K.band ((n.abs_bandLevel h.le).trans h)

/-- A place of a side of the band over the band about the arc is in the frame. -/
private theorem exists_frameMap_eq {t x : ℝ} (hd : (t, x) ∈ arcDomain) {l : Icc (-1 : ℝ) 1}
    (hl : |(l : ℝ)| = 1) :
    ∃ h, |h| = 1 ∧ (t, (x, h)) ∈ notchFrame ∧ n.frameMap (t, (x, h)) = K.band (n.arc (t, x), l) := by
  have hh : |(faceLevel n.side : ℝ) * l| = 1 := by rw [abs_mul, abs_faceLevel, one_mul, hl]
  refine ⟨_, hh, ⟨hd.1, .inl ⟨abs_le.2 hd.2, hh.le⟩⟩, ?_⟩
  rw [n.frameMap_band ((le_abs_self _).trans hh.le), n.bandLevel_mul]

/-- A point of the slab in the sides of the band is over the arc. -/
private theorem slab_bandSides_arc {w} (h : n.slab w ∈ K.bandSides) :
    ∃ t x, (t, x) ∈ arcDomain ∧ n.slab w = K.band (n.arc (t, x), faceLevel n.side) := by
  obtain ⟨z, r⟩ := w
  obtain ⟨t, ht, rfl⟩ := n.eq_disc_lower_of_mem_bandSides _ h
  refine ⟨t, 2 * r, ⟨ht, by linarith [r.2.1], by linarith [r.2.2]⟩, ?_⟩
  have h2 : 2 * (r : ℝ) / 2 ∈ Icc (-1 : ℝ) 1 := by simp
  rw [← n.slab_disc_lower t ht _ h2]
  exact congrArg (fun l => n.slab (_, l)) (Subtype.ext (by simp))

private theorem isCompact_cutBody : IsCompact n.cutBody := by
  obtain ⟨O, hO, hOe⟩ := n.slabsInBody_cons.exists_isOpen_slabInterior 0
  have h0 : n.slab '' {w | |(w.2 : ℝ)| < 1} = O ∩ K.body := by simpa [slabInterior] using hOe
  rw [cutBody, h0, show K.body \ (O ∩ K.body) = K.body \ O from sdiff_inter_self_eq_sdiff]
  exact n.slabsInBody_cons.isCompact.diff hO

variable [T2Space W]

/-- The piece attached to the cut body and the map that absorbs it. -/
private theorem exists_absorb_notch (hU : IsTopologicalManifoldWithBoundary 3 n.cutBody)
    (hUb : Subtype.val '' manifoldBoundary 3 n.cutBody = n.cutPaint) :
    ∃ f : W → W, ContinuousOn f n.cutBody ∧ InjOn f n.cutBody ∧
      f '' n.cutBody = n.cutBody ∪ n.notchPart ∧
      f '' n.cutPaint = (n.cutPaint \ n.notchFloor) ∪ n.notchTop := by
  have := K.isSurface.t2Space
  obtain ⟨μ₀, hμc, hμi, hμ0, hμD, hμT⟩ := BandBend.exists_notchFill
  let g : C(Face, ℝ) := ⟨fun x => 1 - max |(x.1 : ℝ)| |(x.2 : ℝ)|, by fun_prop⟩
  let em : Face × ℝ → (ℝ × ℝ) × ℝ := fun p => (((p.1.1 : ℝ), (p.1.2 : ℝ)), p.2)
  let μ : Face × ℝ → W := fun p => n.frameMap (μ₀ (em p))
  set D : Set (Face × ℝ) := {p | p.2 ∈ Icc 0 (g p.1)}
  have hD : em '' D = {p | p.2 ∈ Icc 0 (1 - max |p.1.1| |p.1.2|)} := by
    refine Subset.antisymm (image_subset_iff.2 fun p hp => hp) fun p hp => ?_
    obtain ⟨⟨a, b⟩, τ⟩ := p
    have hm : max |a| |b| ≤ 1 := by linarith [hp.1, hp.2]
    exact ⟨((⟨a, abs_le.1 ((le_max_left _ _).trans hm)⟩,
      ⟨b, abs_le.1 ((le_max_right _ _).trans hm)⟩), τ), hp, rfl⟩
  have hmem : ∀ {p}, p ∈ D → μ₀ (em p) ∈ Icc (0 : ℝ) 1 ×ˢ BandBend.notch := fun {p} hp =>
    hμD ▸ mem_image_of_mem μ₀ (hD ▸ mem_image_of_mem em hp)
  have hμ00 : ∀ x : Face, μ (x, 0) =
      n.frameMap ((((x.1 : ℝ) + 1) / 2), (2 * (x.2 : ℝ), -1)) := fun x =>
    congrArg n.frameMap (hμ0 (x.1, x.2))
  have hfloor : ∀ x : Face, ((((x.1 : ℝ) + 1) / 2), (2 * (x.2 : ℝ), (-1 : ℝ))) ∈
      Icc (0 : ℝ) 1 ×ˢ Icc (-2) 2 ×ˢ {-1} := fun x =>
    ⟨⟨by linarith [x.1.2.1], by linarith [x.1.2.2]⟩,
      ⟨by linarith [x.2.2.1], by linarith [x.2.2.2]⟩, rfl⟩
  have hfloorN : ∀ {q : ℝ × ℝ × ℝ}, q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-2) 2 ×ˢ {-1} →
      q ∈ Icc (0 : ℝ) 1 ×ˢ BandBend.notch := fun {q} ⟨ht, hx, hh⟩ => by
    refine ⟨ht, ?_⟩
    show q.2.2 ∈ Icc (-1 : ℝ) 2 ∧ _
    rw [show q.2.2 = -1 from hh]
    exact ⟨by norm_num, by rw [neg_add_cancel, zero_div, sub_zero]; exact abs_le.2 hx⟩
  have hrange0 : (range fun x : Face => μ (x, 0)) = n.notchFloor := by
    refine Subset.antisymm (range_subset_iff.2 fun x => ?_) ?_
    · exact hμ00 x ▸ mem_image_of_mem _ (hfloor x)
    · rintro _ ⟨⟨t, x, h⟩, ⟨ht, hx, rfl⟩, rfl⟩
      refine ⟨(⟨2 * t - 1, by linarith [ht.1], by linarith [ht.2]⟩,
        ⟨x / 2, by linarith [hx.1], by linarith [hx.2]⟩), (hμ00 _).trans (congrArg _ ?_)⟩
      simp [mul_div_cancel₀]
  have hrangeT : (range fun x : Face => μ (x, g x)) = n.notchTop := by
    rw [notchTop, ← hμT, ← image_comp]
    refine Subset.antisymm (range_subset_iff.2 fun x => ⟨em (x, g x), ⟨?_, rfl⟩, rfl⟩) ?_
    · show 0 ≤ g x
      exact sub_nonneg.2 (max_le (abs_le.2 x.1.2) (abs_le.2 x.2.2))
    · rintro _ ⟨⟨⟨a, b⟩, τ⟩, ⟨h0, h1⟩, rfl⟩
      simp only at h0 h1
      subst h1
      have hm : max |a| |b| ≤ 1 := by linarith [h0]
      exact ⟨(⟨a, abs_le.1 ((le_max_left _ _).trans hm)⟩,
        ⟨b, abs_le.1 ((le_max_right _ _).trans hm)⟩), rfl⟩
  have hfloorU : n.notchFloor ⊆ n.cutPaint := by
    rintro _ ⟨q, hq, rfl⟩
    refine .inl ⟨.inr (n.frameMap_mem_bandSides (by rw [show q.2.2 = -1 from hq.2.2]; simp)), ?_⟩
    exact ((n.frameMap_notch_mem_iff (hfloorN hq)).2 hq.2.2).2
  obtain ⟨f, hf, hfi, hfU, hfb⟩ := hU.exists_absorb n.isCompact_cutBody (g := g) (μ := μ)
    (fun x => sub_nonneg.2 (max_le (abs_le.2 x.1.2) (abs_le.2 x.2.2)))
    (n.continuousOn_frameMap.comp (hμc.comp (by fun_prop)).continuousOn
      fun p hp => mem_notchFrame_of_notch (hmem hp))
    (fun p hp p' hp' h => by
      have h' := hμi (n.injOn_frameMap (mem_notchFrame_of_notch (hmem hp))
        (mem_notchFrame_of_notch (hmem hp')) h)
      simp only [em, Prod.mk.injEq] at h'
      exact Prod.ext (Prod.ext (Subtype.ext h'.1.1) (Subtype.ext h'.1.2)) h'.2)
    (fun x => hUb ▸ hfloorU (hrange0 ▸ mem_range_self x))
    (fun x τ hτ hin => by
      have hq := hmem (p := (x, τ)) ⟨hτ.1.le, hτ.2⟩
      have h1 := (n.frameMap_notch_mem_iff hq).1 hin
      obtain ⟨ht, ⟨-, hx⟩⟩ := hq
      rw [h1, neg_add_cancel, zero_div, sub_zero, abs_le] at hx
      have he : μ₀ (em (x, τ)) = μ₀ ((2 * (μ₀ (em (x, τ))).1 - 1, (μ₀ (em (x, τ))).2.1 / 2), 0) := by
        rw [hμ0]
        refine Prod.ext (by simp) (Prod.ext (by simp [mul_div_cancel₀]) h1)
      exact hτ.1.ne' (congrArg Prod.snd (hμi he) :))
    (by
      set R' : Set W := K.band '' {q | |(q.2 : ℝ)| = 1 ∧ ¬((faceLevel n.side : ℝ) * q.2 < 0 ∧
        q.1 ∈ n.strip ∧ q.1 ∉ manifoldBoundary 2 K.surface)}
      have hR : IsClosed R' := by
        refine ((IsClosed.isCompact ?_).image K.isEmbedding_band.continuous).isClosed
        refine (isClosed_eq (by fun_prop) continuous_const).inter (IsOpen.isClosed_compl ?_)
        exact (isOpen_lt ((by fun_prop) : Continuous fun q : K.surface × Icc (-1 : ℝ) 1 =>
          (faceLevel n.side : ℝ) * q.2) continuous_const).inter
          ((n.isOpen_strip.preimage continuous_fst).inter
            (isClosed_manifoldBoundary.isOpen_compl.preimage continuous_fst))
      convert ((K.isClosed_outer.union hR).union (isCompact_range
        n.isEmbedding_slab.continuous).isClosed).isOpen_compl.preimage
          (continuous_subtype_val.comp continuous_subtype_val :
            Continuous fun y : manifoldBoundary 3 n.cutBody => ((y : n.cutBody) : W)) using 1
      refine Eq.symm ?_
      ext y
      simp only [mem_preimage, comp_apply, mem_compl_iff, Set.mem_union, not_or, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hout, hR'⟩, hs⟩
        have hy : ((y : n.cutBody) : W) ∈ n.cutPaint := hUb ▸ mem_image_of_mem _ y.2
        rcases hy with ⟨hy | ⟨⟨g', l⟩, hl, he⟩, -⟩ | hy
        · exact absurd hy hout
        swap
        · exact absurd (image_subset_range _ _ hy) hs
        obtain ⟨hlt, ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩, hgb⟩ :=
          not_not.1 fun hn => hR' ⟨(g', l), ⟨hl, hn⟩, he⟩
        rw [n.arc_mem_boundary_iff _ ⟨ht, by linarith [hx.1], by linarith [hx.2]⟩, not_or] at hgb
        have hl1 : (faceLevel n.side : ℝ) * l = -1 := by
          rcases (abs_eq zero_le_one).1 (show |(faceLevel n.side : ℝ) * l| = 1 by
            rw [abs_mul, abs_faceLevel, one_mul]; exact hl) with h | h <;> linarith
        refine ⟨(⟨2 * t - 1, by linarith [ht.1], by linarith [ht.2]⟩,
          ⟨x / 2, by linarith [hx.1], by linarith [hx.2]⟩), ?_, ?_⟩
        · refine sub_ne_zero.2 (ne_of_gt (max_lt ?_ ?_))
          · rw [abs_lt]
            constructor
            · linarith [ht.1.lt_of_ne (Ne.symm hgb.1)]
            · linarith [ht.2.lt_of_ne hgb.2]
          · rw [abs_lt]
            constructor <;> linarith [hx.1, hx.2]
        · rw [hμ00, ← he, n.frameMap_band (by norm_num)]
          simp [mul_div_cancel₀, ← hl1, n.bandLevel_mul]
      · rintro ⟨x, hg, hxy⟩
        rw [hμ00] at hxy
        have hlt : max |(x.1 : ℝ)| |(x.2 : ℝ)| < 1 :=
          lt_of_le_of_ne (max_le (abs_le.2 x.1.2) (abs_le.2 x.2.2)) fun h => hg (by
            show 1 - _ = (0 : ℝ)
            rw [h, sub_self])
        rw [max_lt_iff, abs_lt, abs_lt] at hlt
        have hF := mem_notchFrame_of_notch (hfloorN (hfloor x))
        refine ⟨⟨fun ho => ?_, ?_⟩, ?_⟩
        · rcases (n.frameMap_mem_boundary_iff hF).1 (hxy ▸ ho.1) with h | h | h <;>
            simp only at h <;> linarith
        · rintro ⟨q, ⟨-, hn⟩, he⟩
          rw [← hxy, n.frameMap_band (by norm_num)] at he
          have := K.isEmbedding_band.injective he
          subst this
          refine hn ⟨?_, ?_, ?_⟩
          · show (faceLevel n.side : ℝ) * (n.bandLevel (-1) : ℝ) < 0
            rw [n.coe_bandLevel (by simp), ← mul_assoc, faceLevel_mul_self]
            norm_num
          · exact mem_image_of_mem _ ⟨(hfloor x).1, by linarith, by linarith⟩
          · show n.arc _ ∉ _
            rw [n.arc_mem_boundary_iff _ (mem_arcDomain_of_band hF)]
            simp only
            rintro (h | h) <;> linarith
        · rintro ⟨w, hw⟩
          have hb : n.slab w ∈ K.bandSides := by
            rw [hw, ← hxy]
            exact n.frameMap_mem_bandSides (by simp)
          obtain ⟨t, s, -, he⟩ := n.slab_bandSides_arc hb
          rw [hw, ← hxy, n.frameMap_band (by norm_num)] at he
          have h2 := congrArg (fun q : K.surface × Icc (-1 : ℝ) 1 => (q.2 : ℝ))
            (K.isEmbedding_band.injective he)
          simp only [n.coe_bandLevel (show |(-1 : ℝ)| ≤ 1 by simp), mul_neg, mul_one] at h2
          have := faceLevel_mul_self n.side
          nlinarith)
  refine ⟨f, hf, hfi, hfU.trans (congrArg _ ?_), ?_⟩
  · show μ '' D = _
    rw [notchPart, ← hμD, ← hD, image_image, image_image]
  · rwa [hUb, hrange0, hrangeT] at hfb

omit [T2Space W] in
/-- The surface of the cut body, pushed, is the surface off the band of the cut. -/
private theorem pushedPaint_eq :
    (n.cutPaint \ n.notchFloor) ∪ n.notchTop =
      (manifoldBoundary 3 W \ n.cutBand '' {q | |(q.2 : ℝ)| < 1}) ∪
        n.cutBand '' {q | |(q.2 : ℝ)| = 1} := by
  have hbody : ∀ y, y ∈ n.cutBody ∨ y ∈ n.notchPart → y ∉ n.cutBand '' {q | |(q.2 : ℝ)| < 1} :=
    fun y hy => (n.compl_image_cutBand_open).ge hy
  rw [n.image_cutBand_sides]
  refine Subset.antisymm (union_subset ?_ ?_) (union_subset ?_ (union_subset ?_ ?_))
  · rintro y ⟨hy, hfl⟩
    rcases hy with ⟨hy | ⟨⟨g, l⟩, hl, rfl⟩, hs⟩ | ⟨⟨z, r⟩, hr, rfl⟩
    · exact .inl ⟨hy.1, hbody _ (.inl ⟨K.outer_subset_body hy, hs⟩)⟩
    · by_cases hg : g ∈ n.arc '' arcDomain
      · obtain ⟨⟨t, x⟩, hd, rfl⟩ := hg
        obtain ⟨h, hh, hF, he⟩ := n.exists_frameMap_eq hd hl
        rw [← he] at hs hfl ⊢
        refine .inr (.inr (mem_image_of_mem _ ⟨hd.1, hF.2, .inl ⟨hh, ?_⟩⟩))
        show 2 ≤ |x|
        by_contra hlt
        rcases (abs_eq zero_le_one).1 hh with rfl | rfl
        · rcases (n.frameMap_mem_open_iff hF).2 (.inr ⟨le_rfl, not_le.1 hlt⟩) with ho | ho
          · exact (n.frameMap_mem_body_iff hF).2 (.inl abs_one) ho
          · exact hs ho
        · exact hfl (mem_image_of_mem _ ⟨hd.1, abs_le.1 (not_le.1 hlt).le, rfl⟩)
      · exact .inr (.inl (mem_image_of_mem _ ⟨hl, hg⟩))
    · obtain ⟨⟨t, u⟩, hq, rfl⟩ := n.bijOn_disc.surjOn (mem_univ z)
      have hx : |2 * (r : ℝ)| = 2 := by rw [abs_mul, abs_two, show |(r : ℝ)| = 1 from hr, mul_one]
      refine .inr (.inr ⟨(t, (2 * (r : ℝ), u)), ⟨hq.1, .inr ⟨hx.le, hq.2⟩,
        .inr (.inl ⟨hx, hq.2.1⟩)⟩, ?_⟩)
      rw [n.frameMap_slab hq.1 hx.le hq.2.1]
      exact congrArg (fun l => n.slab (_, l)) (Subtype.ext (by simp))
  · rintro _ ⟨q, ⟨hq, htop⟩, rfl⟩
    have hF := mem_notchFrame_of_notch hq
    by_cases hc : q.1 = 0 ∨ q.1 = 1 ∨ q.2.2 = 2
    · exact .inl ⟨(n.frameMap_mem_boundary_iff hF).2 hc,
        hbody _ (.inr (mem_image_of_mem _ hq))⟩
    · refine .inr (.inr (mem_image_of_mem _ ⟨hq.1, hF.2, .inr (.inr ⟨hq.2, ?_⟩)⟩))
      simpa [not_or.1 hc, (not_or.1 (not_or.1 hc).2)] using htop
  · rintro y ⟨hyb, hyo⟩
    have htop : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ BandBend.notch, n.frameMap q = y → y ∈ n.notchTop := by
      rintro q hq rfl
      refine mem_image_of_mem _ ⟨hq, ?_⟩
      rcases (n.frameMap_mem_boundary_iff (mem_notchFrame_of_notch hq)).1 hyb with h | h | h
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h))]
    rcases n.compl_image_cutBand_open.le hyo with hy | ⟨q, hq, he⟩
    · by_cases hfl : y ∈ n.notchFloor
      · obtain ⟨q, ⟨hq1, hq2, hq3⟩, he⟩ := hfl
        refine .inr (htop q ⟨hq1, ?_⟩ he)
        show q.2.2 ∈ Icc (-1 : ℝ) 2 ∧ _
        rw [show q.2.2 = -1 from hq3]
        exact ⟨by norm_num, by rw [neg_add_cancel, zero_div, sub_zero]; exact abs_le.2 hq2⟩
      · exact .inl ⟨.inl ⟨.inl ⟨hyb, hy.1⟩, hy.2⟩, hfl⟩
    · exact .inr (htop q hq he)
  · rintro _ ⟨⟨g, l⟩, ⟨hl, hg⟩, rfl⟩
    refine .inl ⟨.inl ⟨.inr (mem_image_of_mem K.band hl), ?_⟩, ?_⟩
    · rintro ⟨w, -, hw⟩
      obtain ⟨t, x, hd, he⟩ := n.slab_bandSides_arc (hw ▸ mem_image_of_mem K.band hl)
      exact hg ⟨(t, x), hd, (Prod.ext_iff.1 (K.isEmbedding_band.injective (hw.symm.trans he))).1.symm⟩
    · rintro ⟨q, ⟨hq1, hq2, hq3⟩, he⟩
      rw [n.frameMap_band (by rw [show q.2.2 = -1 from hq3]; norm_num)] at he
      exact hg ⟨(q.1, q.2.1), ⟨hq1, by linarith [hq2.1], by linarith [hq2.2]⟩,
        (Prod.ext_iff.1 (K.isEmbedding_band.injective he)).1⟩
  · rintro _ ⟨⟨t, x, h⟩, ⟨ht, hfr, hc⟩, rfl⟩
    have hF : (t, (x, h)) ∈ notchFrame := ⟨ht, hfr⟩
    rcases hc with ⟨hh, hx⟩ | ⟨hx, hh⟩ | ⟨hn, hx⟩
    · by_cases hfl : n.frameMap (t, (x, h)) ∈ n.notchFloor
      · obtain ⟨q, hq, he⟩ := hfl
        have hqN : q ∈ Icc (0 : ℝ) 1 ×ˢ BandBend.notch := ⟨hq.1, by
          show q.2.2 ∈ Icc (-1 : ℝ) 2 ∧ _
          rw [show q.2.2 = -1 from hq.2.2]
          exact ⟨by norm_num, by rw [neg_add_cancel, zero_div, sub_zero]; exact abs_le.2 hq.2.1⟩⟩
        obtain rfl := n.injOn_frameMap (mem_notchFrame_of_notch hqN) hF he
        refine .inr (mem_image_of_mem _ ⟨hqN, .inr (.inr (.inr ?_))⟩)
        show |x| = 2 - (h + 1) / 3
        rw [show h = -1 from hq.2.2, neg_add_cancel, zero_div, sub_zero]
        exact le_antisymm (abs_le.2 hq.2.1) hx
      · refine .inl ⟨.inl ⟨.inr (n.frameMap_mem_bandSides hh), fun hs => ?_⟩, hfl⟩
        rcases (n.frameMap_mem_open_iff hF).1 (.inr hs) with h' | ⟨-, h'⟩
        · exact h'.ne hh
        · exact absurd hx h'.not_ge
    · refine .inl ⟨.inr ?_, ?_⟩
      · rw [n.frameMap_slab ht hx.le hh]
        refine mem_image_of_mem _ ?_
        show |x / 2| = 1
        rw [abs_div, hx, abs_two, div_self two_ne_zero]
      · rintro ⟨q, hq, he⟩
        have hqF : q ∈ notchFrame := ⟨hq.1, .inl ⟨(abs_le.2 hq.2.1).trans (by norm_num),
          by rw [show q.2.2 = -1 from hq.2.2]; simp⟩⟩
        rw [n.injOn_frameMap hqF hF he] at hq
        linarith [show h = -1 from hq.2.2, show 1 ≤ h from hh]
    · exact .inr (mem_image_of_mem _ ⟨⟨ht, hn⟩, .inr (.inr (.inr hx))⟩)

/-- Cutting at a notch gives a carving by the cut surface. -/
theorem exists_carving [SecondCountableTopology W] :
    ∃ K₁ : Carving W, Nonempty (K₁.surface ≃ₜ n.cut) := by
  have := K.isSurface.t2Space
  have hU : IsTopologicalManifoldWithBoundary 3 n.cutBody :=
    n.slabsInBody_cons.isTopologicalManifoldWithBoundary_cut n.nonempty_homeomorph_cons
  have hUb : Subtype.val '' manifoldBoundary 3 n.cutBody = n.cutPaint :=
    n.slabsInBody_cons.image_manifoldBoundary_cut n.nonempty_homeomorph_cons
  obtain ⟨f, hf, hfi, hfU, hfF⟩ := n.exists_absorb_notch hU hUb
  have hd : ∀ l, Disjoint (range n.slab) (range (K.slab l)) := fun l => by
    simpa [Function.onFun] using n.slabsInBody_cons.disjoint (Fin.succ_ne_zero l).symm
  have hh : SlabsInBody K.slab n.cutBody n.cutPaint :=
    ⟨hU, n.isCompact_cutBody, hUb, K.slabsInBody.isEmbedding, fun i => range_subset_iff.2 fun w =>
      ⟨K.slabsInBody.range_subset i (mem_range_self w), fun hs => disjoint_left.1 (hd i)
        (image_subset_range _ _ hs) (mem_range_self w)⟩,
      fun i w => by
        rw [← K.slabsInBody'.mem_iff i w]
        refine ⟨fun h => h.elim (·.1) fun h => absurd (image_subset_range _ _ h)
          (disjoint_right.1 (hd i) (mem_range_self w)), fun h => .inl ⟨h, fun hs =>
          disjoint_left.1 (hd i) (image_subset_range _ _ hs) (mem_range_self w)⟩⟩,
      K.slabsInBody.disjoint⟩
  have heq : slabComplement K.slab n.cutBody = slabComplement (Fin.cons n.slab K.slab) K.body := by
    rw [slabComplement_cons]
    simp only [slabComplement, cutBody, sdiff_sdiff, union_comm]
  have ht := hh.transport hf hfi
  rw [hfU, ← compl_image_cutBand_open, hfF, pushedPaint_eq] at ht
  obtain ⟨m, e, he, heb, hes⟩ := ht.exists_one_ball_per_component fun z hz => by
    have hball : ∀ x ∈ slabComplement K.slab n.cutBody,
        Nonempty (connectedComponentIn (slabComplement K.slab n.cutBody) x ≃ₜ
          closedBall (0 : E3) 1) := heq ▸ n.nonempty_homeomorph_cons
    have key := hh.nonempty_homeomorph_component_transport hf hfi hball (z := z)
    rw [hfU, ← compl_image_cutBand_open] at key
    exact key hz
  exact ⟨{
    surface := n.cut
    isSurface := n.isTopologicalManifoldWithBoundary_cut
    isCompact_surface := isCompact_iff_compactSpace.1 n.isClosed_cut.isCompact
    band := n.cutBand
    isEmbedding_band := n.isEmbedding_cutBand
    band_mem_boundary_iff := n.cutBand_mem_boundary_iff
    injective_core := n.injective_cutCore
    numSlabs := m
    slab := e
    slabsInBody := he
    nonempty_homeomorph_ball := heb
    subset_ball := hes }, ⟨Homeomorph.refl _⟩⟩

end Canon.Carving.Notch

end
