/-
The stretched homeomorphism of the surface glued from a folding.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.GluedPunctures
import Canon.Lemmas.Surface.FatGraph.Gluing.Images
import Canon.Lemmas.Surface.Panels.OpenMap

/-!
# The stretched homeomorphism

The images of glued points being glued, the stretched map is a map of the glued surface.  It is
continuous and affine on the panels, and a dense set of points has one preimage, so it is a
homeomorphism.  It carries the punctures to the punctures.

These are auxiliary results for the proof of the classification of mapping classes.

* `Surface.FatGraph.FatMap.Folding.stretch`, `stretch_point`: the homeomorphism.
* `Surface.FatGraph.FatMap.Folding.affineAt_stretch`: it is affine with the diagonal matrix.
* `Surface.FatGraph.FatMap.Folding.image_stretch_punctures`: it keeps the punctures.
-/

noncomputable section

open Set Filter Topology Complex

namespace Surface

namespace FatGraph

namespace FatMap

variable {G : FatGraph} {g : FatMap G G}

namespace Folding

open Rectangles

variable (R : g.Folding)

theorem inRect_someImage (p : R.shape.Point) :
    R.InRect (R.exists_isImage (R.inRect_unzee.2 p.2)).choose :=
  R.inRect_of_isImage (R.inRect_unzee.2 p.2)
    (R.exists_isImage (R.inRect_unzee.2 p.2)).choose_spec

/-- The stretched map. -/
def stretchFun : R.panels.Space → R.panels.Space :=
  Quotient.lift (fun p => R.panels.pt (R.point _ (R.inRect_someImage p))) fun p p' h =>
    (R.pt_eq_pt_iff _ _).2 (R.related_image (R.inRect_unzee.2 p.2) (R.gluedSetoid_iff.1 h)
      (R.exists_isImage (R.inRect_unzee.2 p.2)).choose_spec
      (R.exists_isImage (R.inRect_unzee.2 p'.2)).choose_spec)

theorem stretchFun_pt {p : R.shape.Point} {q : RectPoint G} (hq : R.InRect q)
    (h : R.IsImage (unzee p.1) q) :
    R.stretchFun (R.panels.pt p) = R.panels.pt (R.point q hq) :=
  (R.pt_eq_pt_iff (R.inRect_someImage p) hq).2 (R.related_of_isImage (R.inRect_unzee.2 p.2)
    (R.exists_isImage (R.inRect_unzee.2 p.2)).choose_spec h)

/-- The points which the stretched map carries along a strand. -/
def piece (s : g.Strands) : Set R.shape.Point :=
  {p | p.1.1 = s.1 ∧ R.r * p.1.2.re - g.before R.len s ∈ Icc 0 (R.len s.over)}

/-- The translation of a strand. -/
def shift (s : g.Strands) : ℂ :=
  ⟨-g.before R.len s, -g.widthBefore R.wid R.r s⟩

theorem exists_mem_piece (p : R.shape.Point) : ∃ s, p ∈ R.piece s := by
  obtain ⟨_, s, hs, hx, -⟩ := R.exists_isImage (R.inRect_unzee.2 p.2)
  exact ⟨s, hs.symm, hx⟩

theorem isClosed_piece (s : g.Strands) : IsClosed (R.piece s) := by
  refine IsClosed.inter ?_ (IsClosed.preimage (by fun_prop) isClosed_Icc)
  exact (isClosed_discrete {s.1}).preimage (continuous_fst.comp continuous_subtype_val)

theorem isImage_piece {s : g.Strands} {p : R.shape.Point} (hp : p ∈ R.piece s) :
    R.IsImage (unzee p.1) (unzee (s.over, Panels.stretchMap R.r p.1.2 + R.shift s)) := by
  refine ⟨s, hp.1.symm, hp.2, ?_⟩
  simp [unzee, Panels.stretchMap, shift, div_eq_inv_mul]
  ring_nf

theorem inPanel_piece {s : g.Strands} {p : R.shape.Point} (hp : p ∈ R.piece s) :
    R.shape.InPanel (s.over, Panels.stretchMap R.r p.1.2 + R.shift s) :=
  R.inRect_unzee.1 (R.inRect_of_isImage (R.inRect_unzee.2 p.2) (R.isImage_piece hp))

/-- The stretched map on the points of a strand. -/
def pieceMap (s : g.Strands) (p : R.piece s) : R.shape.Point :=
  ⟨_, R.inPanel_piece p.2⟩

theorem continuous_pieceMap (s : g.Strands) : Continuous (R.pieceMap s) := by
  refine Continuous.subtype_mk ?_ _
  have := (Panels.stretchMap R.r).continuous_of_finiteDimensional
  fun_prop

theorem stretchFun_pieceMap (s : g.Strands) (p : R.piece s) :
    R.stretchFun (R.panels.pt p.1) = R.panels.pt (R.pieceMap s p) := by
  have h := R.isImage_piece p.2
  rw [R.stretchFun_pt (R.inRect_of_isImage (R.inRect_unzee.2 p.1.2) h) h]
  exact congrArg R.panels.pt (Subtype.ext (by simp [point, unzee, pieceMap, Complex.ext_iff]))

theorem continuous_stretchFun : Continuous R.stretchFun := by
  refine R.panels.isQuotientMap_pt.continuous_iff.2 ?_
  refine (locallyFinite_of_finite R.piece).continuous
    (iUnion_eq_univ_iff.2 R.exists_mem_piece) R.isClosed_piece fun s => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  exact (R.panels.continuous_pt.comp (R.continuous_pieceMap s)).congr fun p =>
    (R.stretchFun_pieceMap s p).symm

theorem stretchMap_injective : Function.Injective (Panels.stretchMap R.r) := fun z w h => by
  have hr := R.r_pos.ne'
  have h1 := congrArg re h
  have h2 := congrArg im h
  simp [Panels.stretchMap, hr] at h1 h2
  exact Complex.ext h1 h2

/-- The stretched map is affine on the panels with the diagonal matrix of the factor. -/
theorem affineAt_stretchFun (e : R.panels.Space → ℂ) (x : R.panels.Space)
    (he : R.panels.AffineAt e (R.stretchFun x) LinearMap.id) :
    R.panels.AffineAt (e ∘ R.stretchFun) x (Panels.stretchMap R.r) := by
  intro p hp
  subst hp
  set A := Panels.stretchMap R.r
  -- along every strand through the point it is affine
  have hloc : ∀ s, p ∈ R.piece s → ∃ k : ℤˣ × ℂ, ∀ᶠ p' in 𝓝 p,
      p' ∈ R.piece s → e (R.stretchFun (R.panels.pt p')) =
        ((k.1 : ℤ) : ℂ) * A p'.1.2 + k.2 := by
    intro s hs
    obtain ⟨σ, c, hev⟩ := he (R.pieceMap s ⟨p, hs⟩) (R.stretchFun_pieceMap s ⟨p, hs⟩).symm
    refine ⟨(σ, ((σ : ℤ) : ℂ) * R.shift s + c), ?_⟩
    have := ((R.continuous_pieceMap s).tendsto ⟨p, hs⟩).eventually hev
    rw [nhds_subtype_eq_comap, eventually_comap] at this
    filter_upwards [this] with p' hp' hmem
    rw [R.stretchFun_pieceMap s ⟨p', hmem⟩, hp' ⟨p', hmem⟩ rfl]
    simp only [pieceMap, LinearMap.id_apply, A]
    ring
  -- two strands through the point share an upright segment
  obtain ⟨v, hv, hvre, hseg⟩ : ∃ v : ℂ, v ≠ 0 ∧ v.re = 0 ∧
      ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), R.shape.InPanel (p.1.1, p.1.2 + δ * v) := by
    obtain ⟨hre, h0, h1⟩ := p.2
    have hw := R.shape.wid_pos p.1.1
    rcases h1.lt_or_eq with hlt | heq
    · refine ⟨I, I_ne_zero, I_re, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hlt)] with δ hδ
      exact ⟨by simpa using hre, by simp; linarith [hδ.1], by simp; linarith [hδ.2]⟩
    · refine ⟨-I, neg_ne_zero.2 I_ne_zero, by simp, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hw] with δ hδ
      exact ⟨by simpa using hre, by simp [heq]; linarith [hδ.2],
        by simp [heq]; linarith [hδ.1]⟩
  have huniq : ∀ s t (k k' : ℤˣ × ℂ), p ∈ R.piece s → p ∈ R.piece t →
      (∀ᶠ p' in 𝓝 p, p' ∈ R.piece s →
        e (R.stretchFun (R.panels.pt p')) = ((k.1 : ℤ) : ℂ) * A p'.1.2 + k.2) →
      (∀ᶠ p' in 𝓝 p, p' ∈ R.piece t →
        e (R.stretchFun (R.panels.pt p')) = ((k'.1 : ℤ) : ℂ) * A p'.1.2 + k'.2) → k = k' := by
    intro s t k k' hs ht h1 h2
    rw [nhds_subtype_eq_comap, eventually_comap] at h1 h2
    have htr : Tendsto (fun δ : ℝ => (p.1.1, p.1.2 + δ * v)) (𝓝[>] 0) (𝓝 p.1) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ((k.1 : ℤ) : ℂ) * A (p.1.2 + δ * v) + k.2 =
        ((k'.1 : ℤ) : ℂ) * A (p.1.2 + δ * v) + k'.2 := by
      filter_upwards [htr.eventually h1, htr.eventually h2, hseg] with δ e1 e2 hδ
      have hmem : ∀ u, p ∈ R.piece u → (⟨_, hδ⟩ : R.shape.Point) ∈ R.piece u := fun u hu =>
        ⟨hu.1, by simpa [hvre] using hu.2⟩
      exact (e1 ⟨_, hδ⟩ rfl (hmem s hs)).symm.trans (e2 ⟨_, hδ⟩ rfl (hmem t ht))
    obtain ⟨δ₁, g1, hδ₁⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨δ₂, g2, hδ₂⟩ := (hev.and (Ioo_mem_nhdsGT (mem_Ioi.1 hδ₁))).exists
    have hne : A (p.1.2 + δ₁ * v) - A (p.1.2 + δ₂ * v) ≠ 0 := by
      rw [sub_ne_zero]
      refine fun hh => hδ₂.2.ne' ?_
      simpa [hv] using R.stretchMap_injective hh
    have hσ : ((k.1 : ℤ) : ℂ) = ((k'.1 : ℤ) : ℂ) :=
      mul_right_cancel₀ hne (by linear_combination g1 - g2)
    rw [hσ] at g1
    exact Prod.ext (Units.ext (Int.cast_injective hσ)) (add_left_cancel g1)
  obtain ⟨s₀, hs₀⟩ := R.exists_mem_piece p
  obtain ⟨k, hk⟩ := hloc s₀ hs₀
  refine ⟨k.1, k.2, ?_⟩
  have hall : ∀ᶠ p' in 𝓝 p, ∀ s, p' ∈ R.piece s →
      e (R.stretchFun (R.panels.pt p')) = ((k.1 : ℤ) : ℂ) * A p'.1.2 + k.2 := by
    refine eventually_all.2 fun s => ?_
    by_cases hs : p ∈ R.piece s
    · obtain ⟨k', hk'⟩ := hloc s hs
      rwa [huniq s₀ s k k' hs₀ hs hk hk']
    · filter_upwards [(R.isClosed_piece s).isOpen_compl.mem_nhds hs] with p' h h'
      exact absurd h' h
  filter_upwards [hall] with p' h
  obtain ⟨s, hs⟩ := R.exists_mem_piece p'
  exact h s hs

theorem surjective_stretchFun : Function.Surjective R.stretchFun := by
  intro y
  obtain ⟨q, rfl⟩ := R.panels.surjective_pt y
  obtain ⟨a, ha, h⟩ := R.exists_preimage (R.inRect_unzee.2 q.2)
  refine ⟨R.panels.pt (R.point a ha), ?_⟩
  rw [R.stretchFun_pt (p := R.point a ha) (R.inRect_unzee.2 q.2) (by rwa [R.unzee_point])]
  exact congrArg R.panels.pt (Subtype.ext (by simp [point, unzee]))

theorem finite_stretchFun_preimage (y : R.panels.Space) : (R.stretchFun ⁻¹' {y}).Finite := by
  obtain ⟨q, rfl⟩ := R.panels.surjective_pt y
  have hq := R.inRect_unzee.2 q.2
  refine ((((R.finite_related hq).biUnion fun b _ => R.finite_preimage b).preimage
    (f := fun p : R.shape.Point => unzee p.1)
    fun _ _ _ _ h => Subtype.ext (unzee_injective h)).image R.panels.pt).subset ?_
  intro x hx
  obtain ⟨p, rfl⟩ := R.panels.surjective_pt x
  obtain ⟨b, hb⟩ := R.exists_isImage (R.inRect_unzee.2 p.2)
  have hb' := R.inRect_of_isImage (R.inRect_unzee.2 p.2) hb
  refine ⟨p, mem_iUnion₂.2 ⟨b, ?_, hb⟩, rfl⟩
  rw [mem_preimage, mem_singleton_iff, R.stretchFun_pt hb' hb] at hx
  have hr := R.gluedSetoid_iff.1 (R.panels.pt_eq_pt.1 hx)
  rw [R.unzee_point] at hr
  exact hr.symm

/-- The points with one preimage are dense. -/
theorem dense_subsingleton_preimage :
    Dense {y | (R.stretchFun ⁻¹' {y}).Subsingleton} := by
  classical
  set bad : Set ℝ := range (fun s : g.Strands => g.widthBefore R.wid R.r s) ∪
    range fun s : g.Strands => g.widthBefore R.wid R.r s + R.wid s.1 / R.r
  have hbad : bad.Finite := (finite_range _).union (finite_range _)
  set good : Set R.shape.Point := {p | R.shape.IsInner p.1 ∧ -p.1.2.im ∉ bad}
  have hsub : R.panels.pt '' good ⊆ {y | (R.stretchFun ⁻¹' {y}).Subsingleton} := by
    rintro _ ⟨a, ⟨⟨hax, hay⟩, hgood⟩, rfl⟩
    set A := unzee a.1
    have hA := R.inRect_unzee.2 a.2
    obtain ⟨s, hs, hlo, hhi⟩ := R.exists_strand_at A.1 hA.2
    have hstrict : A.2.2 ∈ Ioo (g.widthBefore R.wid R.r s)
        (g.widthBefore R.wid R.r s + R.wid s.1 / R.r) :=
      ⟨lt_of_le_of_ne hlo fun e => hgood (Or.inl ⟨s, e⟩),
        lt_of_le_of_ne hhi fun e => hgood (Or.inr ⟨s, e.symm⟩)⟩
    set c : RectPoint G := (s.1, (g.before R.len s + A.2.1) / R.r,
      (A.2.2 - g.widthBefore R.wid R.r s) * R.r)
    have huniq : ∀ m, R.InRect m → R.IsImage m A → m = c := by
      rintro ⟨d, x, y⟩ ⟨-, h0, h1⟩ ⟨t, ht, -, hAt⟩
      have ho : t.over = A.1 := (congrArg Prod.fst hAt).symm
      have hx : A.2.1 = R.r * x - g.before R.len t := congrArg (fun z => z.2.1) hAt
      have hy : A.2.2 = g.widthBefore R.wid R.r t + y / R.r :=
        congrArg (fun z => z.2.2) hAt
      simp only at ht h0 h1
      subst ht
      obtain rfl : t = s := R.strand_eq_of_mem (hs.trans ho.symm) hstrict
        ⟨by rw [hy]; linarith [div_nonneg h0 R.r_pos.le],
          by rw [hy]; linarith [div_le_div_of_nonneg_right h1 R.r_pos.le]⟩
      have := R.r_pos.ne'
      simp only [c, hx, hy, add_sub_cancel, add_sub_cancel_left]
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> field_simp
    have hfib : ∀ x, R.stretchFun x = R.panels.pt a →
        ∃ h : R.InRect c, x = R.panels.pt (R.point c h) := by
      intro x hx
      obtain ⟨p, rfl⟩ := R.panels.surjective_pt x
      have hp := R.inRect_unzee.2 p.2
      obtain ⟨q, hq⟩ := R.exists_isImage hp
      rw [R.stretchFun_pt (R.inRect_of_isImage hp hq) hq] at hx
      have hrel := R.gluedSetoid_iff.1 (R.panels.pt_eq_pt.1 hx.symm)
      rw [R.unzee_point] at hrel
      obtain ⟨hi1, hi2⟩ := hay
      have hrel' : R.SamePoint A q := R.samePoint_of_interior hax
        ⟨show (0 : ℝ) < -a.1.2.im by linarith,
          show -a.1.2.im < R.wid a.1.1 by simp only [shape] at hi1; linarith⟩ hrel
      obtain ⟨m, hm, hmA, hpm⟩ : ∃ m, R.InRect m ∧ R.IsImage m A ∧
          R.Related (unzee p.1) m := by
        rcases hrel' with rfl | rfl
        · exact ⟨_, hp, hq, .refl _⟩
        · refine ⟨_, R.inRect_turnPt hp, ?_, .rel _ _ (Glued.turn _ _ _ hp)⟩
          simpa [R.turnPt_turnPt] using R.isImage_turnPt hq
      obtain rfl := huniq m hm hmA
      refine ⟨hm, R.panels.pt_eq_pt.2 ?_⟩
      show R.gluedSetoid p (R.point c hm)
      rwa [gluedSetoid_iff, R.unzee_point]
    intro x hx x' hx'
    obtain ⟨h, rfl⟩ := hfib x hx
    obtain ⟨_, rfl⟩ := hfib x' hx'
    rfl
  refine Dense.mono hsub ((R.panels.surjective_pt.denseRange.dense_image
    R.panels.continuous_pt ?_))
  intro p
  obtain ⟨⟨hre0, hre1⟩, him0, him1⟩ := p.2
  have hl := R.shape.len_pos p.1.1
  have hw := R.shape.wid_pos p.1.1
  obtain ⟨γ, hγ0, hγ1, hγ⟩ : ∃ γ, 0 < γ ∧ γ < R.shape.wid p.1.1 ∧ γ ≠ -p.1.2.im := by
    by_cases h : R.shape.wid p.1.1 / 2 = -p.1.2.im
    · exact ⟨R.shape.wid p.1.1 / 3, by linarith, by linarith, by linarith⟩
    · exact ⟨R.shape.wid p.1.1 / 2, by linarith, by linarith, h⟩
  set z₁ : ℂ := ⟨R.shape.len p.1.1 / 2, -γ⟩
  set line : ℝ → G.Dart × ℂ := fun t => (p.1.1, p.1.2 + t * (z₁ - p.1.2))
  have hlim : Tendsto line (𝓝[>] 0) (𝓝 p.1) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp [line]))
  have hgood : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ q : R.shape.Point, q.1 = line t ∧ q ∈ good := by
    have hfin : ((fun t : ℝ => -(line t).2.im) ⁻¹' bad).Finite := by
      refine hbad.preimage fun a _ b _ h => ?_
      simp [line, z₁] at h
      exact h.resolve_right fun h' => hγ (by linarith)
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∉ (fun t : ℝ => -(line t).2.im) ⁻¹' bad \ {0} :=
      nhdsWithin_le_nhds (hfin.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    filter_upwards [h1, Ioo_mem_nhdsGT one_pos] with t ht ⟨ht0, ht1⟩
    have hin : R.shape.IsInner (line t) := by
      simp only [PanelShape.IsInner, line, z₁, add_re, add_im, mul_re, mul_im, sub_re, sub_im,
        ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, mem_Ioo]
      constructor <;> constructor <;> nlinarith
    exact ⟨⟨line t, ⟨Ioo_subset_Icc_self hin.1, Ioo_subset_Icc_self hin.2⟩⟩, rfl, hin,
      fun hb => ht ⟨hb, ht0.ne'⟩⟩
  rw [closure_subtype]
  exact mem_closure_of_tendsto hlim (hgood.mono fun t ⟨q, hq, hg⟩ => ⟨q, hg, hq⟩)

/-- The stretched homeomorphism. -/
def stretch : R.panels.Space ≃ₜ R.panels.Space :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective R.stretchFun
    ⟨Panels.injective_of_affineAt R.continuous_stretchFun R.stretchMap_injective
      R.affineAt_stretchFun R.finite_stretchFun_preimage R.dense_subsingleton_preimage,
      R.surjective_stretchFun⟩) R.continuous_stretchFun

theorem stretch_apply (x : R.panels.Space) : R.stretch x = R.stretchFun x :=
  rfl

theorem stretch_point {p q : RectPoint G} (hp : R.InRect p) (hq : R.InRect q)
    (h : R.IsImage p q) :
    R.stretch (R.panels.pt (R.point p hp)) = R.panels.pt (R.point q hq) :=
  R.stretchFun_pt hq (by rwa [R.unzee_point])

theorem affineAt_stretch (e : R.panels.Space → ℂ) (x : R.panels.Space)
    (he : R.panels.AffineAt e (R.stretch x) LinearMap.id) :
    R.panels.AffineAt (e ∘ R.stretch) x (Panels.stretchMap R.r) :=
  R.affineAt_stretchFun e x he

theorem image_stretch_punctures : R.stretch '' R.punctures = R.punctures := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ R.finite_punctures
  · rintro _ ⟨_, ⟨p, rfl, hp⟩, rfl⟩
    have hin := R.inRect_unzee.2 p.2
    obtain ⟨q, hq⟩ := R.exists_isImage hin
    have hq' := R.inRect_of_isImage hin hq
    rw [stretch_apply, R.stretchFun_pt hq' hq]
    obtain ⟨a, ha, hap, hrel⟩ : ∃ a, R.InRect a ∧ R.IsPuncture a ∧ R.Related a q := by
      rcases hp with ⟨⟨d, t⟩, ha, h0, e⟩ | ⟨⟨d, t⟩, hm, ha, h0, e⟩
      · rw [e] at hq
        obtain ⟨d', t', ht', h0', hrel⟩ := R.along_zero d t ha h0 q hq
        exact ⟨longPt (d', t'), inRect_longPt (p := (d', t')) ht',
          Or.inl ⟨(d', t'), ht', h0', rfl⟩, hrel.symm⟩
      · rw [e] at hq
        refine ⟨shortPt (R.tailImage (d, t)), inRect_shortPt (R.tailImage_mem (p := (d, t)) ha),
          Or.inr ⟨R.tailImage (d, t), ?_, R.tailImage_mem (p := (d, t)) ha, ?_, rfl⟩,
          R.related_of_isImage (inRect_shortPt (p := (d, t)) ha) (R.isImage_shortPt _) hq⟩
        · have hb := g.base_mem_marked d hm
          rw [g.base_eq, List.head_eq_getElem] at hb
          exact hb
        · rw [R.height_marked d hm t ha, show R.cross.height d t = 0 from h0, zero_div]
    exact R.mem_punctures_of ha hap (by rwa [R.unzee_point])
  · rw [Set.ncard_image_of_injective _ R.stretch.injective]

end Folding

end FatMap

end FatGraph

end Surface

end
