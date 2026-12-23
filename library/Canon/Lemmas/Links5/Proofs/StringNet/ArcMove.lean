/-
Arcs with piecewise-linear ends are moved to piecewise-linear arcs.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Restrict
import Canon.Lemmas.Jordan.PushAcross
import Canon.Lemmas.Links5.Proofs.StringNet.PLGraph
import Canon.Lemmas.Links5.Proofs.StringNet.Splice
import Canon.Lemmas.Surface.ArcPlane
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationConj
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Position.Moves

/-!
# Arcs become piecewise linear

An arc of a piecewise-linear surface that is piecewise linear near its ends is moved to a
piecewise-linear one, by moves that rest near the ends and outside any open set about the inner
points of the arc.  The part of the arc between two times near the ends is a diameter of an
embedded disc which the arc does not meet elsewhere.  In this disc the two ends are joined by a
piecewise-linear arc.  It is a second crosscut of the disc, so a homeomorphism of the disc that
fixes the boundary carries the diameter to it, and the Alexander trick makes it a move.

## Main results

* `Links5.StringNet.exists_strictMonoOn_comp`: arcs with one image differ by a change of time.
* `Links5.StringNet.exists_isotopy_diameter`: crosscuts of the disc are moved to each other.
* `Links5.StringNet.exists_arcDisc`: an inner part of an arc is a diameter of a disc.
* `Links5.StringNet.exists_isMoveFamily_arc`: arcs become piecewise linear.
-/

open Set Filter Topology Function Metric
open scoped Manifold ComplexConjugate

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation IsPLPath)
open Canon.StringNet (IsMoveFamily chartTransfer chartTransfer_apply chartTransfer_of_notMem
  exists_isMoveFamily_chartTransfer)

universe s

section Topology

variable {X : Type s} [TopologicalSpace X] [T2Space X]

/-- **Arcs with one image differ by a change of time.** -/
theorem exists_strictMonoOn_comp {c c' : ℝ → X} {a b a' b' : ℝ} (hab : a ≤ b) (hab' : a' ≤ b')
    (hc : ContinuousOn c (Icc a b)) (hi : InjOn c (Icc a b)) (hc' : ContinuousOn c' (Icc a' b'))
    (hi' : InjOn c' (Icc a' b')) (hm : MapsTo c' (Icc a' b') (c '' Icc a b)) (h0 : c' a' = c a)
    (h1 : c' b' = c b) :
    ∃ φ : ℝ → ℝ, φ a' = a ∧ φ b' = b ∧ StrictMonoOn φ (Icc a' b') ∧
      ContinuousOn φ (Icc a' b') ∧ MapsTo φ (Icc a' b') (Icc a b) ∧
      ∀ t ∈ Icc a' b', c (φ t) = c' t := by
  have ha' : a' ∈ Icc a' b' := left_mem_Icc.2 hab'
  have hb' : b' ∈ Icc a' b' := right_mem_Icc.2 hab'
  have hmem : MapsTo (invFunOn c (Icc a b) ∘ c') (Icc a' b') (Icc a b) := fun t ht =>
    invFunOn_mem (hm ht)
  have heq : ∀ t ∈ Icc a' b', c ((invFunOn c (Icc a b) ∘ c') t) = c' t := fun t ht =>
    invFunOn_eq (hm ht)
  have h0' := hi (hmem ha') (left_mem_Icc.2 hab) ((heq _ ha').trans h0)
  have h1' := hi (hmem hb') (right_mem_Icc.2 hab) ((heq _ hb').trans h1)
  have hcont := (BordismPresentation.StringNets.continuousOn_invFunOn_of_isCompact isCompact_Icc hc
    hi).comp hc' hm
  exact ⟨_, h0', h1', hcont.strictMonoOn_of_injOn_Icc hab' (h0'.le.trans (hab.trans h1'.ge))
    fun t ht u hu e => hi' ht hu ((heq t ht).symm.trans ((congrArg c e).trans (heq u hu))),
    hcont, hmem, heq⟩

end Topology

/-- The diameter of the unit disc. -/
theorem segment_subset_ball : segment ℝ (-1 : ℂ) 1 ⊆ ball 0 1 ∪ {-1, 1} := by
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  rcases hs.eq_or_lt with rfl | hs
  · simp [show t = 1 by linarith]
  rcases ht.eq_or_lt with rfl | ht
  · simp [show s = 1 by linarith]
  refine Or.inl (mem_ball_zero_iff.2 ?_)
  rw [show s • (-1 : ℂ) + t • (1 : ℂ) = ((t - s : ℝ) : ℂ) by simp [sub_eq_neg_add],
    Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

/-- **Crosscuts of the disc are moved to each other**: an arc inside the unit disc between `-1` and
`1` is the image of the diameter under an isotopy that fixes the outside. -/
theorem exists_isotopy_diameter {L : Set ℂ} (hL : Jordan.IsArc L (-1) 1)
    (hb : L ⊆ ball 0 1 ∪ {-1, 1}) :
    ∃ H : ℝ → ℂ → ℂ, Continuous (uncurry H) ∧ (∀ t, Injective (H t)) ∧ (∀ z, H 0 z = z) ∧
      (∀ t, ∀ z ∉ ball (0 : ℂ) 1, H t z = z) ∧ H 1 '' segment ℝ (-1) 1 = L := by
  have hJ := Jordan.isJordanCurve_sphere one_pos
  have hin : Jordan.inside (sphere (0 : ℂ) 1) = ball 0 1 := Jordan.inside_sphere one_pos
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ := hJ.exists_arcs (p := -1) (q := 1) (by simp) (by simp)
    (by norm_num)
  obtain ⟨g, hg, hgL⟩ := Jordan.IsCut.exists_homeomorph_fix
    ⟨hJ, h₁, h₂, hun, hint, Jordan.isArc_segment (by norm_num), hin ▸ segment_subset_ball⟩
    ⟨hJ, h₁, h₂, hun, hint, hL, by rwa [hin]⟩
  rw [hin] at hg
  obtain ⟨Ψ, hΨ, h0, h1, hfix⟩ := Jordan.exists_isotopy_of_forall_one_le_norm g fun z hz =>
    hg z (by simpa using hz)
  refine ⟨fun t => Ψ (projIcc 0 1 zero_le_one t), ?_, fun t => (Ψ _).injective, fun z => ?_,
    fun t z hz => hfix _ z (by simpa using hz), ?_⟩
  · exact hΨ.comp (((continuous_projIcc (h := zero_le_one (α := ℝ))).comp continuous_fst).prodMk
      continuous_snd)
  · simp only [projIcc_left]
    exact DFunLike.congr_fun h0 z
  · simp only [projIcc_right]
    exact (congrArg (fun k : ℂ ≃ₜ ℂ => k '' segment ℝ (-1) 1) h1).trans hgL

/-- The stretch of the plane that carries the unit disc to an ellipse about the segment between two
real numbers. -/
def stretch {x y δ : ℝ} (hxy : x < y) (hδ : 0 < δ) : ℂ ≃ₜ ℂ where
  toFun z := ⟨(x + y) / 2 + (y - x) / 2 * z.re, δ * z.im⟩
  invFun z := ⟨(z.re - (x + y) / 2) / ((y - x) / 2), z.im / δ⟩
  left_inv z := by
    have := sub_pos.2 hxy
    apply Complex.ext <;> simp only <;> field_simp
    ring
  right_inv z := by
    have := sub_pos.2 hxy
    apply Complex.ext <;> simp only <;> field_simp
    ring
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun z : ℂ => ((x + y) / 2 + (y - x) / 2 * z.re, δ * z.im)) (by fun_prop)
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun z : ℂ => ((z.re - (x + y) / 2) / ((y - x) / 2), z.im / δ)) (by fun_prop)

theorem stretch_apply {x y δ : ℝ} (hxy : x < y) (hδ : 0 < δ) (z : ℂ) :
    stretch hxy hδ z = ⟨(x + y) / 2 + (y - x) / 2 * z.re, δ * z.im⟩ :=
  rfl

/-- **An inner part of an arc is the diameter of a disc** that does not meet the rest of the arc,
inside any open set about the inner points. -/
theorem exists_arcDisc {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    (o : Canon.SurfaceOrientation S) {γ : ℝ → S} {a t₀ t₁ b : ℝ} (h0 : a < t₀) (h01 : t₀ < t₁)
    (h1 : t₁ < b) (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b)) {V : Set S}
    (hV : IsOpen V) (hγ : MapsTo γ (Ioo a b) V) :
    ∃ f : ℂ → S, IsOpenEmbedding f ∧ (∀ z, o.IsPositiveAt f z) ∧ range f ⊆ V ∧ f (-1) = γ t₀ ∧
      f 1 = γ t₁ ∧ f '' segment ℝ (-1) 1 = γ '' Icc t₀ t₁ ∧
      ∀ t ∈ Icc a b, γ t ∈ f '' closedBall 0 1 → t ∈ Icc t₀ t₁ := by
  set a₁ := (a + t₀) / 2
  set b₁ := (t₁ + b) / 2
  have ha₁ : a < a₁ ∧ a₁ < t₀ := by constructor <;> simp only [a₁] <;> linarith
  have hb₁ : t₁ < b₁ ∧ b₁ < b := by constructor <;> simp only [b₁] <;> linarith
  have hab₁ : a₁ < b₁ := by linarith
  have hsub : Icc a₁ b₁ ⊆ Icc a b := Icc_subset_Icc ha₁.1.le hb₁.2.le
  -- the arc between two times further out is a segment of an embedded plane
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, a₁ + s * (b₁ - a₁) ∈ Icc a₁ b₁ := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have himc : (fun s => γ (a₁ + s * (b₁ - a₁))) '' Icc 0 1 = γ '' Icc a₁ b₁ := by
    refine Subset.antisymm (image_subset_iff.2 fun s hs => mem_image_of_mem γ (hm s hs)) ?_
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨(t - a₁) / (b₁ - a₁), ⟨div_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 hab₁.le),
      (div_le_one (sub_pos.2 hab₁)).2 (by linarith [ht.2])⟩, ?_⟩
    simp only
    congr 1
    have := sub_pos.2 hab₁
    field_simp
    ring
  obtain ⟨g, hg, hgV, hg0, hg1, himg⟩ := Surface.exists_segmentChart (X := S)
    (fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩) (γ := fun s => γ (a₁ + s * (b₁ - a₁)))
    (hc.comp (by fun_prop) fun s hs => hsub (hm s hs))
    (fun s hs s' hs' e => by
      have := hi (hsub (hm s hs)) (hsub (hm s' hs')) e
      have h2 := sub_pos.2 hab₁
      exact mul_right_cancel₀ h2.ne' (by linarith)) hV
    fun s hs => hγ ⟨ha₁.1.trans_le (hm s hs).1, (hm s hs).2.trans_lt hb₁.2⟩
  rw [himc, image_image] at himg
  -- the times on this segment
  obtain ⟨k, hk0, hk1, hkm, hkc, -, hk⟩ := exists_strictMonoOn_comp (c := fun x : ℝ => g x)
    (c' := γ) zero_le_one hab₁.le (hg.continuous.comp Complex.continuous_ofReal).continuousOn
    (fun x _ y _ e => Complex.ofReal_injective (hg.injective e)) (hc.mono hsub) (hi.mono hsub)
    (fun t ht => himg ▸ mem_image_of_mem γ ht) (by simpa using hg0.symm) (by simpa using hg1.symm)
  have ht₀ : t₀ ∈ Icc a₁ b₁ := ⟨ha₁.2.le, h01.le.trans hb₁.1.le⟩
  have ht₁ : t₁ ∈ Icc a₁ b₁ := ⟨ha₁.2.le.trans h01.le, hb₁.1.le⟩
  have hk01 : k t₀ < k t₁ := hkm ht₀ ht₁ h01
  have hkim : k '' Icc t₀ t₁ = Icc (k t₀) (k t₁) := by
    refine Subset.antisymm (image_subset_iff.2 fun t ht => ?_)
      (intermediate_value_Icc h01.le (hkc.mono (Icc_subset_Icc ht₀.1 ht₁.2)))
    have ht' : t ∈ Icc a₁ b₁ := ⟨ht₀.1.trans ht.1, ht.2.trans ht₁.2⟩
    exact ⟨hkm.monotoneOn ht₀ ht' ht.1, hkm.monotoneOn ht' ht₁ ht.2⟩
  -- a thin ellipse about the part in question misses the rest
  have hF : IsClosed (γ '' (Icc a a₁ ∪ Icc b₁ b)) :=
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hc.mono (union_subset
      (Icc_subset_Icc_right (by linarith)) (Icc_subset_Icc_left (by linarith))))).isClosed
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_Icc.image Complex.continuous_ofReal :
    IsCompact (Complex.ofReal '' Icc (k t₀) (k t₁))).exists_cthickening_subset_open
      (hF.isOpen_compl.preimage hg.continuous) (by
        rintro _ ⟨x, hx, rfl⟩ ⟨t, ht, e⟩
        obtain ⟨t', ht', rfl⟩ := hkim.symm.subset hx
        rw [hk t' ⟨ht₀.1.trans ht'.1, ht'.2.trans ht₁.2⟩] at e
        have ht2 : t ∈ Icc a b := ht.elim (fun h => ⟨h.1, by linarith [h.2]⟩)
          fun h => ⟨by linarith [h.1], h.2⟩
        have := hi ht2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ e
        subst this
        rcases ht with h | h
        · linarith [h.2, ht'.1]
        · linarith [h.1, ht'.2])
  have hr := sub_pos.2 hk01
  set ψ := stretch hk01 hδ with hψdef
  have key : ∀ κ : ℂ ≃ₜ ℂ, (∀ x : ℝ, κ x = x) → (∀ z, ‖κ z‖ = ‖z‖) →
      (∀ z, o.IsPositiveAt ((g ∘ ψ) ∘ κ) z) →
      ∃ f : ℂ → S, IsOpenEmbedding f ∧ (∀ z, o.IsPositiveAt f z) ∧ range f ⊆ V ∧ f (-1) = γ t₀ ∧
        f 1 = γ t₁ ∧ f '' segment ℝ (-1) 1 = γ '' Icc t₀ t₁ ∧
        ∀ t ∈ Icc a b, γ t ∈ f '' closedBall 0 1 → t ∈ Icc t₀ t₁ := by
    intro κ hκ hκn hpos
    have hψ : ∀ x : ℝ, ((g ∘ ψ) ∘ κ) x =
        g ((k t₀ + k t₁) / 2 + (k t₁ - k t₀) / 2 * x : ℝ) := fun x => by
      simp only [comp_apply, hκ, hψdef, stretch_apply]
      congr 1
      apply Complex.ext <;> simp
    refine ⟨(g ∘ ψ) ∘ κ, (hg.comp ψ.isOpenEmbedding).comp κ.isOpenEmbedding, hpos, ?_, ?_, ?_, ?_,
      ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact hgV (mem_range_self _)
    · rw [← hk t₀ ht₀, ← Complex.ofReal_one, ← Complex.ofReal_neg, hψ]
      congr 2
      ring
    · rw [← hk t₁ ht₁, ← Complex.ofReal_one, hψ]
      congr 2
      ring
    · have hseg : segment ℝ (-1 : ℂ) 1 = Complex.ofReal '' Icc (-1) 1 := by
        rw [← segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
        have := image_segment ℝ Complex.ofRealCLM.toLinearMap.toAffineMap (-1) 1
        simpa using this.symm
      rw [hseg, image_image, ← (image_congr fun t ht => hk t ⟨ht₀.1.trans ht.1, ht.2.trans ht₁.2⟩ :
        (fun t => g (k t)) '' Icc t₀ t₁ = γ '' Icc t₀ t₁), ← image_image (fun x : ℝ => g x) k, hkim]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨_, ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩, (hψ x).symm⟩
      · rintro _ ⟨x, hx, rfl⟩
        refine ⟨(x - (k t₀ + k t₁) / 2) / ((k t₁ - k t₀) / 2), ⟨?_, ?_⟩, (hψ _).trans ?_⟩
        · rw [le_div_iff₀ (half_pos hr)]
          linarith [hx.1]
        · rw [div_le_iff₀ (half_pos hr)]
          linarith [hx.2]
        · simp only
          congr 2
          field_simp
          ring
    · rintro t ht ⟨z, hz, e⟩
      have hz' : ‖κ z‖ ≤ 1 := (hκn z).trans_le (mem_closedBall_zero_iff.1 hz)
      have hre := abs_le.1 ((Complex.abs_re_le_norm (κ z)).trans hz')
      have hw : ψ (κ z) ∈ cthickening δ (Complex.ofReal '' Icc (k t₀) (k t₁)) := by
        refine mem_cthickening_of_dist_le _
          (((k t₀ + k t₁) / 2 + (k t₁ - k t₀) / 2 * (κ z).re : ℝ) : ℂ) _ _
          (mem_image_of_mem _ ⟨by nlinarith, by nlinarith⟩) ?_
        rw [Complex.dist_of_re_eq (by simp [hψdef, stretch_apply]), Real.dist_eq]
        simp only [hψdef, stretch_apply, Complex.ofReal_im, sub_zero, abs_mul, abs_of_pos hδ]
        exact mul_le_of_le_one_right hδ.le ((Complex.abs_im_le_norm _).trans hz')
      have htF : t ∉ Icc a a₁ ∪ Icc b₁ b := fun h => hthick hw ⟨t, h, e.symm⟩
      have ht' : t ∈ Icc a₁ b₁ := ⟨le_of_not_ge fun h => htF (Or.inl ⟨ht.1, h⟩),
        le_of_not_ge fun h => htF (Or.inr ⟨h, ht.2⟩)⟩
      have hkt : (k t : ℂ) = ψ (κ z) := hg.injective ((hk t ht').trans e.symm)
      have hkt' : k t = (k t₀ + k t₁) / 2 + (k t₁ - k t₀) / 2 * (κ z).re :=
        congrArg Complex.re hkt
      exact ⟨(hkm.le_iff_le ht₀ ht').1 (by nlinarith), (hkm.le_iff_le ht' ht₁).1 (by nlinarith)⟩
  rcases o.isPositiveAt_or_conj (hg.comp ψ.isOpenEmbedding) with h | h
  · exact key (Homeomorph.refl ℂ) (fun _ => rfl) (fun _ => rfl) h
  · exact key Complex.conjCLE.toHomeomorph (fun x => Complex.conj_ofReal x) (fun z => by simp) h

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

/-- **Arcs become piecewise linear**: an arc with piecewise-linear ends is moved to a
piecewise-linear one, inside any open set that contains it but for its ends. -/
theorem exists_isMoveFamily_arc {V : Set S} (hV : IsOpen V) (hVU : V ⊆ U) {γ : ℝ → S}
    {a a' b' b : ℝ} (hab : a' < b') (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b))
    (hγ : MapsTo γ (Ioo a b) V) (ha : IsPLBetween γ a a') (hb : IsPLBetween γ b' b) :
    ∃ (H : ℝ → S → S) (K : Set S), IsMoveFamily (topOrientation σ) U ∅ H ∧
      IsCompact K ∧ K ⊆ V ∧ (∀ t, ∀ x ∉ K, H t x = x) ∧ IsPLBetween (H 1 ∘ γ) a b := by
  have := σ.t2Space
  obtain ⟨φ, hφ0, hφ1, hφm, hφc, hφ⟩ := ha
  obtain ⟨ψ, hψ0, hψ1, hψm, hψc, hψ⟩ := hb
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  -- the part of the arc between two times near the ends is the diameter of a disc
  have hφh : a < φ (1 / 2) ∧ φ (1 / 2) < a' :=
    ⟨hφ0 ▸ hφm h0 hh (by norm_num), hφ1 ▸ hφm hh h1 (by norm_num)⟩
  have hψh : b' < ψ (1 / 2) ∧ ψ (1 / 2) < b :=
    ⟨hψ0 ▸ hψm h0 hh (by norm_num), hψ1 ▸ hψm hh h1 (by norm_num)⟩
  obtain ⟨f, hf, hpos, hfV, hf0, hf1, hfimg, hmeet⟩ := exists_arcDisc (topOrientation σ) hφh.1
    (by linarith) hψh.2 hc hi hV hγ
  set t₀ := φ (1 / 2)
  set t₁ := ψ (1 / 2)
  have hI : ∀ {t}, t ∈ Icc t₀ t₁ → t ∈ Icc a b := fun ht =>
    ⟨hφh.1.le.trans ht.1, ht.2.trans hψh.2.le⟩
  have h01 : t₀ < t₁ := by linarith
  have hMt : ∀ t ∈ Icc a b, γ t ∈ f '' ball 0 1 → t ∈ Ioo t₀ t₁ := by
    intro t ht hm
    obtain ⟨h2, h3⟩ := hmeet t ht (image_mono ball_subset_closedBall hm)
    obtain ⟨z, hz, e⟩ := hm
    refine ⟨h2.lt_of_ne fun h => ?_, h3.lt_of_ne fun h => ?_⟩
    · rw [← h, ← hf0] at e
      simp [hf.injective e] at hz
    · rw [h, ← hf1] at e
      simp [hf.injective e] at hz
  have hseg : ∀ t ∈ Icc t₀ t₁, ∃ z ∈ ball (0 : ℂ) 1 ∪ {-1, 1}, f z = γ t := fun t ht => by
    obtain ⟨z, hz, e⟩ := hfimg.symm.subset (mem_image_of_mem γ ht)
    exact ⟨z, segment_subset_ball hz, e⟩
  have htM : ∀ t ∈ Ioo t₀ t₁, γ t ∈ f '' ball 0 1 := fun t ht => by
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨z, hz | rfl | rfl, e⟩ := hseg t ht'
    · exact ⟨z, hz, e⟩
    · exact absurd (hi (hI ht') (hI ⟨le_rfl, h01.le⟩) (e.symm.trans hf0)) ht.1.ne'
    · exact absurd (hi (hI ht') (hI ⟨h01.le, le_rfl⟩) (e.symm.trans hf1)) ht.2.ne
  -- in the disc the ends are joined by a piecewise-linear arc
  have hφI : MapsTo φ (Icc 0 1) (Icc a a') := fun s hs =>
    ⟨hφ0 ▸ hφm.monotoneOn h0 hs hs.1, hφ1 ▸ hφm.monotoneOn hs h1 hs.2⟩
  have hψI : MapsTo ψ (Icc 0 1) (Icc b' b) := fun s hs =>
    ⟨hψ0 ▸ hψm.monotoneOn h0 hs hs.1, hψ1 ▸ hψm.monotoneOn hs h1 hs.2⟩
  have hs1 : ∀ {s : ℝ}, s ∈ Icc (1 : ℝ) 2 → s - 1 ∈ Icc (0 : ℝ) 1 := fun hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have haI : ∀ {t}, t ∈ Icc a a' → t ∈ Icc a b := fun ht => ⟨ht.1, by linarith [ht.2]⟩
  have hbI : ∀ {t}, t ∈ Icc b' b → t ∈ Icc a b := fun ht => ⟨by linarith [ht.1], ht.2⟩
  have hp : Disjoint ((γ ∘ φ) '' Icc 0 (1 / 2))
      (f '' ball 0 1 ∪ (fun s => γ (ψ (s - 1))) '' Icc 1 2) := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ h
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
    rcases h with h | ⟨r, hr, e⟩
    · exact (hMt _ (haI (hφI hs')) h).1.not_ge (hφm.monotoneOn hs' hh hs.2)
    · have := hi (hbI (hψI (hs1 hr))) (haI (hφI hs')) e
      linarith [(hψI (hs1 hr)).1, (hφI hs').2]
  have hr : Disjoint ((fun s => γ (ψ (s - 1))) '' Icc (3 / 2) 2)
      (f '' ball 0 1 ∪ (γ ∘ φ) '' Icc 0 1) := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ h
    have hs' := hs1 (⟨by linarith [hs.1], hs.2⟩ : s ∈ Icc (1 : ℝ) 2)
    rcases h with h | ⟨r, hr, e⟩
    · exact (hMt _ (hbI (hψI hs')) h).2.not_ge (hψm.monotoneOn hh hs' (by linarith [hs.1]))
    · have := hi (haI (hφI hr)) (hbI (hψI hs')) e
      linarith [(hψI hs').1, (hφI hr).2]
  obtain ⟨η, hη, hηi, hη0, hη1, hηM⟩ := exists_splice σ (α := γ ∘ φ)
    (β := fun s => γ (ψ (s - 1))) (a := 0) (p := 1 / 2) (q := 1) (r := 3 / 2) (b := 2)
    (M := f '' ball 0 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hφ
    (fun s hs s' hs' e => hφm.injOn hs hs' (hi (haI (hφI hs)) (haI (hφI hs')) e))
    (BordismPresentation.StringNets.isPLMap_congr
      (BordismPresentation.StringNets.isPLMap_comp_affine hψ
        (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1) fun s hs => hs1 hs) fun s _ => rfl)
    (fun s hs s' hs' e => by
      have := hψm.injOn (hs1 hs) (hs1 hs') (hi (hbI (hψI (hs1 hs))) (hbI (hψI (hs1 hs'))) e)
      linarith) (hf.isOpenMap _ isOpen_ball)
    ((convex_ball _ _).isPreconnected.image _ hf.continuous.continuousOn)
    (htM _ (by rw [hφ1]; exact ⟨hφh.2, by linarith⟩))
    (htM _ (by rw [sub_self, hψ0]; exact ⟨by linarith, hψh.1⟩)) hp hr
  have hηc : ContinuousOn η (Icc 0 2) := continuousOn_iff_continuous_domRestrict.2 hη.1
  have hηf : ∀ s ∈ Icc (1 / 2 : ℝ) (3 / 2), ∃ z ∈ ball (0 : ℂ) 1 ∪ {-1, 1}, f z = η s := by
    intro s hs
    rcases hηM (mem_image_of_mem η hs) with (⟨r, hr, e⟩ | ⟨z, hz, e⟩) | ⟨r, hr, e⟩
    · have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
      exact e ▸ hseg _ ⟨hφm.monotoneOn hh hr' hr.1, by linarith [(hφI hr').2]⟩
    · exact ⟨z, Or.inl hz, e⟩
    · have hr' := hs1 (⟨hr.1, by linarith [hr.2]⟩ : r ∈ Icc (1 : ℝ) 2)
      exact e ▸ hseg _ ⟨by linarith [(hψI hr').1], hψm.monotoneOn hr' hh (by linarith [hr.2])⟩
  -- read in the disc it is a crosscut, to which the diameter is moved
  set P := hf.toOpenPartialHomeomorph f
  have hP : ∀ z, P.symm (f z) = z := fun z => P.left_inv (by simp [P])
  have hsh : ∀ s ∈ Icc (0 : ℝ) 1, s + 1 / 2 ∈ Icc (1 / 2 : ℝ) (3 / 2) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hL : Jordan.IsArc ((fun s => P.symm (η (s + 1 / 2))) '' Icc 0 1) (-1) 1 := by
    refine ⟨_, ?_, fun s hs s' hs' e => ?_, rfl, ?_, ?_⟩
    · refine P.continuousOn_symm.comp (hηc.comp (by fun_prop) fun s hs => ?_) fun s hs => ?_
      · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · obtain ⟨z, -, e⟩ := hηf _ (hsh s hs)
        exact e ▸ P.map_source (by simp [P])
    · obtain ⟨z, -, hz⟩ := hηf _ (hsh s hs)
      obtain ⟨z', -, hz'⟩ := hηf _ (hsh s' hs')
      simp only [← hz, ← hz', hP] at e
      have := hηi ⟨by linarith [hs.1], by linarith [hs.2]⟩
        ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ (hz.symm.trans ((congrArg f e).trans hz'))
      linarith
    · simp only [zero_add]
      rw [hη0 ⟨by norm_num, le_rfl⟩, comp_apply, ← hf0, hP]
    · rw [hη1 ⟨by norm_num, by norm_num⟩]
      show P.symm (γ (ψ (1 + 1 / 2 - 1))) = 1
      rw [show (1 : ℝ) + 1 / 2 - 1 = 1 / 2 by norm_num, ← hf1, hP]
  obtain ⟨H, hHc, hHi, hH0, hHb, hHL⟩ := exists_isotopy_diameter hL (by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, e⟩ := hηf _ (hsh s hs)
    simpa only [← e, hP] using hz)
  have hHb' : ∀ t, ∀ z ∉ closedBall (0 : ℂ) 1, H t z = z := fun t z hz =>
    hHb t z fun h => hz (ball_subset_closedBall h)
  have hfam : IsMoveFamily (topOrientation σ) U ∅ fun t => chartTransfer P (H t) := by
    refine exists_isMoveFamily_chartTransfer P (fun z _ => hpos z) (by simp [P])
      (isCompact_closedBall 0 1) ?_ hHc hHi hH0 hHb'
    rintro _ ⟨z, -, rfl⟩
    exact ⟨hVU (hfV (mem_range_self z)), notMem_empty _⟩
  refine ⟨_, f '' closedBall 0 1, hfam, (isCompact_closedBall _ _).image hf.continuous,
    (image_subset_range _ _).trans hfV,
    fun t x hx => chartTransfer_of_notMem P (hHb' t) hx, ?_⟩
  -- the moved arc is the piecewise-linear one, up to the time
  have hmove := hfam.isMove 1
  have hΦ : ∀ t ∈ Icc a b, t ∉ Ioo t₀ t₁ → chartTransfer P (H 1) (γ t) = γ t :=
    fun t ht h => chartTransfer_of_notMem P (hHb 1) fun hm => h (hMt t ht hm)
  have haab : a ∈ Icc a b := ⟨le_rfl, by linarith⟩
  have hbab : b ∈ Icc a b := ⟨by linarith, le_rfl⟩
  have h2s : ∀ s ∈ Icc (0 : ℝ) 1, 2 * s ∈ Icc (0 : ℝ) 2 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hηΦ : ∀ s ∈ Icc (0 : ℝ) 2,
      η s ∈ (chartTransfer P (H 1) ∘ γ) '' Icc a b := by
    intro s hs
    rcases le_total s (1 / 2) with h2 | h2
    · have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith⟩
      exact ⟨φ s, haI (hφI hs'), (hΦ _ (haI (hφI hs')) fun h =>
        h.1.not_ge (hφm.monotoneOn hs' hh h2)).trans (hη0 ⟨hs.1, h2⟩).symm⟩
    rcases le_total (3 / 2) s with h3 | h3
    · have hs' := hs1 (⟨by linarith, hs.2⟩ : s ∈ Icc (1 : ℝ) 2)
      exact ⟨ψ (s - 1), hbI (hψI hs'), (hΦ _ (hbI (hψI hs')) fun h =>
        h.2.not_ge (hψm.monotoneOn hh hs' (by linarith))).trans (hη1 ⟨h3, hs.2⟩).symm⟩
    obtain ⟨z, -, hz⟩ := hηf s ⟨h2, h3⟩
    obtain ⟨w, hw, e⟩ := hHL.symm.subset (mem_image_of_mem _
      (⟨by linarith, by linarith⟩ : s - 1 / 2 ∈ Icc (0 : ℝ) 1))
    rw [sub_add_cancel, ← hz, hP] at e
    obtain ⟨t, ht, ht'⟩ := hfimg.subset (mem_image_of_mem f hw)
    refine ⟨t, hI ht, ?_⟩
    rw [comp_apply, ht', ← hz, ← e]
    exact chartTransfer_apply P (by simp [P])
  obtain ⟨θ, hθ0, hθ1, hθm, hθc, -, hθ⟩ := exists_strictMonoOn_comp
    (c := chartTransfer P (H 1) ∘ γ) (c' := fun s => η (2 * s)) (a := a) (b := b)
    (a' := 0) (b' := 1) (by linarith) zero_le_one (hmove.continuous.comp_continuousOn hc)
    (fun t ht t' ht' e => hi ht ht' (hmove.injective e)) (hηc.comp (by fun_prop) h2s)
    (fun s hs s' hs' e => by
      have := hηi (h2s s hs) (h2s s' hs') e
      linarith)
    (fun s hs => hηΦ _ (h2s s hs))
    (by
      show η (2 * 0) = _
      rw [mul_zero, hη0 ⟨le_rfl, by norm_num⟩, comp_apply, hφ0]
      exact (hΦ a haab fun h => h.1.not_gt hφh.1).symm)
    (by
      show η (2 * 1) = _
      rw [mul_one, hη1 ⟨by norm_num, le_rfl⟩]
      show γ (ψ (2 - 1)) = _
      rw [show (2 : ℝ) - 1 = 1 by norm_num, hψ1]
      exact (hΦ b hbab fun h => h.2.not_gt hψh.2).symm)
  refine ⟨θ, hθ0, hθ1, hθm, hθc, BordismPresentation.StringNets.isPLMap_congr
    (BordismPresentation.StringNets.isPLMap_comp_affine hη ((2 : ℝ) • AffineMap.id ℝ ℝ)
      fun s hs => h2s s hs) fun s hs => ?_⟩
  exact hθ s hs

end Links5.StringNet

end
