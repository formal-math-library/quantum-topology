/-
A crossingless link is determined by its ends and its doubled system of curves.
-/
import Canon.Lemmas.Skein.RogerYang.Independence.AmbientIsotopy
import Canon.Lemmas.Skein.RogerYang.Independence.BandPieces
import Canon.Lemmas.Skein.RogerYang.Independence.DiscArc

/-!
# Links with the same ends and isotopic doubled systems

Let two crossingless links of a closed surface have at most one end at every puncture, and the
same end points.  If an isotopy of the surface that fixes the punctures carries the doubled system
of one onto that of the other, the links have one isotopy class.  The isotopy carries pieces to
pieces, arcs in one disc are isotopic there, and the core of a band moves across the band onto a
boundary circle.

## Main definitions

* `Skein.RogerYang.ArcDetermined.endSet w`: the end points of arcs.

## Main statements

* `Skein.RogerYang.ArcDetermined.mk_eq_of_doubling`: the theorem for an ambient isotopy.
* `Skein.RogerYang.ArcDetermined.mk_eq_of_smoothIsotopic_doubling`: for an isotopy of the open
  surface.
-/

open scoped Manifold ContDiff Topology
open Set Topology Function

noncomputable section

namespace Skein.RogerYang.ArcDetermined

open Straighten
open Skein.RogerYang.Span (HasSimpleEnds)

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {p q p' q' : ℕ} {k : Fin p → ℝ × ℝ → Sbar × ℝ}
  {w : Fin q → ℝ × ℝ → Sbar × ℝ} {A : Fin p → ℝ × ℝ → Sbar} {e : Fin q → ℂ → Sbar}
  {k' : Fin p' → ℝ × ℝ → Sbar × ℝ} {w' : Fin q' → ℝ × ℝ → Sbar × ℝ}
  {A' : Fin p' → ℝ × ℝ → Sbar} {e' : Fin q' → ℂ → Sbar}

/-- The end points of a family of arcs. -/
def endSet (w : Fin q → ℝ × ℝ → Sbar × ℝ) : Set Sbar :=
  range fun j : Fin q × Bool => endPoint (w j.1) j.2

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- A bijection that fixes the punctures moves no other point onto one. -/
theorem apply_mem_iff {g : Sbar → Sbar} (hg : Injective g) (hgV : ∀ v ∈ V, g v = v) (x : Sbar) :
    g x ∈ V ↔ x ∈ V := by
  refine ⟨fun h => ?_, fun h => (hgV x h).symm ▸ h⟩
  rwa [← hg (hgV _ h)]

/-- A diffeomorphism fixing the punctures carries loops to loops. -/
theorem IsFlatLoop.image {γ : ℝ → Sbar} (h : IsFlatLoop V γ)
    (g : Sbar ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sbar) (hgV : ∀ v ∈ V, g v = v) :
    IsFlatLoop V fun s => g (γ s) := by
  refine ⟨g.contMDiff.comp h.contMDiff, fun s => congrArg g (h.periodic s), fun s h0 => ?_,
    fun s t e => h.inj s t (g.injective e),
    fun s hs => h.not_mem s ((apply_mem_iff g.injective hgV _).1 hs)⟩
  rw [show (fun s => g (γ s)) = g ∘ γ from rfl,
    mfderiv_comp s (g.mdifferentiable (by simp) _) (h.contMDiff.mdifferentiableAt (by simp))] at h0
  exact h.mfderiv_ne s (ContinuousLinearMap.ext fun v =>
    (g.mfderivToContinuousLinearEquiv (by simp) (γ s)).injective
      ((DFunLike.congr_fun h0 v).trans (map_zero _).symm))

/-- A diffeomorphism fixing the punctures carries arcs to arcs. -/
theorem IsFlatArc.image {δ : ℝ → Sbar} (h : IsFlatArc V δ)
    (g : Sbar ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sbar) (hgV : ∀ v ∈ V, g v = v) :
    IsFlatArc V fun s => g (δ s) := by
  refine ⟨g.contMDiff.comp_contMDiffOn h.contMDiffOn, fun t ht h0 => ?_,
    fun t ht t' ht' e => h.injOn ht ht' (g.injective e),
    fun t ht => (apply_mem_iff g.injective hgV _).trans (h.mem_iff t ht)⟩
  rw [show (fun s => g (δ s)) = g ∘ δ from rfl,
    mfderiv_comp_mfderivWithin t (g.mdifferentiable (by simp) _)
      (h.contMDiffOn.mdifferentiableOn (by simp) t ht)
      (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt] at h0
  exact h.mfderivWithin_ne t ht (ContinuousLinearMap.ext fun v =>
    (g.mfderivToContinuousLinearEquiv (by simp) (δ t)).injective
      ((DFunLike.congr_fun h0 v).trans (map_zero _).symm))

/-- An arc run backwards is an arc. -/
theorem IsFlatArc.reverse {δ : ℝ → Sbar} (h : IsFlatArc V δ) :
    IsFlatArc V fun t => δ (1 - t) := by
  have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨h.contMDiffOn.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hm,
    fun t ht h0 => ?_, fun t ht t' ht' e => by linarith [h.injOn (hm ht) (hm ht') e],
    fun t ht => (h.mem_iff _ (hm ht)).trans ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ) t ht
    rw [show (fun t => δ (1 - t)) = δ ∘ fun t : ℝ => 1 - t from rfl,
      mfderivWithin_comp t (h.contMDiffOn.mdifferentiableOn (by simp) _ (hm ht))
        ((contDiff_const.sub contDiff_id).contMDiff.contMDiffOn.mdifferentiableOn one_ne_zero t ht)
        hm hu.uniqueMDiffWithinAt, mfderivWithin_eq_fderivWithin] at h0
    have he : fderivWithin ℝ (fun t : ℝ => 1 - t) (Icc 0 1) t = -ContinuousLinearMap.id ℝ ℝ :=
      ((hasFDerivAt_id t).const_sub 1).hasFDerivWithinAt.fderivWithin hu
    rw [he] at h0
    refine h.mfderivWithin_ne _ (hm ht) (ContinuousLinearMap.ext fun (v : ℝ) => ?_)
    have h1 := DFunLike.congr_fun h0 (-v : ℝ)
    change mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) δ (Icc 0 1) (1 - t) (- -v) = _ at h1
    rw [neg_neg] at h1
    exact h1
  · rcases h with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rcases h with h | h <;> simp [h]

/-- The circles of a band are loops. -/
theorem IsDoubling.isFlatLoop_level (hd : IsDoubling V k w A e) (i : Fin p) {u : ℝ}
    (hu : |u| ≤ 1) : IsFlatLoop V fun s => A i (s, u) := by
  have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun s => A i (s, u) :=
    (hd.band_contMDiff i).comp (contDiff_id.prodMk contDiff_const).contMDiff
  refine ⟨hs, fun s => hd.band_periodic i s u, fun s h0 => ?_,
    fun s t e => (hd.band_inj i s u t u hu hu e).2, fun s => hd.band_not_mem i s u hu⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((s, u) : ℝ × ℝ)) s
      (ContinuousLinearMap.inl ℝ ℝ ℝ) := (hasFDerivAt_prodMk_left (𝕜 := ℝ) s u).hasMFDerivAt
  rw [show (fun s => A i (s, u)) = A i ∘ fun s : ℝ => ((s, u) : ℝ × ℝ) from rfl,
    (((hd.band_contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt.comp s h1).mfderiv] at h0
  have h2 : ((1, 0) : ℝ × ℝ) = 0 := hd.band_mfderiv i s u hu
    ((DFunLike.congr_fun h0 (1 : ℝ)).trans (map_zero _).symm)
  simpa using congrArg Prod.fst h2

/-- The punctures of a disc are the ends of its arc. -/
theorem IsDoubling.range_inter (hd : IsDoubling V k w A e)
    (hV : ∀ j b, endPoint (w j) b ∈ V) (j : Fin q) :
    range (e j) ∩ V = {endPoint (w j) false, endPoint (w j) true} := by
  refine (hd.disc_inter j).antisymm ?_
  rintro x (rfl | rfl)
  · exact ⟨hd.disc_core j 0 (left_mem_Icc.2 zero_le_one), hV j false⟩
  · refine ⟨?_, hV j true⟩
    simpa [endPoint, endFlip] using hd.disc_core j 1 (right_mem_Icc.2 zero_le_one)

/-- The punctures of the discs are the end points. -/
theorem IsDoubling.inter_iUnion (hd : IsDoubling V k w A e)
    (hV : ∀ j b, endPoint (w j) b ∈ V) : V ∩ ⋃ j, range (e j) = endSet w := by
  ext x
  simp only [mem_inter_iff, mem_iUnion, endSet]
  constructor
  · rintro ⟨hx, j, hxj⟩
    rcases hd.disc_inter j ⟨hxj, hx⟩ with rfl | rfl
    exacts [⟨(j, false), rfl⟩, ⟨(j, true), rfl⟩]
  · rintro ⟨⟨j, b⟩, rfl⟩
    have := (hd.range_inter hV j).ge (show endPoint (w j) b ∈ _ by cases b <;> simp)
    exact ⟨this.2, j, this.1⟩

/-- The ends of the arcs of a link are punctures. -/
theorem endPoint_mem [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {L : Link V}
    (hL : L.IsCrossingless k w) (j : Fin q) (b : Bool) : endPoint (w j) b ∈ V := by
  have h0 : ((0, 0) : ℝ × ℝ) ∈ bandRect := ⟨by simp, by simp⟩
  exact ((hL.1.isArcParam j).mem_iff _ (mapsTo_endFlip b h0)).2 (by cases b <;> simp [endFlip])

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- **A crossingless link with simple ends is determined by its ends and its doubled system.** -/
theorem mk_eq_of_doubling [PreconnectedSpace Sbar] (hne : V.Nonempty) {L L' : Link V}
    (hL : L.IsCrossingless k w) (hw : HasSimpleEnds w) (hd : IsDoubling V k w A e)
    (hL' : L'.IsCrossingless k' w') (hw' : HasSimpleEnds w') (hd' : IsDoubling V k' w' A' e')
    (hends : endSet w = endSet w') {h : ℝ → Sbar ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sbar}
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun x : ℝ × Sbar => h x.1 x.2)
    (h0 : ∀ x, h 0 x = x) (hV : ∀ t, ∀ v ∈ V, h t v = v)
    (hD : h 1 '' doubledSet A e = doubledSet A' e') : LinkClass.mk L = LinkClass.mk L' := by
  obtain ⟨hS, -, eL⟩ := mk_eq_layer hL hw
  obtain ⟨hS', hdis', eL'⟩ := mk_eq_layer hL' hw'
  have hwV := endPoint_mem hL
  have hwV' := endPoint_mem hL'
  set g := h 1
  set G : Sbar ≃ₜ Sbar := g.toHomeomorph
  have hGV : G '' V = V := by
    ext x
    exact ⟨fun ⟨v, hv, e⟩ => e ▸ (hV 1 v hv).symm ▸ hv, fun hx => ⟨x, hx, hV 1 x hx⟩⟩
  have hP := (hd.isPieces fun j => hwV j false).image G hGV
  rw [show G '' doubledSet A e = doubledSet A' e' from hD] at hP
  obtain ⟨σ, τ, hσ, hτ⟩ := hP.exists_equiv hne (hd'.isPieces fun j => hwV' j false) (by
    rw [hd'.inter_iUnion hwV', ← hends, ← hd.inter_iUnion hwV, ← image_iUnion]
    conv_lhs => rw [← hGV, ← image_inter G.injective]
    refine (image_congr fun x hx => hV 1 x hx.1).trans ?_
    exact image_id' _)
  have hloopI : ∀ u i, IsFlatLoop V fun s => h u (core (k i) s) := fun u i =>
    (hS.loop i).image (h u) (hV u)
  -- the isotopy carries the link along
  have hS₁ : IsCurveSystem V (fun i s => g (core (k i) s)) fun j s => g (core (w j) s) :=
    ⟨hloopI 1, fun j => (hS.arc j).image g (hV 1)⟩
  have hsys₀ : IsCurveSystem V (fun i s => h 0 (core (k i) s)) fun j s => h 0 (core (w j) s) :=
    ⟨hloopI 0, fun j => (hS.arc j).image (h 0) (hV 0)⟩
  have c1 : LinkClass.mk (layer hS) = LinkClass.mk (layer hS₁) := by
    rw [layer_congr hS hsys₀ (fun i => by simp only [h0])
      fun j => by simp only [h0]]
    exact mk_layer_eq_of_family (Γ := fun u i s => h u (core (k i) s))
      (Δ := fun u j s => h u (core (w j) s))
      (fun i => hh.comp (contDiff_fst.contMDiff.prodMk ((hS.loop i).contMDiff.comp
        contDiff_snd.contMDiff)))
      (fun j => hh.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
        ((hS.arc j).contMDiffOn.comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2)))
      fun u _ => ⟨hloopI u, fun j => (hS.arc j).image (h u) (hV u)⟩
  -- the arcs inside their discs
  have harc : ∀ j, ∃ δ : ℝ → Sbar, IsFlatArc V δ ∧
      δ '' Icc 0 1 = core (w' (τ j)) '' Icc 0 1 ∧ ∃ H : ℝ → ℝ → Sbar,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (uncurry H) (univ ×ˢ Icc 0 1) ∧
        (∀ s, IsFlatArc V (H s)) ∧ EqOn (H 0) (fun s => g (core (w j) s)) (Icc 0 1) ∧
        EqOn (H 1) δ (Icc 0 1) := by
    intro j
    have hgw : ∀ b, g (endPoint (w j) b) = endPoint (w j) b := fun b => hV 1 _ (hwV j b)
    have hin : ∀ b, endPoint (w j) b = endPoint (w' (τ j)) false ∨
        endPoint (w j) b = endPoint (w' (τ j)) true := by
      intro b
      have hb : endPoint (w j) b ∈ range (e j) ∩ V := by
        rw [hd.range_inter hwV j]
        cases b <;> simp
      refine hd'.disc_inter (τ j) ⟨(hτ j).subset ⟨_, hb.1, hgw b⟩, hb.2⟩
    have hne01 : endPoint (w j) false ≠ endPoint (w j) true := fun e =>
      Bool.false_ne_true (congrArg Prod.snd (@hw (j, false) (j, true) e))
    have hends' : ∃ δ : ℝ → Sbar, IsFlatArc V δ ∧ δ '' Icc 0 1 = core (w' (τ j)) '' Icc 0 1 ∧
        g (core (w j) 0) = δ 0 ∧ g (core (w j) 1) = δ 1 := by
      have e0 : core (w j) 0 = endPoint (w j) false := rfl
      have e1 : core (w j) 1 = endPoint (w j) true := by simp [core, endPoint, endFlip]
      have e0' : core (w' (τ j)) 0 = endPoint (w' (τ j)) false := rfl
      have e1' : core (w' (τ j)) 1 = endPoint (w' (τ j)) true := by simp [core, endPoint, endFlip]
      rw [e0, e1, hgw, hgw]
      rcases hin false with ha | ha <;> rcases hin true with hb | hb
      · exact absurd (ha.trans hb.symm) hne01
      · exact ⟨_, hS'.arc (τ j), rfl, ha.trans e0'.symm, hb.trans e1'.symm⟩
      · refine ⟨_, (hS'.arc (τ j)).reverse, ?_, ?_, ?_⟩
        · rw [show (fun t => core (w' (τ j)) (1 - t)) = core (w' (τ j)) ∘ fun t : ℝ => 1 - t from
            rfl, image_comp, image_const_sub_Icc, sub_self, sub_zero]
        · show endPoint (w j) false = core (w' (τ j)) (1 - 0)
          rw [sub_zero, e1', ha]
        · show endPoint (w j) true = core (w' (τ j)) (1 - 1)
          rw [sub_self, e0', hb]
      · exact absurd (ha.trans hb.symm) hne01
    obtain ⟨δ, hδ, himg, ha, hb⟩ := hends'
    have hγ := (hS.arc j).image g (hV 1)
    have hinj : ∀ {f : ℝ → Sbar}, IsFlatArc V f → ∀ t ∈ Icc (0 : ℝ) 1,
        Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) f (Icc 0 1) t) := by
      intro f hf t ht
      refine (injective_iff_map_eq_zero _).2 fun (v : ℝ) hv => ?_
      by_contra hv0
      refine hf.mfderivWithin_ne t ht (ContinuousLinearMap.ext fun (r : ℝ) => ?_)
      have : r = (r / v) • v := by rw [smul_eq_mul, div_mul_cancel₀ _ hv0]
      rw [this]
      exact (map_smul _ _ _).trans ((congrArg _ hv).trans (smul_zero _))
    obtain ⟨H, hH, hHs, hH0, hH1⟩ := Independence.exists_arc_isotopy
      (hd'.disc_isOpenEmbedding (τ j))
      (hd'.disc_contMDiff _) (hd'.disc_mfderiv _) hγ.contMDiffOn hγ.injOn (hinj hγ)
      (fun t ht => (hτ j).subset ⟨_, hd.disc_core j t ht, rfl⟩) hδ.contMDiffOn hδ.injOn (hinj hδ)
      (fun t ht => by
        obtain ⟨t', ht', e⟩ := himg.subset ⟨t, ht, rfl⟩
        exact e ▸ hd'.disc_core (τ j) t' ht') ha hb
    refine ⟨δ, hδ, himg, H, hH, fun s => ?_, hH0, hH1⟩
    obtain ⟨hsi, hsd, hs0, hs1, hsr⟩ := hHs s
    refine ⟨hH.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun t ht => ⟨trivial, ht⟩, fun t ht h0 => ?_, hsi, fun t ht => ⟨fun ht' => ?_, ?_⟩⟩
    · exact one_ne_zero (α := ℝ) (hsd t ht
        ((DFunLike.congr_fun h0 (1 : ℝ)).trans (map_zero _).symm))
    · have hm := hd'.disc_inter (τ j) ⟨hsr t, ht'⟩
      have hlr : ∀ {x : Sbar}, x = endPoint (w' (τ j)) false ∨ x = endPoint (w' (τ j)) true →
          x = endPoint (w j) false ∨ x = endPoint (w j) true := by
        rintro x (rfl | rfl) <;> rcases hin false with ha' | ha' <;>
          rcases hin true with hb' | hb' <;>
          first
          | exact absurd (ha'.trans hb'.symm) hne01
          | exact Or.inl ha'.symm
          | exact Or.inr hb'.symm
      rcases hlr hm with h' | h'
      · exact Or.inl (hsi ht (left_mem_Icc.2 zero_le_one) (h'.trans
          (hs0.trans (hgw false)).symm))
      · exact Or.inr (hsi ht (right_mem_Icc.2 zero_le_one) (h'.trans (hs1.trans (by
          show g (core (w j) 1) = endPoint (w j) true
          rw [← hgw true]
          simp [core, endPoint, endFlip])).symm))
    · rintro (rfl | rfl)
      · rw [hs0]
        exact (apply_mem_iff g.injective (hV 1) _).2 (hwV j false)
      · rw [hs1]
        exact (hγ.mem_iff 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)
  choose δ hδ himg H hH hHs hH0 hH1 using harc
  -- the loops onto boundary circles, the arcs across their discs
  have hS₂ : ∀ u ∈ Icc (0 : ℝ) 1, IsCurveSystem V (fun i s => g (A i (s, u))) fun j => H j u :=
    fun u hu => ⟨fun i => (hd.isFlatLoop_level i (abs_le.2 ⟨by linarith [hu.1], hu.2⟩)).image g
      (hV 1), fun j => hHs j u⟩
  have c2 : LinkClass.mk (layer hS₁) =
      LinkClass.mk (layer (hS₂ 1 (right_mem_Icc.2 zero_le_one))) := by
    rw [layer_congr hS₁ (hS₂ 0 (left_mem_Icc.2 zero_le_one))
      (fun i => by simp only [hd.band_core, core]) fun j => ((hH0 j).image_eq).symm]
    exact mk_layer_eq_of_family (Γ := fun u i s => g (A i (s, u))) (Δ := fun u j => H j u)
      (fun i => g.contMDiff.comp ((hd.band_contMDiff i).comp
        (contDiff_snd.prodMk contDiff_fst).contMDiff)) hH hS₂
  -- boundary circles onto boundary circles
  choose ε hε hεc using fun i => hd.exists_circle_eq hd' G (hσ i)
  have habs : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, |ε i * (1 - u)| ≤ 1 := fun i u hu => by
    rw [abs_mul, hε i, one_mul, abs_le]
    constructor <;> linarith [hu.1, hu.2]
  have hS₃ : ∀ u ∈ Icc (0 : ℝ) 1,
      IsCurveSystem V (fun i s => A' (σ i) (s, ε i * (1 - u))) δ := fun u hu =>
    ⟨fun i => hd'.isFlatLoop_level (σ i) (habs i u hu), hδ⟩
  have c3 : LinkClass.mk (layer (hS₂ 1 (right_mem_Icc.2 zero_le_one))) =
      LinkClass.mk (layer (hS₃ 1 (right_mem_Icc.2 zero_le_one))) := by
    rw [layer_congr (hS₂ 1 (right_mem_Icc.2 zero_le_one)) (hS₃ 0 (left_mem_Icc.2 zero_le_one))
      (fun i => by
        have := hεc i
        simp only [circleAt, ← range_comp] at this
        simpa [G, Function.comp_def] using this) fun j => (hH1 j).image_eq]
    exact mk_layer_eq_of_family (Γ := fun u i s => A' (σ i) (s, ε i * (1 - u))) (Δ := fun _ => δ)
      (fun i => (hd'.band_contMDiff (σ i)).comp (contDiff_snd.prodMk
        (contDiff_const.mul (contDiff_const.sub contDiff_fst))).contMDiff)
      (fun j => (hδ j).contMDiffOn.comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2) hS₃
  have hS₄ : IsCurveSystem V ((fun i => core (k' i)) ∘ σ) ((fun j => core (w' j)) ∘ τ) :=
    ⟨fun i => hS'.loop (σ i), fun j => hS'.arc (τ j)⟩
  rw [eL, eL', c1, c2, c3, layer_congr (hS₃ 1 (right_mem_Icc.2 zero_le_one)) hS₄
    (fun i => by simp [hd'.band_core]; rfl) himg]
  exact mk_layer_comp hS' hdis' σ τ hS₄

/-- **Isotopy in the open surface suffices.**  The open surface is given by a smooth open
embedding `ι₀` of a surface model onto the complement of the punctures. -/
theorem mk_eq_of_smoothIsotopic_doubling [CompactSpace Sbar] [PreconnectedSpace Sbar]
    (hne : V.Nonempty) {L L' : Link V}
    (hL : L.IsCrossingless k w) (hw : HasSimpleEnds w) (hd : IsDoubling V k w A e)
    (hL' : L'.IsCrossingless k' w') (hw' : HasSimpleEnds w') (hd' : IsDoubling V k' w' A' e')
    (hends : endSet w = endSet w') {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {ι₀ : F → Sbar}
    (hι : IsOpenEmbedding ι₀) (hs : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ ι₀)
    (hsd : ∀ y, Injective (mfderiv (𝓡∂ 2) (𝓡 2) ι₀ y)) (hιV : (range ι₀)ᶜ = V)
    (hDV : Disjoint (doubledSet A e) V) (hDV' : Disjoint (doubledSet A' e') V)
    {N : ℕ} {C : Fin N → Set F} (hC : ∀ i, Surface.IsSmoothSimpleClosedCurve (C i))
    (hdis : Pairwise (Disjoint on C)) (hCD : (⋃ i, C i) = ι₀ ⁻¹' doubledSet A e)
    (hiso : Surface.SmoothIsotopic (ι₀ ⁻¹' doubledSet A e) (ι₀ ⁻¹' doubledSet A' e')) :
    LinkClass.mk L = LinkClass.mk L' := by
  obtain ⟨h, hh, h0, hfix, h1⟩ := exists_ambient_of_smoothIsotopic hι hs hsd hC hdis (hCD ▸ hiso)
  refine mk_eq_of_doubling hne hL hw hd hL' hw' hd' hends hh h0
    (fun t v hv => hfix t v (hιV.ge hv)) ?_
  have hsub : ∀ {D : Set Sbar}, Disjoint D V → ι₀ '' (ι₀ ⁻¹' D) = D := fun {D} hD =>
    image_preimage_eq_of_subset fun x hx => by
      by_contra hx'
      exact disjoint_left.1 hD hx (hιV.le hx')
  rwa [hCD, hsub hDV, hsub hDV'] at h1

end Skein.RogerYang.ArcDetermined
