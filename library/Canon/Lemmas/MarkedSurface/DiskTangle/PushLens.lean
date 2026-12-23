/-
Pushing the boundary circle of a disc across a lens.
-/
import Canon.MarkedSurface.Skein
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.MarkedSurface.Numbering.Flip
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Pushing the boundary circle of a disc across a lens

For a continuous function `w ≥ 0` on the real line, the *lens* of width `w` is the region
`|im z| ≤ w (re z)` of the plane.  The plane has a homeomorphism that moves every point of the
open lens upwards along its vertical line and fixes all other points
(`MarkedSurface.lensPush`).

Such a homeomorphism is carried to a Hausdorff space `S` by a continuous injective map `ψ` of the
closed lens whose restriction to the open lens has open image: conjugate by `ψ` and extend by the
identity (`MarkedSurface.exists_homeomorph_of_injOn`).  If the boundary circle `C` of a closed
disc `B` of `S` with open interior meets the image of the open lens exactly in the image of its
real points, then one of the two halves of the lens lies in `B` and the other one outside, and
the push towards the outside is a homeomorphism `h` of `S` with `B ⊆ h '' B` which moves the
points of that part of `C` out of `B` (`MarkedSurface.IsDisk.exists_push_of_lens`).

## Main definitions and statements

* `MarkedSurface.lensPush w hw hw₀`: the push of the plane in the lens of width `w`.
* `MarkedSurface.exists_homeomorph_of_injOn`: implanting a homeomorphism through an embedding of
  a compact set.
* `MarkedSurface.IsDisk.exists_push_of_lens`: the push of a disc across a lens.
-/

open Set Topology

noncomputable section

namespace MarkedSurface

/-! ### The push along a line -/

/-- The push of the real line in the interval `[-c, c]`: the point `t` of the interval moves
upwards by half of its distance to the complement, other points do not move. -/
def pushReal (c t : ℝ) : ℝ := t + max 0 (c - |t|) / 2

/-- The inverse of the push of the real line in the interval `[-c, c]`. -/
def pullReal (c u : ℝ) : ℝ := min u (max (2 * u - c) ((2 * u - c) / 3))

theorem pullReal_pushReal (c t : ℝ) : pullReal c (pushReal c t) = t := by
  unfold pullReal pushReal
  rcases le_or_gt c |t| with h | h
  · rw [max_eq_left (by linarith : c - |t| ≤ 0), zero_div, add_zero]
    apply min_eq_left
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht] at h
      exact le_max_of_le_left (by linarith)
    · rw [abs_of_neg ht] at h
      exact le_max_of_le_right (by linarith)
  · rw [max_eq_right (by linarith : 0 ≤ c - |t|)]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht] at h ⊢
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      ring
    · rw [abs_of_neg ht] at h ⊢
      rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      ring

theorem pushReal_pullReal {c : ℝ} (hc : 0 ≤ c) (u : ℝ) : pushReal c (pullReal c u) = u := by
  unfold pullReal pushReal
  rcases le_or_gt c u with h | h
  · rw [min_eq_left (le_max_of_le_left (by linarith)), abs_of_nonneg (by linarith),
      max_eq_left (by linarith), zero_div, add_zero]
  rcases le_or_gt u (-c) with h' | h'
  · rw [min_eq_left (le_max_of_le_right (by linarith)), abs_of_nonpos (by linarith),
      max_eq_left (by linarith), zero_div, add_zero]
  rcases le_or_gt (c / 2) u with h2 | h2
  · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonneg (by linarith),
      max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), min_eq_right (by linarith), abs_of_neg (by linarith),
      max_eq_right (by linarith)]
    ring

theorem le_pushReal (c t : ℝ) : t ≤ pushReal c t := by
  unfold pushReal
  linarith [le_max_left 0 (c - |t|)]

theorem pushReal_of_le {c t : ℝ} (h : c ≤ |t|) : pushReal c t = t := by
  unfold pushReal
  rw [max_eq_left (by linarith), zero_div, add_zero]

theorem abs_pushReal_lt {c t : ℝ} (h : |t| < c) : |pushReal c t| < c := by
  unfold pushReal
  rw [max_eq_right (by linarith)]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht] at h ⊢
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_neg ht] at h ⊢
    rw [abs_lt]
    constructor <;> linarith

theorem pushReal_zero {c : ℝ} (hc : 0 ≤ c) : pushReal c 0 = c / 2 := by
  unfold pushReal
  rw [abs_zero, sub_zero, max_eq_right hc, zero_add]

/-! ### The push of the plane in a lens -/

/-- The open lens of width `w`: the points `z` of the plane with `|im z| < w (re z)`. -/
def openLens (w : ℝ → ℝ) : Set ℂ := {z | |z.im| < w z.re}

/-- The closed lens of width `w` over the interval `[s₁, s₂]`. -/
def closedLens (s₁ s₂ : ℝ) (w : ℝ → ℝ) : Set ℂ := {z | z.re ∈ Icc s₁ s₂ ∧ |z.im| ≤ w z.re}

/-- The push of the plane in the lens of width `w`, along the vertical lines. -/
def lensPush (w : ℝ → ℝ) (hw : Continuous w) (hw₀ : ∀ s, 0 ≤ w s) : ℂ ≃ₜ ℂ where
  toFun z := (z.re : ℂ) + (pushReal (w z.re) z.im : ℂ) * Complex.I
  invFun z := (z.re : ℂ) + (pullReal (w z.re) z.im : ℂ) * Complex.I
  left_inv z := by
    apply Complex.ext
    · simp
    · simp [pullReal_pushReal]
  right_inv z := by
    apply Complex.ext
    · simp
    · simp [pushReal_pullReal (hw₀ z.re)]
  continuous_toFun := by
    unfold pushReal
    fun_prop
  continuous_invFun := by
    unfold pullReal
    fun_prop

variable {w : ℝ → ℝ} {hw : Continuous w} {hw₀ : ∀ s, 0 ≤ w s}

@[simp]
theorem lensPush_re (z : ℂ) : (lensPush w hw hw₀ z).re = z.re := by
  simp [lensPush]

theorem lensPush_im (z : ℂ) : (lensPush w hw hw₀ z).im = pushReal (w z.re) z.im := by
  simp [lensPush]

theorem lensPush_of_notMem {z : ℂ} (hz : z ∉ openLens w) : lensPush w hw hw₀ z = z := by
  apply Complex.ext
  · simp
  · rw [lensPush_im, pushReal_of_le (not_lt.1 hz)]

theorem lensPush_mem_openLens {z : ℂ} (hz : z ∈ openLens w) :
    lensPush w hw hw₀ z ∈ openLens w := by
  change |(lensPush w hw hw₀ z).im| < w (lensPush w hw hw₀ z).re
  rw [lensPush_re, lensPush_im]
  exact abs_pushReal_lt hz

theorem im_le_lensPush_im (z : ℂ) : z.im ≤ (lensPush w hw hw₀ z).im := by
  rw [lensPush_im]
  exact le_pushReal _ _

theorem lensPush_symm_mem_openLens {z : ℂ} (hz : z ∈ openLens w) :
    (lensPush w hw hw₀).symm z ∈ openLens w := by
  by_contra h
  have e := lensPush_of_notMem (hw := hw) (hw₀ := hw₀) h
  rw [Homeomorph.apply_symm_apply] at e
  exact h (e ▸ hz)

theorem lensPush_symm_im_le (z : ℂ) : ((lensPush w hw hw₀).symm z).im ≤ z.im := by
  have h := im_le_lensPush_im (hw := hw) (hw₀ := hw₀) ((lensPush w hw hw₀).symm z)
  rwa [Homeomorph.apply_symm_apply] at h

theorem lensPush_ofReal_im {s : ℝ} : (lensPush w hw hw₀ (s : ℂ)).im = w s / 2 := by
  rw [lensPush_im, Complex.ofReal_re, Complex.ofReal_im, pushReal_zero (hw₀ s)]

/-! ### Implanting a homeomorphism -/

variable {S : Type*} [TopologicalSpace S]

/-- Let `ψ` be continuous and injective on the compact set `K`, and let `P` be a continuous map
which maps `K` into itself and fixes the points outside the subset `O` of `K`, the image of `O`
under `ψ` being open.  The map which is `ψ ∘ P ∘ ψ⁻¹` on the image of `K` and the identity
elsewhere is continuous. -/
private theorem continuous_implant [T2Space S] {X : Type*} [TopologicalSpace X] [Nonempty X]
    {K O : Set X} (hK : IsCompact K) (hOK : O ⊆ K) {ψ : X → S} (hψ : ContinuousOn ψ K)
    (hinj : InjOn ψ K) (hO : IsOpen (ψ '' O)) {P : X → X} (hPc : Continuous P)
    (hPK : MapsTo P K K) (hP : ∀ z, z ∉ O → P z = z) [DecidablePred (· ∈ ψ '' K)] :
    Continuous fun x => if x ∈ ψ '' K then ψ (P (Function.invFunOn ψ K x)) else x := by
  have hθ : ContinuousOn (Function.invFunOn ψ K) (ψ '' K) :=
    Jordan.continuousOn_invFunOn hK hψ hinj
  have hθK : MapsTo (Function.invFunOn ψ K) (ψ '' K) K := fun x hx =>
    (Function.invFunOn_pos hx).1
  have h1 : ContinuousOn (fun x => if x ∈ ψ '' K then ψ (P (Function.invFunOn ψ K x)) else x)
      (ψ '' K) :=
    (hψ.comp (hPc.continuousOn.comp hθ (mapsTo_univ _ _))
      (fun x hx => hPK (hθK hx))).congr fun x hx => if_pos hx
  have h2 : ContinuousOn (fun x => if x ∈ ψ '' K then ψ (P (Function.invFunOn ψ K x)) else x)
      (ψ '' O)ᶜ := by
    refine continuousOn_id.congr fun x hx => ?_
    by_cases hxK : x ∈ ψ '' K
    · obtain ⟨k, hk, rfl⟩ := hxK
      have hkO : k ∉ O := fun h => hx ⟨k, h, rfl⟩
      simp only [if_pos (mem_image_of_mem ψ hk), hinj.leftInvOn_invFunOn hk, hP k hkO, id]
    · simp only [if_neg hxK, id]
  have hcover : ψ '' K ∪ (ψ '' O)ᶜ = univ := by
    rw [eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ ψ '' O
    · exact Or.inl (image_mono hOK hx)
    · exact Or.inr hx
  rw [← continuousOn_univ, ← hcover]
  exact h1.union_of_isClosed h2 (hK.image_of_continuousOn hψ).isClosed hO.isClosed_compl

/-- **Implanting a homeomorphism.**  Let `ψ` be continuous and injective on the compact subset
`K` of a space `X`, with values in a Hausdorff space `S`, and let `P` be a homeomorphism of `X`
which fixes the points outside a subset `O` of `K` whose image under `ψ` is open.  Then `S` has
a homeomorphism which is `ψ ∘ P ∘ ψ⁻¹` on the image of `K` and fixes the points outside the
image of `O`. -/
theorem exists_homeomorph_of_injOn [T2Space S] {X : Type*} [TopologicalSpace X] {K O : Set X}
    (hK : IsCompact K) (hOK : O ⊆ K) {ψ : X → S} (hψ : ContinuousOn ψ K) (hinj : InjOn ψ K)
    (hO : IsOpen (ψ '' O)) (P : X ≃ₜ X) (hP : ∀ z, z ∉ O → P z = z) :
    ∃ h : S ≃ₜ S, (∀ z ∈ K, h (ψ z) = ψ (P z)) ∧ ∀ x, x ∉ ψ '' O → h x = x := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨Homeomorph.refl S, fun z => isEmptyElim z, fun x _ => rfl⟩
  have hP' : ∀ z, z ∉ O → P.symm z = z := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hP z hz]
  have hmaps : ∀ R : X ≃ₜ X, (∀ z, z ∉ O → R z = z) → MapsTo R K K := by
    intro R hR z hz
    by_cases hzO : z ∈ O
    · by_contra hRz
      have h1 : R (R z) = R z := hR _ fun h => hRz (hOK h)
      exact hRz (by rw [R.injective h1]; exact hz)
    · rw [hR z hzO]
      exact hz
  have hinv : ∀ R : X ≃ₜ X, (∀ z, z ∉ O → R z = z) → ∀ x,
      (if (if x ∈ ψ '' K then ψ (R (Function.invFunOn ψ K x)) else x) ∈ ψ '' K then
        ψ (R.symm (Function.invFunOn ψ K
          (if x ∈ ψ '' K then ψ (R (Function.invFunOn ψ K x)) else x)))
      else (if x ∈ ψ '' K then ψ (R (Function.invFunOn ψ K x)) else x)) = x := by
    intro R hR x
    by_cases hx : x ∈ ψ '' K
    · obtain ⟨k, hk, rfl⟩ := hx
      have hRk : R k ∈ K := hmaps R hR hk
      simp only [if_pos (mem_image_of_mem ψ hk), hinj.leftInvOn_invFunOn hk,
        if_pos (mem_image_of_mem ψ hRk), hinj.leftInvOn_invFunOn hRk, Homeomorph.symm_apply_apply]
    · simp only [if_neg hx]
  refine ⟨{ toFun := fun x => if x ∈ ψ '' K then ψ (P (Function.invFunOn ψ K x)) else x
            invFun := fun x => if x ∈ ψ '' K then ψ (P.symm (Function.invFunOn ψ K x)) else x
            left_inv := hinv P hP
            right_inv := fun x => by
              have h := hinv P.symm hP' x
              rwa [Homeomorph.symm_symm] at h
            continuous_toFun := continuous_implant hK hOK hψ hinj hO P.continuous
              (hmaps P hP) hP
            continuous_invFun := continuous_implant hK hOK hψ hinj hO P.symm.continuous
              (hmaps P.symm hP') hP' }, fun z hz => ?_, fun x hx => ?_⟩
  · change (if ψ z ∈ ψ '' K then ψ (P (Function.invFunOn ψ K (ψ z))) else ψ z) = ψ (P z)
    rw [if_pos (mem_image_of_mem ψ hz), hinj.leftInvOn_invFunOn hz]
  · change (if x ∈ ψ '' K then ψ (P (Function.invFunOn ψ K x)) else x) = x
    by_cases hxK : x ∈ ψ '' K
    · obtain ⟨k, hk, rfl⟩ := hxK
      have hkO : k ∉ O := fun h => hx ⟨k, h, rfl⟩
      rw [if_pos (mem_image_of_mem ψ hk), hinj.leftInvOn_invFunOn hk, hP k hkO]
    · rw [if_neg hxK]

/-! ### Pushing a disc across a lens -/

theorem openLens_subset_closedLens {s₁ s₂ : ℝ} (hw0 : ∀ s, s ∉ Ioo s₁ s₂ → w s = 0) :
    openLens w ⊆ closedLens s₁ s₂ w := by
  intro z hz
  have hz' : |z.im| < w z.re := hz
  have hre : z.re ∈ Ioo s₁ s₂ := by
    by_contra h
    rw [hw0 _ h] at hz'
    exact absurd hz' (not_lt.2 (abs_nonneg _))
  exact ⟨Ioo_subset_Icc_self hre, hz'.le⟩

theorem isCompact_closedLens (hw : Continuous w) (s₁ s₂ : ℝ) :
    IsCompact (closedLens s₁ s₂ w) := by
  obtain ⟨W, hW⟩ := (isCompact_Icc (a := s₁) (b := s₂)).exists_bound_of_continuousOn
    hw.continuousOn
  have hsub : closedLens s₁ s₂ w ⊆ Icc s₁ s₂ ×ℂ Icc (-W) W := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have h1 := hW z.re hz.1
    rw [Real.norm_eq_abs] at h1
    exact abs_le.1 (hz.2.trans ((le_abs_self _).trans h1))
  have hcl : IsClosed (closedLens s₁ s₂ w) :=
    (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_le (f := fun z : ℂ => |z.im|) (g := fun z : ℂ => w z.re) (by fun_prop)
        (by fun_prop))
  exact (isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset hcl hsub

/-- The upper half of the open lens over an interval is connected. -/
theorem isPreconnected_upper_openLens (hw : Continuous w) {s₁ s₂ : ℝ}
    (hw0 : ∀ s, s ∉ Ioo s₁ s₂ → w s = 0) (hwpos : ∀ s ∈ Ioo s₁ s₂, 0 < w s) :
    IsPreconnected {z : ℂ | 0 < z.im ∧ z.im < w z.re} := by
  have himg : {z : ℂ | 0 < z.im ∧ z.im < w z.re} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) + ((p.2 * w p.1 : ℝ) : ℂ) * Complex.I) ''
        (Ioo s₁ s₂ ×ˢ Ioo (0 : ℝ) 1) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have hre : z.re ∈ Ioo s₁ s₂ := by
        by_contra h
        rw [hw0 _ h] at h2
        linarith
      have hpos := hwpos _ hre
      refine ⟨(z.re, z.im / w z.re), ⟨hre, div_pos h1 hpos, (div_lt_one hpos).2 h2⟩, ?_⟩
      apply Complex.ext
      · simp
      · simp [div_mul_cancel₀ _ hpos.ne']
    · rintro ⟨⟨s, l⟩, ⟨hs, hl⟩, rfl⟩
      have hpos := hwpos _ hs
      have h1 : 0 < l * w s := mul_pos hl.1 hpos
      have h2 : l * w s < w s := by nlinarith [hl.2]
      simpa using And.intro h1 h2
  rw [himg]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    (by fun_prop : Continuous fun p : ℝ × ℝ =>
      (p.1 : ℂ) + ((p.2 * w p.1 : ℝ) : ℂ) * Complex.I).continuousOn

/-- A continuous injective map of an open subset of the plane into a closed disc does not meet
the boundary circle of the disc. -/
theorem IsDisk.notMem_circle_of_injOn {B C : Set S} (hB : IsDisk B C) {O : Set ℂ}
    (hO : IsOpen O) {ψ : ℂ → S} (hψ : ContinuousOn ψ O) (hinj : InjOn ψ O) (hOB : ψ '' O ⊆ B)
    {z : ℂ} (hz : z ∈ O) : ψ z ∉ C := by
  classical
  obtain ⟨f, hf, rfl, rfl⟩ := hB
  rintro ⟨u, hu, huz⟩
  let g : S → ℂ := fun y =>
    if hy : y ∈ range f then ((hf.toHomeomorph.symm ⟨y, hy⟩ : Metric.closedBall (0 : ℂ) 1) : ℂ)
    else 0
  have hgf : ∀ x, g (f x) = x := by
    intro x
    simp only [g, dif_pos (mem_range_self x), hf.toHomeomorph_symm_apply]
  have hgc : ContinuousOn g (range f) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : (range f).domRestrict g =
        fun y => ((hf.toHomeomorph.symm y : Metric.closedBall (0 : ℂ) 1) : ℂ) := by
      funext y
      simp only [g, domRestrict_apply, dif_pos y.2, Subtype.coe_eta]
    rw [hres]
    exact continuous_subtype_val.comp hf.toHomeomorph.symm.continuous
  have hginj : InjOn g (range f) := by
    rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ hxx'
    rw [hgf, hgf] at hxx'
    rw [Subtype.ext hxx']
  have hmaps : MapsTo ψ O (range f) := fun x hx => hOB (mem_image_of_mem ψ hx)
  have hopen : IsOpen ((g ∘ ψ) '' O) :=
    Complex.isOpen_image_of_continuousOn_of_injOn hO (hgc.comp hψ hmaps)
      (hginj.comp hinj hmaps)
  have hsub : (g ∘ ψ) '' O ⊆ Metric.closedBall 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv⟩ := hmaps hx
    rw [Function.comp_apply, ← hv, hgf]
    exact v.2
  have hu' : (u : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    refine interior_maximal hsub hopen ⟨z, hz, ?_⟩
    rw [Function.comp_apply, ← huz, hgf]
  exact (mem_ball_zero_iff.1 hu').ne hu

/-- **The push of a disc across a lens.**  Let `B` be a closed disc with boundary circle `C`
and open interior in a Hausdorff space, and let `ψ` be a continuous injective map of the closed
lens of width `w` over `[s₁, s₂]`, with `w` positive exactly on the open interval, such that the
image of the open lens is open and meets `C` exactly in the image of the real points.  Then some
homeomorphism `h` of the space fixes the points outside the image of the open lens, satisfies
`B ⊆ h '' B`, and moves the image of every real point of the open lens out of `B`. -/
theorem IsDisk.exists_push_of_lens [T2Space S] {B C : Set S} (hB : IsDisk B C)
    (hBo : IsOpen (B \ C)) (hw : Continuous w) {s₁ s₂ : ℝ} (hs : s₁ < s₂)
    (hw0 : ∀ s, s ∉ Ioo s₁ s₂ → w s = 0) (hwpos : ∀ s ∈ Ioo s₁ s₂, 0 < w s) {ψ : ℂ → S}
    (hψ : ContinuousOn ψ (closedLens s₁ s₂ w)) (hinj : InjOn ψ (closedLens s₁ s₂ w))
    (hO : IsOpen (ψ '' openLens w)) (hC : ∀ z ∈ openLens w, ψ z ∈ C ↔ z.im = 0) :
    ∃ h : S ≃ₜ S, (∀ x, x ∉ ψ '' openLens w → h x = x) ∧ B ⊆ h '' B ∧
      ∀ s ∈ Ioo s₁ s₂, h (ψ s) ∉ B := by
  have hw₀ : ∀ s, 0 ≤ w s := fun s => by
    by_cases h : s ∈ Ioo s₁ s₂
    · exact (hwpos s h).le
    · exact (hw0 s h).ge
  have hOK : openLens w ⊆ closedLens s₁ s₂ w := openLens_subset_closedLens hw0
  have hCB : C ⊆ B := by
    obtain ⟨f, -, rfl, rfl⟩ := hB
    exact image_subset_range _ _
  have hreal : ∀ s ∈ Ioo s₁ s₂, (s : ℂ) ∈ openLens w := fun s hs => by
    change |(s : ℂ).im| < w (s : ℂ).re
    simpa using hwpos s hs
  -- the push, when the lower half of the lens lies in the disc and the upper half outside
  have key : ∀ ψ' : ℂ → S, ContinuousOn ψ' (closedLens s₁ s₂ w) →
      InjOn ψ' (closedLens s₁ s₂ w) → ψ' '' openLens w = ψ '' openLens w →
      (∀ s : ℝ, ψ' s = ψ s) → (∀ z ∈ openLens w, z.im < 0 → ψ' z ∈ B) →
      (∀ z ∈ openLens w, 0 < z.im → ψ' z ∉ B) →
      ∃ h : S ≃ₜ S, (∀ x, x ∉ ψ '' openLens w → h x = x) ∧ B ⊆ h '' B ∧
        ∀ s ∈ Ioo s₁ s₂, h (ψ s) ∉ B := by
    intro ψ' hψ' hinj' himg hre hdn hup
    obtain ⟨h, h1, h2⟩ := exists_homeomorph_of_injOn (isCompact_closedLens hw s₁ s₂) hOK hψ'
      hinj' (himg ▸ hO) (lensPush w hw hw₀) fun z hz => lensPush_of_notMem hz
    refine ⟨h, fun x hx => h2 x (himg ▸ hx), fun y hy => ?_, fun s hs => ?_⟩
    · by_cases hyO : y ∈ ψ' '' openLens w
      · obtain ⟨z, hz, rfl⟩ := hyO
        have hzim : z.im ≤ 0 := by
          by_contra hh
          exact hup z hz (not_le.1 hh) hy
        have hz'O : (lensPush w hw hw₀).symm z ∈ openLens w := lensPush_symm_mem_openLens hz
        have hz'im : ((lensPush w hw hw₀).symm z).im ≤ 0 := (lensPush_symm_im_le z).trans hzim
        have hz'B : ψ' ((lensPush w hw hw₀).symm z) ∈ B := by
          rcases hz'im.eq_or_lt with h0 | h0
          · have e : (lensPush w hw hw₀).symm z = (((lensPush w hw hw₀).symm z).re : ℂ) :=
              Complex.ext (by simp) (by simp [h0])
            rw [e, hre]
            exact hCB ((hC _ (e ▸ hz'O)).2 (by simp))
          · exact hdn _ hz'O h0
        refine ⟨_, hz'B, ?_⟩
        rw [h1 _ (hOK hz'O), Homeomorph.apply_symm_apply]
      · exact ⟨y, hy, h2 y hyO⟩
    · rw [← hre s, h1 _ (hOK (hreal s hs))]
      refine hup _ (lensPush_mem_openLens (hreal s hs)) ?_
      rw [lensPush_ofReal_im]
      linarith [hwpos s hs]
  -- each half of the lens lies in the open disc or outside the disc
  have hlt : ∀ z ∈ openLens w, -w z.re < z.im ∧ z.im < w z.re := fun z hz => abs_lt.1 hz
  have hup_sub : {z : ℂ | 0 < z.im ∧ z.im < w z.re} ⊆ openLens w := by
    rintro z ⟨h1, h2⟩
    change |z.im| < w z.re
    exact abs_lt.2 ⟨by linarith [hw₀ z.re], h2⟩
  have hdn_sub : {z : ℂ | z.im < 0 ∧ -z.im < w z.re} ⊆ openLens w := by
    rintro z ⟨h1, h2⟩
    change |z.im| < w z.re
    exact abs_lt.2 ⟨by linarith, by linarith [hw₀ z.re]⟩
  have hupc : IsPreconnected {z : ℂ | 0 < z.im ∧ z.im < w z.re} :=
    isPreconnected_upper_openLens hw hw0 hwpos
  have hdnc : IsPreconnected {z : ℂ | z.im < 0 ∧ -z.im < w z.re} := by
    have e : {z : ℂ | z.im < 0 ∧ -z.im < w z.re} =
        (starRingEnd ℂ) '' {z : ℂ | 0 < z.im ∧ z.im < w z.re} := by
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨starRingEnd ℂ z, ⟨by simpa using h1, by simpa using h2⟩, by simp⟩
      · rintro ⟨z', ⟨h1, h2⟩, rfl⟩
        exact ⟨by simpa using h1, by simpa using h2⟩
    rw [e]
    exact hupc.image _ Complex.continuous_conj.continuousOn
  have hstat : ∀ N : Set ℂ, IsPreconnected N → N ⊆ openLens w → (∀ z ∈ N, z.im ≠ 0) →
      ψ '' N ⊆ B \ C ∨ ψ '' N ⊆ Bᶜ := by
    intro N hN hNO hNim
    refine (hN.image ψ (hψ.mono (hNO.trans hOK))).subset_or_subset hBo
      hB.isClosed_disc.isOpen_compl (disjoint_left.2 fun x hx hx' => hx' hx.1) ?_
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzB : ψ z ∈ B
    · exact Or.inl ⟨hzB, fun hzC => hNim z hz ((hC z (hNO hz)).1 hzC)⟩
    · exact Or.inr hzB
  have hm : (s₁ + s₂) / 2 ∈ Ioo s₁ s₂ := ⟨by linarith, by linarith⟩
  have hmC : ψ (((s₁ + s₂) / 2 : ℝ) : ℂ) ∈ C := (hC _ (hreal _ hm)).2 (by simp)
  rcases hstat _ hupc hup_sub (fun z hz => hz.1.ne') with hU | hU <;>
    rcases hstat _ hdnc hdn_sub (fun z hz => hz.1.ne) with hL | hL
  · -- both halves in the disc: the image of the open lens is an open subset of the disc
    exfalso
    refine hB.notMem_circle_of_injOn (O := openLens w)
      (isOpen_lt (by fun_prop) (by fun_prop)) (hψ.mono hOK) (hinj.mono hOK) ?_ (hreal _ hm) hmC
    rintro _ ⟨z, hz, rfl⟩
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact (hL ⟨z, ⟨h, by linarith [(hlt z hz).1]⟩, rfl⟩).1
    · exact hCB ((hC z hz).2 h)
    · exact (hU ⟨z, ⟨h, (hlt z hz).2⟩, rfl⟩).1
  · -- the upper half in the disc: turn the lens over
    have hconj : ∀ z, starRingEnd ℂ z ∈ closedLens s₁ s₂ w ↔ z ∈ closedLens s₁ s₂ w := fun z => by
      simp [closedLens]
    have hconjO : ∀ z, starRingEnd ℂ z ∈ openLens w ↔ z ∈ openLens w := fun z => by
      simp [openLens]
    refine key (fun z => ψ (starRingEnd ℂ z)) ?_ ?_ ?_ (fun s => by simp) ?_ ?_
    · exact hψ.comp Complex.continuous_conj.continuousOn fun z hz => (hconj z).2 hz
    · intro z hz z' hz' e
      exact (starRingEnd ℂ).injective (hinj ((hconj z).2 hz) ((hconj z').2 hz') e)
    · ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, (hconjO z).2 hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨starRingEnd ℂ z, (hconjO z).2 hz, by simp⟩
    · intro z hz h
      have hz' := hlt z hz
      exact (hU ⟨starRingEnd ℂ z, ⟨by simpa using h, by
        simp only [Complex.conj_im, Complex.conj_re]
        linarith [hz'.1]⟩, rfl⟩).1
    · intro z hz h
      have hz' := hlt z hz
      exact hL ⟨starRingEnd ℂ z, ⟨by simpa using h, by simpa using hz'.2⟩, rfl⟩
  · -- the lower half in the disc
    refine key ψ hψ hinj rfl (fun s => rfl) ?_ ?_
    · intro z hz h
      exact (hL ⟨z, ⟨h, by linarith [(hlt z hz).1]⟩, rfl⟩).1
    · intro z hz h
      exact hU ⟨z, ⟨h, (hlt z hz).2⟩, rfl⟩
  · -- both halves outside: the point of the circle is not a limit of interior points
    exfalso
    obtain ⟨y, hyO, hyB⟩ := mem_closure_iff.1 (isDisk_subset_closure_diff hB hmC) _ hO
      ⟨_, hreal _ hm, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hyO
    have hzim : z.im ≠ 0 := fun h0 => hyB.2 ((hC z hz).2 h0)
    rcases lt_or_gt_of_ne hzim with h | h
    · exact hL ⟨z, ⟨h, by linarith [(hlt z hz).1]⟩, rfl⟩ hyB.1
    · exact hU ⟨z, ⟨h, (hlt z hz).2⟩, rfl⟩ hyB.1

end MarkedSurface
