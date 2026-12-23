/-
The isotopy relations of tangles are equivalence relations: `TangleB.FixedEndIsotopic`,
`TangleB.IsotopicB` and `TangleB.FreeEndIsotopic`, with the implications between them. A rescaling
that keeps the box and the end points of a tangle is a fixed-end isotopy.
-/
import Canon.Lemmas.Tangle.Family
import Mathlib.GroupTheory.OrderOfElement

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Fixed-end isotopy -/

/-- A reparametrisation of a tangle is fixed-end isotopic to it. -/
theorem IsReparam.fixedEndIsotopic {T T' : TangleB a c} (h : T.IsReparam T') :
    T.FixedEndIsotopic T' :=
  ⟨fun _ => T, isSmoothFamily_const T, hasFixedEnds_const T, IsReparam.refl T, h⟩

/-- Every tangle is fixed-end isotopic to itself. -/
theorem FixedEndIsotopic.refl (T : TangleB a c) : T.FixedEndIsotopic T :=
  (IsReparam.refl T).fixedEndIsotopic

/-- Fixed-end isotopy is symmetric. -/
theorem FixedEndIsotopic.symm {T T' : TangleB a c} (h : T.FixedEndIsotopic T') :
    T'.FixedEndIsotopic T := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h
  refine ⟨fun s => F (1 - s), hF.comp (contDiff_const.sub contDiff_id), hE.comp _, ?_, ?_⟩
  · show T'.IsReparam (F (1 - 0))
    rw [sub_zero]
    exact h1.symm
  · show (F (1 - 1)).IsReparam T
    rw [sub_self]
    exact h0.symm

/-- Fixed-end isotopy is transitive. -/
theorem FixedEndIsotopic.trans {T T' T'' : TangleB a c} (h₁ : T.FixedEndIsotopic T')
    (h₂ : T'.FixedEndIsotopic T'') : T.FixedEndIsotopic T'' := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h₁
  obtain ⟨G, hG, hE', h0', h1'⟩ := h₂
  obtain ⟨H, hH, hH0, hH1, hHE⟩ := hF.exists_concat hG (h1.trans h0')
  refine ⟨H, hH, hHE hE hE', ?_, hH1.trans h1'⟩
  rw [hH0]
  exact h0

/-- Fixed-end isotopy is an equivalence relation on the tangles with given numbers of
components. -/
theorem fixedEndIsotopic_equivalence : Equivalence (FixedEndIsotopic (a := a) (c := c)) :=
  ⟨FixedEndIsotopic.refl, FixedEndIsotopic.symm, FixedEndIsotopic.trans⟩

/-- Fixed-end isotopic tangles lie in boxes of the same width. -/
theorem FixedEndIsotopic.width_eq {T T' : TangleB a c} (h : T.FixedEndIsotopic T') :
    T.width = T'.width := by
  obtain ⟨F, hF, -, h0, h1⟩ := h
  exact h0.width_eq.trans ((hF.width_eq 0 1).trans h1.width_eq)

/-- Fixed-end isotopic tangles lie in boxes of the same height. -/
theorem FixedEndIsotopic.height_eq {T T' : TangleB a c} (h : T.FixedEndIsotopic T') :
    T.height = T'.height := by
  obtain ⟨F, hF, -, h0, h1⟩ := h
  exact h0.height_eq.trans ((hF.height_eq 0 1).trans h1.height_eq)

/-- Rescaling two fixed-end isotopic tangles in the same way gives fixed-end isotopic
tangles. -/
theorem FixedEndIsotopic.rescale {T T' : TangleB a c} (h : T.FixedEndIsotopic T') {f g : ℝ → ℝ}
    (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (T.rescale f g hf hg hf0 hg0).FixedEndIsotopic (T'.rescale f g hf hg hf0 hg0) := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h
  exact ⟨fun s => (F s).rescale f g hf hg hf0 hg0, hF.rescale hf hg hf0 hg0,
    hE.rescale hf hg hf0 hg0, h0.rescale hf hg hf0 hg0, h1.rescale hf hg hf0 hg0⟩

/-! ### Isotopy -/

/-- A rescaling of the box followed by a fixed-end isotopy is an isotopy. -/
theorem IsotopicB.of_rescaling {T T₁ T' : TangleB a c} (hr : T.IsRescaling T₁)
    (hfe : T₁.FixedEndIsotopic T') : T.IsotopicB T' :=
  Relation.EqvGen.rel T T' ⟨T₁, hr, hfe⟩

/-- Fixed-end isotopic tangles are isotopic. -/
theorem FixedEndIsotopic.isotopic {T T' : TangleB a c} (h : T.FixedEndIsotopic T') :
    T.IsotopicB T' :=
  IsotopicB.of_rescaling (IsRescaling.refl T) h

/-- A rescaling of a tangle is isotopic to it. -/
theorem IsRescaling.isotopic {T T' : TangleB a c} (h : T.IsRescaling T') : T.IsotopicB T' :=
  IsotopicB.of_rescaling h (FixedEndIsotopic.refl T')

/-- Every tangle is isotopic to itself. -/
theorem IsotopicB.refl (T : TangleB a c) : T.IsotopicB T :=
  Relation.EqvGen.refl T

/-- Isotopy is symmetric. -/
theorem IsotopicB.symm {T T' : TangleB a c} (h : T.IsotopicB T') : T'.IsotopicB T :=
  Relation.EqvGen.symm T T' h

/-- Isotopy is transitive. -/
theorem IsotopicB.trans {T T' T'' : TangleB a c} (h₁ : T.IsotopicB T') (h₂ : T'.IsotopicB T'') :
    T.IsotopicB T'' :=
  Relation.EqvGen.trans T T' T'' h₁ h₂

/-- Isotopy is an equivalence relation on the tangles with given numbers of components. -/
theorem isotopic_equivalence : Equivalence (IsotopicB (a := a) (c := c)) :=
  ⟨IsotopicB.refl, IsotopicB.symm, IsotopicB.trans⟩

/-- The generating step of isotopy is already an equivalence relation, so two isotopic tangles
become fixed-end isotopic after a single rescaling of the box of the first. -/
theorem IsotopicB.exists_rescaling {T T' : TangleB a c} (h : T.IsotopicB T') :
    ∃ T₁ : TangleB a c, T.IsRescaling T₁ ∧ T₁.FixedEndIsotopic T' := by
  induction h with
  | rel _ _ h => exact h
  | refl T => exact ⟨T, IsRescaling.refl T, FixedEndIsotopic.refl T⟩
  | symm S S' _ ih =>
    obtain ⟨T₁, ⟨f, g, hr⟩, hfe⟩ := ih
    have hf := hr.diffeo_fst
    have hg := hr.diffeo_snd
    have hf0 := hf.invFun_zero hr.fst_zero
    have hg0 := hg.invFun_zero hr.snd_zero
    refine ⟨S'.rescale (Function.invFun f) (Function.invFun g) hf.invFun hg.invFun hf0 hg0,
      ⟨_, _, isRescalingVia_rescale S' hf.invFun hg.invFun hf0 hg0⟩, ?_⟩
    have h2 := hfe.symm.rescale hf.invFun hg.invFun hf0 hg0
    have e : T₁.rescale (Function.invFun f) (Function.invFun g) hf.invFun hg.invFun hf0 hg0 = S := by
      rw [hr.eq_rescale]
      exact rescale_rescale_invFun S hf hg hr.fst_zero hr.snd_zero hf0 hg0
    rw [e] at h2
    exact h2
  | trans S S' S'' _ _ ih₁ ih₂ =>
    obtain ⟨T₁, hr₁, hfe₁⟩ := ih₁
    obtain ⟨T₂, ⟨f, g, hr₂⟩, hfe₂⟩ := ih₂
    have hf := hr₂.diffeo_fst
    have hg := hr₂.diffeo_snd
    refine ⟨T₁.rescale f g hf hg hr₂.fst_zero hr₂.snd_zero,
      hr₁.trans ⟨f, g, isRescalingVia_rescale T₁ hf hg hr₂.fst_zero hr₂.snd_zero⟩, ?_⟩
    have h2 := hfe₁.rescale hf hg hr₂.fst_zero hr₂.snd_zero
    rw [← hr₂.eq_rescale] at h2
    exact h2.trans hfe₂

/-! ### Isotopy with free ends -/

/-- Isotopic tangles are isotopic with free ends. -/
theorem IsotopicB.freeEndIsotopic {T T' : TangleB a c} (h : T.IsotopicB T') :
    T.FreeEndIsotopic T' := by
  obtain ⟨T₁, hr, F, hF, -, h0, h1⟩ := h.exists_rescaling
  exact ⟨T₁, hr, F, hF, h0, h1⟩

/-- Every tangle is isotopic with free ends to itself. -/
theorem FreeEndIsotopic.refl (T : TangleB a c) : T.FreeEndIsotopic T :=
  (IsotopicB.refl T).freeEndIsotopic

/-- Isotopy with free ends is symmetric. -/
theorem FreeEndIsotopic.symm {T T' : TangleB a c} (h : T.FreeEndIsotopic T') :
    T'.FreeEndIsotopic T := by
  obtain ⟨T₁, ⟨f, g, hr⟩, F, hF, h0, h1⟩ := h
  have hf := hr.diffeo_fst
  have hg := hr.diffeo_snd
  have hf0 := hf.invFun_zero hr.fst_zero
  have hg0 := hg.invFun_zero hr.snd_zero
  have e : T₁.rescale (Function.invFun f) (Function.invFun g) hf.invFun hg.invFun hf0 hg0 = T := by
    rw [hr.eq_rescale]
    exact rescale_rescale_invFun T hf hg hr.fst_zero hr.snd_zero hf0 hg0
  refine ⟨T'.rescale (Function.invFun f) (Function.invFun g) hf.invFun hg.invFun hf0 hg0,
    ⟨_, _, isRescalingVia_rescale T' hf.invFun hg.invFun hf0 hg0⟩,
    fun s => (F (1 - s)).rescale (Function.invFun f) (Function.invFun g) hf.invFun hg.invFun hf0
      hg0,
    (hF.comp (contDiff_const.sub contDiff_id)).rescale hf.invFun hg.invFun hf0 hg0, ?_, ?_⟩
  · have h2 := h1.symm.rescale hf.invFun hg.invFun hf0 hg0
    rw [← sub_zero (1 : ℝ)] at h2
    exact h2
  · have h2 := h0.symm.rescale hf.invFun hg.invFun hf0 hg0
    rw [e, ← sub_self (1 : ℝ)] at h2
    exact h2

/-- Isotopy with free ends is transitive. -/
theorem FreeEndIsotopic.trans {T T' T'' : TangleB a c} (h₁ : T.FreeEndIsotopic T')
    (h₂ : T'.FreeEndIsotopic T'') : T.FreeEndIsotopic T'' := by
  obtain ⟨T₁, hr₁, F, hF, h0, h1⟩ := h₁
  obtain ⟨T₂, ⟨f, g, hr₂⟩, G, hG, h0', h1'⟩ := h₂
  have hf := hr₂.diffeo_fst
  have hg := hr₂.diffeo_snd
  have h2 := h1.rescale hf hg hr₂.fst_zero hr₂.snd_zero
  rw [← hr₂.eq_rescale] at h2
  obtain ⟨H, hH, hH0, hH1, -⟩ :=
    (hF.rescale hf hg hr₂.fst_zero hr₂.snd_zero).exists_concat hG (h2.trans h0')
  refine ⟨T₁.rescale f g hf hg hr₂.fst_zero hr₂.snd_zero,
    hr₁.trans ⟨f, g, isRescalingVia_rescale T₁ hf hg hr₂.fst_zero hr₂.snd_zero⟩, H, hH, ?_,
    hH1.trans h1'⟩
  rw [hH0]
  exact h0.rescale hf hg hr₂.fst_zero hr₂.snd_zero

/-- Isotopy with free ends is an equivalence relation on the tangles with given numbers of
components. -/
theorem freeEndIsotopic_equivalence : Equivalence (FreeEndIsotopic (a := a) (c := c)) :=
  ⟨FreeEndIsotopic.refl, FreeEndIsotopic.symm, FreeEndIsotopic.trans⟩

/-! ### Rescalings that keep the end points -/

/-- A point between the identity and an increasing diffeomorphism of the line is an increasing
diffeomorphism: for `0 ≤ u ≤ 1` the map `x ↦ x + u * (f x - x)` is one. -/
theorem IsIncrDiffeo.lerp_id {f : ℝ → ℝ} (hf : IsIncrDiffeo f) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) : IsIncrDiffeo fun x => x + u * (f x - x) := by
  have hd : ∀ x, HasDerivAt (fun x => x + u * (f x - x)) (1 + u * (deriv f x - 1)) x := fun x =>
    (hasDerivAt_id x).add (((hf.hasDerivAt x).sub (hasDerivAt_id x)).const_mul u)
  have hpos : ∀ x, 0 < 1 + u * (deriv f x - 1) := fun x => by
    rcases hu1.lt_or_eq with h | h
    · have := mul_nonneg hu0 (hf.deriv_pos x).le
      linarith
    · rw [h]
      linarith [hf.deriv_pos x]
  refine ⟨contDiff_id.add (contDiff_const.mul (hf.contDiff.sub contDiff_id)), fun x => ?_,
    fun y => ?_⟩
  · rw [(hd x).deriv]
    exact hpos x
  · obtain ⟨z, hz⟩ := hf.surjective y
    have hcont : Continuous fun x => x + u * (f x - x) :=
      continuous_id.add (continuous_const.mul (hf.contDiff.continuous.sub continuous_id))
    have hlo : min y z + u * (f (min y z) - min y z) ≤ y := by
      have h1 : min y z ≤ y := min_le_left _ _
      have h2 : f (min y z) ≤ y := hz ▸ hf.strictMono.monotone (min_le_right _ _)
      nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 h1),
        mul_nonneg hu0 (sub_nonneg.2 h2)]
    have hhi : y ≤ max y z + u * (f (max y z) - max y z) := by
      have h1 : y ≤ max y z := le_max_left _ _
      have h2 : y ≤ f (max y z) := hz ▸ hf.strictMono.monotone (le_max_right _ _)
      nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 h1),
        mul_nonneg hu0 (sub_nonneg.2 h2)]
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (min_le_max (a := y) (b := z))
      hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨x, hx⟩

/-- A rescaling that keeps the box and every end point is a fixed-end isotopy: the rescalings
`(x, y, z) ↦ (x + u * (f x - x), y, z + u * (g z - z))`, `0 ≤ u ≤ 1`, join the tangle to its
image. -/
theorem IsRescalingVia.fixedEndIsotopic {T T' : TangleB a c} {f g : ℝ → ℝ}
    (h : T.IsRescalingVia T' f g) (hw : T'.width = T.width) (hh : T'.height = T.height)
    (he : ∀ i, T'.arc i 0 = T.arc i 0 ∧ T'.arc i 1 = T.arc i 1) : T.FixedEndIsotopic T' := by
  have hχ0 : ∀ s, 0 ≤ Real.smoothTransition s := Real.smoothTransition.nonneg
  have hχ1 : ∀ s, Real.smoothTransition s ≤ 1 := Real.smoothTransition.le_one
  have hf := h.diffeo_fst
  have hg := h.diffeo_snd
  have hf0 : ∀ s : ℝ, (0 : ℝ) + Real.smoothTransition s * (f 0 - 0) = 0 := fun s => by
    rw [h.fst_zero]
    ring
  have hg0 : ∀ s : ℝ, (0 : ℝ) + Real.smoothTransition s * (g 0 - 0) = 0 := fun s => by
    rw [h.snd_zero]
    ring
  have hfw : f T.width = T.width := h.fst_width.trans hw
  have hgh : g T.height = T.height := h.snd_height.trans hh
  have hχs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hjoint : ∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ((γ p.2).1 + Real.smoothTransition p.1 * (f (γ p.2).1 - (γ p.2).1), (γ p.2).2.1,
        (γ p.2).2.2 + Real.smoothTransition p.1 * (g (γ p.2).2.2 - (γ p.2).2.2)) := by
    intro γ hγ
    have hγ2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.2 := hγ.comp contDiff_snd
    have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ => (γ p.2).1 := contDiff_fst.comp hγ2
    have hy : ContDiff ℝ ∞ fun p : ℝ × ℝ => (γ p.2).2.1 :=
      contDiff_fst.comp (contDiff_snd.comp hγ2)
    have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => (γ p.2).2.2 :=
      contDiff_snd.comp (contDiff_snd.comp hγ2)
    exact (hx.add (hχs.mul ((hf.contDiff.comp hx).sub hx))).prodMk
      (hy.prodMk (hz.add (hχs.mul ((hg.contDiff.comp hz).sub hz))))
  have hfix : ∀ i (t : ℝ), T'.arc i t = T.arc i t → ∀ s : ℝ,
      ((T.arc i t).1 + Real.smoothTransition s * (f (T.arc i t).1 - (T.arc i t).1),
        (T.arc i t).2.1,
        (T.arc i t).2.2 + Real.smoothTransition s * (g (T.arc i t).2.2 - (T.arc i t).2.2)) =
      T.arc i t := by
    intro i t ht s
    have h1 := h.arc_eq i t
    rw [ht] at h1
    have hx : f (T.arc i t).1 = (T.arc i t).1 := (congrArg Prod.fst h1).symm
    have hz : g (T.arc i t).2.2 = (T.arc i t).2.2 := (congrArg (fun q => q.2.2) h1).symm
    rw [hx, hz]
    ext <;> simp
  refine ⟨fun s => T.rescale (fun x => x + Real.smoothTransition s * (f x - x))
    (fun z => z + Real.smoothTransition s * (g z - z)) (hf.lerp_id (hχ0 s) (hχ1 s))
    (hg.lerp_id (hχ0 s) (hχ1 s)) (hf0 s) (hg0 s), ?_, ?_, ?_, ?_⟩
  · refine IsSmoothFamily.of_forall (fun s => ?_) (fun s => ?_)
      (fun i => hjoint _ (T.arc_contDiff i)) (fun j => hjoint _ (T.circle_contDiff j))
    · show T.width + Real.smoothTransition s * (f T.width - T.width) =
        T.width + Real.smoothTransition 0 * (f T.width - T.width)
      rw [hfw]
      ring
    · show T.height + Real.smoothTransition s * (g T.height - T.height) =
        T.height + Real.smoothTransition 0 * (g T.height - T.height)
      rw [hgh]
      ring
  · refine HasFixedEnds.of_forall (fun s i => ?_) (fun s i => ?_)
    · exact (hfix i 0 (he i).1 s).trans (hfix i 0 (he i).1 0).symm
    · exact (hfix i 1 (he i).2 s).trans (hfix i 1 (he i).2 0).symm
  · refine isReparam_of_eqOn ?_ ?_ (fun i t _ => ?_) (fun j t => ?_)
    · show T.width = T.width + Real.smoothTransition 0 * (f T.width - T.width)
      rw [Real.smoothTransition.zero]
      ring
    · show T.height = T.height + Real.smoothTransition 0 * (g T.height - T.height)
      rw [Real.smoothTransition.zero]
      ring
    · show ((T.arc i t).1 + Real.smoothTransition 0 * (f (T.arc i t).1 - (T.arc i t).1),
        (T.arc i t).2.1,
        (T.arc i t).2.2 + Real.smoothTransition 0 * (g (T.arc i t).2.2 - (T.arc i t).2.2)) = _
      rw [Real.smoothTransition.zero]
      ext <;> simp
    · show ((T.circle j t).1 + Real.smoothTransition 0 * (f (T.circle j t).1 - (T.circle j t).1),
        (T.circle j t).2.1, (T.circle j t).2.2 +
          Real.smoothTransition 0 * (g (T.circle j t).2.2 - (T.circle j t).2.2)) = _
      rw [Real.smoothTransition.zero]
      ext <;> simp
  · refine isReparam_of_eqOn ?_ ?_ (fun i t _ => ?_) (fun j t => ?_)
    · show T.width + Real.smoothTransition 1 * (f T.width - T.width) = T'.width
      rw [Real.smoothTransition.one, hfw, hw]
      ring
    · show T.height + Real.smoothTransition 1 * (g T.height - T.height) = T'.height
      rw [Real.smoothTransition.one, hgh, hh]
      ring
    · rw [h.arc_eq i t]
      show _ = ((T.arc i t).1 + Real.smoothTransition 1 * (f (T.arc i t).1 - (T.arc i t).1),
        (T.arc i t).2.1,
        (T.arc i t).2.2 + Real.smoothTransition 1 * (g (T.arc i t).2.2 - (T.arc i t).2.2))
      rw [Real.smoothTransition.one]
      ext <;> simp
    · rw [h.circle_eq j t]
      show _ = ((T.circle j t).1 +
          Real.smoothTransition 1 * (f (T.circle j t).1 - (T.circle j t).1),
        (T.circle j t).2.1, (T.circle j t).2.2 +
          Real.smoothTransition 1 * (g (T.circle j t).2.2 - (T.circle j t).2.2))
      rw [Real.smoothTransition.one]
      ext <;> simp

end TangleB

/-- A strictly increasing map that permutes the values of a finite family fixes each of them. -/
theorem StrictMono.apply_eq_of_forall_apply_eq_perm {ι α : Type*} [Finite ι] [LinearOrder α]
    {f : α → α} (hf : StrictMono f) {p : ι → α} {σ : Equiv.Perm ι} (h : ∀ i, f (p i) = p (σ i))
    (i : ι) : f (p i) = p i := by
  have hstep : ∀ k : ℕ, f (p ((σ ^ k) i)) = p ((σ ^ (k + 1)) i) := fun k => by
    rw [h, pow_succ', Equiv.Perm.mul_apply]
  have hN : 0 < orderOf σ := (isOfFinOrder_of_finite σ).orderOf_pos
  have hend : p ((σ ^ orderOf σ) i) = p ((σ ^ 0) i) := by
    rw [pow_orderOf_eq_one, pow_zero]
  rcases lt_trichotomy (f (p i)) (p i) with hlt | heq | hgt
  · have hanti : StrictAnti fun k : ℕ => p ((σ ^ k) i) := by
      refine strictAnti_nat_of_succ_lt fun k => ?_
      induction k with
      | zero => simpa [← h] using hlt
      | succ k ih =>
        have hk := hf ih
        rwa [hstep, hstep] at hk
    exact absurd hend (hanti hN).ne
  · exact heq
  · have hmono : StrictMono fun k : ℕ => p ((σ ^ k) i) := by
      refine strictMono_nat_of_lt_succ fun k => ?_
      induction k with
      | zero => simpa [← h] using hgt
      | succ k ih =>
        have hk := hf ih
        rwa [hstep, hstep] at hk
    exact absurd hend (hmono hN).ne'
