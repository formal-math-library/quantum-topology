import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling

/-!
# Denting a half space along a tube

Let a closed set meet some tubes of a family in half tubes and miss the others. Pushing vertically
in the disc coordinates takes it homeomorphically onto its part outside the open unit tubes, the
segment `[-1,1]` of the diameter going onto the half circle.

## Main results

* `Canon.ChainMail.exists_dent`
-/

open Set

noncomputable section

namespace Canon.ChainMail

open Link Link.IsOpenTubeFamily

/-- The depth of the dent below a point of the line. -/
def dentDepth (x : ℝ) : ℝ := √(max (1 - x ^ 2) 0)

/-- The depth is at most one. -/
theorem dentDepth_le_one (x : ℝ) : dentDepth x ≤ 1 :=
  Real.sqrt_le_one.2 (max_le (by nlinarith) zero_le_one)

/-- Outside the segment there is no dent. -/
theorem dentDepth_eq_zero {x : ℝ} (h : 1 ≤ |x|) : dentDepth x = 0 := by
  rw [dentDepth, max_eq_right, Real.sqrt_zero]
  nlinarith [sq_abs x]

/-- The vertical push of a half plane on the side `-ε`. -/
def dentFun (ε : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re, z.im - ε * (dentDepth z.re * max (1 - |z.im| / 2) 0)⟩

/-- The push is continuous. -/
theorem continuous_dentFun (ε : ℝ) : Continuous (dentFun ε) :=
  Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk
    (Complex.continuous_im.sub (continuous_const.mul ((Real.continuous_sqrt.comp
      ((continuous_const.sub (Complex.continuous_re.pow 2)).max continuous_const)).mul
      ((continuous_const.sub (Complex.continuous_im.abs.div_const 2)).max continuous_const)))))

/-- Outside the box the push does nothing. -/
theorem dentFun_eq_self {ε : ℝ} {z : ℂ} (h : 1 ≤ |z.re| ∨ 2 ≤ |z.im|) : dentFun ε z = z := by
  apply Complex.ext
  · rfl
  rcases h with h | h
  · simp [dentFun, dentDepth_eq_zero h]
  · simp [dentFun, max_eq_right (show 1 - |z.im| / 2 ≤ 0 by linarith)]

variable {ε : ℝ} (hε : ε = 1 ∨ ε = -1)

include hε in
/-- The depth of a pushed point below the line. -/
theorem depth_dentFun {z : ℂ} (hz : ε * z.im ≤ 0) :
    -(ε * (dentFun ε z).im) =
      -(ε * z.im) + dentDepth z.re * max (1 - -(ε * z.im) / 2) 0 := by
  rcases hε with rfl | rfl
  · simp only [one_mul] at hz
    simp [dentFun, abs_of_nonpos hz]
    ring
  · simp only [neg_one_mul, Left.neg_nonpos_iff] at hz
    simp [dentFun, abs_of_nonneg hz]

include hε in
/-- The push stays on its side and outside the unit disc. -/
theorem dentFun_spec {z : ℂ} (hz : ε * z.im ≤ 0) :
    ε * (dentFun ε z).im ≤ 0 ∧ 1 ≤ ‖dentFun ε z‖ := by
  have hd := depth_dentFun hε hz
  set g := dentDepth z.re
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hge : g ≤ -(ε * (dentFun ε z).im) := by
    rw [hd]
    rcases le_total (1 - -(ε * z.im) / 2) 0 with h | h
    · rw [max_eq_right h]; linarith [dentDepth_le_one z.re]
    · rw [max_eq_left h]; nlinarith [dentDepth_le_one z.re]
  refine ⟨by linarith, ?_⟩
  have hsq : g ^ 2 = max (1 - z.re ^ 2) 0 := Real.sq_sqrt (le_max_right _ _)
  have him : (ε * (dentFun ε z).im) ^ 2 = (dentFun ε z).im ^ 2 := by
    rcases hε with rfl | rfl <;> ring
  have hre : (dentFun ε z).re = z.re := rfl
  have h2 : 1 ≤ (dentFun ε z).re ^ 2 + (dentFun ε z).im ^ 2 := by
    rw [hre, ← him]
    nlinarith [le_max_left (1 - z.re ^ 2) 0]
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.le_sqrt zero_le_one (by positivity)]
  linarith

include hε in
/-- The push is injective on its half plane. -/
theorem injOn_dentFun : InjOn (dentFun ε) {z | ε * z.im ≤ 0} := by
  intro z hz w hw h
  have hre : z.re = w.re := (congrArg Complex.re h :)
  refine Complex.ext hre ?_
  have h1 := depth_dentFun hε hz
  rw [h, depth_dentFun hε hw, hre] at h1
  have hg := dentDepth_le_one w.re
  have hg0 : 0 ≤ dentDepth w.re := Real.sqrt_nonneg _
  have key : -(ε * z.im) = -(ε * w.im) := by
    rcases le_total (1 - -(ε * z.im) / 2) 0 with a | a <;>
      rcases le_total (1 - -(ε * w.im) / 2) 0 with b | b <;>
      simp only [max_eq_right, max_eq_left, a, b] at h1 <;> nlinarith
  rcases hε with rfl | rfl <;> linarith

include hε in
/-- The push reaches every point of the half plane outside the open unit disc. -/
theorem exists_dentFun_eq {w : ℂ} (hw : ε * w.im ≤ 0) (hn : 1 ≤ ‖w‖) :
    ∃ z : ℂ, ε * z.im ≤ 0 ∧ dentFun ε z = w := by
  set g := dentDepth w.re with hgdef
  have hg1 : g ≤ 1 := dentDepth_le_one _
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  by_cases h2 : 2 ≤ |w.im|
  · exact ⟨w, hw, dentFun_eq_self (Or.inr h2)⟩
  have habs : |w.im| = -(ε * w.im) := by
    rcases hε with rfl | rfl
    · simp only [one_mul] at hw ⊢; exact abs_of_nonpos hw
    · simp only [neg_one_mul, Left.neg_nonpos_iff] at hw ⊢; rw [neg_neg]; exact abs_of_nonneg hw
  have hge : g ≤ |w.im| := by
    have hsq : g ^ 2 = max (1 - w.re ^ 2) 0 := Real.sq_sqrt (le_max_right _ _)
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.le_sqrt zero_le_one (by positivity)] at hn
    rcases le_total (1 - w.re ^ 2) 0 with h | h
    · rw [max_eq_right h] at hsq; nlinarith [abs_nonneg w.im]
    · rw [max_eq_left h] at hsq; nlinarith [sq_abs w.im, abs_nonneg w.im]
  set d := 2 * (|w.im| - g) / (2 - g) with hddef
  have hd0 : 0 ≤ d := div_nonneg (by linarith) (by linarith)
  have hdd : d * (2 - g) = 2 * (|w.im| - g) := div_mul_cancel₀ _ (by linarith)
  have hd2 : d ≤ 2 := by nlinarith [not_le.1 h2]
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨⟨w.re, -(ε * d)⟩, ?_, ?_⟩
  · show ε * -(ε * d) ≤ 0
    nlinarith
  · refine Complex.ext rfl ?_
    have hz : ε * (⟨w.re, -(ε * d)⟩ : ℂ).im ≤ 0 := by show ε * -(ε * d) ≤ 0; nlinarith
    have hd' := depth_dentFun hε hz
    simp only at hd'
    rw [show -(ε * -(ε * d)) = d by linear_combination d * hεε, ← hgdef,
      max_eq_left (by linarith : (0 : ℝ) ≤ 1 - d / 2)] at hd'
    have hkey : -(ε * (dentFun ε ⟨w.re, -(ε * d)⟩).im) = -(ε * w.im) := by
      rw [hd', ← habs]; linarith
    rcases hε with rfl | rfl <;> linarith

/-- Where the diameter goes. -/
theorem dentFun_ofReal (ε : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    dentFun ε (s : ℂ) = ⟨s, -(ε * √(1 - s ^ 2))⟩ := by
  apply Complex.ext
  · simp [dentFun]
  · have : (0 : ℝ) ≤ 1 - s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
    simp [dentFun, dentDepth, max_eq_left this]

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- A closed set meeting the tubes of `J` in half tubes and missing the others is homeomorphic to
its part outside the open unit tubes, by a map which moves only the boxes round the diameters. -/
theorem exists_dent (hτ : L.IsOpenTubeFamily τ) {J : Set (Fin L.numComponents)}
    {side : Fin L.numComponents → ℝ} (hside : ∀ i, side i = 1 ∨ side i = -1)
    {A : Set SphereThree}
    (hA : ∀ i p, sphereTube τ i p ∈ A ↔ i ∈ J ∧ side i * p.2.im ≤ 0) :
    ∃ D : C(A, SphereThree), Function.Injective D ∧
      range D = A \ ⋃ i, sphereTube τ i '' {p | ‖p.2‖ < 1} ∧
      (∀ i (a : Circle) (s : ℝ), |s| ≤ 1 → ∀ x : A, x.1 = sphereTube τ i (a, (s : ℂ)) →
        D x = sphereTube τ i (a, ⟨s, -(side i * √(1 - s ^ 2))⟩)) ∧
      ∀ x : A, (∀ i p, |p.2.re| < 1 → |p.2.im| < 2 → sphereTube τ i p ≠ x) → D x = x.1 := by
  classical
  let inBox : Fin L.numComponents × (Circle × ℂ) → Prop := fun q =>
    |q.2.2.re| ≤ 1 ∧ |q.2.2.im| ≤ 2
  let F : A → SphereThree := fun x =>
    if h : ∃ q, inBox q ∧ sphereTube τ q.1 q.2 = x.1 then
      sphereTube τ h.choose.1 (h.choose.2.1, dentFun (side h.choose.1) h.choose.2.2)
    else x.1
  have hFbox : ∀ (x : A) i p, inBox (i, p) → sphereTube τ i p = x.1 →
      F x = sphereTube τ i (p.1, dentFun (side i) p.2) := fun x i p hp e => by
    have h : ∃ q, inBox q ∧ sphereTube τ q.1 q.2 = x.1 := ⟨(i, p), hp, e⟩
    obtain ⟨h1, h2⟩ := sphereTube_eq hτ (h.choose_spec.2.trans e.symm)
    simp only [F, dif_pos h, h1, h2]
  have hFout : ∀ x : A, (∀ i p, |p.2.re| < 1 → |p.2.im| < 2 → sphereTube τ i p ≠ x.1) →
      F x = x.1 := fun x hx => by
    by_cases h : ∃ q, inBox q ∧ sphereTube τ q.1 q.2 = x.1
    · obtain ⟨⟨i, p⟩, hp, e⟩ := h
      rw [hFbox x i p hp e, dentFun_eq_self, Prod.mk.eta, e]
      by_contra hc
      simp only [not_or, not_le] at hc
      exact hx i p hc.1 hc.2 e
    · exact dif_neg h
  have hhalf : ∀ (x : A) i p, sphereTube τ i p = x.1 → i ∈ J ∧ side i * p.2.im ≤ 0 :=
    fun x i p e => (hA i p).1 (e ▸ x.2)
  let box : Fin L.numComponents → Set A := fun i =>
    Subtype.val ⁻¹' (sphereTube τ i '' {p | |p.2.re| ≤ 1 ∧ |p.2.im| ≤ 2})
  let out : Set A := (Subtype.val ⁻¹' ⋃ i, sphereTube τ i '' {p | |p.2.re| < 1 ∧ |p.2.im| < 2})ᶜ
  have hopen : IsOpen (⋃ i, sphereTube τ i '' {p | |p.2.re| < 1 ∧ |p.2.im| < 2}) :=
    isOpen_iUnion fun i => (isOpenEmbedding_sphereTube hτ i).isOpenMap _
      ((isOpen_lt (Complex.continuous_re.comp continuous_snd).abs continuous_const).inter
        (isOpen_lt (Complex.continuous_im.comp continuous_snd).abs continuous_const))
  have hbox : ∀ i, IsClosed (box i) := fun i => by
    refine ((IsCompact.image ?_ (isOpenEmbedding_sphereTube hτ i).continuous).isClosed).preimage
      continuous_subtype_val
    have hsub : {p : Circle × ℂ | |p.2.re| ≤ 1 ∧ |p.2.im| ≤ 2} ⊆
        univ ×ˢ Metric.closedBall (0 : ℂ) 3 := fun p hp => ⟨mem_univ _, by
      rw [mem_closedBall_zero_iff]
      linarith [Complex.norm_le_abs_re_add_abs_im p.2, hp.1, hp.2]⟩
    exact (isCompact_univ.prod (isCompact_closedBall _ _)).of_isClosed_subset
      ((isClosed_le (Complex.continuous_re.comp continuous_snd).abs continuous_const).inter
        (isClosed_le (Complex.continuous_im.comp continuous_snd).abs continuous_const)) hsub
  have hFc : Continuous F := by
    refine (locallyFinite_of_finite (fun o : Option (Fin L.numComponents) =>
      o.elim out box)).continuous ?_ ?_ ?_
    · refine eq_univ_of_forall fun x => ?_
      by_cases h : x ∈ out
      · exact mem_iUnion.2 ⟨none, h⟩
      · simp only [out, mem_compl_iff, not_not, mem_preimage, mem_iUnion] at h
        obtain ⟨i, p, hp, e⟩ := h
        exact mem_iUnion.2 ⟨some i, p, ⟨hp.1.le, hp.2.le⟩, e⟩
    · rintro (_ | i)
      · exact (hopen.preimage continuous_subtype_val).isClosed_compl
      · exact hbox i
    · rintro (_ | i)
      · refine continuous_subtype_val.continuousOn.congr fun x hx => hFout x fun i p h1 h2 e => ?_
        exact hx (mem_iUnion.2 ⟨i, p, ⟨h1, h2⟩, e⟩)
      · let e := (isOpenEmbedding_sphereTube hτ i).toOpenPartialHomeomorph (sphereTube τ i)
        have hcon : ContinuousOn (fun x : A => sphereTube τ i
            ((e.symm x.1).1, dentFun (side i) (e.symm x.1).2)) (box i) := by
          have hsymm : ContinuousOn (fun x : A => e.symm x.1) (box i) :=
            e.continuousOn_symm.comp continuous_subtype_val.continuousOn fun x hx => by
              obtain ⟨p, -, hp⟩ := hx
              exact ⟨p, mem_univ p, hp⟩
          exact (isOpenEmbedding_sphereTube hτ i).continuous.comp_continuousOn
            ((continuous_fst.comp_continuousOn hsymm).prodMk
              ((continuous_dentFun _).comp_continuousOn (continuous_snd.comp_continuousOn hsymm)))
        refine hcon.congr fun x hx => ?_
        obtain ⟨p, hp, he⟩ := hx
        rw [hFbox x i p hp he]
        have : e.symm x.1 = p := by
          rw [← he]
          exact e.left_inv (mem_univ p)
        simp only [this]
  have hmem : ∀ (x : A) i p, inBox (i, p) → sphereTube τ i p = x.1 →
      F x ∈ A \ ⋃ j, sphereTube τ j '' {q | ‖q.2‖ < 1} := fun x i p hp e => by
    obtain ⟨hJ, hh⟩ := hhalf x i p e
    obtain ⟨h1, h2⟩ := dentFun_spec (hside i) hh
    rw [hFbox x i p hp e]
    refine ⟨(hA _ _).2 ⟨hJ, h1⟩, fun hm => ?_⟩
    obtain ⟨j, q, hq, eq⟩ := mem_iUnion.1 hm
    obtain ⟨-, rfl⟩ := sphereTube_eq hτ eq
    exact (h2.trans_lt hq).false
  have hinBox : ∀ {i : Fin L.numComponents} {z : ℂ} (a : Circle), side i * z.im ≤ 0 →
      dentFun (side i) z ≠ z → inBox (i, (a, z)) := fun {i z} a hz hne => by
    by_contra hc
    simp only [inBox, not_and_or, not_le] at hc
    exact hne (dentFun_eq_self (hc.imp le_of_lt le_of_lt))
  refine ⟨⟨F, hFc⟩, fun x y e => Subtype.ext ?_, ?_, fun i a s hs x hx => ?_, hFout⟩
  · change F x = F y at e
    have key : ∀ x : A, ∀ i p, sphereTube τ i p = F x → inBox (i, p) →
        ∃ z, side i * z.im ≤ 0 ∧ sphereTube τ i (p.1, z) = x.1 ∧ dentFun (side i) z = p.2 := by
      intro x i p hp hb
      by_cases h : ∃ q, inBox q ∧ sphereTube τ q.1 q.2 = x.1
      · obtain ⟨⟨j, q⟩, hq, eq⟩ := h
        rw [hFbox x j q hq eq] at hp
        obtain ⟨rfl, rfl⟩ := sphereTube_eq hτ hp
        exact ⟨q.2, (hhalf x i q eq).2, eq, rfl⟩
      · have hx : F x = x.1 := dif_neg h
        exact absurd ⟨(i, p), hb, hp.trans hx⟩ h
    by_cases hx : ∃ q, inBox q ∧ sphereTube τ q.1 q.2 = x.1
    · obtain ⟨⟨i, p⟩, hp, ep⟩ := hx
      have hFx := hFbox x i p hp ep
      have hpp : inBox (i, (p.1, dentFun (side i) p.2)) := by
        obtain ⟨h1, -⟩ := dentFun_spec (hside i) (hhalf x i p ep).2
        by_contra hc
        simp only [inBox, not_and_or, not_le] at hc
        have h2 : dentFun (side i) (dentFun (side i) p.2) = dentFun (side i) p.2 :=
          dentFun_eq_self (hc.imp le_of_lt le_of_lt)
        have h3 := injOn_dentFun (hside i) h1 (hhalf x i p ep).2 h2
        rw [h3] at hc
        exact hc.elim (fun a => a.not_ge hp.1) fun a => a.not_ge hp.2
      obtain ⟨z, hz, ez, hdz⟩ := key y i _ (hFx.symm.trans e) hpp
      rw [← ez, ← ep]
      show sphereTube τ i (p.1, p.2) = _
      rw [injOn_dentFun (hside i) hz (hhalf x i p ep).2 hdz]
    · have hFx : F x = x.1 := dif_neg hx
      by_cases hy : ∃ q, inBox q ∧ sphereTube τ q.1 q.2 = y.1
      · obtain ⟨⟨i, p⟩, hp, ep⟩ := hy
        rw [hFbox y i p hp ep, hFx] at e
        rcases eq_or_ne (dentFun (side i) p.2) p.2 with h | h
        · rwa [h, Prod.mk.eta, ep] at e
        · refine absurd ⟨(i, _), ?_, e.symm⟩ hx
          obtain ⟨h1, -⟩ := dentFun_spec (hside i) (hhalf y i p ep).2
          exact hinBox p.1 h1 fun h2 => h (injOn_dentFun (hside i) h1 (hhalf y i p ep).2 h2)
      · rwa [hFx, show F y = y.1 from dif_neg hy] at e
  · refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun y hy => ?_
    · by_cases h : ∃ q, inBox q ∧ sphereTube τ q.1 q.2 = x.1
      · obtain ⟨⟨i, p⟩, hp, e⟩ := h
        exact hmem x i p hp e
      · show F x ∈ _
        rw [show F x = x.1 from dif_neg h]
        refine ⟨x.2, fun hm => ?_⟩
        obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hm
        have hp' : ‖p.2‖ < 1 := hp
        exact h ⟨(i, p), ⟨((Complex.abs_re_le_norm _).trans hp'.le),
          ((Complex.abs_im_le_norm _).trans (by linarith))⟩, e⟩
    · by_cases h : ∃ q, inBox q ∧ sphereTube τ q.1 q.2 = y
      · obtain ⟨⟨i, p⟩, hp, e⟩ := h
        obtain ⟨hJ, hh⟩ := (hA i p).1 (e ▸ hy.1)
        have hn : 1 ≤ ‖p.2‖ := le_of_not_gt fun hlt => hy.2 (mem_iUnion.2 ⟨i, p, hlt, e⟩)
        obtain ⟨z, hz, hzp⟩ := exists_dentFun_eq (hside i) hh hn
        refine ⟨⟨_, (hA i (p.1, z)).2 ⟨hJ, hz⟩⟩, ?_⟩
        show F _ = y
        rcases eq_or_ne (dentFun (side i) z) z with hne | hne
        · rw [hFbox _ i (p.1, z) (by rw [← hne, hzp]; exact hp) rfl]
          rw [hzp]
          exact e
        · rw [hFbox _ i (p.1, z) (hinBox p.1 hz hne) rfl, hzp]
          exact e
      · refine ⟨⟨y, hy.1⟩, ?_⟩
        exact dif_neg h
  · show F x = _
    rw [hFbox x i (a, (s : ℂ)) ⟨by simpa using hs, by simp⟩ hx.symm]
    show sphereTube τ i (a, dentFun (side i) s) = _
    rw [dentFun_ofReal _ hs]

end Canon.ChainMail

end
