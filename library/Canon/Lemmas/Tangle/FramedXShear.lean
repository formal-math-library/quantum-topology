/-
Horizontal shears of framed tangles: the image of a framed tangle under a horizontal shear
`(x, y, z) ↦ (χ (x, z), y, z)` of its box, with the framing carried by the differential of the
shear, and the framed forms of the results of `Canon.Lemmas.Tangle.XShearIsotopy`: framed
tangles in one box that are isotopic with free ends become fixed-end isotopic after a
horizontal shear of the first.
-/
import Canon.Lemmas.Tangle.XShearIsotopy
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Tangle.Category

open Set
open scoped ContDiff

namespace FramedTangleB

variable {a c : ℕ}

/-- The image of a framed tangle under a horizontal shear `(x, y, z) ↦ (χ (x, z), y, z)` of its
box: the underlying tangle is sheared and the framing vectors are carried along by the
differential of the shear. -/
noncomputable def xShear (T : FramedTangleB a c) (χ : ℝ × ℝ → ℝ) (h : TangleB.IsXShear χ T.width) :
    FramedTangleB a c where
  toTangleB := T.toTangleB.xShear χ h
  arcFrame i t := TangleB.xShearVec χ (T.arc i t) (T.arcFrame i t)
  circleFrame j t := TangleB.xShearVec χ (T.circle j t) (T.circleFrame j t)
  arcFrame_not_tangent i t ht r e := by
    rw [TangleB.deriv_xShear_arc, ← TangleB.xShearVec_smul] at e
    have h0 : TangleB.xShearVec χ (T.arc i t) (T.arcFrame i t - r • deriv (T.arc i) t) = 0 := by
      rw [TangleB.xShearVec_sub, e, sub_self]
    exact T.arcFrame_not_tangent i t ht r (sub_eq_zero.1 (h.xShearVec_eq_zero h0))
  arcFrame_zero i := by
    rw [T.arcFrame_zero i]
    exact TangleB.xShearVec_zero_neg_one_zero _ _
  arcFrame_one i := by
    rw [T.arcFrame_one i]
    exact TangleB.xShearVec_zero_neg_one_zero _ _
  arcFrame_contDiff i :=
    TangleB.contDiff_xShearVec h.contDiff (T.arc_contDiff i) (T.arcFrame_contDiff i)
  circleFrame_not_tangent j t r e := by
    rw [TangleB.deriv_xShear_circle, ← TangleB.xShearVec_smul] at e
    have h0 : TangleB.xShearVec χ (T.circle j t)
        (T.circleFrame j t - r • deriv (T.circle j) t) = 0 := by
      rw [TangleB.xShearVec_sub, e, sub_self]
    exact T.circleFrame_not_tangent j t r (sub_eq_zero.1 (h.xShearVec_eq_zero h0))
  circleFrame_periodic j t := by
    show TangleB.xShearVec χ (T.circle j (t + 1)) (T.circleFrame j (t + 1)) = _
    rw [T.circle_periodic j t, T.circleFrame_periodic j t]
  circleFrame_contDiff j :=
    TangleB.contDiff_xShearVec h.contDiff (T.circle_contDiff j) (T.circleFrame_contDiff j)

section Shear

variable {T T' : FramedTangleB a c} {χ : ℝ × ℝ → ℝ}

/-- The framing vectors along the arcs of a sheared framed tangle. -/
theorem xShear_arcFrame (T : FramedTangleB a c) (h : TangleB.IsXShear χ T.width) (i : Fin a)
    (t : ℝ) : (T.xShear χ h).arcFrame i t = TangleB.xShearVec χ (T.arc i t) (T.arcFrame i t) :=
  rfl

/-- The framing vectors along the closed components of a sheared framed tangle. -/
theorem xShear_circleFrame (T : FramedTangleB a c) (h : TangleB.IsXShear χ T.width) (j : Fin c)
    (t : ℝ) :
    (T.xShear χ h).circleFrame j t = TangleB.xShearVec χ (T.circle j t) (T.circleFrame j t) :=
  rfl

/-- The framing of a sheared framed tangle is the image of the framing of the framed tangle
under the shear and its differential. -/
theorem framing_xShear (T : FramedTangleB a c) (h : TangleB.IsXShear χ T.width) :
    (T.xShear χ h).framing =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        (TangleB.xShearMap χ q.1, TangleB.xShearVec χ q.1 q.2)) '' T.framing := by
  ext q
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨(T.arc i t, T.arcFrame i t), Or.inl ⟨i, t, ht, rfl⟩, rfl⟩
    · exact ⟨(T.circle j t, T.circleFrame j t), Or.inr ⟨j, t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, ht, rfl⟩
    · exact Or.inr ⟨j, t, rfl⟩

/-- Shearing two framed tangles that differ by a change of parametrisation in the same way
gives framed tangles that differ by the same change of parametrisation. -/
theorem IsReparam.xShear (h : T.IsReparam T') (hχ : TangleB.IsXShear χ T.width)
    (hχ' : TangleB.IsXShear χ T'.width) : (T.xShear χ hχ).IsReparam (T'.xShear χ hχ') := by
  obtain ⟨σ, τ, φ, ψ, h, hA, hC⟩ := h
  refine ⟨σ, τ, φ, ψ, TangleB.IsReparamVia.of_forall h.width_eq h.height_eq
    (fun i => ⟨h.arc_diffeo i, h.arc_zero i, h.arc_one i, fun t ht => ?_⟩)
    (fun j => ⟨h.circle_diffeo j, h.circle_add_one j, fun t => ?_⟩), fun i t ht => ?_,
    fun j t => ?_⟩
  · show TangleB.xShearMap χ (T'.arc (σ i) t) = TangleB.xShearMap χ (T.arc i (φ i t))
    rw [h.arc_eq i ht]
  · show TangleB.xShearMap χ (T'.circle (τ j) t) = TangleB.xShearMap χ (T.circle j (ψ j t))
    rw [h.circle_eq j t]
  · show TangleB.xShearVec χ (T'.arc (σ i) t) (T'.arcFrame (σ i) t) =
      TangleB.xShearVec χ (T.arc i (φ i t)) (T.arcFrame i (φ i t))
    rw [h.arc_eq i ht, hA i t ht]
  · show TangleB.xShearVec χ (T'.circle (τ j) t) (T'.circleFrame (τ j) t) =
      TangleB.xShearVec χ (T.circle j (ψ j t)) (T.circleFrame j (ψ j t))
    rw [h.circle_eq j t, hC j t]

/-- Shearing the members of a smooth family of framed tangles by a smooth family of shears
gives a smooth family of framed tangles. -/
theorem IsSmoothFamily.xShear {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F)
    {X : ℝ → ℝ × ℝ → ℝ} (hX : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => X q.1 q.2)
    (hs : ∀ s, TangleB.IsXShear (X s) (F s).width) :
    IsSmoothFamily fun s => (F s).xShear (X s) (hs s) :=
  ⟨hF.1.xShear hX hs,
    fun i => TangleB.contDiff_xShearVec_family hX contDiff_fst (hF.1.contDiff_arc i)
      (hF.contDiff_arcFrame i),
    fun j => TangleB.contDiff_xShearVec_family hX contDiff_fst (hF.1.contDiff_circle j)
      (hF.contDiff_circleFrame j)⟩

/-- A framed tangle is joined to its image under a horizontal shear by the smooth family of its
images under the shears between the identity and that shear. -/
theorem exists_isSmoothFamily_xShear (T : FramedTangleB a c) (h : TangleB.IsXShear χ T.width) :
    ∃ F : ℝ → FramedTangleB a c, IsSmoothFamily F ∧ T.IsReparam (F 0) ∧
      (F 1).IsReparam (T.xShear χ h) ∧
      ∀ s i t, (F s).arc i t = ((T.arc i t).1 + Real.smoothTransition s *
        (χ ((T.arc i t).1, (T.arc i t).2.2) - (T.arc i t).1), (T.arc i t).2.1,
          (T.arc i t).2.2) := by
  have hl : ∀ s : ℝ,
      TangleB.IsXShear (fun p => p.1 + Real.smoothTransition s * (χ p - p.1)) T.width :=
    fun s => h.lerp_id (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)
  have hX : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      q.2.1 + Real.smoothTransition q.1 * (χ q.2 - q.2.1) :=
    contDiff_snd.fst.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((h.contDiff.comp contDiff_snd).sub contDiff_snd.fst))
  have e0 : (fun p : ℝ × ℝ => p.1 + Real.smoothTransition 0 * (χ p - p.1)) = Prod.fst := by
    funext p
    rw [Real.smoothTransition.zero]
    ring
  have e1 : (fun p : ℝ × ℝ => p.1 + Real.smoothTransition 1 * (χ p - p.1)) = χ := by
    funext p
    rw [Real.smoothTransition.one]
    ring
  have hm0 : ∀ p : ℝ × ℝ × ℝ, TangleB.xShearMap
      (fun p : ℝ × ℝ => p.1 + Real.smoothTransition 0 * (χ p - p.1)) p = p := by
    intro p
    rw [e0]
    rfl
  have hv0 : ∀ p v : ℝ × ℝ × ℝ, TangleB.xShearVec
      (fun p : ℝ × ℝ => p.1 + Real.smoothTransition 0 * (χ p - p.1)) p v = v := by
    intro p v
    rw [e0, TangleB.xShearVec_fst]
  have hm1 : ∀ p : ℝ × ℝ × ℝ, TangleB.xShearMap
      (fun p : ℝ × ℝ => p.1 + Real.smoothTransition 1 * (χ p - p.1)) p =
        TangleB.xShearMap χ p := by
    intro p
    rw [e1]
  have hv1 : ∀ p v : ℝ × ℝ × ℝ, TangleB.xShearVec
      (fun p : ℝ × ℝ => p.1 + Real.smoothTransition 1 * (χ p - p.1)) p v =
        TangleB.xShearVec χ p v := by
    intro p v
    rw [e1]
  refine ⟨fun s => T.xShear _ (hl s), (isSmoothFamily_const T).xShear hX hl, ?_, ?_,
    fun s i t => rfl⟩
  · exact isReparam_of_eqOn rfl rfl (fun i t _ => hm0 _) (fun j t => hm0 _)
      (fun i t _ => hv0 _ _) (fun j t => hv0 _ _)
  · exact isReparam_of_eqOn rfl rfl (fun i t _ => (hm1 _).symm) (fun j t => (hm1 _).symm)
      (fun i t _ => (hv1 _ _).symm) (fun j t => (hv1 _ _).symm)

/-- A framed tangle is isotopic with free ends to its image under a horizontal shear of its
box. -/
theorem freeEndIsotopic_xShear (T : FramedTangleB a c) (h : TangleB.IsXShear χ T.width) :
    T.FreeEndIsotopic (T.xShear χ h) := by
  obtain ⟨F, hF, h0, h1, -⟩ := T.exists_isSmoothFamily_xShear h
  exact ⟨T, IsRescaling.refl T, F, hF, h0, h1⟩

end Shear

/-! ### Rescalings that keep the end points -/

/-- The framing of a rescaled framed tangle is the image of the framing of the framed tangle
under the rescaling and its differential. -/
theorem framing_rescale (T : FramedTangleB a c) {f g : ℝ → ℝ} (hf : TangleB.IsIncrDiffeo f)
    (hg : TangleB.IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (T.rescale f g hf hg hf0 hg0).framing =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => ((f q.1.1, q.1.2.1, g q.1.2.2),
        (deriv f q.1.1 * q.2.1, q.2.2.1, deriv g q.1.2.2 * q.2.2.2))) '' T.framing := by
  ext q
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨(T.arc i t, T.arcFrame i t), Or.inl ⟨i, t, ht, rfl⟩, rfl⟩
    · exact ⟨(T.circle j t, T.circleFrame j t), Or.inr ⟨j, t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, ht, rfl⟩
    · exact Or.inr ⟨j, t, rfl⟩

/-- A rescaling of a framed tangle that keeps its box and its end points is a fixed-end
isotopy: the rescalings `(x, y, z) ↦ (x + u * (f x - x), y, z + u * (g z - z))`, `0 ≤ u ≤ 1`,
join the framed tangle to its image. -/
theorem fixedEndIsotopic_rescale_of_fixed (T : FramedTangleB a c) {f g : ℝ → ℝ}
    (hf : TangleB.IsIncrDiffeo f) (hg : TangleB.IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hw : f T.width = T.width) (hh : g T.height = T.height)
    (he : ∀ i, f (T.arc i 0).1 = (T.arc i 0).1 ∧ f (T.arc i 1).1 = (T.arc i 1).1) :
    T.FixedEndIsotopic (T.rescale f g hf hg hf0 hg0) := by
  have hσ0 : ∀ s, 0 ≤ Real.smoothTransition s := Real.smoothTransition.nonneg
  have hσ1 : ∀ s, Real.smoothTransition s ≤ 1 := Real.smoothTransition.le_one
  have hf0' : ∀ s : ℝ, (0 : ℝ) + Real.smoothTransition s * (f 0 - 0) = 0 := fun s => by
    rw [hf0]
    ring
  have hg0' : ∀ s : ℝ, (0 : ℝ) + Real.smoothTransition s * (g 0 - 0) = 0 := fun s => by
    rw [hg0]
    ring
  have hdl : ∀ {k : ℝ → ℝ}, TangleB.IsIncrDiffeo k → ∀ u x : ℝ,
      deriv (fun x => x + u * (k x - x)) x = 1 + u * (deriv k x - 1) := fun hk u x =>
    ((hasDerivAt_id x).add (((hk.hasDerivAt x).sub (hasDerivAt_id x)).const_mul u)).deriv
  have hσs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  -- the points and the framing vectors move smoothly
  have hjoint : ∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ((γ p.2).1 + Real.smoothTransition p.1 * (f (γ p.2).1 - (γ p.2).1), (γ p.2).2.1,
        (γ p.2).2.2 + Real.smoothTransition p.1 * (g (γ p.2).2.2 - (γ p.2).2.2)) := by
    intro γ hγ
    have hγ2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.2 := hγ.comp contDiff_snd
    exact (hγ2.fst.add (hσs.mul ((hf.contDiff.comp hγ2.fst).sub hγ2.fst))).prodMk
      (hγ2.snd.fst.prodMk
        (hγ2.snd.snd.add (hσs.mul ((hg.contDiff.comp hγ2.snd.snd).sub hγ2.snd.snd))))
  have hframe : ∀ γ ν : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ ν →
      ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (deriv (fun x => x + Real.smoothTransition p.1 * (f x - x)) (γ p.2).1 * (ν p.2).1,
          (ν p.2).2.1,
          deriv (fun z => z + Real.smoothTransition p.1 * (g z - z)) (γ p.2).2.2 *
            (ν p.2).2.2) := by
    intro γ ν hγ hν
    have hγ2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.2 := hγ.comp contDiff_snd
    have hν2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ν p.2 := hν.comp contDiff_snd
    have e : (fun p : ℝ × ℝ =>
        (deriv (fun x => x + Real.smoothTransition p.1 * (f x - x)) (γ p.2).1 * (ν p.2).1,
          (ν p.2).2.1,
          deriv (fun z => z + Real.smoothTransition p.1 * (g z - z)) (γ p.2).2.2 *
            (ν p.2).2.2)) = fun p : ℝ × ℝ =>
        ((1 + Real.smoothTransition p.1 * (deriv f (γ p.2).1 - 1)) * (ν p.2).1, (ν p.2).2.1,
          (1 + Real.smoothTransition p.1 * (deriv g (γ p.2).2.2 - 1)) * (ν p.2).2.2) := by
      funext p
      rw [hdl hf, hdl hg]
    rw [e]
    exact ((contDiff_const.add (hσs.mul
      (((contDiff_deriv_of_isIncrDiffeo hf).comp hγ2.fst).sub contDiff_const))).mul
        hν2.fst).prodMk (hν2.snd.fst.prodMk ((contDiff_const.add (hσs.mul
      (((contDiff_deriv_of_isIncrDiffeo hg).comp hγ2.snd.snd).sub contDiff_const))).mul
        hν2.snd.snd))
  -- the end points do not move
  have hfix : ∀ p ∈ TangleB.endLines T.width T.height, f p.1 = p.1 → ∀ s : ℝ,
      (p.1 + Real.smoothTransition s * (f p.1 - p.1), p.2.1,
        p.2.2 + Real.smoothTransition s * (g p.2.2 - p.2.2)) = p := by
    rintro p ⟨-, -, -, hz⟩ hx s
    have hgz : g p.2.2 = p.2.2 := by
      rcases hz with hz | hz
      · rw [hz, hg0]
      · rw [hz, hh]
    rw [hx, hgz]
    ext <;> simp
  refine ⟨fun s => T.rescale (fun x => x + Real.smoothTransition s * (f x - x))
    (fun z => z + Real.smoothTransition s * (g z - z)) (hf.lerp_id (hσ0 s) (hσ1 s))
    (hg.lerp_id (hσ0 s) (hσ1 s)) (hf0' s) (hg0' s), ⟨?_, fun i => ?_, fun j => ?_⟩, ?_, ?_, ?_⟩
  · refine TangleB.IsSmoothFamily.of_forall (fun s => ?_) (fun s => ?_)
      (fun i => hjoint _ (T.arc_contDiff i)) (fun j => hjoint _ (T.circle_contDiff j))
    · show T.width + Real.smoothTransition s * (f T.width - T.width) =
        T.width + Real.smoothTransition 0 * (f T.width - T.width)
      rw [hw]
      ring
    · show T.height + Real.smoothTransition s * (g T.height - T.height) =
        T.height + Real.smoothTransition 0 * (g T.height - T.height)
      rw [hh]
      ring
  · exact hframe _ _ (T.arc_contDiff i) (T.arcFrame_contDiff i)
  · exact hframe _ _ (T.circle_contDiff j) (T.circleFrame_contDiff j)
  · refine TangleB.HasFixedEnds.of_forall (fun s i => ?_) (fun s i => ?_)
    · exact (hfix _ (T.arc_zero_mem i) (he i).1 s).trans
        (hfix _ (T.arc_zero_mem i) (he i).1 0).symm
    · exact (hfix _ (T.arc_one_mem i) (he i).2 s).trans
        (hfix _ (T.arc_one_mem i) (he i).2 0).symm
  · refine isReparam_of_eqOn ?_ ?_ (fun i t _ => ?_) (fun j t => ?_) (fun i t _ => ?_)
      (fun j t => ?_)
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
    · show (deriv (fun x => x + Real.smoothTransition 0 * (f x - x)) (T.arc i t).1 *
          (T.arcFrame i t).1, (T.arcFrame i t).2.1,
        deriv (fun z => z + Real.smoothTransition 0 * (g z - z)) (T.arc i t).2.2 *
          (T.arcFrame i t).2.2) = _
      rw [hdl hf, hdl hg, Real.smoothTransition.zero]
      ext <;> simp
    · show (deriv (fun x => x + Real.smoothTransition 0 * (f x - x)) (T.circle j t).1 *
          (T.circleFrame j t).1, (T.circleFrame j t).2.1,
        deriv (fun z => z + Real.smoothTransition 0 * (g z - z)) (T.circle j t).2.2 *
          (T.circleFrame j t).2.2) = _
      rw [hdl hf, hdl hg, Real.smoothTransition.zero]
      ext <;> simp
  · refine isReparam_of_eqOn ?_ ?_ (fun i t _ => ?_) (fun j t => ?_) (fun i t _ => ?_)
      (fun j t => ?_)
    · show T.width + Real.smoothTransition 1 * (f T.width - T.width) = f T.width
      rw [Real.smoothTransition.one]
      ring
    · show T.height + Real.smoothTransition 1 * (g T.height - T.height) = g T.height
      rw [Real.smoothTransition.one]
      ring
    · show (f (T.arc i t).1, (T.arc i t).2.1, g (T.arc i t).2.2) =
        ((T.arc i t).1 + Real.smoothTransition 1 * (f (T.arc i t).1 - (T.arc i t).1),
        (T.arc i t).2.1,
        (T.arc i t).2.2 + Real.smoothTransition 1 * (g (T.arc i t).2.2 - (T.arc i t).2.2))
      rw [Real.smoothTransition.one]
      ext <;> simp
    · show (f (T.circle j t).1, (T.circle j t).2.1, g (T.circle j t).2.2) =
        ((T.circle j t).1 + Real.smoothTransition 1 * (f (T.circle j t).1 - (T.circle j t).1),
        (T.circle j t).2.1, (T.circle j t).2.2 +
          Real.smoothTransition 1 * (g (T.circle j t).2.2 - (T.circle j t).2.2))
      rw [Real.smoothTransition.one]
      ext <;> simp
    · show (deriv f (T.arc i t).1 * (T.arcFrame i t).1, (T.arcFrame i t).2.1,
        deriv g (T.arc i t).2.2 * (T.arcFrame i t).2.2) =
        (deriv (fun x => x + Real.smoothTransition 1 * (f x - x)) (T.arc i t).1 *
          (T.arcFrame i t).1, (T.arcFrame i t).2.1,
        deriv (fun z => z + Real.smoothTransition 1 * (g z - z)) (T.arc i t).2.2 *
          (T.arcFrame i t).2.2)
      rw [hdl hf, hdl hg, Real.smoothTransition.one]
      ext <;> simp
    · show (deriv f (T.circle j t).1 * (T.circleFrame j t).1, (T.circleFrame j t).2.1,
        deriv g (T.circle j t).2.2 * (T.circleFrame j t).2.2) =
        (deriv (fun x => x + Real.smoothTransition 1 * (f x - x)) (T.circle j t).1 *
          (T.circleFrame j t).1, (T.circleFrame j t).2.1,
        deriv (fun z => z + Real.smoothTransition 1 * (g z - z)) (T.circle j t).2.2 *
          (T.circleFrame j t).2.2)
      rw [hdl hf, hdl hg, Real.smoothTransition.one]
      ext <;> simp

/-! ### Isotopies with free ends and shears -/

/-- Framed tangles in one box that are isotopic with free ends are joined, up to changes of
parametrisation, by a smooth family of framed tangles: no rescaling is needed. -/
theorem FreeEndIsotopic.exists_isSmoothFamily {S S' : FramedTangleB a c}
    (h : S.FreeEndIsotopic S') (hw : S.width = S'.width) (hh : S.height = S'.height) :
    ∃ F : ℝ → FramedTangleB a c, IsSmoothFamily F ∧ S.IsReparam (F 0) ∧ (F 1).IsReparam S' := by
  obtain ⟨R, hr, F, hF, h0, h1⟩ := h
  obtain ⟨f, g, hf, hg, hf0, hg0, rfl⟩ := hr.exists_eq_rescale
  have hRw : f S.width = S.width := by
    have e : (S.rescale f g hf hg hf0 hg0).width = S.width := by
      rw [h0.toTangleB.width_eq, hF.1.width_eq 0 1, h1.toTangleB.width_eq, hw]
    exact e
  have hRh : g S.height = S.height := by
    have e : (S.rescale f g hf hg hf0 hg0).height = S.height := by
      rw [h0.toTangleB.height_eq, hF.1.height_eq 0 1, h1.toTangleB.height_eq, hh]
    exact e
  -- the rescaling of the width is a horizontal shear
  have hχ : TangleB.IsXShear (fun p : ℝ × ℝ => f p.1) S.width :=
    ⟨hf.contDiff.comp contDiff_fst, fun _ => hf, fun _ => hf0, fun _ => hRw⟩
  obtain ⟨F₁, hF₁, h10, h11, -⟩ := S.exists_isSmoothFamily_xShear hχ
  -- the rescaling of the height keeps the end points
  obtain ⟨F₂, hF₂, -, h20, h21⟩ := fixedEndIsotopic_rescale_of_fixed (S.xShear _ hχ)
    TangleB.isIncrDiffeo_id hg rfl hg0 rfl hRh (fun i => ⟨rfl, rfl⟩)
  have hR : ((S.xShear _ hχ).rescale (fun x => x) g TangleB.isIncrDiffeo_id hg rfl hg0).IsReparam
      (S.rescale f g hf hg hf0 hg0) := by
    have hd : ∀ x : ℝ, DifferentiableAt ℝ f x := fun x =>
      (hf.contDiff.differentiable (by simp)) x
    have hid : ∀ x : ℝ, deriv (fun x : ℝ => x) x = 1 := fun x => deriv_id x
    refine isReparam_of_eqOn hRw.symm rfl (fun i t _ => rfl) (fun j t => rfl) (fun i t _ => ?_)
      (fun j t => ?_)
    · show (deriv f (S.arc i t).1 * (S.arcFrame i t).1, (S.arcFrame i t).2.1,
        deriv g (S.arc i t).2.2 * (S.arcFrame i t).2.2) =
        (deriv (fun x : ℝ => x) (f (S.arc i t).1) *
          (TangleB.xShearVec (fun p : ℝ × ℝ => f p.1) (S.arc i t) (S.arcFrame i t)).1,
          (TangleB.xShearVec (fun p : ℝ × ℝ => f p.1) (S.arc i t) (S.arcFrame i t)).2.1,
          deriv g (S.arc i t).2.2 *
            (TangleB.xShearVec (fun p : ℝ × ℝ => f p.1) (S.arc i t) (S.arcFrame i t)).2.2)
      rw [TangleB.xShearVec_comp_fst _ _ (hd _), hid, one_mul]
    · show (deriv f (S.circle j t).1 * (S.circleFrame j t).1, (S.circleFrame j t).2.1,
        deriv g (S.circle j t).2.2 * (S.circleFrame j t).2.2) =
        (deriv (fun x : ℝ => x) (f (S.circle j t).1) *
          (TangleB.xShearVec (fun p : ℝ × ℝ => f p.1) (S.circle j t) (S.circleFrame j t)).1,
          (TangleB.xShearVec (fun p : ℝ × ℝ => f p.1) (S.circle j t) (S.circleFrame j t)).2.1,
          deriv g (S.circle j t).2.2 *
            (TangleB.xShearVec (fun p : ℝ × ℝ => f p.1) (S.circle j t)
              (S.circleFrame j t)).2.2)
      rw [TangleB.xShearVec_comp_fst _ _ (hd _), hid, one_mul]
  obtain ⟨H₁, hH₁, hH₁0, hH₁1, -⟩ := hF₁.exists_concat hF₂ (h11.trans h20)
  obtain ⟨H, hH, hH0, hH1, -⟩ := hH₁.exists_concat hF (((hH₁1.trans h21).trans hR).trans h0)
  refine ⟨H, hH, ?_, hH1.trans h1⟩
  rw [hH0, hH₁0]
  exact h10

/-- **A family of framed tangles with moving end points becomes a family with fixed end points
after shearing.**  For a smooth family `F` of framed tangles there is a horizontal shear of
their box, constant in the height near the bottom and near the top face, that carries `F 0` to
a framed tangle that is fixed-end isotopic to `F 1`. -/
theorem IsSmoothFamily.exists_xShear_fixedEndIsotopic {F : ℝ → FramedTangleB a c}
    (hF : IsSmoothFamily F) :
    ∃ (χ : ℝ × ℝ → ℝ) (hχ : TangleB.IsXShear χ (F 0).width),
      (∀ x z, z ≤ (F 0).height / 3 → χ (x, z) = χ (x, 0)) ∧
      (∀ x z, 2 * (F 0).height / 3 ≤ z → χ (x, z) = χ (x, (F 0).height)) ∧
      ((F 0).xShear χ hχ).FixedEndIsotopic (F 1) := by
  obtain ⟨X, hX, hs, hlo, hhi, hX1, hend⟩ := hF.1.exists_xShear_family
  have e1 : X 1 = Prod.fst := funext hX1
  have hid : ∀ p : ℝ × ℝ × ℝ, TangleB.xShearMap (X 1) p = p := fun p => Prod.ext (hX1 _) rfl
  have hv : ∀ p v : ℝ × ℝ × ℝ, TangleB.xShearVec (X 1) p v = v := by
    intro p v
    rw [e1, TangleB.xShearVec_fst]
  refine ⟨X 0, hs 0, hlo 0, hhi 0, fun s => (F s).xShear (X s) (hs s), hF.xShear hX hs,
    TangleB.HasFixedEnds.of_forall (fun s i => ?_) (fun s i => ?_), IsReparam.refl _, ?_⟩
  · exact (hend (i, false) s).trans (hend (i, false) 0).symm
  · exact (hend (i, true) s).trans (hend (i, true) 0).symm
  · exact isReparam_of_eqOn rfl rfl (fun i t _ => (hid _).symm) (fun j t => (hid _).symm)
      (fun i t _ => (hv _ _).symm) (fun j t => (hv _ _).symm)

/-- **Isotopy with free ends of framed tangles is fixed-end isotopy after a horizontal
shear.**  If two framed tangles in one box are isotopic with free ends, some horizontal shear
of the box, constant in the height near the bottom and near the top face, carries the first to
a framed tangle that is fixed-end isotopic to the second. -/
theorem FreeEndIsotopic.exists_xShear_fixedEndIsotopic {S S' : FramedTangleB a c}
    (h : S.FreeEndIsotopic S') (hw : S.width = S'.width) (hh : S.height = S'.height) :
    ∃ (χ : ℝ × ℝ → ℝ) (hχ : TangleB.IsXShear χ S.width),
      (∀ x z, z ≤ S.height / 3 → χ (x, z) = χ (x, 0)) ∧
      (∀ x z, 2 * S.height / 3 ≤ z → χ (x, z) = χ (x, S.height)) ∧
      (S.xShear χ hχ).FixedEndIsotopic S' := by
  obtain ⟨F, hF, h0, h1⟩ := h.exists_isSmoothFamily hw hh
  obtain ⟨χ, hχ, hlo, hhi, hfix⟩ := hF.exists_xShear_fixedEndIsotopic
  have hw0 : S.width = (F 0).width := h0.toTangleB.width_eq
  have hh0 : S.height = (F 0).height := h0.toTangleB.height_eq
  rw [← hw0] at hχ
  rw [← hh0] at hlo hhi
  exact ⟨χ, hχ, hlo, hhi,
    ((h0.xShear hχ _).fixedEndIsotopic.trans hfix).trans h1.fixedEndIsotopic⟩

end FramedTangleB
