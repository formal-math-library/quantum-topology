/-
Isotopies with free ends and horizontal shears: a smooth family of tangles whose end points move
becomes a family with fixed end points after shearing its members, so that tangles in one box
that are isotopic with free ends become fixed-end isotopic after a horizontal shear of the first.
-/
import Canon.Lemmas.Tangle.XShear
import Canon.Lemmas.Tangle.PointPush
import Canon.Lemmas.Tangle.EndInvariants

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- A point between two increasing diffeomorphisms of the line is an increasing diffeomorphism:
for `0 ≤ u ≤ 1` the map `x ↦ (1 - u) * f x + u * g x` is one. -/
theorem IsIncrDiffeo.lerp {f g : ℝ → ℝ} (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : IsIncrDiffeo fun x => (1 - u) * f x + u * g x := by
  have h := ((hg.comp hf.invFun).lerp_id hu0 hu1).comp hf
  have e : (fun x => (1 - u) * f x + u * g x) =
      fun t => f t + u * (g (Function.invFun f (f t)) - f t) := by
    funext x
    rw [hf.invFun_apply]
    ring
  rw [e]
  exact h

/-- Two increasing diffeomorphisms of the line that fix `0` and `w`, joined along the height by
a smooth function with values between `0` and `1`, give a horizontal shear of the boxes of
width `w`. -/
theorem isXShear_lerp {w : ℝ} {f g ρ : ℝ → ℝ} (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g)
    (hf0 : f 0 = 0) (hfw : f w = w) (hg0 : g 0 = 0) (hgw : g w = w) (hρ : ContDiff ℝ ∞ ρ)
    (hρ01 : ∀ z, ρ z ∈ Icc (0 : ℝ) 1) :
    IsXShear (fun p => (1 - ρ p.2) * f p.1 + ρ p.2 * g p.1) w where
  contDiff := ((contDiff_const.sub (hρ.comp contDiff_snd)).mul (hf.contDiff.comp contDiff_fst)).add
    ((hρ.comp contDiff_snd).mul (hg.contDiff.comp contDiff_fst))
  isIncrDiffeo z := hf.lerp hg (hρ01 z).1 (hρ01 z).2
  apply_zero z := by
    show (1 - ρ z) * f 0 + ρ z * g 0 = 0
    rw [hf0, hg0]
    ring
  apply_width z := by
    show (1 - ρ z) * f w + ρ z * g w = w
    rw [hfw, hgw]
    ring

/-- In a smooth family of tangles the `x`-coordinate of every end point moves smoothly. -/
theorem IsSmoothFamily.contDiff_fst_endPoint {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (e : Fin a × Bool) : ContDiff ℝ ∞ fun s => ((F s).endPoint e).1 :=
  ((hF.contDiff_arc e.1).comp (contDiff_id.prodMk contDiff_const)).fst

/-- The end points on one face of the members of a smooth family of tangles are pushed back to
their positions at the time `1` by a smooth family of increasing diffeomorphisms of the line
that fix `0` and the width. -/
theorem IsSmoothFamily.exists_push {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) (top : Bool) :
    ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s, IsIncrDiffeo fun x => χ (s, x)) ∧
      (∀ s, χ (s, 0) = 0) ∧ (∀ s, χ (s, (F 0).width) = (F 0).width) ∧ (∀ x, χ (1, x) = x) ∧
      ∀ e, ((F 0).IsTopEnd e ↔ top = true) → ∀ s,
        χ (s, ((F s).endPoint e).1) = ((F 1).endPoint e).1 := by
  obtain ⟨L, hmem, hsorted⟩ := (F 0).exists_list_faceWord top
  obtain ⟨χ, hχ, hd, h0, hw, h1, hpush⟩ := exists_contDiff_isIncrDiffeo_push (F 0).width_pos
    (L.map fun e s => ((F s).endPoint e).1)
    (fun f hf => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hf
      exact hF.contDiff_fst_endPoint e)
    (fun f hf s => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hf
      obtain ⟨h1, h2, -, -⟩ := (F s).endPoint_mem_endLines e
      rw [hF.width_eq s 0] at h2
      exact ⟨h1, h2⟩)
    (List.pairwise_map.2 (hsorted.imp_of_mem fun {e e'} he he' hlt s =>
      hF.fst_endPoint_lt (by rw [(hmem e).1 he, (hmem e').1 he']) hlt s))
  exact ⟨χ, hχ, hd, h0, hw, h1, fun e he s =>
    hpush _ (List.mem_map.2 ⟨e, (hmem e).2 he, rfl⟩) s⟩

/-- **The shears that stop the end points of a family.**  For a smooth family `F` of tangles
there is a smooth family `X s` of horizontal shears of their box, constant in the height near
the bottom and near the top face, that ends at the identity and carries every end point of
`F s` to the end point of `F 1` with the same label. -/
theorem IsSmoothFamily.exists_xShear_family {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) :
    ∃ X : ℝ → ℝ × ℝ → ℝ, (ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => X q.1 q.2) ∧
      (∀ s, IsXShear (X s) (F s).width) ∧
      (∀ s x z, z ≤ (F 0).height / 3 → X s (x, z) = X s (x, 0)) ∧
      (∀ s x z, 2 * (F 0).height / 3 ≤ z → X s (x, z) = X s (x, (F 0).height)) ∧
      (∀ p, X 1 p = p.1) ∧
      ∀ e s, xShearMap (X s) ((F s).endPoint e) = (F 1).endPoint e := by
  obtain ⟨χb, hχb, hdb, hb0, hbw, hb1, hpb⟩ := hF.exists_push false
  obtain ⟨χt, hχt, hdt, ht0, htw, ht1, hpt⟩ := hF.exists_push true
  have hh : 0 < (F 0).height := (F 0).height_pos
  -- the transition from the bottom face to the top face
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ,
      ρ = fun z => Real.smoothTransition ((3 * z - (F 0).height) / (F 0).height) := ⟨_, rfl⟩
  have hρc : ContDiff ℝ ∞ ρ := by
    rw [hρ]
    exact Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)
  have hρ01 : ∀ z, ρ z ∈ Icc (0 : ℝ) 1 := fun z => by
    rw [hρ]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hρlo : ∀ z, z ≤ (F 0).height / 3 → ρ z = 0 := fun z hz => by
    rw [hρ]
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)
  have hρhi : ∀ z, 2 * (F 0).height / 3 ≤ z → ρ z = 1 := fun z hz => by
    rw [hρ]
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ hh]
    linarith
  -- the shears
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ → ℝ × ℝ → ℝ,
      X = fun s p => (1 - ρ p.2) * χb (s, p.1) + ρ p.2 * χt (s, p.1) := ⟨_, rfl⟩
  have hX : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => X q.1 q.2 := by
    rw [hXdef]
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ρ q.2.2 := hρc.comp contDiff_snd.snd
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) :=
      contDiff_fst.prodMk contDiff_snd.fst
    exact ((contDiff_const.sub h1).mul (hχb.comp h2)).add (h1.mul (hχt.comp h2))
  have hs : ∀ s, IsXShear (X s) (F s).width := fun s => by
    rw [hXdef, hF.width_eq s 0]
    exact isXShear_lerp (hdb s) (hdt s) (hb0 s) (hbw s) (ht0 s) (htw s) hρc hρ01
  have hXlo : ∀ s x z, z ≤ (F 0).height / 3 → X s (x, z) = χb (s, x) := fun s x z hz => by
    rw [hXdef]
    show (1 - ρ z) * χb (s, x) + ρ z * χt (s, x) = χb (s, x)
    rw [hρlo z hz]
    ring
  have hXhi : ∀ s x z, 2 * (F 0).height / 3 ≤ z → X s (x, z) = χt (s, x) := fun s x z hz => by
    rw [hXdef]
    show (1 - ρ z) * χb (s, x) + ρ z * χt (s, x) = χt (s, x)
    rw [hρhi z hz]
    ring
  refine ⟨X, hX, hs, fun s x z hz => ?_, fun s x z hz => ?_, fun p => ?_, fun e s => ?_⟩
  · rw [hXlo s x z hz, hXlo s x 0 (by linarith)]
  · rw [hXhi s x z hz, hXhi s x _ (by linarith)]
  · rw [hXdef]
    show (1 - ρ p.2) * χb (1, p.1) + ρ p.2 * χt (1, p.1) = p.1
    rw [hb1, ht1]
    ring
  · -- the sheared end points do not move
    obtain ⟨-, -, hy, -⟩ := (F s).endPoint_mem_endLines e
    obtain ⟨-, -, hy1, -⟩ := (F 1).endPoint_mem_endLines e
    by_cases htop : (F 0).IsTopEnd e
    · have hz : ((F s).endPoint e).2.2 = (F 0).height :=
        ((hF.isTopEnd_iff e s).2 htop).trans (hF.height_eq s 0)
      have hz1 : ((F 1).endPoint e).2.2 = (F 0).height :=
        ((hF.isTopEnd_iff e 1).2 htop).trans (hF.height_eq 1 0)
      refine Prod.ext ?_ (Prod.ext (hy.trans hy1.symm) (hz.trans hz1.symm))
      show X s (((F s).endPoint e).1, ((F s).endPoint e).2.2) = ((F 1).endPoint e).1
      rw [hz, hXhi s _ _ (by linarith)]
      exact hpt e (by simpa using htop) s
    · have hz : ((F s).endPoint e).2.2 = 0 :=
        ((F s).not_isTopEnd_iff e).1 fun h => htop ((hF.isTopEnd_iff e s).1 h)
      have hz1 : ((F 1).endPoint e).2.2 = 0 :=
        ((F 1).not_isTopEnd_iff e).1 fun h => htop ((hF.isTopEnd_iff e 1).1 h)
      refine Prod.ext ?_ (Prod.ext (hy.trans hy1.symm) (hz.trans hz1.symm))
      show X s (((F s).endPoint e).1, ((F s).endPoint e).2.2) = ((F 1).endPoint e).1
      rw [hz, hXlo s _ _ (by linarith)]
      exact hpb e (by simpa using htop) s

/-- **A family with moving end points becomes a family with fixed end points after shearing.**
For a smooth family `F` of tangles there is a horizontal shear of their box, constant in the
height near the bottom and near the top face, that carries `F 0` to a tangle that is fixed-end
isotopic to `F 1`. -/
theorem IsSmoothFamily.exists_xShear_fixedEndIsotopic {F : ℝ → TangleB a c}
    (hF : IsSmoothFamily F) :
    ∃ (χ : ℝ × ℝ → ℝ) (hχ : IsXShear χ (F 0).width),
      (∀ x z, z ≤ (F 0).height / 3 → χ (x, z) = χ (x, 0)) ∧
      (∀ x z, 2 * (F 0).height / 3 ≤ z → χ (x, z) = χ (x, (F 0).height)) ∧
      ((F 0).xShear χ hχ).FixedEndIsotopic (F 1) := by
  obtain ⟨X, hX, hs, hlo, hhi, hX1, hend⟩ := hF.exists_xShear_family
  refine ⟨X 0, hs 0, hlo 0, hhi 0, fun s => (F s).xShear (X s) (hs s),
    hF.xShear hX hs, HasFixedEnds.of_forall (fun s i => ?_) (fun s i => ?_), IsReparam.refl _, ?_⟩
  · exact (hend (i, false) s).trans (hend (i, false) 0).symm
  · exact (hend (i, true) s).trans (hend (i, true) 0).symm
  · have hid : ∀ p : ℝ × ℝ × ℝ, xShearMap (X 1) p = p := fun p => Prod.ext (hX1 _) rfl
    exact isReparam_of_eqOn rfl rfl (fun i t _ => (hid _).symm) (fun j t => (hid _).symm)

/-- Tangles in one box that are isotopic with free ends are joined, up to changes of
parametrisation, by a smooth family of tangles: no rescaling is needed. -/
theorem FreeEndIsotopic.exists_isSmoothFamily {S S' : TangleB a c} (h : S.FreeEndIsotopic S')
    (hw : S.width = S'.width) (hh : S.height = S'.height) :
    ∃ F : ℝ → TangleB a c, IsSmoothFamily F ∧ S.IsReparam (F 0) ∧ (F 1).IsReparam S' := by
  obtain ⟨R, ⟨f, g, hr⟩, F, hF, h0, h1⟩ := h
  have hRw : R.width = S.width := by
    rw [h0.width_eq, hF.width_eq 0 1, h1.width_eq, hw]
  have hRh : R.height = S.height := by
    rw [h0.height_eq, hF.height_eq 0 1, h1.height_eq, hh]
  have hf := hr.diffeo_fst
  -- the rescaling of the width is a horizontal shear
  have hχ : IsXShear (fun p : ℝ × ℝ => f p.1) S.width :=
    ⟨hf.contDiff.comp contDiff_fst, fun _ => hf, fun _ => hr.fst_zero,
      fun _ => hr.fst_width.trans hRw⟩
  obtain ⟨F₁, hF₁, h10, h11, -⟩ := S.exists_isSmoothFamily_xShear hχ
  -- the rescaling of the height keeps the end points
  have hz : ∀ p ∈ endLines S.width S.height, g p.2.2 = p.2.2 := by
    rintro p ⟨-, -, -, hp | hp⟩
    · rw [hp, hr.snd_zero]
    · rw [hp, hr.snd_height, hRh]
  have hfix : (S.xShear _ hχ).FixedEndIsotopic R := by
    refine IsRescalingVia.fixedEndIsotopic (f := fun x => x) (g := g)
      (IsRescalingVia.of_forall isIncrDiffeo_id hr.diffeo_snd rfl hRw.symm hr.snd_zero
        hr.snd_height (fun i t => hr.arc_eq i t) (fun j t => hr.circle_eq j t)) hRw hRh
      (fun i => ⟨?_, ?_⟩)
    · rw [hr.arc_eq i 0, hz _ (S.arc_zero_mem i)]
      rfl
    · rw [hr.arc_eq i 1, hz _ (S.arc_one_mem i)]
      rfl
  obtain ⟨F₂, hF₂, -, h20, h21⟩ := hfix
  obtain ⟨H₁, hH₁, hH₁0, hH₁1, -⟩ := hF₁.exists_concat hF₂ (h11.trans h20)
  obtain ⟨H, hH, hH0, hH1, -⟩ := hH₁.exists_concat hF ((hH₁1.trans h21).trans h0)
  refine ⟨H, hH, ?_, hH1.trans h1⟩
  rw [hH0, hH₁0]
  exact h10

/-- **Isotopy with free ends is fixed-end isotopy after a horizontal shear.**  If two tangles
in one box are isotopic with free ends, some horizontal shear of the box, constant in the
height near the bottom and near the top face, carries the first to a tangle that is fixed-end
isotopic to the second. -/
theorem FreeEndIsotopic.exists_xShear_fixedEndIsotopic {S S' : TangleB a c}
    (h : S.FreeEndIsotopic S') (hw : S.width = S'.width) (hh : S.height = S'.height) :
    ∃ (χ : ℝ × ℝ → ℝ) (hχ : IsXShear χ S.width),
      (∀ x z, z ≤ S.height / 3 → χ (x, z) = χ (x, 0)) ∧
      (∀ x z, 2 * S.height / 3 ≤ z → χ (x, z) = χ (x, S.height)) ∧
      (S.xShear χ hχ).FixedEndIsotopic S' := by
  obtain ⟨F, hF, h0, h1⟩ := h.exists_isSmoothFamily hw hh
  obtain ⟨χ, hχ, hlo, hhi, hfix⟩ := hF.exists_xShear_fixedEndIsotopic
  rw [← h0.width_eq] at hχ
  rw [← h0.height_eq] at hlo hhi
  exact ⟨χ, hχ, hlo, hhi,
    ((h0.xShear hχ _).fixedEndIsotopic.trans hfix).trans h1.fixedEndIsotopic⟩

end TangleB
