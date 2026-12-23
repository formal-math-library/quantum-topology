/-
Thin flat bands on the two strands of a crossing of a relative framed link.
-/
import Canon.Lemmas.Skein.Fibred.ThinBand
import Canon.Lemmas.Skein.RelFibred.Span.GermWindow
import Canon.Lemmas.Skein.RelFibred.Span.GoodParam

/-!
# Thin standard bands on standard cores of a relative framed link

Let `p : W → F` be a fibred map from an oriented three-manifold to a surface with boundary, with
a section `s`, and let `(b, a)` be a collared parametrisation of a relative framed link whose
centre lines are standard at a crossing in a fibre chart `φ`
(`Skein.RelFibred.IsStandardCoresOn`).  The link is joined by a chain of isotopies of bands to
one with the same centre lines and collars which along the two strands of the crossing is a pair
of thin flat strips of the chart and has no other point over a square about the crossing.  This
is the relative form of `Skein.Fibred.IsStandardCores.exists_thin_band`.

## Main definitions

* `Skein.RelFibred.collarTaper δ ε`: a width function for rectangles which is `1` near the two
  ends and `ε` between the collars of size `δ`.

## Main results

* `Skein.IsRelLinkParam.exists_window`: window surgery of a band of a relative framed link in a
  chart, as a chain of isotopies of bands; the relative form of
  `Skein.exists_isBandFamily_window`.
* `Skein.IsRelLinkParam.exists_strand`: the same along a strand run through at constant speed,
  for a strip lying over the plane.
* `Skein.IsRelLinkParam.exists_pos_forall_mem_of_proj_mem`: thin bands have no point over a
  closed set of the surface, away from given windows of the centre lines.
* `Skein.RelFibred.IsStandardCoresOn.exists_thin_band`: the thin standard band.

## Proof

A window surgery is a family of germs of relative framed links
(`Skein.RelFibred.exists_germ_window_family`), which one taper narrows to an isotopy of bands
(`Skein.exists_pos_forall_isRelLinkParamOn`); the taper is `1` near the ends, so the collars are
not touched.  The two strands are pieces of centre lines shorter than a period which, for a
rectangle, lie between the collars, because the collars lie over the zone and the square of the
chart does not; two surgeries make the bands flat thin strips along them.  The centre lines
away from the open windows of the strands have their shadows off the compact square, so by the
tube lemma this holds for thin bands about them, and the collars lie over the zone; one more
narrowing gives the statement.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred KRel

section Window

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {δ : ℝ}

/-! ### A taper which keeps the collars -/

/-- A width function for rectangles which is `1` on the two end intervals `[0, δ / 2]` and
`[1 - δ / 2, 1]` and `ε` on `[δ, 1 - δ]`: narrowing by it keeps the collars of size `δ / 2`. -/
def collarTaper (δ ε s : ℝ) : ℝ :=
  1 - (1 - ε) * (Real.smoothTransition ((2 * s - δ) / δ) *
    Real.smoothTransition ((2 * (1 - s) - δ) / δ))

/-- The width function `Skein.RelFibred.collarTaper δ ε` is `ε` on `[δ, 1 - δ]`. -/
theorem collarTaper_eq {δ ε s : ℝ} (hδ : 0 < δ) (h1 : δ ≤ s) (h2 : s ≤ 1 - δ) :
    collarTaper δ ε s = ε := by
  have e1 : Real.smoothTransition ((2 * s - δ) / δ) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
  have e2 : Real.smoothTransition ((2 * (1 - s) - δ) / δ) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
  rw [collarTaper, e1, e2]
  ring

/-- The width function `Skein.RelFibred.collarTaper δ ε` is `1` on `[0, δ / 2]` and on
`[1 - δ / 2, 1]`. -/
theorem collarTaper_eq_one {δ ε s : ℝ} (hδ : 0 < δ) (h : s ≤ δ / 2 ∨ 1 - δ / 2 ≤ s) :
    collarTaper δ ε s = 1 := by
  rcases h with h | h
  · have e1 : Real.smoothTransition ((2 * s - δ) / δ) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    rw [collarTaper, e1]
    ring
  · have e2 : Real.smoothTransition ((2 * (1 - s) - δ) / δ) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    rw [collarTaper, e2]
    ring

/-- The width `ε` with the width function `Skein.RelFibred.collarTaper δ ε` is a taper. -/
theorem isTaper_collarTaper {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsTaper ε (collarTaper δ ε) := by
  have hχ : ∀ s : ℝ, Real.smoothTransition ((2 * s - δ) / δ) *
      Real.smoothTransition ((2 * (1 - s) - δ) / δ) ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  refine ⟨hε, hε1, ?_, fun s _ => ?_, fun s _ => ?_, ?_, ?_⟩
  · exact contDiff_const.sub (contDiff_const.mul
      ((Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const δ)).mul
        (Real.smoothTransition.contDiff.comp
          (((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const).div_const
            δ))))
  · have := mul_le_mul_of_nonneg_left (hχ s).2 (sub_nonneg.2 hε1)
    unfold collarTaper
    linarith
  · have := mul_nonneg (sub_nonneg.2 hε1) (hχ s).1
    unfold collarTaper
    linarith
  · exact collarTaper_eq_one hδ (Or.inl (by linarith))
  · exact collarTaper_eq_one hδ (Or.inr (by linarith))

/-! ### Window surgery of a relative framed link -/

omit [T2Space W] [IsManifold I ∞ W] in
/-- A curve of a system of closed curves and arcs is a closed curve or an arc. -/
theorem exists_eq_castAdd_or_natAdd (x : Fin (n + m)) :
    (∃ i : Fin n, x = Fin.castAdd m i) ∨ ∃ j : Fin m, x = Fin.natAdd n j :=
  Fin.addCases (motive := fun x => (∃ i : Fin n, x = Fin.castAdd m i) ∨
    ∃ j : Fin m, x = Fin.natAdd n j) (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) x

/-- **Window surgery of a band of a relative framed link in a chart.**  Let `(b, a)` parametrise
a relative framed link, `ψ : ℝ³ → W` an injective local diffeomorphism and `S : ℝ × ℝ → ℝ³` a
smooth map such that `ψ ∘ S` is a band germ on the centre line of the curve `x₀` along a window
`α ≤ τ ≤ β` shorter than a period, which for a rectangle lies between the collars of size `δ`.
Then the link is joined by a chain of isotopies of bands to one parametrised by `(b', a')` with
the same centre lines such that, for some width `0 < ε ≤ 1`, the band of `x₀` is the thinned
germ `(τ, t) ↦ ψ (S (τ, ε t))` along the inner window `α' ≤ τ ≤ β'`, and away from the window
the bands are the old ones narrowed: the closed bands to the width `ε`, the rectangles by the
taper `Skein.RelFibred.collarTaper δ ε`, which keeps the collars of size `δ / 2`. -/
theorem _root_.Skein.IsRelLinkParam.exists_window (hp : IsRelLinkParam I N ξ b a) (hδ : 0 < δ)
    (x₀ : Fin (n + m)) {ψ : EuclideanSpace ℝ (Fin 3) → W}
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (hinj : Function.Injective ψ)
    {α α' β' β : ℝ} (hα : α < α') (hαβ : α' ≤ β') (hβ : β' < β) (hlt : β - α < 1)
    (harc : relPer n m x₀ = false → δ < α ∧ β < 1 - δ)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ S)
    (hcore : ∀ τ ∈ Icc α β, ψ (S (τ, 0)) = relGerm b a x₀ (τ, 0))
    (hSinj : ∀ τ ∈ Icc α β, Function.Injective (fderiv ℝ S (τ, 0))) :
    ∃ (b' : Fin n → ℝ × ℝ → W) (a' : Fin m → ℝ × ℝ → W) (ε : ℝ), 0 < ε ∧ ε ≤ 1 ∧
      IsRelLinkParam I N ξ b' a' ∧
      Relation.EqvGen (Directed.RelBandIsotopic I N ξ) (bandSet b ∪ arcSet a)
        (bandSet b' ∪ arcSet a') ∧
      (∀ x τ, relGerm b' a' x (τ, 0) = relGerm b a x (τ, 0)) ∧
      (∀ τ ∈ Icc α' β', ∀ t ∈ Icc (-1 : ℝ) 1, relGerm b' a' x₀ (τ, t) = ψ (S (τ, ε * t))) ∧
      (∀ i τ, (Fin.castAdd m i ≠ x₀ ∨ ∀ z : ℤ, τ + (z : ℝ) ∉ Ioo α β) →
        ∀ t ∈ Icc (-1 : ℝ) 1, b' i (τ, t) = b i (τ, ε * t)) ∧
      ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, (Fin.natAdd n j ≠ x₀ ∨ σ ∉ Ioo α β) →
        ∀ t ∈ Icc (-1 : ℝ) 1, a' j (σ, t) = a j (σ, collarTaper δ ε σ * t) := by
  obtain ⟨B, A, ε₁, hε₁, hBsm, hAsm, hgerm, hB0, hA0, hcoreBA, hwin, hoff⟩ :=
    exists_germ_window_family hδ ((hp.isRelLinkParamOn δ).mono zero_le_one) x₀ hψ hinj hα hαβ hβ
      hlt harc hS hcore hSinj
  obtain ⟨ε₀, hε₀, hon⟩ := exists_pos_forall_isRelLinkParamOn hBsm hAsm hδ fun u _ => hgerm u
  set ε : ℝ := min (min ε₀ ε₁) 1 with hε
  have hεpos : 0 < ε := lt_min (lt_min hε₀ hε₁) one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hεε₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have ht : IsTaper ε (collarTaper δ ε) := isTaper_collarTaper hδ hεpos hε1
  have hwt : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      collarTaper δ ε σ * t ∈ Icc (-1 : ℝ) 1 := by
    intro σ hσ t ht'
    refine abs_le.1 ?_
    rw [abs_mul, abs_of_pos (ht.width_pos σ hσ)]
    exact (mul_le_of_le_one_right (ht.width_pos σ hσ).le (abs_le.2 ht')).trans
      (ht.width_le_one σ hσ)
  have hεt : ∀ t ∈ Icc (-1 : ℝ) 1, |ε * t| ≤ ε := by
    intro t ht'
    rw [abs_mul, abs_of_pos hεpos]
    exact mul_le_of_le_one_right hεpos.le (abs_le.2 ht')
  -- the family of the narrowed germs
  have hfam : IsRelFamily I N ξ (fun u => thinBand ε (B u))
      fun u => narrowArc (fun _ => collarTaper δ ε) (A u) := by
    refine ⟨fun i => ?_, fun j => ?_, fun u hu => ?_⟩
    · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((q.1, (q.2.1, ε * q.2.2)) : ℝ × ℝ × ℝ) :=
        contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_const.mul contDiff_snd.snd))
      have h2 : (fun q : ℝ × ℝ × ℝ => thinBand ε (B q.1) i q.2) =
          (fun q : ℝ × ℝ × ℝ => B q.1 i q.2) ∘
            fun q : ℝ × ℝ × ℝ => ((q.1, (q.2.1, ε * q.2.2)) : ℝ × ℝ × ℝ) := by
        funext q
        simp [thinBand, widthAffine]
      rw [h2]
      exact (hBsm i).comp h1.contMDiff
    · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
          ((q.1, (q.2.1, collarTaper δ ε q.2.1 * q.2.2)) : ℝ × ℝ × ℝ) :=
        contDiff_fst.prodMk (contDiff_snd.fst.prodMk
          ((ht.contDiff.comp contDiff_snd.fst).mul contDiff_snd.snd))
      have h2 : MapsTo (fun q : ℝ × ℝ × ℝ =>
          ((q.1, (q.2.1, collarTaper δ ε q.2.1 * q.2.2)) : ℝ × ℝ × ℝ))
          (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
          (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
        rintro ⟨u, s, t⟩ ⟨-, hs, ht'⟩
        exact ⟨mem_univ _, hs, hwt s hs t ht'⟩
      exact (hAsm j).comp h1.contMDiff.contMDiffOn h2
    · refine (hon u hu).isRelLinkParam_narrow ht hεε₀ fun σ _ h1 h2 => ?_
      rw [collarTaper_eq hδ h1.le h2.le]
      exact hεε₀
  have hp1 : IsRelLinkParam I N ξ (thinBand ε (B 1))
      (narrowArc (fun _ => collarTaper δ ε) (A 1)) := hfam.2.2 1 ⟨zero_le_one, le_rfl⟩
  have e0 := hp.relBandIsotopic_narrow ht.pos ht.le_one (w := fun _ => collarTaper δ ε)
    (fun _ => ht.contDiff) (fun _ => ht.width_pos) (fun _ => ht.width_le_one)
    fun _ => ⟨ht.width_zero, ht.width_one⟩
  have e1 := hfam.relBandIsotopic
  rw [hB0, hA0] at e1
  refine ⟨thinBand ε (B 1), narrowArc (fun _ => collarTaper δ ε) (A 1), ε, hεpos, hε1, hp1,
    (Relation.EqvGen.rel _ _ e0).trans _ _ _ (Relation.EqvGen.rel _ _ e1), fun x τ => ?_,
    fun τ hτ t ht' => ?_, fun i τ h t ht' => ?_, fun j σ hσ h t ht' => ?_⟩
  · rw [← hcoreBA 1 x τ]
    rcases exists_eq_castAdd_or_natAdd x with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [relGerm_castAdd, relGerm_castAdd, thinBand_apply, mul_zero]
    · rw [relGerm_natAdd, relGerm_natAdd, narrowArc_apply, mul_zero]
  · rcases exists_eq_castAdd_or_natAdd x₀ with ⟨i₀, rfl⟩ | ⟨j₀, rfl⟩
    · rw [relGerm_castAdd, thinBand_apply, ← hwin τ hτ (ε * t) ((hεt t ht').trans hεε₁),
        relGerm_castAdd]
    · obtain ⟨h1, h2⟩ := harc (relPer_natAdd j₀)
      rw [relGerm_natAdd, narrowArc_apply,
        collarTaper_eq hδ (by linarith [hτ.1]) (by linarith [hτ.2]),
        ← hwin τ hτ (ε * t) ((hεt t ht').trans hεε₁), relGerm_natAdd]
  · have h1 := hoff 1 (Fin.castAdd m i) τ (ε * t) h
    rw [relGerm_castAdd, relGerm_castAdd] at h1
    rw [thinBand_apply, h1]
  · have h' : Fin.natAdd n j ≠ x₀ ∨ ∀ z : ℤ, σ + (z : ℝ) ∉ Ioo α β := by
      by_cases hx : Fin.natAdd n j = x₀
      · refine Or.inr fun z hz => ?_
        obtain ⟨h1, h2⟩ := harc (hx ▸ relPer_natAdd j)
        have hz0 : z = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt0 | hgt0
          · have : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt0
            linarith [hz.1, hσ.2]
          · have : (1 : ℝ) ≤ z := by exact_mod_cast Int.add_one_le_of_lt hgt0
            linarith [hz.2, hσ.1]
        rw [hz0, Int.cast_zero, add_zero] at hz
        exact (h.resolve_left (not_not.2 hx)) hz
      · exact Or.inl hx
    have h1 := hoff 1 (Fin.natAdd n j) σ (collarTaper δ ε σ * t) h'
    rw [relGerm_natAdd, relGerm_natAdd] at h1
    rw [narrowArc_apply, h1]

/-- **Window surgery along a strand of a relative framed link read in a chart.**  Let `(b, a)`
parametrise a relative framed link, `ψ : ℝ³ → W` an injective local diffeomorphism, and
`G : ℝ × ℝ → ℝ³` a smooth strip lying over the plane, `P (G (x, s)) = (x, e s)` for a linear map
`P` and a number `e ≠ 0`, such that `ψ ∘ G` has the centre line `x ↦ relGerm b a x₀ (t₀ + c₀ x, 0)`
for `-4 ≤ x ≤ 4`: a piece of the centre line of the curve `x₀`, shorter than a period, which
for a rectangle lies between the collars of size `δ`.  Then the link is joined by a chain of
isotopies of bands to one parametrised by `(b', a')` with the same centre lines such that, for
some width `0 < ε ≤ 1`, the band of `x₀` is the thinned strip `(x, t) ↦ ψ (G (x, ε t))` for
`-7/2 ≤ x ≤ 7/2`, and away from the piece the bands are the old ones narrowed: the closed bands
to the width `ε`, the rectangles by the taper `Skein.RelFibred.collarTaper δ ε`. -/
theorem _root_.Skein.IsRelLinkParam.exists_strand (hp : IsRelLinkParam I N ξ b a) (hδ : 0 < δ)
    (x₀ : Fin (n + m)) {ψ : EuclideanSpace ℝ (Fin 3) → W}
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (hinj : Function.Injective ψ)
    {t₀ c₀ : ℝ} (hc₀ : c₀ ≠ 0) (hlt : 8 * |c₀| < 1)
    (harc : relPer n m x₀ = false → δ < t₀ - 4 * |c₀| ∧ t₀ + 4 * |c₀| < 1 - δ)
    {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hG : ContDiff ℝ ∞ G)
    (hcore : ∀ x ∈ Icc (-4 : ℝ) 4, ψ (G (x, 0)) = relGerm b a x₀ (t₀ + c₀ * x, 0))
    (P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ) {e : ℝ} (he : e ≠ 0)
    (hP : ∀ x s, P (G (x, s)) = (x, e * s)) :
    ∃ (b' : Fin n → ℝ × ℝ → W) (a' : Fin m → ℝ × ℝ → W) (ε : ℝ), 0 < ε ∧ ε ≤ 1 ∧
      IsRelLinkParam I N ξ b' a' ∧
      Relation.EqvGen (Directed.RelBandIsotopic I N ξ) (bandSet b ∪ arcSet a)
        (bandSet b' ∪ arcSet a') ∧
      (∀ x τ, relGerm b' a' x (τ, 0) = relGerm b a x (τ, 0)) ∧
      (∀ x ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-1 : ℝ) 1,
        relGerm b' a' x₀ (t₀ + c₀ * x, t) = ψ (G (x, ε * t))) ∧
      (∀ i τ, (Fin.castAdd m i ≠ x₀ ∨
          ∀ z : ℤ, ∀ x ∈ Ioo (-4 : ℝ) 4, τ + (z : ℝ) ≠ t₀ + c₀ * x) →
        ∀ t ∈ Icc (-1 : ℝ) 1, b' i (τ, t) = b i (τ, ε * t)) ∧
      ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1,
        (Fin.natAdd n j ≠ x₀ ∨ ∀ x ∈ Ioo (-4 : ℝ) 4, σ ≠ t₀ + c₀ * x) →
        ∀ t ∈ Icc (-1 : ℝ) 1, a' j (σ, t) = a j (σ, collarTaper δ ε σ * t) := by
  have hc : 0 < |c₀| := abs_pos.2 hc₀
  have hmul : ∀ τ : ℝ, c₀ * ((τ - t₀) / c₀) = τ - t₀ := fun τ => mul_div_cancel₀ _ hc₀
  have hS : ContDiff ℝ ∞ fun z : ℝ × ℝ => G ((z.1 - t₀) / c₀, z.2) :=
    hG.comp (by fun_prop : ContDiff ℝ ∞ fun z : ℝ × ℝ => ((z.1 - t₀) / c₀, z.2))
  have hSinj : ∀ z : ℝ × ℝ,
      Function.Injective (fderiv ℝ (fun z : ℝ × ℝ => G ((z.1 - t₀) / c₀, z.2)) z) := by
    intro z
    refine injective_fderiv_of_comp_eq (P := fun v => P v + (t₀ / c₀, 0))
      (L := (c₀⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (hS.differentiable (by simp) z) (P.differentiableAt.add_const _) (fun v w hvw => ?_)
      fun y => ?_
    · have h5 : c₀⁻¹ * v.1 = c₀⁻¹ * w.1 ∧ e * v.2 = e * w.2 := by
        simpa [Prod.ext_iff] using hvw
      exact Prod.ext (mul_left_cancel₀ (inv_ne_zero hc₀) h5.1) (mul_left_cancel₀ he h5.2)
    · rw [hP]
      simp only [Prod.mk_add_mk, add_zero, ContinuousLinearMap.prod_apply, _root_.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk.injEq,
        and_true]
      field_simp
      ring
  have hmem : ∀ τ ∈ Icc (t₀ - 4 * |c₀|) (t₀ + 4 * |c₀|), (τ - t₀) / c₀ ∈ Icc (-4 : ℝ) 4 := by
    intro τ hτ
    have h1 : |(τ - t₀) / c₀| ≤ 4 := by
      rw [abs_div, div_le_iff₀ hc]
      exact abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    exact ⟨(abs_le.1 h1).1, (abs_le.1 h1).2⟩
  have hwinmem : ∀ {z : ℝ}, z ∈ Ioo (t₀ - 4 * |c₀|) (t₀ + 4 * |c₀|) →
      (z - t₀) / c₀ ∈ Ioo (-4 : ℝ) 4 := by
    intro z hz
    have h1 : |(z - t₀) / c₀| < 4 := by
      rw [abs_div, div_lt_iff₀ hc]
      exact abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact ⟨(abs_lt.1 h1).1, (abs_lt.1 h1).2⟩
  obtain ⟨b', a', ε, hε, hε1, hp', hiso, hcore', hwin, hoffb, hoffa⟩ :=
    hp.exists_window hδ x₀ hψ hinj (α := t₀ - 4 * |c₀|) (α' := t₀ - 7 / 2 * |c₀|)
      (β' := t₀ + 7 / 2 * |c₀|) (β := t₀ + 4 * |c₀|) (by linarith) (by linarith) (by linarith)
      (by linarith) harc hS
      (fun τ hτ => by
        have h1 := hcore _ (hmem τ hτ)
        rw [hmul τ, add_sub_cancel] at h1
        exact h1)
      fun τ _ => hSinj _
  refine ⟨b', a', ε, hε, hε1, hp', hiso, hcore', fun x hx t ht => ?_, fun i τ h t ht => ?_,
    fun j σ hσ h t ht => ?_⟩
  · have h1 : |c₀ * x| ≤ 7 / 2 * |c₀| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨hx.1, hx.2⟩) hc.le
    have h2 := hwin (t₀ + c₀ * x)
      ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩ t ht
    rw [h2]
    simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hc₀]
  · refine hoffb i τ ?_ t ht
    rcases h with h | h
    · exact Or.inl h
    · refine Or.inr fun z hz => ?_
      refine h z ((τ + z - t₀) / c₀) (hwinmem hz) ?_
      rw [hmul]
      ring
  · refine hoffa j σ hσ ?_ t ht
    rcases h with h | h
    · exact Or.inl h
    · refine Or.inr fun hz => ?_
      refine h ((σ - t₀) / c₀) (hwinmem hz) ?_
      rw [hmul]
      ring

/-! ### Thin bands away from windows of the centre lines -/

/-- A compact set of points of the line `r = 0` of the plane off a closed set has a
neighbourhood `|r| ≤ w` off it. -/
theorem exists_pos_forall_notMem_of_isCompact {K : Set ℝ} (hK : IsCompact K) {C : Set (ℝ × ℝ)}
    (hC : IsClosed C) (h : ∀ σ ∈ K, ((σ, 0) : ℝ × ℝ) ∉ C) :
    ∃ w : ℝ, 0 < w ∧ ∀ σ ∈ K, ∀ r : ℝ, |r| ≤ w → ((σ, r) : ℝ × ℝ) ∉ C := by
  have hsub : K ×ˢ ({0} : Set ℝ) ⊆ Cᶜ := by
    rintro ⟨σ, r⟩ ⟨hσ, hr⟩
    have hr0 : r = 0 := hr
    subst hr0
    exact h σ hσ
  obtain ⟨u, v, -, hv, hKu, h0v, huv⟩ :=
    generalized_tube_lemma hK isCompact_singleton hC.isOpen_compl hsub
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨η / 2, by positivity, fun σ hσ r hr => ?_⟩
  have hr' : r ∈ v := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith)
  exact huv (Set.mk_mem_prod (hKu hσ) hr')

/-- **Thin bands stay off a closed set of the surface, away from windows of the centre
lines.**  Let `(b, a)` parametrise a relative framed link, `p` a continuous map to a space `F`,
`Q` a closed subset of `F` and `U x` open sets of parameters, invariant under the translations
by integers, which contain every parameter of the centre line of the curve `x` whose point lies
over `Q`.  Then there is a width `w > 0` such that every point `relGerm b a x (σ, r)` with
`|r| ≤ w` which lies over `Q` has its parameter `σ` in `U x`. -/
theorem _root_.Skein.IsRelLinkParam.exists_pos_forall_mem_of_proj_mem {F : Type*}
    [TopologicalSpace F] (h : IsRelLinkParam I N ξ b a) {p : W → F} (hpc : Continuous p)
    {Q : Set F} (hQ : IsClosed Q) {U : Fin (n + m) → Set ℝ} (hU : ∀ x, IsOpen (U x))
    (hUper : ∀ x σ (z : ℤ), σ ∈ U x → σ + (z : ℝ) ∈ U x)
    (hcore : ∀ x, ∀ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) ∈ Q → σ ∈ U x) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ ∀ x, ∀ σ ∈ window (relPer n m) x, ∀ r : ℝ, |r| ≤ w →
      p (relGerm b a x (σ, r)) ∈ Q → σ ∈ U x := by
  have key : ∀ x : Fin (n + m), ∃ w : ℝ, 0 < w ∧ ∀ σ ∈ window (relPer n m) x, ∀ r : ℝ,
      |r| ≤ w → |r| ≤ 1 → p (relGerm b a x (σ, r)) ∈ Q → σ ∈ U x := by
    intro x
    have hK : IsCompact (Icc (0 : ℝ) 1 \ U x) := isCompact_Icc.diff (hU x)
    rcases exists_eq_castAdd_or_natAdd x with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · have hcont : Continuous fun z : ℝ × ℝ => p (b i z) := hpc.comp (h.1.1 i).continuous
      obtain ⟨w, hw, hwK⟩ := exists_pos_forall_notMem_of_isCompact hK (hQ.preimage hcont)
        fun σ hσ hq => hσ.2 (hcore _ σ (by
          rw [window_eq_univ (relPer_castAdd i)]
          exact mem_univ _) (by
          rw [relGerm_castAdd]
          exact hq))
      refine ⟨w, hw, fun σ _ r hr _ hq => ?_⟩
      by_contra hσU
      have hfr : Int.fract σ ∈ Icc (0 : ℝ) 1 \ U (Fin.castAdd m i) := by
        refine ⟨⟨Int.fract_nonneg σ, (Int.fract_lt_one σ).le⟩, fun h' => hσU ?_⟩
        have h1 := hUper _ (Int.fract σ) ⌊σ⌋ h'
        rwa [Int.fract_add_floor] at h1
      refine hwK _ hfr r hr ?_
      change p (b i (Int.fract σ, r)) ∈ Q
      have h3 := apply_add_int_of_periodic (h.1.2.1 i) ⌊σ⌋ (Int.fract σ) r
      rw [Int.fract_add_floor] at h3
      rw [relGerm_castAdd] at hq
      rw [← h3]
      exact hq
    · have hcont : ContinuousOn (fun z : ℝ × ℝ => p (a j z))
          (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
        hpc.comp_continuousOn (h.2.2.1 j).continuousOn
      have hC : IsClosed ((Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩
          (fun z : ℝ × ℝ => p (a j z)) ⁻¹' Q) :=
        hcont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hQ
      obtain ⟨w, hw, hwK⟩ := exists_pos_forall_notMem_of_isCompact hK hC
        fun σ hσ hq => hσ.2 (hcore _ σ (by
          rw [window_eq_Icc (relPer_natAdd j)]
          exact hσ.1) (by
          rw [relGerm_natAdd]
          exact hq.2))
      refine ⟨w, hw, fun σ hσ r hr hr1 hq => ?_⟩
      rw [window_eq_Icc (relPer_natAdd j)] at hσ
      by_contra hσU
      rw [relGerm_natAdd] at hq
      exact hwK σ ⟨hσ, hσU⟩ r hr ⟨⟨hσ, abs_le.1 hr1⟩, hq⟩
  choose wx hwx hwxU using key
  refine ⟨Finset.univ.inf' ⟨none, Finset.mem_univ _⟩
    (fun x : Option (Fin (n + m)) => x.elim 1 wx), (Finset.lt_inf'_iff _).2 fun x _ => ?_,
    Finset.inf'_le (fun x : Option (Fin (n + m)) => x.elim 1 wx) (Finset.mem_univ none),
    fun x σ hσ r hr hq => ?_⟩
  · cases x with
    | none => exact one_pos
    | some x => exact hwx x
  · exact hwxU x σ hσ r
      (hr.trans (Finset.inf'_le (fun x : Option (Fin (n + m)) => x.elim 1 wx)
        (Finset.mem_univ (some x))))
      (hr.trans (Finset.inf'_le (fun x : Option (Fin (n + m)) => x.elim 1 wx)
        (Finset.mem_univ none))) hq

end Window

/-! ### The thin standard band -/

section Crossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] {o : Manifold.Orientation I W} {p : W → F}
  {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {δ : ℝ}

/-- **Thin flat bands on standard cores.**  Let `(b, a)` be a collared parametrisation of a
relative framed link whose centre lines are standard at a crossing in the fibre chart `φ`, the
square `|x| ≤ 4`, `|y| ≤ 4` of the chart lying off the zone of the collars.  For all signs `e₁`,
`e₂` the link is joined by a chain of isotopies of bands to one with a collared parametrisation
`(b', a')` with the same centre lines which over the windows `|x| ≤ 7/2`, `|y| ≤ 7/2` of the two
strands is given by the flat strips `φ (x, e₁ κ₁ t, hill x)` and `φ (e₂ κ₂ t, y, -hill y)`,
`|t| ≤ 1`, of half-widths `κ₁, κ₂ ≤ 1/4`, and whose points with shadow over the square
`|x| ≤ 13/4`, `|y| ≤ 13/4` of the chart all lie on these two strips. -/
theorem IsStandardCoresOn.exists_thin_band (hpc : Continuous p) (hps : ∀ y, p (s y) = y)
    (hst : IsStandardEnds s ξ χ)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 3) → W}
    {x₁ x₂ : Fin (n + m)} {t₁ c₁ t₂ c₂ : ℝ}
    (hstd : IsStandardCoresOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) e φ
      x₁ x₂ t₁ c₁ t₂ c₂)
    (h : IsRelLinkParam I univ ξ b a) (hcol : IsCollared s χ δ a)
    (hzone : ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 4 → |q 1| ≤ 4 → p (φ q) ∉ zone χ δ)
    {e₁ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1) :
    ∃ (b' : Fin n → ℝ × ℝ → W) (a' : Fin m → ℝ × ℝ → W) (δ' κ₁ κ₂ : ℝ), δ' ≤ δ ∧
      IsRelLinkParam I univ ξ b' a' ∧ IsCollared s χ δ' a' ∧
      Relation.EqvGen (Directed.RelBandIsotopic I univ ξ) (bandSet b ∪ arcSet a)
        (bandSet b' ∪ arcSet a') ∧
      (∀ x, ∀ σ ∈ window (relPer n m) x, relGerm b' a' x (σ, 0) = relGerm b a x (σ, 0)) ∧
      0 < κ₁ ∧ κ₁ ≤ 1 / 4 ∧ 0 < κ₂ ∧ κ₂ ≤ 1 / 4 ∧
      (∀ x ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-1 : ℝ) 1,
        relGerm b' a' x₁ (t₁ + c₁ * x, t) = φ !₂[x, e₁ * κ₁ * t, hill x]) ∧
      (∀ y ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-1 : ℝ) 1,
        relGerm b' a' x₂ (t₂ + c₂ * y, t) = φ !₂[e₂ * κ₂ * t, y, -hill y]) ∧
      ∀ z ∈ bandSet b' ∪ arcSet a', ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 13 / 4 →
        |q 1| ≤ 13 / 4 → p z = p (φ q) →
        (∃ x ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ t ∈ Icc (-1 : ℝ) 1,
          z = φ !₂[x, e₁ * κ₁ * t, hill x]) ∨
        ∃ y ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ t ∈ Icc (-1 : ℝ) 1,
          z = φ !₂[e₂ * κ₂ * t, y, -hill y] := by
  have hchart := hstd.chart
  have hloc := hchart.isLocalDiffeomorph
  have hba : IsRelBandGerm I s χ δ b a := h.isRelBandGerm hst hcol
  obtain ⟨hδ, hδ2, hcoll⟩ := hcol
  have hδ4 : 0 < δ / 4 := by positivity
  have he₁0 : e₁ ≠ 0 := by
    rintro rfl
    simp at he₁
  have he₂0 : e₂ ≠ 0 := by
    rintro rfl
    simp at he₂
  have hover : ∀ x ∈ Icc (-4 : ℝ) 4, relGerm b a x₁ (t₁ + c₁ * x, 0) = φ !₂[x, 0, hill x] :=
    fun x hx => (hstd.strand_over x hx).2
  have hunder : ∀ y ∈ Icc (-4 : ℝ) 4, relGerm b a x₂ (t₂ + c₂ * y, 0) = φ !₂[0, y, -hill y] :=
    fun y hy => (hstd.strand_under y hy).2
  have hcolumn : ∀ x, ∀ σ ∈ window (relPer n m) x, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 4 →
      |q 1| ≤ 4 → p (relGerm b a x (σ, 0)) = p (φ q) →
      (q 1 = 0 ∧ relGerm b a x (σ, 0) = φ !₂[q 0, 0, hill (q 0)]) ∨
        (q 0 = 0 ∧ relGerm b a x (σ, 0) = φ !₂[0, q 1, -hill (q 1)]) := hstd.column
  -- the two strands are disjoint
  have hne : ∀ x y : ℝ, φ !₂[x, 0, hill x] ≠ φ !₂[0, y, -hill y] := by
    intro x y h'
    have h'' := hchart.injective h'
    have h0 : x = 0 := by simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h''
    have h1 : 0 = y := by simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h''
    have h2 : hill x = -hill y := by
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h''
    rw [h0, ← h1, hill_zero] at h2
    linarith
  -- the collars lie over the zone
  have hcolzone : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, σ ≤ δ ∨ 1 - δ ≤ σ → ∀ t ∈ Icc (-1 : ℝ) 1,
      p (a j (σ, t)) ∈ zone χ δ := by
    intro j σ hσ hσ' t ht
    obtain ⟨i, i', hii⟩ := hcoll j
    rcases hσ' with h1 | h1
    · rw [(hii σ ⟨hσ.1, h1⟩ t ht).1, proj_collarBand hps]
      exact symm_halfPoint_mem_zone i hσ.1 h1 (by
        rw [abs_neg]
        exact abs_le.2 ht)
    · have h2 := (hii (1 - σ) ⟨by linarith [hσ.2], by linarith⟩ t ht).2
      rw [sub_sub_cancel] at h2
      rw [h2, proj_collarBand hps]
      exact symm_halfPoint_mem_zone i' (by linarith [hσ.2]) (by linarith) (abs_le.2 ht)
  -- the strands of the rectangles lie between the collars
  have hbetween : ∀ {x₀ : Fin (n + m)} {τ : ℝ} {q : EuclideanSpace ℝ (Fin 3)},
      relPer n m x₀ = false → τ ∈ window (relPer n m) x₀ → |q 0| ≤ 4 → |q 1| ≤ 4 →
      relGerm b a x₀ (τ, 0) = φ q → δ < τ ∧ τ < 1 - δ := by
    intro x₀ τ q hx₀ hτ h0 h1 hq
    rcases exists_eq_castAdd_or_natAdd x₀ with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [relPer_castAdd] at hx₀
      exact absurd hx₀ (by simp)
    · rw [window_eq_Icc (relPer_natAdd j)] at hτ
      rw [relGerm_natAdd] at hq
      by_contra hcon
      have hor : τ ≤ δ ∨ 1 - δ ≤ τ := by
        by_contra hn
        exact hcon ⟨lt_of_not_ge fun h' => hn (Or.inl h'), lt_of_not_ge fun h' => hn (Or.inr h')⟩
      have h2 := hcolzone j τ hτ hor 0 ⟨by norm_num, by norm_num⟩
      rw [hq] at h2
      exact hzone q h0 h1 h2
  have hstrand₁ : relPer n m x₁ = false → ∀ x ∈ Icc (-4 : ℝ) 4,
      δ < t₁ + c₁ * x ∧ t₁ + c₁ * x < 1 - δ := fun hx₁ x hx =>
    hbetween hx₁ (hstd.strand_over x hx).1 (by simpa using abs_le.2 ⟨hx.1, hx.2⟩) (by simp)
      (hover x hx)
  have hstrand₂ : relPer n m x₂ = false → ∀ y ∈ Icc (-4 : ℝ) 4,
      δ < t₂ + c₂ * y ∧ t₂ + c₂ * y < 1 - δ := fun hx₂ y hy =>
    hbetween hx₂ (hstd.strand_under y hy).1 (by simp) (by simpa using abs_le.2 ⟨hy.1, hy.2⟩)
      (hunder y hy)
  have hends : ∀ {t₀ c₀ : ℝ}, (∀ x ∈ Icc (-4 : ℝ) 4, δ < t₀ + c₀ * x ∧ t₀ + c₀ * x < 1 - δ) →
      δ < t₀ - 4 * |c₀| ∧ t₀ + 4 * |c₀| < 1 - δ := by
    intro t₀ c₀ hs
    have h4 := hs 4 ⟨by norm_num, le_rfl⟩
    have h4' := hs (-4) ⟨le_rfl, by norm_num⟩
    rcases abs_cases c₀ with ⟨hc, -⟩ | ⟨hc, -⟩ <;> rw [hc] <;> constructor <;>
      linarith [h4.1, h4.2, h4'.1, h4'.2]
  -- the two pieces are shorter than a period
  have hlt₁ : 8 * |c₁| < 1 := by
    cases hx₁ : relPer n m x₁ with
    | true =>
      refine eight_mul_abs_lt_one (γ := fun σ => relGerm b a x₁ (σ, 0)) (t₀ := t₁)
        (fun σ => hba.relGerm_add_one hx₁ σ 0) hstd.speed_over fun x hx x' hx' h' => ?_
      have h'' : φ !₂[x, 0, hill x] = φ !₂[x', 0, hill x'] := by
        rw [← hover x hx, ← hover x' hx']
        exact h'
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) (hchart.injective h'')
    | false =>
      have := hends (hstrand₁ hx₁)
      linarith [this.1, this.2]
  have hlt₂ : 8 * |c₂| < 1 := by
    cases hx₂ : relPer n m x₂ with
    | true =>
      refine eight_mul_abs_lt_one (γ := fun σ => relGerm b a x₂ (σ, 0)) (t₀ := t₂)
        (fun σ => hba.relGerm_add_one hx₂ σ 0) hstd.speed_under fun y hy y' hy' h' => ?_
      have h'' : φ !₂[0, y, -hill y] = φ !₂[0, y', -hill y'] := by
        rw [← hunder y hy, ← hunder y' hy']
        exact h'
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) (hchart.injective h'')
    | false =>
      have := hends (hstrand₂ hx₂)
      linarith [this.1, this.2]
  -- the two flat strips
  set G₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun z => !₂[z.1, e₁ * z.2, hill z.1] with hG₁
  set G₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun z => !₂[e₂ * z.2, z.1, -hill z.1] with hG₂
  have hhill : ContDiff ℝ ∞ fun z : ℝ × ℝ => hill z.1 := contDiff_hill.comp contDiff_fst
  have hG₁s : ContDiff ℝ ∞ G₁ := by
    rw [contDiff_euclidean]
    intro l
    fin_cases l
    · simpa [hG₁] using contDiff_fst
    · simpa [hG₁] using contDiff_const.mul contDiff_snd
    · simpa [hG₁] using hhill
  have hG₂s : ContDiff ℝ ∞ G₂ := by
    rw [contDiff_euclidean]
    intro l
    fin_cases l
    · simpa [hG₂] using contDiff_const.mul contDiff_snd
    · simpa [hG₂] using contDiff_fst
    · simpa [hG₂] using hhill.neg
  -- the surgery along the upper strand, then along the lower strand
  obtain ⟨b1, a1, ε₁, hε₁, hε₁1, hp1, hiso1, hcore1, hwin1, -, hoffa1⟩ :=
    h.exists_strand hδ x₁ hloc hchart.injective hstd.speed_over hlt₁
      (fun hx₁ => hends (hstrand₁ hx₁)) hG₁s
      (fun x hx => by
        rw [hover x hx]
        simp [hG₁])
      ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))) he₁0
      (fun x s => by simp [hG₁])
  obtain ⟨b2, a2, ε₂, hε₂, hε₂1, hp2, hiso2, hcore2, hwin2, hoffb2, hoffa2⟩ :=
    hp1.exists_strand (t₀ := t₂) (half_pos hδ) x₂ hloc hchart.injective hstd.speed_under hlt₂
      (fun hx₂ => by
        have := hends (hstrand₂ hx₂)
        constructor <;> linarith [this.1, this.2])
      hG₂s
      (fun y hy => by
        rw [hcore1, hunder y hy]
        simp [hG₂])
      ((EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (0 : Fin 3))) he₂0
      (fun x s => by simp [hG₂])
  have hcore12 : ∀ x τ, relGerm b2 a2 x (τ, 0) = relGerm b a x (τ, 0) := fun x τ =>
    (hcore2 x τ).trans (hcore1 x τ)
  have hεε : ∀ t ∈ Icc (-1 : ℝ) 1, ε₂ * t ∈ Icc (-1 : ℝ) 1 := by
    intro t ht
    have h3 : |ε₂ * t| ≤ 1 * 1 := by
      rw [abs_mul, abs_of_pos hε₂]
      exact mul_le_mul hε₂1 (abs_le.2 ht) (abs_nonneg _) zero_le_one
    exact ⟨by linarith [(abs_le.1 h3).1], by linarith [(abs_le.1 h3).2]⟩
  -- the upper strip survives the second surgery
  have hform1 : ∀ x ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-1 : ℝ) 1,
      relGerm b2 a2 x₁ (t₁ + c₁ * x, t) = φ (G₁ (x, ε₁ * (ε₂ * t))) := by
    intro x hx t ht
    have hx4 : x ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [← hwin1 x hx (ε₂ * t) (hεε t ht)]
    rcases exists_eq_castAdd_or_natAdd x₁ with ⟨i₁, hi₁⟩ | ⟨j₁, hj₁⟩
    · rw [hi₁, relGerm_castAdd, relGerm_castAdd]
      refine hoffb2 i₁ _ ?_ t ht
      by_cases hx12 : Fin.castAdd m i₁ = x₂
      · refine Or.inr fun z y hy hk => ?_
        have h1 : relGerm b a x₁ (t₁ + c₁ * x, 0) = relGerm b a x₂ (t₂ + c₂ * y, 0) := by
          rw [← hx12, ← hk, hi₁, relGerm_castAdd]
          exact (apply_add_int_of_periodic (h.1.2.1 i₁) z _ 0).symm
        rw [hover x hx4, hunder y ⟨hy.1.le, hy.2.le⟩] at h1
        exact hne x y h1
      · exact Or.inl hx12
    · have hs := hstrand₁ (hj₁ ▸ relPer_natAdd j₁) x hx4
      rw [hj₁, relGerm_natAdd, relGerm_natAdd,
        hoffa2 j₁ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ ?_ t ht,
        collarTaper_eq (half_pos hδ) (by linarith [hs.1]) (by linarith [hs.2])]
      by_cases hx12 : Fin.natAdd n j₁ = x₂
      · refine Or.inr fun y hy hk => ?_
        have h1 : relGerm b a x₁ (t₁ + c₁ * x, 0) = relGerm b a x₂ (t₂ + c₂ * y, 0) := by
          rw [← hx12, ← hk, hj₁]
        rw [hover x hx4, hunder y ⟨hy.1.le, hy.2.le⟩] at h1
        exact hne x y h1
      · exact Or.inl hx12
  -- the shadow of the square
  set Q : Set F := (fun z : ℝ × ℝ => e.symm !₂[z.1, z.2]) ''
    (Icc (-(13 / 4) : ℝ) (13 / 4) ×ˢ Icc (-(13 / 4) : ℝ) (13 / 4)) with hQ
  have hQc : IsCompact Q := by
    refine (isCompact_Icc.prod isCompact_Icc).image (hchart.continuous_symm.comp ?_)
    have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => (!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2)) := by
      rw [contDiff_euclidean]
      intro l
      fin_cases l
      · simpa using contDiff_fst
      · simpa using contDiff_snd
    exact h2.continuous
  have hQcl : IsClosed Q := hQc.isClosed
  have hmemQ : ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 13 / 4 → |q 1| ≤ 13 / 4 →
      p (φ q) ∈ Q := by
    intro q h0 h1
    rw [hchart.proj q]
    exact ⟨(q 0, q 1), ⟨⟨(abs_le.1 h0).1, (abs_le.1 h0).2⟩, ⟨(abs_le.1 h1).1, (abs_le.1 h1).2⟩⟩,
      rfl⟩
  -- the parameters of the two open windows
  set U : Fin (n + m) → Set ℝ := fun x => {σ |
    (x = x₁ ∧ ∃ ζ ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ z : ℤ, σ = t₁ + c₁ * ζ + z) ∨
      (x = x₂ ∧ ∃ y ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ z : ℤ, σ = t₂ + c₂ * y + z)} with hU
  have hopen : ∀ {t₀ c₀ : ℝ}, c₀ ≠ 0 → ∀ (z : ℤ) (x : ℝ), x ∈ Ioo (-(7 / 2) : ℝ) (7 / 2) →
      ∀ᶠ s' in 𝓝 (t₀ + c₀ * x + z), ∃ x' ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), s' = t₀ + c₀ * x' + z := by
    intro t₀ c₀ hc₀ z x hx
    have hcont : Continuous fun s' : ℝ => (s' - t₀ - z) / c₀ := by fun_prop
    have hmem : (fun s' : ℝ => (s' - t₀ - z) / c₀) ⁻¹' Ioo (-(7 / 2) : ℝ) (7 / 2) ∈
        𝓝 (t₀ + c₀ * x + z) := by
      refine (isOpen_Ioo.preimage hcont).mem_nhds ?_
      have h1 : (t₀ + c₀ * x + z - t₀ - z) / c₀ = x := by
        field_simp
        ring
      rw [mem_preimage, h1]
      exact hx
    filter_upwards [hmem] with s' hs'
    refine ⟨_, hs', ?_⟩
    field_simp
    ring
  have hUopen : ∀ x, IsOpen (U x) := by
    intro x
    rw [isOpen_iff_mem_nhds]
    rintro σ (⟨hx, ζ, hζ, z, rfl⟩ | ⟨hx, y, hy, z, rfl⟩)
    · filter_upwards [hopen hstd.speed_over z ζ hζ] with s' hs'
      obtain ⟨x', hx', hs'⟩ := hs'
      exact Or.inl ⟨hx, x', hx', z, hs'⟩
    · filter_upwards [hopen hstd.speed_under z y hy] with s' hs'
      obtain ⟨y', hy', hs'⟩ := hs'
      exact Or.inr ⟨hx, y', hy', z, hs'⟩
  have hUper : ∀ x σ (z : ℤ), σ ∈ U x → σ + (z : ℝ) ∈ U x := by
    rintro x σ z (⟨hx, ζ, hζ, l, rfl⟩ | ⟨hx, y, hy, l, rfl⟩)
    · exact Or.inl ⟨hx, ζ, hζ, l + z, by push_cast; ring⟩
    · exact Or.inr ⟨hx, y, hy, l + z, by push_cast; ring⟩
  have hcoreU : ∀ x, ∀ σ ∈ window (relPer n m) x, p (relGerm b2 a2 x (σ, 0)) ∈ Q →
      σ ∈ U x := by
    rintro x σ hσ ⟨z, hz, hzq⟩
    have h1 : p (relGerm b a x (σ, 0)) = p (φ !₂[z.1, z.2, 0]) := by
      rw [hchart.proj, ← hcore12, ← hzq]
      simp
    have hz1 : z.1 ∈ Ioo (-(7 / 2) : ℝ) (7 / 2) := ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have hz2 : z.2 ∈ Ioo (-(7 / 2) : ℝ) (7 / 2) := ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hz14 : z.1 ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have hz24 : z.2 ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    rcases hcolumn x σ hσ !₂[z.1, z.2, 0] (by simpa using abs_le.2 ⟨hz14.1, hz14.2⟩)
      (by simpa using abs_le.2 ⟨hz24.1, hz24.2⟩) h1 with ⟨-, hc⟩ | ⟨-, hc⟩
    · have hc' : relGerm b a x (σ, 0) = relGerm b a x₁ (t₁ + c₁ * z.1, 0) := by
        rw [hover z.1 hz14, hc]
        simp
      obtain ⟨hx, hsame⟩ := hba.sameParam hσ (hstd.strand_over z.1 hz14).1 hc'
      refine Or.inl ⟨hx, z.1, hz1, ?_⟩
      rcases hsame with h3 | ⟨-, l, h3⟩
      · exact ⟨0, by push_cast; linarith⟩
      · exact ⟨-l, by push_cast; linarith⟩
    · have hc' : relGerm b a x (σ, 0) = relGerm b a x₂ (t₂ + c₂ * z.2, 0) := by
        rw [hunder z.2 hz24, hc]
        simp
      obtain ⟨hx, hsame⟩ := hba.sameParam hσ (hstd.strand_under z.2 hz24).1 hc'
      refine Or.inr ⟨hx, z.2, hz2, ?_⟩
      rcases hsame with h3 | ⟨-, l, h3⟩
      · exact ⟨0, by push_cast; linarith⟩
      · exact ⟨-l, by push_cast; linarith⟩
  -- thinner bands stay off the square away from the strands
  obtain ⟨w₀, hw₀, -, htube⟩ :=
    hp2.exists_pos_forall_mem_of_proj_mem hpc hQcl hUopen hUper hcoreU
  set ε₃ : ℝ := min w₀ (1 / 4) with hε₃
  have hε₃pos : 0 < ε₃ := lt_min hw₀ (by norm_num)
  have hε₃4 : ε₃ ≤ 1 / 4 := min_le_right _ _
  have hε₃w : ε₃ ≤ w₀ := min_le_left _ _
  have ht3 : IsTaper ε₃ (collarTaper (δ / 4) ε₃) :=
    isTaper_collarTaper hδ4 hε₃pos (by linarith)
  have hp3 : IsRelLinkParam I univ ξ (thinBand ε₃ b2)
      (narrowArc (fun _ => collarTaper (δ / 4) ε₃) a2) := hp2.narrow_of_isTaper ht3
  have hiso3 := hp2.relBandIsotopic_narrow ht3.pos ht3.le_one
    (w := fun _ => collarTaper (δ / 4) ε₃) (fun _ => ht3.contDiff) (fun _ => ht3.width_pos)
    (fun _ => ht3.width_le_one) fun _ => ⟨ht3.width_zero, ht3.width_one⟩
  have hε₃t : ∀ t ∈ Icc (-1 : ℝ) 1, ε₃ * t ∈ Icc (-1 : ℝ) 1 ∧ |ε₃ * t| ≤ w₀ := by
    intro t ht
    have h3 : |ε₃ * t| ≤ ε₃ := by
      rw [abs_mul, abs_of_pos hε₃pos]
      exact mul_le_of_le_one_right hε₃pos.le (abs_le.2 ht)
    exact ⟨abs_le.1 (h3.trans (by linarith)), h3.trans hε₃w⟩
  have hw3t : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      collarTaper (δ / 4) ε₃ σ * t ∈ Icc (-1 : ℝ) 1 := by
    intro σ hσ t ht'
    refine abs_le.1 ?_
    rw [abs_mul, abs_of_pos (ht3.width_pos σ hσ)]
    exact (mul_le_of_le_one_right (ht3.width_pos σ hσ).le (abs_le.2 ht')).trans
      (ht3.width_le_one σ hσ)
  -- near their ends the rectangles are the old ones
  have hend2 : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, σ ≤ δ / 4 ∨ 1 - δ / 4 ≤ σ → ∀ t ∈ Icc (-1 : ℝ) 1,
      a2 j (σ, t) = a j (σ, t) := by
    intro j σ hσ hσ' t ht
    have hoff1 : Fin.natAdd n j ≠ x₁ ∨ ∀ x ∈ Ioo (-4 : ℝ) 4, σ ≠ t₁ + c₁ * x := by
      by_cases hx : Fin.natAdd n j = x₁
      · refine Or.inr fun x hx' hσx => ?_
        have hs := hstrand₁ (hx ▸ relPer_natAdd j) x ⟨hx'.1.le, hx'.2.le⟩
        rcases hσ' with h1 | h1 <;> linarith [hs.1, hs.2]
      · exact Or.inl hx
    have hoff2 : Fin.natAdd n j ≠ x₂ ∨ ∀ y ∈ Ioo (-4 : ℝ) 4, σ ≠ t₂ + c₂ * y := by
      by_cases hx : Fin.natAdd n j = x₂
      · refine Or.inr fun y hy' hσy => ?_
        have hs := hstrand₂ (hx ▸ relPer_natAdd j) y ⟨hy'.1.le, hy'.2.le⟩
        rcases hσ' with h1 | h1 <;> linarith [hs.1, hs.2]
      · exact Or.inl hx
    rw [hoffa2 j σ hσ hoff2 t ht,
      collarTaper_eq_one (half_pos hδ) (hσ'.imp (fun h1 => by linarith) fun h1 => by linarith),
      one_mul, hoffa1 j σ hσ hoff1 t ht,
      collarTaper_eq_one hδ (hσ'.imp (fun h1 => by linarith) fun h1 => by linarith), one_mul]
  -- the two strips
  have hstrip1 : ∀ x ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-1 : ℝ) 1,
      relGerm (thinBand ε₃ b2) (narrowArc (fun _ => collarTaper (δ / 4) ε₃) a2) x₁
        (t₁ + c₁ * x, t) = φ !₂[x, e₁ * (ε₁ * ε₂ * ε₃) * t, hill x] := by
    intro x hx t ht
    have hx4 : x ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : e₁ * (ε₁ * (ε₂ * (ε₃ * t))) = e₁ * (ε₁ * ε₂ * ε₃) * t := by ring
    have key : relGerm (thinBand ε₃ b2) (narrowArc (fun _ => collarTaper (δ / 4) ε₃) a2) x₁
        (t₁ + c₁ * x, t) = relGerm b2 a2 x₁ (t₁ + c₁ * x, ε₃ * t) := by
      rcases exists_eq_castAdd_or_natAdd x₁ with ⟨i₁, hi₁⟩ | ⟨j₁, hj₁⟩
      · rw [hi₁, relGerm_castAdd, relGerm_castAdd, thinBand_apply]
      · have hs := hstrand₁ (hj₁ ▸ relPer_natAdd j₁) x hx4
        rw [hj₁, relGerm_natAdd, relGerm_natAdd, narrowArc_apply,
          collarTaper_eq hδ4 (by linarith [hs.1]) (by linarith [hs.2])]
    rw [key, hform1 x hx (ε₃ * t) (hε₃t t ht).1]
    simp only [hG₁, h2]
  have hstrip2 : ∀ y ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-1 : ℝ) 1,
      relGerm (thinBand ε₃ b2) (narrowArc (fun _ => collarTaper (δ / 4) ε₃) a2) x₂
        (t₂ + c₂ * y, t) = φ !₂[e₂ * (ε₂ * ε₃) * t, y, -hill y] := by
    intro y hy t ht
    have hy4 : y ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h2 : e₂ * (ε₂ * (ε₃ * t)) = e₂ * (ε₂ * ε₃) * t := by ring
    have key : relGerm (thinBand ε₃ b2) (narrowArc (fun _ => collarTaper (δ / 4) ε₃) a2) x₂
        (t₂ + c₂ * y, t) = relGerm b2 a2 x₂ (t₂ + c₂ * y, ε₃ * t) := by
      rcases exists_eq_castAdd_or_natAdd x₂ with ⟨i₂, hi₂⟩ | ⟨j₂, hj₂⟩
      · rw [hi₂, relGerm_castAdd, relGerm_castAdd, thinBand_apply]
      · have hs := hstrand₂ (hj₂ ▸ relPer_natAdd j₂) y hy4
        rw [hj₂, relGerm_natAdd, relGerm_natAdd, narrowArc_apply,
          collarTaper_eq hδ4 (by linarith [hs.1]) (by linarith [hs.2])]
    rw [key, hwin2 y hy (ε₃ * t) (hε₃t t ht).1]
    simp only [hG₂, h2]
  refine ⟨thinBand ε₃ b2, narrowArc (fun _ => collarTaper (δ / 4) ε₃) a2, δ / 8, ε₁ * ε₂ * ε₃,
    ε₂ * ε₃, by linarith, hp3, ⟨by positivity, by linarith, fun j => ?_⟩,
    (hiso1.trans _ _ _ hiso2).trans _ _ _ (Relation.EqvGen.rel _ _ hiso3), fun x σ _ => ?_,
    by positivity, ?_, by positivity, ?_, hstrip1, hstrip2, fun z hz q h0 h1 hpz => ?_⟩
  · obtain ⟨i, i', hii⟩ := hcoll j
    refine ⟨i, i', fun σ hσ t ht => ?_⟩
    have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, by linarith [hσ.2]⟩
    have hσ1' : 1 - σ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    constructor
    · rw [narrowArc_apply, collarTaper_eq_one hδ4 (Or.inl (by linarith [hσ.2])), one_mul,
        hend2 j σ hσ1 (Or.inl (by linarith [hσ.2])) t ht]
      exact (hii σ ⟨hσ.1, by linarith [hσ.2]⟩ t ht).1
    · rw [narrowArc_apply, collarTaper_eq_one hδ4 (Or.inr (by linarith [hσ.2])), one_mul,
        hend2 j (1 - σ) hσ1' (Or.inr (by linarith [hσ.2])) t ht]
      exact (hii σ ⟨hσ.1, by linarith [hσ.2]⟩ t ht).2
  · rw [← hcore12 x σ]
    rcases exists_eq_castAdd_or_natAdd x with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [relGerm_castAdd, relGerm_castAdd, thinBand_apply, mul_zero]
    · rw [relGerm_natAdd, relGerm_natAdd, narrowArc_apply, mul_zero]
  · have h1 : ε₁ * ε₂ ≤ 1 := mul_le_one₀ hε₁1 hε₂.le hε₂1
    calc ε₁ * ε₂ * ε₃ ≤ 1 * ε₃ := mul_le_mul_of_nonneg_right h1 hε₃pos.le
      _ ≤ 1 / 4 := by linarith
  · calc ε₂ * ε₃ ≤ 1 * ε₃ := mul_le_mul_of_nonneg_right hε₂1 hε₃pos.le
      _ ≤ 1 / 4 := by linarith
  · have hq4 : |q 0| ≤ 4 ∧ |q 1| ≤ 4 := ⟨by linarith, by linarith⟩
    have hzQ : p z ∈ Q := by
      rw [hpz]
      exact hmemQ q h0 h1
    rcases hz with ⟨i, σ, t, ht, rfl⟩ | ⟨j, σ, t, hσ0, hσ1, ht, rfl⟩
    · have ht' := abs_le.1 ht
      rw [thinBand_apply] at hzQ
      have hU' := htube (Fin.castAdd m i) σ (by
        rw [window_eq_univ (relPer_castAdd i)]
        exact mem_univ _) (ε₃ * t) (hε₃t t ht').2 (by
        rw [relGerm_castAdd]
        exact hzQ)
      rcases hU' with ⟨hx, ζ, hζ, l, hσl⟩ | ⟨hx, y, hy, l, hσl⟩
      · refine Or.inl ⟨ζ, hζ, t, ht', ?_⟩
        have h5 := hstrip1 ζ ⟨hζ.1.le, hζ.2.le⟩ t ht'
        rw [← hx, relGerm_castAdd] at h5
        rw [← h5, hσl]
        exact apply_add_int_of_periodic (hp3.1.2.1 i) l _ t
      · refine Or.inr ⟨y, hy, t, ht', ?_⟩
        have h5 := hstrip2 y ⟨hy.1.le, hy.2.le⟩ t ht'
        rw [← hx, relGerm_castAdd] at h5
        rw [← h5, hσl]
        exact apply_add_int_of_periodic (hp3.1.2.1 i) l _ t
    · have hσ : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ0, hσ1⟩
      have ht' := abs_le.1 ht
      rw [narrowArc_apply] at hzQ hpz
      by_cases hσc : σ ≤ δ / 4 ∨ 1 - δ / 4 ≤ σ
      · exfalso
        have h6 : p (a2 j (σ, collarTaper (δ / 4) ε₃ σ * t)) ∈ zone χ δ := by
          rw [hend2 j σ hσ hσc _ (hw3t σ hσ t ht')]
          exact hcolzone j σ hσ (hσc.imp (fun h1 => by linarith) fun h1 => by linarith) _
            (hw3t σ hσ t ht')
        rw [hpz] at h6
        exact hzone q hq4.1 hq4.2 h6
      · have hw : collarTaper (δ / 4) ε₃ σ = ε₃ :=
          collarTaper_eq hδ4 (le_of_not_ge fun h' => hσc (Or.inl h'))
            (le_of_not_ge fun h' => hσc (Or.inr h'))
        rw [hw] at hzQ
        have hU' := htube (Fin.natAdd n j) σ (by
          rw [window_eq_Icc (relPer_natAdd j)]
          exact hσ) (ε₃ * t) (hε₃t t ht').2 (by
          rw [relGerm_natAdd]
          exact hzQ)
        have hl0 : ∀ {τ : ℝ} {l : ℤ}, δ < τ → τ < 1 - δ → σ = τ + l → l = 0 := by
          intro τ l h1 h2 h3
          by_contra hne0
          rcases lt_or_gt_of_ne hne0 with hlt0 | hgt0
          · have : (l : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt0
            linarith
          · have : (1 : ℝ) ≤ l := by exact_mod_cast Int.add_one_le_of_lt hgt0
            linarith
        rcases hU' with ⟨hx, ζ, hζ, l, hσl⟩ | ⟨hx, y, hy, l, hσl⟩
        · refine Or.inl ⟨ζ, hζ, t, ht', ?_⟩
          have hs := hstrand₁ (hx ▸ relPer_natAdd j) ζ
            ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
          have h5 := hstrip1 ζ ⟨hζ.1.le, hζ.2.le⟩ t ht'
          rw [← hx, relGerm_natAdd] at h5
          rw [← h5, hσl, hl0 hs.1 hs.2 hσl, narrowArc_apply, narrowArc_apply]
          simp
        · refine Or.inr ⟨y, hy, t, ht', ?_⟩
          have hs := hstrand₂ (hx ▸ relPer_natAdd j) y
            ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have h5 := hstrip2 y ⟨hy.1.le, hy.2.le⟩ t ht'
          rw [← hx, relGerm_natAdd] at h5
          rw [← h5, hσl, hl0 hs.1 hs.2 hσl, narrowArc_apply, narrowArc_apply]
          simp

end Crossing

end Skein.RelFibred
