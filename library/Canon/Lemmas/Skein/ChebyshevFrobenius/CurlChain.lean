/-
A curl from the ∞-smoothing of a crossing by two one-strand moves.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.StrandEnds
import Canon.Lemmas.Skein.ChebyshevFrobenius.SmoothingPieces
import Canon.Lemmas.Skein.ChebyshevFrobenius.CellPlanMove
import Canon.Lemmas.Skein.ChebyshevFrobenius.CellCurl

/-!
# Two one-strand moves from the `∞`-smoothing of a crossing

Let `L∞` be the `∞`-smoothing of a skein triple at the oriented coordinate ball `φ`: in the ball
it is the standard `∞`-smoothing, two arcs, one joining the negative ends of the two axes and one
joining their positive ends.  Suppose that the two arcs are strips `A₁`, `A₂` of two cells `Γ₁`,
`Γ₂` of the standard ball, whose flat ends are affinely parametrised pieces of the arms of the
crossing, and that

* the strip `A₁` is joined to a strip `S₁` of the first cell, which misses the second arc;
* the strip `A₂` is joined to the flat strip of the second cell, and a strip `S₂` of the second
  cell is joined to the straight strip with one full negative turn, the second cell missing the
  strand `Γ₁ ∘ S₁`.

Then a framed link which is `L₊` outside the ball and the picture `Γ₁ ∘ S₁ ∪ Γ₂ ∘ S₂` inside is,
up to isotopy, a framed link of which `L∞` is, up to isotopy, a positive twist of the framing:
`Skein.KCF.IsSkeinTripleAt.exists_isFramingTwist_of_cells`.  The bands of `L∞` are known only
on the arms of the crossing (`Skein.KCF.IsSkeinTripleAt.exists_bands_infty`), so the two moves
are moves in cells known at their two ends (`Skein.KCF.exists_move_of_ends`,
`Skein.KCF.exists_isFramingTwist_of_ends`).

`Skein.KCF.IsSkeinTripleAt.exists_isFramingTwist_of_strands` is the same statement for two
triangular cells, with the arcs and the two new strands given in the coordinates of the cube
(`Skein.KCF.IsPlanStrand`, `Skein.KCF.IsCurlStrand`).
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.StripSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {Lp L0 Li : FramedLink I M}

/-- **A curl by two one-strand moves.**  Let the two arcs of the standard `∞`-smoothing be the
images of strips `A₁`, `A₂` of two cells `Γ₁` (the arc joining the negative ends of the axes)
and `Γ₂` (the arc joining the positive ends) of the standard ball, inside the open cube except
at their ends; let the flat ends of the cells be affinely parametrised pieces of the four arms
of the crossing beyond the coordinate `13/5`.  Let `A₁` be joined to the strip `S₁` of the first
cell, `A₂` to the flat strip of the second cell, and the strip `S₂` of the second cell to the
straight strip with one full negative turn; let the first cell miss the second arc and the
second cell miss the strand `Γ₁ ∘ S₁`.  Then a framed link which is `L₊` outside the ball of a
skein triple and the image of the picture `Γ₁ ∘ S₁ ∪ Γ₂ ∘ S₂` inside is, up to isotopy, a framed
link of which `L∞` is, up to isotopy, a positive twist of the framing. -/
theorem IsSkeinTripleAt.exists_isFramingTwist_of_cells [T2Space M]
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li)
    {Γ₁ Γ₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΓ₁ : IsOrientedBall (Manifold.Orientation.euclidean 3) Γ₁)
    (hsub₁ : Γ₁ '' standardBall ⊆ standardBall)
    (hΓ₂ : IsOrientedBall (Manifold.Orientation.euclidean 3) Γ₂)
    (hsub₂ : Γ₂ '' standardBall ⊆ standardBall)
    {aW wW εW aS wS εS aE wE εE aN wN εN : ℝ}
    (hwW : wW ≠ 0) (hεW : |εW| = 1)
    (hW : ∀ t ∈ Icc (-3 : ℝ) (-2), aW + wW * t ∈ Icc (-3 : ℝ) (-(13 / 5)))
    (hentry₁ : ∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
      Γ₁ !₂[t, s / 4, 0] = overStrip (aW + wW * t, εW * s))
    (hwS : wS ≠ 0) (hεS : |εS| = 1)
    (hS : ∀ t ∈ Icc (2 : ℝ) 3, aS + wS * t ∈ Icc (-3 : ℝ) (-(13 / 5)))
    (hexit₁ : ∀ t ∈ Icc (2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      Γ₁ !₂[t, s / 4, 0] = underStrip (aS + wS * t, εS * s))
    (hwE : wE ≠ 0) (hεE : |εE| = 1)
    (hE : ∀ t ∈ Icc (-3 : ℝ) (-2), aE + wE * t ∈ Icc (13 / 5 : ℝ) 3)
    (hentry₂ : ∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
      Γ₂ !₂[t, s / 4, 0] = overStrip (aE + wE * t, εE * s))
    (hwN : wN ≠ 0) (hεN : |εN| = 1)
    (hN : ∀ t ∈ Icc (2 : ℝ) 3, aN + wN * t ∈ Icc (13 / 5 : ℝ) 3)
    (hexit₂ : ∀ t ∈ Icc (2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      Γ₂ !₂[t, s / 4, 0] = underStrip (aN + wN * t, εN * s))
    {A₁ A₂ S₁ S₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hA₁ : IsStripOn 1 A₁ ℓ)
    (hin₁ : ∀ t ∈ Ioo (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ k, |A₁ (t, s) k| < 3)
    (hA₂ : IsStripOn 1 A₂ ℓ)
    (hin₂ : ∀ t ∈ Ioo (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ k, |A₂ (t, s) k| < 3)
    (hinfty : inftySmoothing ∩ standardBall =
      Γ₁ '' (A₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∪
        Γ₂ '' (A₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    (hmiss₁ : Disjoint (Γ₂ '' (A₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
      (Γ₁ '' standardBall))
    (hS₁ : IsStripOn 1 S₁ ℓ) (hiso₁ : StripIsotopic A₁ ℓ S₁ ℓ)
    (hisoA₂ : StripIsotopic A₂ ℓ
      (fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) ℓ)
    (hS₂ : IsStripOn 1 S₂ ℓ) (hiso₂ : StripIsotopic S₂ ℓ (angleStrip (turnAngle (-1))) ℓ)
    (hmiss₂ : Disjoint (Γ₁ '' (S₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
      (Γ₂ '' standardBall))
    {X : FramedLink I M}
    (hX : (X : Set M) = (Lp : Set M) \ φ '' standardBall ∪
      φ '' (Γ₁ '' (S₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∪
        Γ₂ '' (S₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))) :
    ∃ X' Li' : FramedLink I M, X'.IsotopicB X ∧ Li'.IsotopicB Li ∧ IsFramingTwist o X' Li' := by
  obtain ⟨n', b', hb', hLi, hover, hunder⟩ := h.exists_bands_infty
  obtain ⟨iW, αW, ωW, eW, hωW, heW, hpW⟩ := hover (-3) (-(13 / 5)) le_rfl (by norm_num)
    (by norm_num) (Or.inl (by norm_num))
  obtain ⟨iS, αS, ωS, eS, hωS, heS, hpS⟩ := hunder (-3) (-(13 / 5)) le_rfl (by norm_num)
    (by norm_num) (Or.inl (by norm_num))
  obtain ⟨iE, αE, ωE, eE, hωE, heE, hpE⟩ := hover (13 / 5) 3 (by norm_num) (by norm_num)
    le_rfl (Or.inr (by norm_num))
  obtain ⟨iN, αN, ωN, eN, hωN, heN, hpN⟩ := hunder (13 / 5) 3 (by norm_num) (by norm_num)
    le_rfl (Or.inr (by norm_num))
  have hsign : ∀ {ε s : ℝ}, |ε| = 1 → s ∈ Icc (-1 : ℝ) 1 → ε * s ∈ Icc (-1 : ℝ) 1 := by
    intro ε s hε hs
    have : |ε * s| ≤ 1 := by
      rw [abs_mul, hε, one_mul]
      exact abs_le.2 hs
    exact abs_le.1 this
  have habs : ∀ {e ε : ℝ}, |e| = 1 → |ε| = 1 → |e * ε| = 1 := by
    intro e ε he hε
    rw [abs_mul, he, hε, one_mul]
  -- the four ends in the family of `L∞`
  have hentryW : ∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
      b' iW (αW + ωW * aW + ωW * wW * t, eW * εW * s) = φ (Γ₁ !₂[t, s / 4, 0]) := by
    intro t ht s hs
    rw [hentry₁ t ht s hs, ← hpW _ (hW t ht) _ (hsign hεW hs)]
    congr 2 <;> ring
  have hexitS : ∀ t ∈ Icc (2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b' iS (αS + ωS * aS + ωS * wS * t, eS * εS * s) = φ (Γ₁ !₂[t, s / 4, 0]) := by
    intro t ht s hs
    rw [hexit₁ t ht s hs, ← hpS _ (hS t ht) _ (hsign hεS hs)]
    congr 2 <;> ring
  have hentryE : ∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
      b' iE (αE + ωE * aE + ωE * wE * t, eE * εE * s) = φ (Γ₂ !₂[t, s / 4, 0]) := by
    intro t ht s hs
    rw [hentry₂ t ht s hs, ← hpE _ (hE t ht) _ (hsign hεE hs)]
    congr 2 <;> ring
  have hexitN : ∀ t ∈ Icc (2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b' iN (αN + ωN * aN + ωN * wN * t, eN * εN * s) = φ (Γ₂ !₂[t, s / 4, 0]) := by
    intro t ht s hs
    rw [hexit₂ t ht s hs, ← hpN _ (hN t ht) _ (hsign hεN hs)]
    congr 2 <;> ring
  -- the first move: the arc of the first cell becomes the strand `Γ₁ ∘ S₁`
  have hbT₁ : bandSet b' ∩ φ '' standardBall =
      φ '' (Γ₁ '' (A₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∪
        Γ₂ '' (A₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) := by
    rw [← hLi, h.inter_infty, hinfty]
  have hZ₁ : Γ₂ '' (A₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ⊆ standardBall :=
    (image_strip_subset_cell hA₂).trans hsub₂
  have hZ₁c : IsCompact (Γ₂ '' (A₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) :=
    ((isCompact_Icc.prod isCompact_Icc).image hA₂.contDiff.continuous).image hΓ₂.1.continuous
  obtain ⟨b₁, hb₁, hpic₁, hout₁, hiso, hkeep⟩ := exists_move_of_ends h.ball hb' hΓ₁ hsub₁ hZ₁
    hZ₁c hmiss₁ hA₁ hin₁ hbT₁ (mul_ne_zero hωW hwW) (habs heW hεW) (mul_ne_zero hωS hwS)
    (habs heS hεS) hentryW hexitS hS₁ hiso₁
  -- the two ends of the second cell are still pieces of bands
  have hentryE' : ∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
      b₁ iE (αE + ωE * aE + ωE * wE * t, eE * εE * s) = φ (Γ₂ !₂[t, s / 4, 0]) := by
    intro t ht s hs
    rw [← hentryE t ht s hs]
    refine hkeep _ _ _ (abs_le.2 (hsign (habs heE hεE) hs)) ?_
    rw [hentryE t ht s hs, ← hA₂.flat t s (by rw [le_abs]; right; linarith [ht.2])]
    exact ⟨_, ⟨_, ⟨(t, s), ⟨⟨ht.1, by linarith [ht.2]⟩, hs⟩, rfl⟩, rfl⟩, rfl⟩
  have hexitN' : ∀ t ∈ Icc (2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b₁ iN (αN + ωN * aN + ωN * wN * t, eN * εN * s) = φ (Γ₂ !₂[t, s / 4, 0]) := by
    intro t ht s hs
    rw [← hexitN t ht s hs]
    refine hkeep _ _ _ (abs_le.2 (hsign (habs heN hεN) hs)) ?_
    rw [hexitN t ht s hs, ← hA₂.flat t s (by rw [le_abs]; left; exact ht.1)]
    exact ⟨_, ⟨_, ⟨(t, s), ⟨⟨by linarith [ht.1], ht.2⟩, hs⟩, rfl⟩, rfl⟩, rfl⟩
  -- the second move: the arc of the second cell against the curl `Γ₂ ∘ S₂`
  have hZ₂ : Γ₁ '' (S₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ⊆ standardBall :=
    (image_strip_subset_cell hS₁).trans hsub₁
  have hbT₂ : bandSet b₁ ∩ φ '' standardBall =
      φ '' (Γ₂ '' (A₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∪
        Γ₁ '' (S₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) := by
    rw [hpic₁, union_comm]
  have hX' : (X : Set M) = bandSet b₁ \ φ '' standardBall ∪
      φ '' (Γ₂ '' (S₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∪
        Γ₁ '' (S₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) := by
    rw [hX, hout₁, ← hLi, ← h.diff_infty, union_comm (Γ₂ '' _)]
  obtain ⟨X', L', hX'iso, hL', htw⟩ := exists_isFramingTwist_of_ends h.ball hb₁ hΓ₂ hsub₂ hZ₂
    hmiss₂ hA₂ hin₂ hisoA₂ hbT₂ (mul_ne_zero hωE hwE) (habs heE hεE) (mul_ne_zero hωN hwN)
    (habs heN hεN) hentryE' hexitN' hS₂ hiso₂ hX'
  have e0 : (⟨bandSet b', n', b', hb', rfl⟩ : FramedLink I M) = Li := FramedLink.ext hLi.symm
  refine ⟨X', L', hX'iso, ?_, htw⟩
  rw [← e0]
  exact Relation.EqvGen.trans _ _ _ hL' (Relation.EqvGen.symm _ _ hiso)

/-- **A curl by two one-strand moves in triangular cells.**  Let the two arcs of the standard
`∞`-smoothing be strands `α₁`, `α₂` with good plans in two triangular cells of the standard
ball, inside the open cells except at their ends; let the flat ends of the cells be affinely
parametrised pieces of the four arms of the crossing beyond the coordinate `13/5`.  Let `σ₁` be
a strand with a good plan in the first cell and `σ₂` a strand of the second cell which makes
one full turn to the left and passes lower the second time; let the first cell miss the second
arc and the second cell miss the strand `σ₁`.  Then a framed link which is `L₊` outside the ball
of a skein triple and the image of the picture `σ₁ ∪ σ₂` inside is, up to isotopy, a framed link
of which `L∞` is, up to isotopy, a positive twist of the framing. -/
theorem IsSkeinTripleAt.exists_isFramingTwist_of_strands [T2Space M]
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li)
    {R₁ R₂ : ℝ × ℝ → ℝ × ℝ} {G₁ G₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR₁ : ContDiff ℝ ∞ R₁) (hG₁ : ContDiff ℝ ∞ G₁) (hR₁inj : Function.Injective R₁)
    (hR₁det : ∀ q, 0 < (fderiv ℝ R₁ q (1, 0)).1 * (fderiv ℝ R₁ q (0, 1)).2 -
      (fderiv ℝ R₁ q (1, 0)).2 * (fderiv ℝ R₁ q (0, 1)).1)
    (hG₁z : ∀ p, 0 < fderiv ℝ G₁ p (EuclideanSpace.single 2 1))
    (hsub₁ : triangularChart R₁ G₁ '' standardBall ⊆ standardBall)
    (hR₂ : ContDiff ℝ ∞ R₂) (hG₂ : ContDiff ℝ ∞ G₂) (hR₂inj : Function.Injective R₂)
    (hR₂det : ∀ q, 0 < (fderiv ℝ R₂ q (1, 0)).1 * (fderiv ℝ R₂ q (0, 1)).2 -
      (fderiv ℝ R₂ q (1, 0)).2 * (fderiv ℝ R₂ q (0, 1)).1)
    (hG₂z : ∀ p, 0 < fderiv ℝ G₂ p (EuclideanSpace.single 2 1))
    (hsub₂ : triangularChart R₂ G₂ '' standardBall ⊆ standardBall)
    {aW wW εW aS wS εS aE wE εE aN wN εN : ℝ}
    (hwW : wW ≠ 0) (hεW : |εW| = 1)
    (hW : ∀ t ∈ Icc (-3 : ℝ) (-2), aW + wW * t ∈ Icc (-3 : ℝ) (-(13 / 5)))
    (hentry₁ : ∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
      triangularChart R₁ G₁ !₂[t, s / 4, 0] = overStrip (aW + wW * t, εW * s))
    (hwS : wS ≠ 0) (hεS : |εS| = 1)
    (hS : ∀ t ∈ Icc (2 : ℝ) 3, aS + wS * t ∈ Icc (-3 : ℝ) (-(13 / 5)))
    (hexit₁ : ∀ t ∈ Icc (2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      triangularChart R₁ G₁ !₂[t, s / 4, 0] = underStrip (aS + wS * t, εS * s))
    (hwE : wE ≠ 0) (hεE : |εE| = 1)
    (hE : ∀ t ∈ Icc (-3 : ℝ) (-2), aE + wE * t ∈ Icc (13 / 5 : ℝ) 3)
    (hentry₂ : ∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
      triangularChart R₂ G₂ !₂[t, s / 4, 0] = overStrip (aE + wE * t, εE * s))
    (hwN : wN ≠ 0) (hεN : |εN| = 1)
    (hN : ∀ t ∈ Icc (2 : ℝ) 3, aN + wN * t ∈ Icc (13 / 5 : ℝ) 3)
    (hexit₂ : ∀ t ∈ Icc (2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      triangularChart R₂ G₂ !₂[t, s / 4, 0] = underStrip (aN + wN * t, εN * s))
    {α₁ α₂ σ₁ σ₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {δ₁ δ₂ δ₃ δ₄ τ₁ τ₂ : ℝ}
    (hα₁ : IsPlanStrand R₁ G₁ α₁ δ₁)
    (hin₁ : ∀ t ∈ Ioo (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      α₁ (t, s) ∈ triangularChart R₁ G₁ '' {p | ∀ k, |p k| < 3})
    (hα₂ : IsPlanStrand R₂ G₂ α₂ δ₂)
    (hin₂ : ∀ t ∈ Ioo (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      α₂ (t, s) ∈ triangularChart R₂ G₂ '' {p | ∀ k, |p k| < 3})
    (hinfty : inftySmoothing ∩ standardBall =
      α₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪ α₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))
    (hmiss₁ : Disjoint (α₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))
      (triangularChart R₁ G₁ '' standardBall))
    (hσ₁ : IsPlanStrand R₁ G₁ σ₁ δ₃) (hσ₂ : IsCurlStrand R₂ G₂ σ₂ δ₄ τ₁ τ₂)
    (hmiss₂ : Disjoint (σ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))
      (triangularChart R₂ G₂ '' standardBall))
    {X : FramedLink I M}
    (hX : (X : Set M) = (Lp : Set M) \ φ '' standardBall ∪
      φ '' (σ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        σ₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) :
    ∃ X' Li' : FramedLink I M, X'.IsotopicB X ∧ Li'.IsotopicB Li ∧ IsFramingTwist o X' Li' := by
  let ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun j => j.elim0
  have hΓ₁ : IsOrientedBall (Manifold.Orientation.euclidean 3) (triangularChart R₁ G₁) :=
    (isOrientedBall_triangular hR₁ hG₁ hR₁inj hR₁det hG₁z).1
  have hΓ₂ : IsOrientedBall (Manifold.Orientation.euclidean 3) (triangularChart R₂ G₂) :=
    (isOrientedBall_triangular hR₂ hG₂ hR₂inj hR₂det hG₂z).1
  obtain ⟨A₁, hA₁, hA₁Γ, hA₁iso⟩ := hα₁.exists_strip hR₁ hG₁ hR₁inj hR₁det hG₁z ℓ
  obtain ⟨A₂, hA₂, hA₂Γ, hA₂iso⟩ := hα₂.exists_strip hR₂ hG₂ hR₂inj hR₂det hG₂z ℓ
  obtain ⟨S₁, hS₁, hS₁Γ, hS₁iso⟩ := hσ₁.exists_strip hR₁ hG₁ hR₁inj hR₁det hG₁z ℓ
  obtain ⟨S₂, hS₂, hS₂Γ, hS₂iso⟩ := hσ₂.exists_strip hR₂ hG₂ hR₂inj hR₂det hG₂z ℓ
  -- the images of the strips are the strands
  have himg : ∀ {Γ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
      {S σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)},
      (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, Γ (S (t, s)) = σ (t, s)) →
      Γ '' (S '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) =
        σ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    intro Γ S σ hΓS
    rw [image_image]
    exact image_congr fun q hq => hΓS q.1 hq.1 q.2 hq.2
  -- the arcs stay in the open cube in the coordinates of the cells
  have hopen : ∀ {Γ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
      {S σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}, Function.Injective Γ →
      (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, Γ (S (t, s)) = σ (t, s)) →
      (∀ t ∈ Ioo (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, σ (t, s) ∈ Γ '' {p | ∀ k, |p k| < 3}) →
      ∀ t ∈ Ioo (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ k, |S (t, s) k| < 3 := by
    intro Γ S σ hinj hΓS hσ t ht s hs k
    obtain ⟨p, hp, hpσ⟩ := hσ t ht s hs
    rw [← hΓS t ⟨ht.1.le, ht.2.le⟩ s hs] at hpσ
    rw [← hinj hpσ]
    exact hp k
  refine h.exists_isFramingTwist_of_cells hΓ₁ hsub₁ hΓ₂ hsub₂ hwW hεW hW hentry₁ hwS hεS hS
    hexit₁ hwE hεE hE hentry₂ hwN hεN hN hexit₂ hA₁
    (hopen (injective_triangularChart hG₁ hR₁inj hG₁z) hA₁Γ hin₁) hA₂
    (hopen (injective_triangularChart hG₂ hR₂inj hG₂z) hA₂Γ hin₂) ?_ ?_ hS₁
    (hA₁iso.trans hS₁iso.symm) hA₂iso hS₂ hS₂iso ?_ ?_
  · rw [himg hA₁Γ, himg hA₂Γ]
    exact hinfty
  · rw [himg hA₂Γ]
    exact hmiss₁
  · rw [himg hS₁Γ]
    exact hmiss₂
  · rw [himg hS₁Γ, himg hS₂Γ]
    exact hX

end Skein.KCF
