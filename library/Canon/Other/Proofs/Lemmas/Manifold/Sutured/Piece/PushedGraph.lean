import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Pushed
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# The positive part pushed in as a graph

In a slab of the edge extend the sign constantly along the fibres and subtract a great multiple of
the height. The zeros in the piece are `R₊` pushed in, one over each of its points, and the piece
can be raised continuously along the fibres beyond them.

## Main results

* `Canon.Sutured.Piece.exists_pushed_graph`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N}

/-- `R₊` pushed in as the zeros of the fibrewise constant sign less a multiple of the height, and
the piece raised beyond them. -/
theorem exists_pushed_graph (P : Piece N) :
    ∃ (g : N → ℝ) (δ : ℝ) (raise : ℝ × N → N), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ 0 < δ ∧
      (∀ y ∈ P.side, g y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y ≠ 0) ∧
      (∀ y, P.height y = 0 → g y = P.sign y) ∧
      ContinuousOn raise (Ici 0 ×ˢ P.side) ∧
      (∀ p ∈ Ici (0 : ℝ) ×ˢ P.side, raise p ∈ P.side ∧ g (raise p) ≤ 0 ∧
        (0 < p.1 → g (raise p) < 0) ∧ min p.1 δ ≤ P.height (raise p) ∧
        (P.height p.2 = 0 → 0 < P.sign p.2 → 0 < P.height (raise p))) ∧
      BijOn (fun y => raise (0, y)) P.rPlus (P.side ∩ g ⁻¹' {0}) ∧
      ∀ y ∈ P.sutures, raise (0, y) = y := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hh := P.isCompactSide
  obtain ⟨ε, r, c, hε, hc, hr, hrc, hmid⟩ := hh.exists_slab_retraction
  obtain ⟨m₀, hm₀, hlevel⟩ := hh.exists_pos_sub
    (hc.isOpen_range.inter (isOpen_interior (s := {y | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y ≠ 0})))
    fun y hy => ⟨⟨_, hmid ⟨y, hy⟩⟩, mem_interior_iff_mem_nhds.2
      (eventually_mfderiv_ne_zero hh.contMDiff (hh.regular y hy))⟩
  set m := min m₀ (ε / 2)
  have hm : 0 < m := lt_min hm₀ (half_pos hε)
  set A := P.side ∩ {y | P.height y ≤ m}
  have hAc : IsCompact A := P.isCompact_side.inter_right
    (isClosed_le P.continuous_height continuous_const)
  have hA : ∀ y ∈ A, y ∈ range c ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y ≠ 0 := fun y hy =>
    ⟨((hlevel m hm.le (min_le_left _ _)).2 hy).1,
      interior_subset (s := {y | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y ≠ 0})
        ((hlevel m hm.le (min_le_left _ _)).2 hy).2⟩
  have hre : ∀ y ∈ A, r y ∈ P.edge := fun y hy => by
    obtain ⟨⟨s, u⟩, rfl⟩ := (hA y hy).1
    rw [(hrc s u).1]
    exact s.2
  -- the sign carried along the fibres
  obtain ⟨θ, hθ0, hθ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hc.isOpen_range.isClosed_compl hAc.isClosed (disjoint_left.2 fun y hy hy' => hy (hA y hy').1)
  let σ : N → ℝ := fun y => θ y * P.sign (r y)
  have hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ := fun y => by
    by_cases hy : y ∈ range c
    · exact (θ.contMDiff y).mul
        ((P.contMDiff_sign _).comp y (hr.contMDiffAt (hc.isOpen_range.mem_nhds hy)))
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((show ∀ᶠ z in 𝓝 y, θ z = 0 from mem_nhdsSet_iff_forall.1 hθ0 y hy).mono
          fun z hz => by simp [σ, hz])
  have hσA : ∀ y ∈ A, σ y = P.sign (r y) := fun y hy => by
    simp [σ, (show ∀ᶠ z in 𝓝 y, θ z = 1 from mem_nhdsSet_iff_forall.1 hθ1 y hy).self_of_nhds]
  have hedge : ∀ x ∈ P.edge, x ∈ A ∧ r x = x := fun x hx =>
    ⟨⟨hx.ge, show P.height x ≤ m from (show P.height x = 0 from hx).trans_le hm.le⟩,
      (congrArg r (hmid ⟨x, hx⟩)).symm.trans (hrc _ _).1⟩
  obtain ⟨X, -, V, hX, -, -, -, hAV, -, hX1⟩ := exists_field_mfderiv_eq_one
    (W := univ) isOpen_univ hh.contMDiff.contMDiffOn hAc (subset_univ _) fun y hy => (hA y hy).2
  have hdσ : Continuous fun y => (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) σ y (X y)) :=
    continuousOn_univ.1 (continuousOn_mfderiv_apply isOpen_univ hσ.contMDiffOn hX.contMDiffOn)
  obtain ⟨D, hD⟩ := hAc.exists_bound_of_continuousOn hdσ.continuousOn
  obtain ⟨B, hB⟩ := P.isCompact_side.exists_bound_of_continuousOn hσ.continuous.continuousOn
  set k := max (|D| + 1) (4 * (|B| + 1) / m)
  have hk : 0 < k := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hkm : 4 * (|B| + 1) ≤ k * m := (div_le_iff₀ hm).1 (le_max_right _ _)
  let g : N → ℝ := fun y => σ y - k * P.height y
  have hσB : ∀ y ∈ P.side, σ y ≤ |B| := fun y hy =>
    (le_abs_self _).trans (((Real.norm_eq_abs _).symm.trans_le (hB y hy)).trans (le_abs_self _))
  have hzero : ∀ y ∈ P.side, g y = 0 → y ∈ A ∧ P.height y ≤ m / 2 ∧
      P.sign (r y) = k * P.height y := fun y hy h0 => by
    have h1 : k * P.height y ≤ |B| := by linarith [hσB y hy, show σ y - k * P.height y = 0 from h0]
    have h2 : P.height y ≤ m / 2 := by nlinarith [abs_nonneg B]
    have hyA : y ∈ A := ⟨hy, show P.height y ≤ m by linarith⟩
    exact ⟨hyA, h2, by rw [← hσA y hyA]; linarith [show σ y - k * P.height y = 0 from h0]⟩
  -- raising to a height
  let tgt : ℝ × N → ℝ := fun p => max (P.height p.2) (max (σ p.2 / k) 0 + min p.1 (m / 4))
  have htgtc : Continuous tgt := (P.continuous_height.comp continuous_snd).max
    ((((hσ.continuous.comp continuous_snd).div_const k).max continuous_const).add
      (continuous_fst.min continuous_const))
  let raise : ℝ × N → N := fun p =>
    if P.height p.2 ≤ m / 2 then
      if h : r p.2 ∈ P.edge ∧ tgt p / ε ∈ Ioo (-1 : ℝ) 1 then
        c (⟨r p.2, h.1⟩, ⟨tgt p / ε, h.2⟩) else p.2
    else p.2
  have htgt : ∀ p ∈ Ici (0 : ℝ) ×ˢ P.side, P.height p.2 ≤ m / 2 →
      p.2 ∈ A ∧ 0 ≤ tgt p ∧ tgt p ≤ m / 2 ∧ tgt p / ε ∈ Ioo (-1 : ℝ) 1 := fun p hp hlow => by
    have h0 : 0 ≤ tgt p := le_trans (show 0 ≤ P.height p.2 from hp.2) (le_max_left _ _)
    have h1 : tgt p ≤ m / 2 := max_le hlow (by
      have h : max (σ p.2 / k) 0 ≤ m / 4 :=
        max_le ((div_le_iff₀ hk).2 (by linarith [hσB _ hp.2])) (by linarith)
      linarith [min_le_right p.1 (m / 4)])
    have h2 : tgt p < ε := by linarith [min_le_right m₀ (ε / 2)]
    exact ⟨⟨hp.2, show P.height p.2 ≤ m by linarith⟩, h0, h1,
      lt_of_lt_of_le (by norm_num) (div_nonneg h0 hε.le), (div_lt_one hε).2 h2⟩
  have hlowr : ∀ p ∈ Ici (0 : ℝ) ×ˢ P.side, P.height p.2 ≤ m / 2 →
      P.height (raise p) = tgt p ∧ r (raise p) = r p.2 ∧ raise p ∈ A := fun p hp hlow => by
    obtain ⟨hpA, h0, h1, h2⟩ := htgt p hp hlow
    have he : raise p = c (⟨r p.2, hre _ hpA⟩, ⟨tgt p / ε, h2⟩) := by
      simp only [raise, if_pos hlow, dif_pos (And.intro (hre _ hpA) h2)]
    have hh' : P.height (raise p) = tgt p := by
      rw [he, (hrc _ _).2]
      show ε * (tgt p / ε) = tgt p
      field_simp
    exact ⟨hh', he ▸ (hrc _ _).1, show 0 ≤ P.height (raise p) from hh'.symm ▸ h0,
      show P.height (raise p) ≤ m by linarith⟩
  have hhighr : ∀ p : ℝ × N, m / 2 < P.height p.2 → raise p = p.2 := fun p h => if_neg h.not_ge
  have hfix : ∀ y (hy : y ∈ A), ∀ u (hu : u ∈ Ioo (-1 : ℝ) 1), ε * u = P.height y →
      c (⟨r y, hre y hy⟩, ⟨u, hu⟩) = y := fun y hy u hu h => by
    obtain ⟨⟨s, u'⟩, rfl⟩ := (hA y hy).1
    rw [(hrc s u').2] at h
    exact congrArg c (Prod.ext (Subtype.ext (hrc s u').1)
      (Subtype.ext (mul_left_cancel₀ hε.ne' h)))
  refine ⟨g, m / 4, raise, hσ.sub (contMDiff_const.mul hh.contMDiff), by linarith,
    fun y hy h0 hd => ?_, fun y hy => ?_, ?_, fun p hp => ?_, ⟨fun x hx => ?_, ?_, fun y hy => ?_⟩,
    fun y hy => ?_⟩
  · obtain ⟨hyA, -, -⟩ := hzero y hy h0
    obtain ⟨Lσ, hLσ, hLσ'⟩ : ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) σ y L ∧ ∀ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) σ y w = L w :=
      ⟨_, ((hσ y).mdifferentiableAt (by simp)).hasMFDerivAt, fun _ => rfl⟩
    obtain ⟨Lh, hLh, hLh'⟩ : ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) P.height y L ∧
          ∀ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y w = L w :=
      ⟨_, ((hh.contMDiff y).mdifferentiableAt (by simp)).hasMFDerivAt, fun _ => rfl⟩
    have h1 := DFunLike.congr_fun ((hLσ.sub ((hasMFDerivAt_const k y).mul hLh)).mfderiv.symm.trans
      hd) (X y)
    change Lσ (X y) - (k * Lh (X y) + P.height y * 0) = 0 at h1
    rw [show Lh (X y) = 1 from (hLh' _).symm.trans (hX1 y (hAV hyA))] at h1
    have h2 : |Lσ (X y)| ≤ |D| := by
      rw [← Real.norm_eq_abs]
      exact le_trans (le_of_eq (congrArg norm (hLσ' _).symm)) ((hD y hyA).trans (le_abs_self D))
    linarith [le_abs_self (Lσ (X y)), le_max_left (|D| + 1) (4 * (|B| + 1) / m)]
  · show σ y - k * P.height y = P.sign y
    rw [hσA y (hedge y hy).1, (hedge y hy).2, hy]
    ring
  · refine ContinuousOn.if (fun p hp => ?_) ?_ continuousOn_snd
    · have hpm : P.height p.2 = m / 2 := frontier_le_subset_eq
        (P.continuous_height.comp continuous_snd) continuous_const hp.2
      obtain ⟨hpA, -, h1, h2⟩ := htgt p hp.1 hpm.le
      rw [dif_pos ⟨hre _ hpA, h2⟩]
      refine hfix p.2 hpA _ h2 ?_
      rw [le_antisymm h1 (hpm ▸ le_max_left _ _), hpm]
      field_simp
    · set T := Ici (0 : ℝ) ×ˢ P.side ∩ closure {p : ℝ × N | P.height p.2 ≤ m / 2}
      have hT : ∀ p ∈ T, p.2 ∈ A ∧ tgt p / ε ∈ Ioo (-1 : ℝ) 1 := fun p hp => by
        have h := htgt p hp.1 (closure_minimal subset_rfl
          (isClosed_le (P.continuous_height.comp continuous_snd) continuous_const) hp.2)
        exact ⟨h.1, h.2.2.2⟩
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      have hcomp : Continuous fun p : T => c ((⟨r p.1.2, hre _ (hT p p.2).1⟩ :
          {x | P.height x = 0}), (⟨tgt p.1 / ε, (hT p p.2).2⟩ : Ioo (-1 : ℝ) 1)) :=
        hc.continuous.comp ((((hr.continuousOn.mono fun y hy => (hA y hy).1).comp_continuous
          (continuous_snd.comp continuous_subtype_val) fun p : T => (hT p p.2).1).subtype_mk
          _).prodMk (((htgtc.comp continuous_subtype_val).div_const ε).subtype_mk _))
      exact hcomp.congr fun p => by
        simp only [Set.domRestrict_apply, dif_pos (And.intro (hre _ (hT p p.2).1) (hT p p.2).2)]
  · by_cases hlow : P.height p.2 ≤ m / 2
    · obtain ⟨hpA, h0, h1, -⟩ := htgt p hp hlow
      obtain ⟨hh', hr', hA'⟩ := hlowr p hp hlow
      have hval : g (raise p) = σ p.2 - k * tgt p := by
        show σ (raise p) - k * P.height (raise p) = _
        rw [hσA _ hA', hr', ← hσA _ hpA, hh']
      have hmin : 0 ≤ min p.1 (m / 4) := le_min hp.1 (by linarith)
      have hle : σ p.2 + k * min p.1 (m / 4) ≤ k * tgt p := by
        have h : σ p.2 / k + min p.1 (m / 4) ≤ tgt p :=
          (add_le_add (le_max_left _ _) le_rfl).trans (le_max_right _ _)
        calc σ p.2 + k * min p.1 (m / 4) = k * (σ p.2 / k + min p.1 (m / 4)) := by
              field_simp
          _ ≤ k * tgt p := mul_le_mul_of_nonneg_left h hk.le
      refine ⟨hA'.1, by nlinarith, fun hpos => ?_, ?_, fun he hpos => ?_⟩
      · nlinarith [mul_pos hk (lt_min hpos (by linarith : (0 : ℝ) < m / 4))]
      · rw [hh']
        exact (le_add_of_nonneg_left (le_max_right _ _)).trans (le_max_right _ _)
      · rw [hh']
        refine lt_of_lt_of_le (div_pos ?_ hk) (((le_max_left _ _).trans
          (le_add_of_nonneg_right hmin)).trans (le_max_right _ _))
        rwa [hσA _ hpA, (hedge _ he).2]
    · rw [not_le] at hlow
      rw [hhighr p hlow]
      have : σ p.2 - k * P.height p.2 < 0 := by
        nlinarith [hσB _ hp.2, mul_lt_mul_of_pos_left hlow hk]
      exact ⟨hp.2, this.le, fun _ => this, (min_le_right _ _).trans (by linarith),
        fun he => absurd he (by linarith)⟩
  · obtain ⟨hxA, hrx⟩ := hedge x hx.1
    have hp : ((0 : ℝ), x) ∈ Ici (0 : ℝ) ×ˢ P.side := ⟨self_mem_Ici, hxA.1⟩
    obtain ⟨hh', hr', hA'⟩ := hlowr _ hp ((show P.height x = 0 from hx.1).trans_le (half_pos hm).le)
    refine ⟨hA'.1, show σ (raise (0, x)) - k * P.height (raise (0, x)) = 0 from ?_⟩
    rw [hσA _ hA', hr', hrx, hh']
    have : tgt (0, x) = P.sign x / k := by
      show max (P.height x) (max (σ x / k) 0 + min 0 (m / 4)) = _
      rw [hσA x hxA, hrx, hx.1, min_eq_left (show (0 : ℝ) ≤ m / 4 by linarith), add_zero,
        max_eq_left (div_nonneg hx.2 hk.le), max_eq_right (div_nonneg hx.2 hk.le)]
    rw [this]
    field_simp
    ring
  · intro x hx y hy h
    have hlow : ∀ {x}, x ∈ P.rPlus → r (raise (0, x)) = x := fun {x} hx => by
      obtain ⟨hxA, hrx⟩ := hedge x hx.1
      exact (hlowr (0, x) ⟨self_mem_Ici, hxA.1⟩
        ((show P.height x = 0 from hx.1).trans_le (half_pos hm).le)).2.1.trans hrx
    simpa [hlow hx, hlow hy] using congrArg r h
  · obtain ⟨hyA, hy2, hys⟩ := hzero y hy.1 hy.2
    have hry : r y ∈ P.rPlus := ⟨hre y hyA, hys.symm ▸ mul_nonneg hk.le hy.1⟩
    refine ⟨r y, hry, ?_⟩
    obtain ⟨hxA, hrr⟩ := hedge _ hry.1
    have hlow : P.height (r y) ≤ m / 2 :=
      (show P.height (r y) = 0 from hry.1).trans_le (half_pos hm).le
    obtain ⟨-, -, -, h2⟩ := htgt ((0 : ℝ), r y) ⟨self_mem_Ici, hxA.1⟩ hlow
    have heq : tgt (0, r y) = P.height y := by
      show max (P.height (r y)) (max (σ (r y) / k) 0 + min 0 (m / 4)) = _
      rw [hσA _ hxA, hrr, hry.1, hys, min_eq_left (show (0 : ℝ) ≤ m / 4 by linarith), add_zero,
        mul_div_cancel_left₀ _ hk.ne',
        max_eq_left (show 0 ≤ P.height y from hy.1), max_eq_right (show 0 ≤ P.height y from hy.1)]
    simp only [raise, if_pos hlow, dif_pos (And.intro (hre _ hxA) h2)]
    have : (⟨r (r y), hre _ hxA⟩ : {x | P.height x = 0}) = ⟨r y, hre y hyA⟩ := Subtype.ext hrr
    rw [this]
    refine hfix y hyA _ h2 ?_
    rw [heq]
    field_simp
  · obtain ⟨hyA, hry⟩ := hedge y hy.1
    have hlow : P.height y ≤ m / 2 := (show P.height y = 0 from hy.1).trans_le (half_pos hm).le
    obtain ⟨-, -, -, h2⟩ := htgt ((0 : ℝ), y) ⟨self_mem_Ici, hyA.1⟩ hlow
    have heq : tgt (0, y) = 0 := by
      show max (P.height y) (max (σ y / k) 0 + min 0 (m / 4)) = 0
      rw [hσA _ hyA, hry, hy.1, hy.2, zero_div, min_eq_left (show (0 : ℝ) ≤ m / 4 by linarith)]
      simp
    simp only [raise, if_pos hlow, dif_pos (And.intro (hre _ hyA) h2)]
    refine hfix y hyA _ h2 ?_
    rw [heq, zero_div, mul_zero, hy.1]

end Canon.Sutured.Piece

end
