/-
Curves that cobound a smooth annulus in a surface are smoothly isotopic.
-/
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.BandLevelSlide
import Canon.Lemmas.Surface.SmoothPrimitive
import Canon.Lemmas.Surface.SmoothMulticurve

/-!
# Curves that cobound an annulus are isotopic

Two curves of a surface that cobound a smoothly embedded annulus are parallel: an isotopy of the
surface carries one onto the other.  The annulus is given by a map of the closed strip
`ℝ × [0, 1]`; near each of its two boundary circles the map is still an embedding of a thin band
(`Skein.exists_pos_forall_isBandFamily_thinBand`), so the boundary circle can be slid onto a
nearby level inside the annulus, and the levels strictly inside the annulus are slid onto each
other (`Skein.IsBandFamily.exists_isotopy_level`).

## Main results

* `Surface.CoboundSmoothAnnulus.smoothIsotopic`: curves that cobound a smooth annulus are
  smoothly isotopic.
* `Surface.isSmoothPrimitiveDiagram_iUnion`: pairwise disjoint, pairwise non-isotopic smooth
  simple closed curves, none bounding a disc, form a smooth primitive diagram.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Let `f` be a smooth map of the plane into a surface, of period `1` in the first variable,
whose level `c` is an embedded closed curve along which the differential of `f` is injective.
Then the nearby levels of `f` are smoothly isotopic to the level `c`. -/
theorem exists_pos_forall_smoothIsotopic_level {f : ℝ × ℝ → F}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f) (hper : ∀ s t, f (s + 1, t) = f (s, t)) (c : ℝ)
    (hder : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, c)))
    (hinj : ∀ s s', f (s, c) = f (s', c) → ∃ k : ℤ, s' = s + k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, |t - c| < ε →
      SmoothIsotopic (range fun s => f (s, c)) (range fun s => f (s, t)) := by
  set g : ℝ × ℝ → F := fun p => f (Skein.widthAffine c 1 p) with hg
  have hgs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g :=
    hf.comp (Skein.contDiff_widthAffine c 1).contMDiff
  have hg0 : ∀ s, Skein.widthAffine c 1 (s, 0) = (s, c) := fun s => by simp
  have hgerm : Skein.IsBandGerm (𝓡∂ 2) (fun _ : Fin 1 => g) := by
    refine ⟨fun _ => hgs, fun _ s t => hper s _, fun _ s => ?_, fun i j s s' h => ?_,
      fun _ s => ?_⟩
    · refine Skein.injective_mfderiv_comp_widthAffine hf c one_ne_zero (s, 0) ?_
      rw [hg0]
      exact hder s
    · refine ⟨Subsingleton.elim i j, hinj s s' ?_⟩
      simpa [hg] using h
    · have h1 := isInteriorPoint_of_injective_mfderiv hf (hder s)
      simpa [hg] using h1
  obtain ⟨ε, hε, hband⟩ := Skein.exists_pos_forall_isBandFamily_thinBand
    (Φ := fun _ _ => g) (fun _ => hgs.comp (contMDiff_iff_contDiff.2 contDiff_snd))
    fun _ _ => hgerm
  refine ⟨ε, hε, fun t ht => ?_⟩
  have hτ := hband 0 ⟨le_rfl, zero_le_one⟩ ε hε le_rfl
  have hb : |(t - c) / ε| < 1 := by
    rw [abs_div, abs_of_pos hε, div_lt_one hε]
    exact ht
  obtain ⟨Φ, h1, h0, hΦ⟩ := hτ.exists_isotopy_level (fun _ => 0) (fun _ => (t - c) / ε)
    (fun _ => by simp) fun _ => hb
  refine ⟨Φ, h1, h0, ?_⟩
  have h := hΦ 0
  have e0 : (fun s : ℝ => Skein.thinBand ε (fun _ : Fin 1 => g) 0 (s, 0)) = fun s => f (s, c) := by
    funext s
    simp [Skein.thinBand_apply, hg]
  have e1 : (fun s : ℝ => Skein.thinBand ε (fun _ : Fin 1 => g) 0 (s, (t - c) / ε)) =
      fun s => f (s, t) := by
    funext s
    have h2 : c + ε * ((t - c) / ε) = t := by
      field_simp
      ring
    simp [Skein.thinBand_apply, hg, h2]
  rw [e0, e1] at h
  exact h

/-- Two levels strictly inside a smooth annulus of a surface are smoothly isotopic.  The annulus
is the image of the strip `ℝ × [0, 1]` under a smooth map of period `1` in the first variable
which is an immersion of the strip and injective on it up to the period. -/
theorem smoothIsotopic_level_of_annulus {f : ℝ × ℝ → F}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f) (hper : ∀ s t, f (s + 1, t) = f (s, t))
    (hder : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, t)))
    (hinj : ∀ s s', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      f (s, t) = f (s', t') → t = t' ∧ ∃ k : ℤ, s' = s + k)
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    SmoothIsotopic (range fun s => f (s, a)) (range fun s => f (s, b)) := by
  set g : ℝ × ℝ → F := fun p => f (Skein.widthAffine (1 / 2) (1 / 2) p) with hg
  have hmem : ∀ t : ℝ, |t| ≤ 1 → 1 / 2 + 1 / 2 * t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rw [abs_le] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hband : Skein.IsBandFamily (𝓡∂ 2) (fun _ : Fin 1 => g) := by
    refine ⟨fun _ => hf.comp (Skein.contDiff_widthAffine _ _).contMDiff, fun _ s t => hper s _,
      fun _ s t ht => ?_, fun i j s t s' t' ht ht' h => ?_, fun _ s t ht => ?_⟩
    · exact Skein.injective_mfderiv_comp_widthAffine hf _ (by norm_num) (s, t)
        (hder s _ (hmem t ht))
    · obtain ⟨h1, h2⟩ := hinj s s' _ (hmem t ht) _ (hmem t' ht') h
      exact ⟨Subsingleton.elim i j, by linarith, h2⟩
    · exact isInteriorPoint_of_injective_mfderiv hf (hder s _ (hmem t ht))
  have ha' : |2 * a - 1| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [ha.1, ha.2]
  have hb' : |2 * b - 1| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [hb.1, hb.2]
  obtain ⟨Φ, h1, h0, hΦ⟩ := hband.exists_isotopy_level (fun _ => 2 * a - 1) (fun _ => 2 * b - 1)
    (fun _ => ha') fun _ => hb'
  refine ⟨Φ, h1, h0, ?_⟩
  have h := hΦ 0
  have e : ∀ x : ℝ, (fun s : ℝ => g (s, 2 * x - 1)) = fun s => f (s, x) := fun x => by
    funext s
    have h2 : (1 : ℝ) / 2 + 1 / 2 * (2 * x - 1) = x := by ring
    show f (Skein.widthAffine (1 / 2) (1 / 2) (s, 2 * x - 1)) = f (s, x)
    rw [Skein.widthAffine_apply, h2]
  rw [e a, e b] at h
  exact h

/-- Two curves of a surface that cobound a smooth annulus are smoothly isotopic: each boundary
circle of the annulus is slid onto a nearby level inside the annulus, and the two levels are slid
onto each other along the annulus. -/
theorem CoboundSmoothAnnulus.smoothIsotopic {S S' : Set F} (h : CoboundSmoothAnnulus S S') :
    SmoothIsotopic S S' := by
  obtain ⟨f, hf, hper, hder, hinj, rfl, rfl⟩ := h
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨ε₀, hε₀, hl₀⟩ := exists_pos_forall_smoothIsotopic_level hf hper 0
    (fun s => hder s 0 h0m) fun s s' e => (hinj s s' 0 h0m 0 h0m e).2
  obtain ⟨ε₁, hε₁, hl₁⟩ := exists_pos_forall_smoothIsotopic_level hf hper 1
    (fun s => hder s 1 h1m) fun s s' e => (hinj s s' 1 h1m 1 h1m e).2
  set a : ℝ := min (ε₀ / 2) (1 / 2) with ha
  set b : ℝ := min (ε₁ / 2) (1 / 2) with hb
  have ha0 : 0 < a := lt_min (by linarith) (by norm_num)
  have hb0 : 0 < b := lt_min (by linarith) (by norm_num)
  have ha1 : a ≤ 1 / 2 := min_le_right _ _
  have hb1 : b ≤ 1 / 2 := min_le_right _ _
  have haε : a < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hbε : b < ε₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hA : SmoothIsotopic (range fun s => f (s, 0)) (range fun s => f (s, a)) :=
    hl₀ a (by rw [sub_zero, abs_of_pos ha0]; exact haε)
  have hB : SmoothIsotopic (range fun s => f (s, 1)) (range fun s => f (s, 1 - b)) :=
    hl₁ (1 - b) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hb0]; exact hbε)
  have hM : SmoothIsotopic (range fun s => f (s, a)) (range fun s => f (s, 1 - b)) :=
    smoothIsotopic_level_of_annulus hf hper hder hinj ⟨ha0, by linarith⟩
      ⟨by linarith, by linarith⟩
  exact (hA.trans hM).trans hB.symm

/-- Pairwise disjoint smooth simple closed curves of a surface, none of which bounds a smooth
disc and no two of which are smoothly isotopic, form a smooth primitive diagram: curves that
cobound a smooth annulus would be isotopic. -/
theorem isSmoothPrimitiveDiagram_iUnion {k : ℕ} {c : Fin k → Set F}
    (hc : ∀ j, IsSmoothSimpleClosedCurve (c j) ∧ ¬ BoundsSmoothDisk (c j))
    (hdis : Pairwise (Function.onFun Disjoint c))
    (hne : ∀ j j', SmoothIsotopic (c j) (c j') → j = j') :
    IsSmoothPrimitiveDiagram (⋃ j, c j) :=
  (isSmoothPrimitiveDiagram_iff_exists_family _).2
    ⟨k, c, hc, hdis, fun i j h => by
      have hij := hne i j h.smoothIsotopic
      subst hij
      exact not_coboundSmoothAnnulus_self _ h, rfl⟩

end Surface
