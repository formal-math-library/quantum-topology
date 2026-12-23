import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Crossing.Field

/-!
# Cores at varying levels

The core of a band raised to a level which depends on the time, with a field given in the
coordinates of the band which is level wherever the level changes, is a framed curve. Families of
such curves which keep apart give isotopic links.

## Main results

* `LayerCollar.isIsotopicVia_of_graphs`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.LayerCollar

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  (c : LayerCollar F)

/-- The level may be moved into the last coordinate of a thickened band. -/
theorem fderiv_thickBand_level (A : SignedBand F) {z y z' y' : ℝ} (hz : z + y = z' + y') (p : ℝ × ℝ)
    (v : (ℝ × ℝ) × ℝ) :
    fderiv ℝ (c.thickBand A z) (p, y) v = fderiv ℝ (c.thickBand A z') (p, y') v :=
  c.fderiv_eq_of_parts_eq rfl hz rfl rfl

/-- The velocity of a core raised to a varying level. -/
theorem hasDerivAt_thickBand_level (A : SignedBand F) {ζ : ℝ → ℝ} {d t : ℝ}
    (hζ : HasDerivAt ζ d t) :
    HasDerivAt (fun s => c.thickBand A (ζ s) ((s, 0), 0))
      (fderiv ℝ (c.thickBand A (ζ t)) ((t, 0), 0) ((1, 0), d)) t := by
  have hl : HasDerivAt (fun s : ℝ => (((s, (0 : ℝ)) : ℝ × ℝ), ζ s)) (((1 : ℝ), (0 : ℝ)), d) t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))).prodMk hζ
  rw [c.fderiv_thickBand_level A (show ζ t + 0 = 0 + ζ t by ring)]
  refine (((c.contDiff_thickBand A 0).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    hl).congr_of_eventuallyEq (.of_forall fun s => ?_)
  simp [thickBand]

/-- A field off the core, level where the level changes, frames a raised core. -/
theorem ne_smul_deriv_thickBand_level (A : SignedBand F) {ζ : ℝ → ℝ} {t : ℝ}
    (hζ : DifferentiableAt ℝ ζ t) {w : (ℝ × ℝ) × ℝ} (hne : w.1.2 ≠ 0 ∨ w.2 ≠ 0)
    (hflat : deriv ζ t ≠ 0 → w.2 = 0) (r : ℝ) :
    fderiv ℝ (c.thickBand A (ζ t)) ((t, 0), 0) w ≠
      r • deriv (fun s => c.thickBand A (ζ s) ((s, 0), 0)) t := fun h => by
  rw [(c.hasDerivAt_thickBand_level A hζ.hasDerivAt).deriv, ← map_smul] at h
  obtain rfl := c.injective_fderiv_thickBand A _ _ h
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, ne_eq, not_true, false_or] at hne hflat
  exact hne (hflat fun h0 => hne (by rw [h0, mul_zero]))

/-- Families of cores at varying levels which keep apart, with fields level where the levels
change, give isotopic links. -/
theorem isIsotopicVia_of_graphs {L L' : SpatialFramedLink}
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (A : Fin L.numComponents → SignedBand F)
    (ζ : Fin L.numComponents → ℝ → ℝ → ℝ) (w : Fin L.numComponents → ℝ → ℝ → (ℝ × ℝ) × ℝ)
    (hζ : ∀ i, ContDiff ℝ ∞ (uncurry (ζ i))) (hζp : ∀ i u, Periodic (ζ i u) 1)
    (hw : ∀ i, ContDiff ℝ ∞ (uncurry (w i))) (hwp : ∀ i u, Periodic (w i u) 1)
    (hne : ∀ i u t, (w i u t).1.2 ≠ 0 ∨ (w i u t).2 ≠ 0)
    (hflat : ∀ i u t, deriv (ζ i u) t ≠ 0 → (w i u t).2 = 0)
    (hsep : ∀ u i j s t, i ≠ j → ζ i u s = ζ j u t → (A i).band (s, 0) ≠ (A j).band (t, 0))
    (h0 : ∀ i t, L.curve i t = c.thickBand (A i) (ζ i 0 t) ((t, 0), 0))
    (hW0 : ∀ i t, L.framing i t =
      fderiv ℝ (c.thickBand (A i) (ζ i 0 t)) ((t, 0), 0) (w i 0 t))
    (h1 : ∀ i t, L'.curve (e i) t = c.thickBand (A i) (ζ i 1 t) ((t, 0), 0))
    (hW1 : ∀ i t, L'.framing (e i) t =
      fderiv ℝ (c.thickBand (A i) (ζ i 1 t)) ((t, 0), 0) (w i 1 t)) :
    L.IsIsotopicVia L' e := by
  have hH : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c.thickBand (A i) (ζ i q.1 q.2) ((q.2, 0), 0) :=
    fun i => by
      convert (c.contDiff_thickBand (A i) 0).comp
        ((contDiff_snd.prodMk (contDiff_const (c := (0 : ℝ)))).prodMk (hζ i)) using 1
      funext q
      simp [thickBand, uncurry]
  have hd : ∀ i u t, DifferentiableAt ℝ (ζ i u) t := fun i u t =>
    ((hζ i).comp ((contDiff_const (c := u)).prodMk contDiff_id)).differentiable (by simp) t
  have hW : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      fderiv ℝ (c.thickBand (A i) (ζ i q.1 q.2)) ((q.2, 0), 0) (w i q.1 q.2) := fun i => by
    convert ((((c.contDiff_thickBand (A i) 0).fderiv_right le_rfl).comp
      ((contDiff_snd.prodMk (contDiff_const (c := (0 : ℝ)))).prodMk (hζ i))).clm_apply
        (hw i)) using 1
    exact funext fun q =>
      c.fderiv_thickBand_level (A i) (show ζ i q.1 q.2 + 0 = 0 + ζ i q.1 q.2 by ring) _ _
  refine SpatialFramedLink.isIsotopicVia_of_family e
    (H := fun i u t => c.thickBand (A i) (ζ i u t) ((t, 0), 0))
    (W := fun i u t => fderiv ℝ (c.thickBand (A i) (ζ i u t)) ((t, 0), 0) (w i u t))
    hH hW (fun i u t => ?_) (fun i u t h => ?_) (fun u i j s t h => ?_)
    (fun i u => ⟨(hW i).comp ((contDiff_const (c := u)).prodMk contDiff_id), fun t => ?_,
      fun t r => c.ne_smul_deriv_thickBand_level (A i) (hd i u t) (hne i u t) (hflat i u t) r⟩)
    (fun i => (funext (h0 i)).symm) (fun i => (funext (hW0 i)).symm) (fun i => (funext (h1 i)).symm)
    fun i => (funext (hW1 i)).symm
  · simp only [hζp i u t, thickBand, (A i).isAnnularBand.periodic]
  · rw [(c.hasDerivAt_thickBand_level (A i) (hd i u t).hasDerivAt).deriv] at h
    have h' := c.injective_fderiv_thickBand _ _ _ (h.trans (map_zero _).symm)
    simp at h'
  · obtain ⟨hp, hl⟩ := Prod.ext_iff.1 (c.injective h)
    simp only [add_zero] at hl
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, ((A i).isAnnularBand.injective_mod _ _ hp).2⟩
    · exact absurd hp (hsep u i j s t hij hl)
  · simp only [hζp i u t, hwp i u t]
    have hk := c.fderiv_thickBand_add_int (A i) (ζ i u t) ((t, 0), 0) 1
    simp only [Prod.mk_add_mk, add_zero, Int.cast_one] at hk
    rw [hk]

end Canon.LayerCollar
