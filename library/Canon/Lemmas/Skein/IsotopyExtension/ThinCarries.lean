/-
Germs of bands carried by ambient isotopies: thin bands.
-/
import Canon.Lemmas.Skein.IsotopyExtension.Main

/-!
# Carrying germs of bands

A germ of a family of bands along its cores (`Skein.IsTwistedBandGerm`) is no family of bands, but
its thin bands are.  This file records the relation between germs which the isotopy extension
theorem produces: all sufficiently thin bands of the first are carried, point by point, to the
thin bands of the same width of the second.

## Main definitions and results

* `Skein.ThinCarries I g g'`: for all small widths `w`, the bands `(s, t) ↦ g i (s, w * t)` are
  carried to the bands `(s, t) ↦ g' i (s, w * t)` by an ambient isotopy.  The relation is
  reflexive, symmetric and transitive.
* `Skein.thinCarries_of_germ_family`: the two ends of a smooth family of germs of bands.
* `Skein.thinCarries_of_eqOn`: two maps which agree near the cores.
* `Skein.ThinCarries.isotopyCarries`: two families of bands related in this way are carried one
  to the other.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

variable (I) in
/-- All sufficiently thin bands of `g` are carried to the thin bands of the same width of `g'`:
there is `ε > 0` such that for every width `0 < w ≤ ε` an ambient isotopy carries the point
`g i (s, w * t)` to the point `g' i (s, w * t)`, for all `i`, `s` and `|t| ≤ 1`. -/
def ThinCarries (g g' : Fin n → ℝ × ℝ → M) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ Ioc 0 ε, IsotopyCarries I {x : Fin n × ℝ × ℝ | |x.2.2| ≤ 1}
    (fun x => g x.1 (x.2.1, w * x.2.2)) (fun x => g' x.1 (x.2.1, w * x.2.2))

theorem ThinCarries.refl (g : Fin n → ℝ × ℝ → M) : ThinCarries I g g :=
  ⟨1, one_pos, fun _ _ => IsotopyCarries.refl _ _⟩

theorem ThinCarries.symm {g g' : Fin n → ℝ × ℝ → M} (h : ThinCarries I g g') :
    ThinCarries I g' g := by
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, fun w hw => (h w hw).symm⟩

theorem ThinCarries.trans {g g' g'' : Fin n → ℝ × ℝ → M} (h : ThinCarries I g g')
    (h' : ThinCarries I g' g'') : ThinCarries I g g'' := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨ε', hε', h'⟩ := h'
  exact ⟨min ε ε', lt_min hε hε', fun w hw =>
    (h w ⟨hw.1, hw.2.trans (min_le_left _ _)⟩).trans (h' w ⟨hw.1, hw.2.trans (min_le_right _ _)⟩)⟩

/-- Two maps which agree on a neighbourhood of uniform width of the cores have the same thin
bands. -/
theorem thinCarries_of_eqOn {g g' : Fin n → ℝ × ℝ → M} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i s t, |t| ≤ δ → g i (s, t) = g' i (s, t)) : ThinCarries I g g' := by
  refine ⟨δ, hδ, fun w hw => (IsotopyCarries.refl _ _).congr_right fun x hx => ?_⟩
  refine h x.1 x.2.1 _ ?_
  rw [abs_mul, abs_of_pos hw.1]
  calc w * |x.2.2| ≤ w * 1 := mul_le_mul_of_nonneg_left hx hw.1.le
    _ = w := mul_one w
    _ ≤ δ := hw.2

variable [T2Space M] [IsManifold I ∞ M]

/-- **Isotopy extension for germs, thin form.**  The thin bands of the member at the time `0` of
a smooth family of germs of annuli and Möbius bands in a Hausdorff three-manifold are carried to
the thin bands of the member at the time `1`. -/
theorem thinCarries_of_germ_family (hE : Module.finrank ℝ E = 3) {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsTwistedBandGerm I (G u)) : ThinCarries I (G 0) (G 1) := by
  obtain ⟨ε, hε, hthin⟩ := exists_pos_forall_isTwistedBandFamily_thinBand hG hgerm
  refine ⟨ε, hε, fun w hw => ?_⟩
  exact isotopyCarries_family hE (G := fun u i q => G u i (q.1, w * q.2))
    (fun i => by
      have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, w * p.2.2) :=
        contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_const.mul contDiff_snd.snd))
      exact (hG i).comp h2.contMDiff)
    (fun u hu => hthin w hw u hu)

/-- Two families of annuli and Möbius bands whose thin bands are carried one to the other are
carried one to the other. -/
theorem ThinCarries.isotopyCarries (hE : Module.finrank ℝ E = 3) {g g' : Fin n → ℝ × ℝ → M}
    (h : ThinCarries I g g') (hg : IsTwistedBandFamily I g) (hg' : IsTwistedBandFamily I g') :
    IsotopyCarries I {x : Fin n × ℝ × ℝ | |x.2.2| ≤ 1} (fun x => g x.1 x.2)
      (fun x => g' x.1 x.2) := by
  obtain ⟨ε, hε, h⟩ := h
  have hw : 0 < min ε 1 := lt_min hε one_pos
  have hw1 : min ε 1 ≤ 1 := min_le_right _ _
  exact ((isotopyCarries_thinBand hE hg hw hw1).trans (h _ ⟨hw, min_le_left _ _⟩)).trans
    (isotopyCarries_thinBand hE hg' hw hw1).symm

end Skein
