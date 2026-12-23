/-
Threading polynomials along germs of bands.
-/
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.ThreadFamily
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadSpectators

/-!
# Threading along germs of bands

All sufficiently thin bands of a germ of bands (`Skein.IsBandGerm`) form families of bands, and
threading polynomials along them gives one element of the skein module, independent of the width:
the threading `Skein.germThread` along the germ.  It is invariant under smooth deformations
through germs, so an identity between threadings is checked on the cores and their first
derivatives only.

## Main results

* `Skein.IsBandGerm.germThread_eq`: the threading along any thin band family of the germ.
* `Skein.IsBandFamily.germThread_eq`: for a family of bands it is the threading along it.
* `Skein.germThread_eq_of_family`: invariance under deformations through germs.
* `Skein.germThread_congr`: the threading depends on the maps near the cores only.
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R]
  (o : Manifold.Orientation I M) (A : Rˣ)

open Classical in
/-- The threading of polynomials along a germ of bands: the threading along its bands of one
sufficiently small width, and `0` when no thin bands form families of bands. -/
def germThread {n : ℕ} (P : Fin n → R[X]) (b : Fin n → ℝ × ℝ → M) : SkeinModule o R A :=
  if h : ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ Ioc 0 ε, IsBandFamily I (thinBand w b) then
    threadFamily o A P (thinBand h.choose b) else 0

/-- The sufficiently thin bands of a germ form families of bands. -/
theorem IsBandGerm.exists_pos_thinBand {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ Ioc 0 ε, IsBandFamily I (thinBand w b) := by
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_isBandFamily_thinBand (Φ := fun _ => b)
    (fun i => (hb.1 i).comp (contMDiff_iff_contDiff.2 contDiff_snd)) fun _ _ => hb
  exact ⟨ε, hε, fun w hw => h 0 (left_mem_Icc.2 zero_le_one) w hw.1 hw.2⟩

/-- Two widths at which the thin bands of a map form families of bands give the same
threading. -/
theorem thread_thinBand_eq_thread_thinBand {n : ℕ} {b : Fin n → ℝ × ℝ → M} {w w' : ℝ}
    (hw : 0 < w) (hw' : 0 < w') (h : IsBandFamily I (thinBand w b))
    (h' : IsBandFamily I (thinBand w' b)) (P : Fin n → R[X]) :
    threadFamily o A P (thinBand w b) = threadFamily o A P (thinBand w' b) := by
  have key : ∀ {u v : ℝ}, 0 < u → u ≤ v → IsBandFamily I (thinBand v b) →
      threadFamily o A P (thinBand u b) = threadFamily o A P (thinBand v b) := by
    intro u v hu huv hv
    have hv0 : 0 < v := hu.trans_le huv
    rw [← KCF.thread_comp_mul_snd (A := A) hv (ρ := fun _ => u / v) (fun _ => div_pos hu hv0)
      (fun _ => (div_le_one hv0).2 huv) P]
    congr 1
    funext i p
    show thinBand u b i (p.1, p.2) = thinBand v b i (p.1, u / v * p.2)
    rw [thinBand_apply, thinBand_apply, ← mul_assoc, mul_div_cancel₀ u hv0.ne']
  rcases le_total w w' with hle | hle
  · exact key hw hle h'
  · exact (key hw' hle h).symm

/-- The threading along a germ is the threading along any family of its thin bands. -/
theorem IsBandGerm.germThread_eq {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) {w : ℝ}
    (hw : 0 < w) (h : IsBandFamily I (thinBand w b)) (P : Fin n → R[X]) :
    germThread o A P b = threadFamily o A P (thinBand w b) := by
  have hex := hb.exists_pos_thinBand
  rw [germThread, dif_pos hex]
  obtain ⟨h0, hfam⟩ := hex.choose_spec
  exact thread_thinBand_eq_thread_thinBand o A h0 hw (hfam _ ⟨h0, le_rfl⟩) h P

/-- For a family of bands the threading along its germ is the threading along the family. -/
theorem IsBandFamily.germThread_eq {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (P : Fin n → R[X]) : germThread o A P b = threadFamily o A P b := by
  rw [hb.isBandGerm.germThread_eq o A one_pos (by rwa [thinBand_one]) P, thinBand_one]

/-- **Invariance under deformations through germs.**  Threading along the two ends of a smooth
family of germs of bands gives the same element. -/
theorem germThread_eq_of_family {n : ℕ} {Φ : ℝ → Fin n → ℝ × ℝ → M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (Φ u)) (P : Fin n → R[X]) :
    germThread o A P (Φ 0) = germThread o A P (Φ 1) := by
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_isBandFamily_thinBand hΦ hgerm
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [(hgerm 0 h0).germThread_eq o A hε (h 0 h0 ε hε le_rfl) P,
    (hgerm 1 h1).germThread_eq o A hε (h 1 h1 ε hε le_rfl) P]
  refine thread_eq_of_family o A (B := fun u => thinBand ε (Φ u)) (fun i => ?_)
    (fun u hu => h u hu ε hε le_rfl) P
  exact (hΦ i).comp (contMDiff_iff_contDiff.2
    (contDiff_fst.prodMk ((contDiff_widthAffine 0 ε).comp contDiff_snd)))

/-- The threading along germs depends on the maps near the cores only. -/
theorem germThread_congr {n : ℕ} {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b)
    (hb' : IsBandGerm I b') {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ i s t, |t| ≤ δ → b i (s, t) = b' i (s, t)) (P : Fin n → R[X]) :
    germThread o A P b = germThread o A P b' := by
  obtain ⟨ε, hε, h⟩ := hb.exists_pos_thinBand
  obtain ⟨ε', hε', h'⟩ := hb'.exists_pos_thinBand
  have hw : 0 < min δ (min ε ε') := lt_min hδ (lt_min hε hε')
  rw [hb.germThread_eq o A hw
      (h _ ⟨hw, (min_le_right _ _).trans (min_le_left _ _)⟩) P,
    hb'.germThread_eq o A hw
      (h' _ ⟨hw, (min_le_right _ _).trans (min_le_right _ _)⟩) P]
  refine KCF.thread_congr_of_eqOn (fun i s t ht => ?_) P
  rw [thinBand_apply, thinBand_apply]
  refine heq i s _ ?_
  rw [abs_mul, abs_of_pos hw]
  exact (mul_le_of_le_one_right hw.le ht).trans (min_le_left _ _)

end Skein
