import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Basic
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveInverse
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Maps of the open half plane with bands

When the bands of a band surface are disjoint, a map given on the open half plane and on each band,
in the coordinates of these and agreeing where a band ends, is a map of their union, smooth and
immersed where it is so in the coordinates.

## Main definitions

* `Canon.BandSurface.domain`

## Main results

* `Canon.BandSurface.exists_extend`
* `Canon.BandSurface.contMDiffOn_of_parts`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.BandSurface

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ} {x : Fin n → S}
  (B : BandSurface I x)

/-- The open half plane with the bands. -/
def domain : Set S := B.disc '' {w | w.im < 1} ∪ ⋃ q, B.band q '' bandStrip

lemma disc_mem_domain {w : ℂ} (hw : w.im < 1) : B.disc w ∈ B.domain :=
  Or.inl (mem_image_of_mem _ hw)

lemma band_mem_domain (q : Fin B.numBands) {z : ℂ} (hz : z ∈ bandStrip) :
    B.band q z ∈ B.domain :=
  Or.inr (mem_iUnion.2 ⟨q, mem_image_of_mem _ hz⟩)

lemma core_subset_domain : B.core ⊆ B.domain :=
  union_subset subset_union_left
    (iUnion_subset fun q => subset_union_of_subset_right
      ((image_mono inter_subset_left).trans (subset_iUnion (fun q => B.band q '' bandStrip) q)) _)

lemma isInteriorPoint_of_mem_domain {p : S} (hp : p ∈ B.domain) : I.IsInteriorPoint p := by
  rcases hp with ⟨w, -, rfl⟩ | hp
  · exact B.disc_interior w
  · obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 hp
    exact B.band_interior q z hz

/-- A point of a band in the open half plane lies at one of the ends. -/
lemma eq_of_band_eq_disc {q : Fin B.numBands} {z w : ℂ} (hz : z ∈ bandStrip) (hw : w.im < 1)
    (he : B.band q z = B.disc w) :
    (z.re < 0 ∧ w = ⟨B.foot q false - B.width * z.im, 1 + z.re⟩) ∨
      (1 < z.re ∧ w = ⟨B.foot q true + B.width * z.im, 2 - z.re⟩) := by
  by_cases hs : z.re ∈ Ioo (0 : ℝ) 1
  · exact absurd he (B.band_disc q z hz hs w hw.le)
  rcases not_and_or.1 hs with h | h <;> rw [not_lt] at h
  · have := B.disc_injective ((B.band_start q z hz (by linarith)).symm.trans he)
    subst this
    simp only at hw
    exact Or.inl ⟨by linarith, rfl⟩
  · have := B.disc_injective ((B.band_end q z hz (by linarith)).symm.trans he)
    subst this
    simp only at hw
    exact Or.inr ⟨by linarith, rfl⟩

variable {B}
  (hdisj : Pairwise fun q q' => Disjoint (B.band q '' bandStrip) (B.band q' '' bandStrip))

include hdisj in
/-- A band point determines its band and its coordinates. -/
lemma band_eq_iff {q q' : Fin B.numBands} {z z' : ℂ} (hz : z ∈ bandStrip) (hz' : z' ∈ bandStrip) :
    B.band q z = B.band q' z' ↔ q = q' ∧ z = z' := by
  refine ⟨fun he => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain rfl : q = q' := by
    by_contra hne
    exact disjoint_left.1 (hdisj hne) (mem_image_of_mem _ hz) (he ▸ mem_image_of_mem _ hz')
  exact ⟨rfl, B.band_injOn q hz hz' he⟩

include hdisj in
/-- Maps of the open half plane and of the bands that agree where bands end make one map of the
union. -/
theorem exists_extend {X : Type*} [Nonempty X] (Gd : ℂ → X) (Gb : Fin B.numBands → ℂ → X)
    (hstart : ∀ q, ∀ z ∈ bandStrip, z.re < 0 →
      Gb q z = Gd ⟨B.foot q false - B.width * z.im, 1 + z.re⟩)
    (hend : ∀ q, ∀ z ∈ bandStrip, 1 < z.re →
      Gb q z = Gd ⟨B.foot q true + B.width * z.im, 2 - z.re⟩) :
    ∃ g : S → X, (∀ w : ℂ, w.im < 1 → g (B.disc w) = Gd w) ∧
      ∀ q, ∀ z ∈ bandStrip, g (B.band q z) = Gb q z := by
  classical
  let g : S → X := fun p =>
    if h : ∃ w : ℂ, w.im < 1 ∧ B.disc w = p then Gd h.choose
    else if h' : ∃ qz : Fin B.numBands × ℂ, qz.2 ∈ bandStrip ∧ B.band qz.1 qz.2 = p then
      Gb h'.choose.1 h'.choose.2
    else Classical.arbitrary X
  have hd : ∀ w : ℂ, w.im < 1 → g (B.disc w) = Gd w := fun w hw => by
    have h : ∃ v : ℂ, v.im < 1 ∧ B.disc v = B.disc w := ⟨w, hw, rfl⟩
    simp only [g, dif_pos h, B.disc_injective h.choose_spec.2]
  refine ⟨g, hd, fun q z hz => ?_⟩
  by_cases h : ∃ w : ℂ, w.im < 1 ∧ B.disc w = B.band q z
  · obtain ⟨w, hw, he⟩ := h
    rw [← he, hd w hw]
    rcases B.eq_of_band_eq_disc hz hw he.symm with ⟨hr, rfl⟩ | ⟨hr, rfl⟩
    · exact (hstart q z hz hr).symm
    · exact (hend q z hz hr).symm
  · have h' : ∃ qz : Fin B.numBands × ℂ, qz.2 ∈ bandStrip ∧ B.band qz.1 qz.2 = B.band q z :=
      ⟨(q, z), hz, rfl⟩
    obtain ⟨h1, h2⟩ := (band_eq_iff hdisj h'.choose_spec.1 hz).1 h'.choose_spec.2
    simp only [g, dif_neg h, dif_pos h']
    rw [h2, h1]

section Smooth

variable (B) [IsManifold I ∞ S]

private lemma isOpen_strip : IsOpen bandStrip := isOpen_Ioo.reProdIm isOpen_Ioo

private lemma finrank_eq :
    Module.finrank ℝ ℂ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  simp [Complex.finrank_real_complex]

private lemma disc_inverse (w : ℂ) (hw : w.im < 1) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (invFunOn B.disc {w | w.im < 1}) (B.disc w) ∧
      B.disc '' {w | w.im < 1} ∈ 𝓝 (B.disc w) :=
  contMDiffAt_invFunOn_of_immersion finrank_eq
    (isOpen_lt Complex.continuous_im continuous_const) B.disc_injective.injOn
    B.disc_smooth.contMDiffOn hw (B.disc_differential w) BoundarylessManifold.isInteriorPoint
    (B.disc_interior w)

private lemma band_inverse (q : Fin B.numBands) (z : ℂ) (hz : z ∈ bandStrip) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (invFunOn (B.band q) bandStrip) (B.band q z) ∧
      B.band q '' bandStrip ∈ 𝓝 (B.band q z) :=
  contMDiffAt_invFunOn_of_immersion finrank_eq isOpen_strip (B.band_injOn q) (B.band_smooth q) hz
    (B.band_differential q z hz) BoundarylessManifold.isInteriorPoint (B.band_interior q z hz)

/-- The half plane with the bands is open. -/
theorem isOpen_domain : IsOpen B.domain := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  rcases hp with ⟨w, hw, rfl⟩ | hp
  · exact mem_of_superset (B.disc_inverse w hw).2 subset_union_left
  · obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 hp
    exact mem_of_superset (B.band_inverse q z hz).2
      (subset_union_of_subset_right (subset_iUnion (fun q => B.band q '' bandStrip) q) _)

/-- A family of maps of the half plane with the bands that is smooth in the coordinates is
smooth. -/
theorem contMDiffOn_of_parts {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {g : ℝ → S → N}
    (hd : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) J ∞ (fun q : ℝ × ℂ => g q.1 (B.disc q.2))
      (univ ×ˢ {w | w.im < 1}))
    (hb : ∀ q, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) J ∞ (fun a : ℝ × ℂ => g a.1 (B.band q a.2))
      (univ ×ˢ bandStrip)) :
    ContMDiffOn (𝓘(ℝ).prod I) J ∞ (fun a : ℝ × S => g a.1 a.2) (univ ×ˢ B.domain) := by
  have key : ∀ {e : ℂ → S} {U : Set ℂ}, IsOpen U →
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) J ∞ (fun a : ℝ × ℂ => g a.1 (e a.2)) (univ ×ˢ U) →
      ∀ u, ∀ z ∈ U, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (invFunOn e U) (e z) ∧ e '' U ∈ 𝓝 (e z) →
        InjOn e U → ContMDiffAt (𝓘(ℝ).prod I) J ∞ (fun a : ℝ × S => g a.1 a.2) (u, e z) := by
    intro e U hU hg u z hz hinv hinj
    have hback : invFunOn e U (e z) = z := hinj.leftInvOn_invFunOn hz
    have h1 : ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) ∞
        (fun a : ℝ × S => (a.1, invFunOn e U a.2)) (u, e z) :=
      contMDiffAt_fst.prodMk (hinv.1.comp (u, e z) contMDiffAt_snd)
    refine ((hg.contMDiffAt ((isOpen_univ.prod hU).mem_nhds (show (u, invFunOn e U (e z)) ∈ _ from
      ⟨trivial, hback.symm ▸ hz⟩))).comp (u, e z) h1).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hinv.2] with a ha
    simp only [comp_apply, invFunOn_eq ha]
  rintro ⟨u, p⟩ ⟨-, hp⟩
  rcases hp with ⟨w, hw, rfl⟩ | hp
  · exact (key (isOpen_lt Complex.continuous_im continuous_const) hd u w hw (B.disc_inverse w hw)
      B.disc_injective.injOn).contMDiffWithinAt
  · obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 hp
    exact (key isOpen_strip (hb q) u z hz (B.band_inverse q z hz)
      (B.band_injOn q)).contMDiffWithinAt

/-- A map of the half plane with the bands that is immersed in the coordinates is immersed. -/
theorem injective_mfderiv_of_parts {g : S → S} (hg : ContMDiffOn I I ∞ g B.domain)
    (hd : ∀ w : ℂ, w.im < 1 → Injective (mfderiv 𝓘(ℝ, ℂ) I (g ∘ B.disc) w))
    (hb : ∀ q, ∀ z ∈ bandStrip, Injective (mfderiv 𝓘(ℝ, ℂ) I (g ∘ B.band q) z)) :
    ∀ p ∈ B.domain, Injective (mfderiv I I g p) := by
  have key : ∀ {e : ℂ → S} {z : ℂ}, e z ∈ B.domain → MDifferentiableAt 𝓘(ℝ, ℂ) I e z →
      Injective (mfderiv 𝓘(ℝ, ℂ) I e z) → Injective (mfderiv 𝓘(ℝ, ℂ) I (g ∘ e) z) →
      Injective (mfderiv I I g (e z)) := by
    intro e z hez he hei hi
    rw [mfderiv_comp z ((hg.contMDiffAt (B.isOpen_domain.mem_nhds hez)).mdifferentiableAt
      (by simp)) he] at hi
    exact fun v w h => by
      have hsurj : Surjective (mfderiv 𝓘(ℝ, ℂ) I e z).toLinearMap :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrank_eq).1 hei
      obtain ⟨a, rfl⟩ := hsurj v
      obtain ⟨b, rfl⟩ := hsurj w
      exact congrArg _ (hi h)
  intro p hp
  rcases hp with ⟨w, hw, rfl⟩ | hp
  · exact key (B.disc_mem_domain hw) ((B.disc_smooth w).mdifferentiableAt (by simp))
      (B.disc_differential w) (hd w hw)
  · obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 hp
    exact key (B.band_mem_domain q hz)
      (((B.band_smooth q).contMDiffAt (isOpen_strip.mem_nhds hz)).mdifferentiableAt (by simp))
      (B.band_differential q z hz) (hb q z hz)

end Smooth

end Canon.BandSurface
