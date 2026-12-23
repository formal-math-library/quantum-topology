/-
The band around a meridian of a tube, and its union with a framed link of a link complement.
-/
import Canon.Knot.Complement
import Canon.Knot.Tube
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.CircleBand
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.Stack

/-!
# Meridian bands

A tube `T` of a link `K` in a 3-manifold carries, around each component, the meridian circle
`θ ↦ T i (0, e^{iθ})` of the boundary torus.  Thickened along the component it is the annulus
`T i ([-δ, δ] × S¹)`, a band around the meridian.  For `0 < δ < π` this annulus is embedded: it is
swept out by the band `(s, t) ↦ T i (δ t, e^{2πis})`.

## Main definitions and results

* `Skein.meridianBand T i δ`: the band `(s, t) ↦ T i (δ t, e^{2πis})`.
* `Skein.isBandFamily_meridianBand`: for `0 < δ < π` it is an embedded annulus.
* `Skein.bandSet_meridianBand`: it sweeps out `T i ([-δ, δ] × S¹)`.
* `Skein.FramedLink.exists_union_meridianBand`: a framed link of the complement of `K` that
  misses the closed tube of `T` has a union with the meridian band, a framed link of the
  complement with one component more.
* `Skein.FramedLink.exists_tube_disjoint`: every framed link of the complement of a link of the
  3-sphere misses the closed tube of some tube of the link.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Skein

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {K : Knot.Link (𝓡 3) M n}

/-- The band of half-width `δ` around the meridian circle of the `i`-th solid torus of a tube:
the map `(s, t) ↦ T i (δ t, e^{2πis})`. -/
def meridianBand (T : Knot.Tube K) (i : Fin n) (δ : ℝ) (p : ℝ × ℝ) : M :=
  T i (δ * p.2, CircleBand.curve p.1)

/-- The band around the meridian sweeps out the image of `[-δ, δ] × S¹` under the tube. -/
theorem bandSet_meridianBand (T : Knot.Tube K) (i : Fin n) {δ : ℝ} (hδ : 0 < δ) :
    bandSet (fun _ : Fin 1 => meridianBand T i δ) = T i '' (Icc (-δ) δ ×ˢ sphere (0 : ℂ) 1) := by
  ext x
  constructor
  · rintro ⟨-, s, t, ht, rfl⟩
    have ht' := abs_le.1 ht
    refine ⟨(δ * t, CircleBand.curve s), ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    exact CircleBand.norm_curve s
  · rintro ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw' : w ∈ range CircleBand.curve := by
      rw [CircleBand.range_curve]
      exact mem_sphere_zero_iff_norm.1 hw
    obtain ⟨s, rfl⟩ := hw'
    refine ⟨0, s, u / δ, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hδ, div_le_one hδ]
      exact abs_le.2 hu
    · show T i (δ * (u / δ), CircleBand.curve s) = _
      rw [mul_div_cancel₀ u hδ.ne']

/-- The meridian band lies on the boundary torus of the tube, hence in the closed tube. -/
theorem bandSet_meridianBand_subset_closedTube (T : Knot.Tube K) (i : Fin n) {δ : ℝ}
    (hδ : 0 < δ) : bandSet (fun _ : Fin 1 => meridianBand T i δ) ⊆ T.closedTube := by
  rw [bandSet_meridianBand T i hδ]
  rintro _ ⟨p, hp, rfl⟩
  refine mem_iUnion.2 ⟨i, p, ⟨mem_univ _, ?_⟩, rfl⟩
  exact sphere_subset_closedBall hp.2

/-- No point of the meridian band lies on the link. -/
theorem meridianBand_notMem_carrier (T : Knot.Tube K) (i : Fin n) (δ : ℝ) (p : ℝ × ℝ) :
    meridianBand T i δ p ∉ K.carrier := by
  intro h
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
  have h1 : T j (t, 0) = T i (δ * p.2, CircleBand.curve p.1) := (T.core j t).trans ht
  have h2 : (0 : ℂ) = CircleBand.curve p.1 := (T.injective h1).2.1
  have h3 := CircleBand.norm_curve p.1
  rw [← h2, norm_zero] at h3
  exact zero_ne_one h3

/-- For `0 < δ < π` the band around the meridian of a tube is an embedded annulus. -/
theorem isBandFamily_meridianBand (T : Knot.Tube K) (i : Fin n) {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < Real.pi) : IsBandFamily (𝓡 3) (fun _ : Fin 1 => meridianBand T i δ) := by
  have hℓ : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun q : ℂ × ℝ => (δ * q.2, q.1)) :=
    ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd).prodMk contMDiff_fst
  have hℓ' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℂ => (q.2, δ⁻¹ * q.1)) :=
    contMDiff_snd.prodMk ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst)
  have hf : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (fun q : ℂ × ℝ => T i (δ * q.2, q.1)) :=
    (T.contMDiff i).comp hℓ
  have h := CircleBand.isBandFamily_band.comp_of_injOn hf ?_ ?_ ?_
  · have he : (fun (_ : Fin 1) (p : ℝ × ℝ) => T i (δ * (CircleBand.band p).2, (CircleBand.band p).1))
        = fun _ : Fin 1 => meridianBand T i δ := by
      funext _ p
      obtain ⟨s, t⟩ := p
      rw [CircleBand.band_apply]
      rfl
    rw [← he]
    exact h
  · rw [CircleBand.bandSet_band]
    rintro x ⟨-, hx⟩ y ⟨-, hy⟩ hxy
    obtain ⟨-, h1, k, hk⟩ := T.injective hxy
    have hx' := abs_le.1 hx
    have hy' := abs_le.1 hy
    have hk0 : k = 0 := by
      by_contra hne
      have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hne
      have h3 : |δ * x.2 - δ * y.2| = |(k : ℝ)| * (2 * Real.pi) := by
        rw [hk, abs_mul, abs_of_pos Real.two_pi_pos]
      have h4 : |δ * x.2 - δ * y.2| ≤ 2 * δ := by
        rw [abs_le]
        constructor <;> nlinarith
      nlinarith [Real.pi_pos]
    rw [hk0, Int.cast_zero, zero_mul] at hk
    have h5 : x.2 = y.2 := by
      have h6 : δ * (x.2 - y.2) = 0 := by linarith
      rcases mul_eq_zero.1 h6 with h7 | h7
      · exact absurd h7 hδ.ne'
      · linarith
    exact Prod.ext h1 h5
  · intro x _
    have h1 : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
        (fun q : ℂ × ℝ => (δ * q.2, q.1)) x := hℓ.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (δ * x.2, x.1) :=
      (T.contMDiff i).mdifferentiableAt (by simp)
    have h3 : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (fun q : ℂ × ℝ => T i (δ * q.2, q.1)) x =
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (δ * x.2, x.1)).comp
          (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
            (fun q : ℂ × ℝ => (δ * q.2, q.1)) x) :=
      mfderiv_comp x h2 h1
    rw [h3]
    refine (T.mfderiv_injective i _).comp ?_
    refine injective_mfderiv_of_leftInverse (g := fun q : ℝ × ℂ => (q.2, δ⁻¹ * q.1)) h1
      (hℓ'.mdifferentiableAt (by simp)) fun y => ?_
    show (y.1, δ⁻¹ * (δ * y.2)) = y
    rw [inv_mul_cancel_left₀ hδ.ne']
  · intro x _
    exact BoundarylessManifold.isInteriorPoint

namespace FramedLink

/-- A framed link of the complement of a link that misses the closed tube of a tube `T` has a
union with the band around the meridian of `T`: a framed link of the complement, with one
component more. -/
theorem exists_union_meridianBand [IsManifold (𝓡 3) ∞ M] [T2Space M] (T : Knot.Tube K) (i : Fin n)
    {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) (L : FramedLink (𝓡 3) K.complement)
    (hL : Disjoint (Subtype.val '' (L : Set K.complement)) T.closedTube) :
    ∃ L' : FramedLink (𝓡 3) K.complement,
      Subtype.val '' (L' : Set K.complement) =
        Subtype.val '' (L : Set K.complement) ∪ T i '' (Icc (-δ) δ ×ˢ sphere (0 : ℂ) 1) ∧
      L'.numComponentsB = L.numComponentsB + 1 := by
  obtain ⟨m, b₀, hb₀, hL₀⟩ := L.exists_bands
  have hL₀' : (L : Set K.complement) = bandSet b₀ := hL₀
  have hm : L.numComponentsB = m := numComponents_eq hb₀ hL₀'
  have hval : Subtype.val '' (L : Set K.complement) = bandSet fun j p => (b₀ j p : M) := by
    rw [hL₀', bandSet_comp]
  have hβ := isBandFamily_meridianBand T i hδ hδπ
  have hd : Disjoint (bandSet fun j p => (b₀ j p : M))
      (bandSet fun _ : Fin 1 => meridianBand T i δ) := by
    rw [← hval]
    exact hL.mono_right (bandSet_meridianBand_subset_closedTube T i hδ)
  have happ := hb₀.subtype_val.append hβ hd
  have hU : ∀ j p, Fin.append (fun j p => (b₀ j p : M)) (fun _ : Fin 1 => meridianBand T i δ) j p ∈
      K.complement := by
    intro j p
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact (b₀ j p).2
    | right j =>
      rw [Fin.append_right]
      exact meridianBand_notMem_carrier T i δ p
  have happ' := IsBandFamily.of_subtype_val (U := K.complement)
    (b := fun j p => (⟨Fin.append (fun j p => (b₀ j p : M))
      (fun _ : Fin 1 => meridianBand T i δ) j p, hU j p⟩ : K.complement)) happ
  obtain ⟨L', hL'⟩ := exists_of_forall_mem_opens (U := K.complement) happ hU
  have hL'' : (L' : Set K.complement) = bandSet fun j p =>
      (⟨Fin.append (fun j p => (b₀ j p : M)) (fun _ : Fin 1 => meridianBand T i δ) j p,
        hU j p⟩ : K.complement) := by
    apply Set.image_injective.2 Subtype.val_injective
    rw [hL']
    exact bandSet_comp Subtype.val fun j p =>
      (⟨Fin.append (fun j p => (b₀ j p : M)) (fun _ : Fin 1 => meridianBand T i δ) j p,
        hU j p⟩ : K.complement)
  refine ⟨L', ?_, ?_⟩
  · rw [hL', bandSet_append, ← hval, bandSet_meridianBand T i hδ]
  · rw [hm]
    exact numComponents_eq happ' hL''

/-- Every framed link of the complement of a link of the 3-sphere misses the closed tube of some
tube of the link. -/
theorem exists_tube_disjoint {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (L : FramedLink (𝓡 3) K.complement) :
    ∃ T : Knot.Tube K, Disjoint (Subtype.val '' (L : Set K.complement)) T.closedTube := by
  have hc : IsClosed (Subtype.val '' (L : Set K.complement)) :=
    (L.isCompact_coe.image continuous_subtype_val).isClosed
  have hK : K.carrier ⊆ (Subtype.val '' (L : Set K.complement))ᶜ := by
    rintro x hx ⟨y, -, rfl⟩
    exact y.2 hx
  obtain ⟨T, hT⟩ := Knot.Tube.exists_closedTube_subset_sphere K hc.isOpen_compl hK
  exact ⟨T, disjoint_left.2 fun x hx hx' => hT hx' hx⟩

end FramedLink

end Skein
