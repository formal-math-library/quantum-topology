/-
Bands around the meridian circles of a tube moved by a core family, in the complement of a knot.
-/
import Canon.Knot.Complement
import Canon.Knot.Tube
import Canon.Skein.Module
import Canon.Lemmas.Knot.TubeFamily
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.BandFamilyUnion
import Canon.Lemmas.Skein.CircleBand
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.MeridianOperator.TubeCollar
import Canon.Lemmas.Skein.ModuleLift

/-!
# Moving a meridian band along a core family

Let `T` be a tube of a knot `K` of the 3-sphere and `Γ u` a core family: a smooth family of
embeddings of the open solid torus into itself which fix the core.  The band
`Skein.coreBand T (Γ u) δ ρ` is the image under `T 0 ∘ Γ u` of the annulus `[-δ, δ] × S¹(ρ)`,
a band around the meridian circle of radius `ρ`.  When `u`, the width `δ` and the radius `ρ`
vary smoothly, these bands form a deformation of bands of the complement of `K`; if they stay
off a framed link `L` of the complement, the union of `L` with the band at the time `0` and
the union with the band at the time `1` have the same class in the skein module.

## Main definitions and results

* `Skein.coreBand`: the band.
* `Skein.bandSet_coreBand`, `Skein.isBandFamily_coreBand`: it sweeps out the image of the
  annulus, and it is an embedded annulus for `0 < δ < π`.
* `Skein.FramedLink.exists_union_coreBand`: its union with a framed link that it misses.
* `Skein.mk_eq_of_coreBand_path`: the classes at the two ends of a path agree.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The band around the meridian circle of radius `ρ` of a tube `T`, of half-width `δ`, carried
by a map `Γ` of the solid torus: the map `(s, t) ↦ T 0 (Γ (δ t, ρ e^{2πis}))`. -/
def coreBand (T : Knot.Tube K) (Γ : ℝ × ℂ → ℝ × ℂ) (δ ρ : ℝ) (p : ℝ × ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  T 0 (Γ (δ * p.2, ρ • CircleBand.curve p.1))

/-- The band sweeps out the image of the annulus `[-δ, δ] × S¹(ρ)`. -/
theorem bandSet_coreBand (T : Knot.Tube K) (Γ : ℝ × ℂ → ℝ × ℂ) {δ ρ : ℝ} (hδ : 0 < δ)
    (hρ : 0 < ρ) :
    bandSet (fun _ : Fin 1 => coreBand T Γ δ ρ) =
      T 0 '' (Γ '' (Icc (-δ) δ ×ˢ sphere (0 : ℂ) ρ)) := by
  ext x
  constructor
  · rintro ⟨-, s, t, ht, rfl⟩
    have ht' := abs_le.1 ht
    refine ⟨_, ⟨(δ * t, ρ • CircleBand.curve s), ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩, rfl⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, CircleBand.norm_curve, mul_one, Real.norm_eq_abs,
      abs_of_pos hρ]
  · rintro ⟨-, ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩, rfl⟩
    have hw' : ‖w‖ = ρ := mem_sphere_zero_iff_norm.1 hw
    have hw1 : ρ⁻¹ • w ∈ range CircleBand.curve := by
      rw [CircleBand.range_curve]
      show ‖ρ⁻¹ • w‖ = 1
      rw [norm_smul, hw', Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), inv_mul_cancel₀ hρ.ne']
    obtain ⟨s, hs⟩ := hw1
    refine ⟨0, s, a / δ, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hδ, div_le_one hδ]
      exact abs_le.2 ha
    · show T 0 (Γ (δ * (a / δ), ρ • CircleBand.curve s)) = _
      rw [mul_div_cancel₀ a hδ.ne', hs, smul_inv_smul₀ hρ.ne']

/-- No point of the band of a member of a core family lies on the knot. -/
theorem coreBand_notMem_carrier (T : Knot.Tube K) {Γ : ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΓ : Knot.IsCoreFamily Γ) (u : ℝ) (δ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (p : ℝ × ℝ) :
    coreBand T (Γ u) δ ρ p ∉ K.carrier := by
  unfold coreBand
  have h0 : ρ • CircleBand.curve p.1 ≠ 0 := by
    intro h
    have hn := congrArg norm h
    rw [norm_smul, CircleBand.norm_curve, mul_one, norm_zero, norm_eq_zero] at hn
    exact hρ hn
  have h1 := hΓ.snd_ne_zero u (p := (δ * p.2, ρ • CircleBand.curve p.1)) h0
  intro h
  have h2 := (T.apply_mem_carrier_iff 0 (Γ u (δ * p.2, ρ • CircleBand.curve p.1)).1
    (Γ u (δ * p.2, ρ • CircleBand.curve p.1)).2).1 h
  exact h1 h2

/-- For `0 < δ < π` the band of a member of a core family is an embedded annulus. -/
theorem isBandFamily_coreBand (T : Knot.Tube K) {Γ : ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΓ : Knot.IsCoreFamily Γ) (u : ℝ) {δ ρ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (hρ : ρ ≠ 0) : IsBandFamily (𝓡 3) (fun _ : Fin 1 => coreBand T (Γ u) δ ρ) := by
  set ℓ : ℂ × ℝ →L[ℝ] ℝ × ℂ :=
    (δ • ContinuousLinearMap.snd ℝ ℂ ℝ).prod (ρ • ContinuousLinearMap.fst ℝ ℂ ℝ) with hℓ
  have hℓa : ∀ q : ℂ × ℝ, ℓ q = (δ * q.2, ρ • q.1) := fun q => rfl
  have hℓinj : Injective ℓ := by
    intro q q' h
    rw [hℓa, hℓa, Prod.mk.injEq] at h
    exact Prod.ext (smul_right_injective ℂ hρ h.2) (mul_left_cancel₀ hδ.ne' h.1)
  have hΓu : ContDiff ℝ ∞ (Γ u) :=
    hΓ.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hg : ContDiff ℝ ∞ fun q : ℂ × ℝ => Γ u (ℓ q) := hΓu.comp ℓ.contDiff
  have hf : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (fun q : ℂ × ℝ => T 0 (Γ u (ℓ q))) :=
    (T.contMDiff_self 0).comp hg.contMDiff
  have hd : ∀ x : ℂ × ℝ,
      Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun q : ℂ × ℝ => T 0 (Γ u (ℓ q))) x) := by
    intro x
    have hc : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (T 0 ∘ fun q : ℂ × ℝ => Γ u (ℓ q)) x =
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (Γ u (ℓ x))).comp
          (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ × ℂ) (fun q : ℂ × ℝ => Γ u (ℓ q)) x) :=
      mfderiv_comp x ((T.contMDiff_self 0).mdifferentiableAt (by simp))
        (hg.contMDiff.mdifferentiableAt (by simp))
    have hc' : (fun q : ℂ × ℝ => T 0 (Γ u (ℓ q))) = T 0 ∘ fun q : ℂ × ℝ => Γ u (ℓ q) := rfl
    have hfd : fderiv ℝ (fun q : ℂ × ℝ => Γ u (ℓ q)) x = (fderiv ℝ (Γ u) (ℓ x)).comp ℓ := by
      have h1 : HasFDerivAt (fun q : ℂ × ℝ => Γ u (ℓ q)) ((fderiv ℝ (Γ u) (ℓ x)).comp ℓ) x :=
        ((hΓu.differentiable (by simp) (ℓ x)).hasFDerivAt).comp x ℓ.hasFDerivAt
      exact h1.fderiv
    rw [hc', hc, mfderiv_eq_fderiv, hfd]
    exact (T.mfderiv_self_injective 0 _).comp ((hΓ.fderiv_inj u (ℓ x)).comp hℓinj)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hf hd
  have h := CircleBand.isBandFamily_band.comp_of_injOn hf ?_ (fun x _ => hd x)
    (fun x _ => BoundarylessManifold.isInteriorPoint)
  · have he : (fun (_ : Fin 1) (p : ℝ × ℝ) => T 0 (Γ u (ℓ (CircleBand.band p)))) =
        fun _ : Fin 1 => coreBand T (Γ u) δ ρ := by
      funext _ p
      obtain ⟨s, t⟩ := p
      rw [CircleBand.band_apply]
      rfl
    rw [← he]
    exact h
  · rw [CircleBand.bandSet_band]
    rintro x ⟨-, hx⟩ y ⟨-, hy⟩ hxy
    obtain ⟨-, h2, h1⟩ := T.injective hxy
    obtain ⟨h2', k, hk⟩ := hΓ.inj u (ℓ x) (ℓ y) h2 h1
    rw [hℓa, hℓa] at h2' hk
    simp only at h2' hk
    have hx' := abs_le.1 hx
    have hy' := abs_le.1 hy
    have hk0 : k = 0 := by
      by_contra hne
      have h3 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hne
      have h4 : |δ * x.2 - δ * y.2| = |(k : ℝ)| * (2 * Real.pi) := by
        rw [hk, abs_mul, abs_of_pos Real.two_pi_pos]
      have h5 : |δ * x.2 - δ * y.2| ≤ 2 * δ := by
        rw [abs_le]
        constructor <;> nlinarith
      nlinarith [Real.pi_pos]
    rw [hk0, Int.cast_zero, zero_mul] at hk
    have h6 : x.2 = y.2 := by
      have h7 : δ * (x.2 - y.2) = 0 := by linarith
      rcases mul_eq_zero.1 h7 with h8 | h8
      · exact absurd h8 hδ.ne'
      · linarith
    exact Prod.ext (smul_right_injective ℂ hρ h2') h6

/-- The bands of a core family, with widths and radii depending smoothly on the time, depend
smoothly on the time and the point. -/
theorem contMDiff_coreBand_family (T : Knot.Tube K) {Γ : ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΓ : Knot.IsCoreFamily Γ) {δ ρ : ℝ → ℝ} (hδ : ContDiff ℝ ∞ δ) (hρ : ContDiff ℝ ∞ ρ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℝ => coreBand T (Γ q.1) (δ q.1) (ρ q.1) q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      Γ q.1 (δ q.1 * q.2.2, ρ q.1 • CircleBand.curve q.2.1) :=
    hΓ.contDiff.comp (contDiff_fst.prodMk
      (((hδ.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd)).prodMk
        ((hρ.comp contDiff_fst).smul
          (CircleBand.contDiff_curve.comp (contDiff_fst.comp contDiff_snd)))))
  exact (T.contMDiff_self 0).comp h1.contMDiff

namespace FramedLink

/-- A framed link of the complement of a knot which misses the band of a member of a core
family has a union with this band, a framed link of the complement. -/
theorem exists_union_coreBand (T : Knot.Tube K) {Γ : ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΓ : Knot.IsCoreFamily Γ) (u : ℝ) {δ ρ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) (hρ : 0 < ρ)
    (L : FramedLink (𝓡 3) K.complement)
    (hoff : Disjoint (Subtype.val '' (L : Set K.complement))
      (T 0 '' (Γ u '' (Icc (-δ) δ ×ˢ sphere (0 : ℂ) ρ)))) :
    ∃ L' : FramedLink (𝓡 3) K.complement, Subtype.val '' (L' : Set K.complement) =
      Subtype.val '' (L : Set K.complement) ∪ T 0 '' (Γ u '' (Icc (-δ) δ ×ˢ sphere (0 : ℂ) ρ)) := by
  obtain ⟨m, c, hc, hcU, hLc⟩ := L.exists_bands_subtype_val
  have hβ := isBandFamily_coreBand T hΓ u hδ hδπ hρ.ne'
  have hd : Disjoint (bandSet c) (bandSet fun _ : Fin 1 => coreBand T (Γ u) δ ρ) := by
    rw [← hLc, bandSet_coreBand T (Γ u) hδ hρ]
    exact hoff
  have hU : ∀ j p, Fin.append c (fun _ : Fin 1 => coreBand T (Γ u) δ ρ) j p ∈ K.complement := by
    intro j p
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact hcU j p
    | right j =>
      rw [Fin.append_right]
      exact coreBand_notMem_carrier T hΓ u δ hρ.ne' p
  obtain ⟨L', hL'⟩ := exists_of_forall_mem_opens (hc.append hβ hd) hU
  exact ⟨L', by rw [hL', bandSet_append, ← hLc, bandSet_coreBand T (Γ u) hδ hρ]⟩

end FramedLink

/-- **Moving a meridian band along a core family.**  Let the bands `T 0 (Γ u ([-δ u, δ u] ×
S¹(ρ u)))`, `0 ≤ u ≤ 1`, of a core family `Γ`, with widths `0 < δ u < π` and radii `ρ u > 0`
depending smoothly on `u`, miss the framed link `L` of the complement of the knot.  Then the
unions of `L` with the band at the time `0` and with the band at the time `1` have the same
class in the skein module of the complement. -/
theorem mk_eq_of_coreBand_path (T : Knot.Tube K) {Γ : ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΓ : Knot.IsCoreFamily Γ) {δ ρ : ℝ → ℝ} (hδ : ContDiff ℝ ∞ δ) (hρ : ContDiff ℝ ∞ ρ)
    (hδ1 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < δ u ∧ δ u < Real.pi) (hρ0 : ∀ u, 0 < ρ u)
    (o : Manifold.Orientation (𝓡 3) K.complement) (R : Type*) [CommRing R] (A : Rˣ)
    {L L₀ L₁ : FramedLink (𝓡 3) K.complement}
    (hoff : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint (Subtype.val '' (L : Set K.complement))
      (T 0 '' (Γ u '' (Icc (-δ u) (δ u) ×ˢ sphere (0 : ℂ) (ρ u)))))
    (h0 : Subtype.val '' (L₀ : Set K.complement) = Subtype.val '' (L : Set K.complement) ∪
      T 0 '' (Γ 0 '' (Icc (-δ 0) (δ 0) ×ˢ sphere (0 : ℂ) (ρ 0))))
    (h1 : Subtype.val '' (L₁ : Set K.complement) = Subtype.val '' (L : Set K.complement) ∪
      T 0 '' (Γ 1 '' (Icc (-δ 1) (δ 1) ×ˢ sphere (0 : ℂ) (ρ 1)))) :
    SkeinModule.mk o R A L₀ = SkeinModule.mk o R A L₁ := by
  obtain ⟨m, c, hc, hcU, hLc⟩ := L.exists_bands_subtype_val
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hG₁ : IsBandDeformation (𝓡 3) fun _ : ℝ => c :=
    ⟨fun i => contMDiff_bands_const hc i, fun _ _ => hc⟩
  have hG₂ : IsBandDeformation (𝓡 3)
      fun (u : ℝ) (_ : Fin 1) => coreBand T (Γ u) (δ u) (ρ u) :=
    ⟨fun _ => contMDiff_coreBand_family T hΓ hδ hρ,
      fun u hu => isBandFamily_coreBand T hΓ u (hδ1 u hu).1 (hδ1 u hu).2 (hρ0 u).ne'⟩
  have hG := hG₁.append hG₂ fun u hu => by
    rw [← hLc, bandSet_coreBand T (Γ u) (hδ1 u hu).1 (hρ0 u)]
    exact hoff u hu
  have hU : ∀ (u : ℝ) (j : Fin (m + 1)) (p : ℝ × ℝ),
      Fin.append c (fun _ : Fin 1 => coreBand T (Γ u) (δ u) (ρ u)) j p ∈ K.complement := by
    intro u j p
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact hcU j p
    | right j =>
      rw [Fin.append_right]
      exact coreBand_notMem_carrier T hΓ u (δ u) (hρ0 u).ne' p
  refine SkeinModule.mk_eq_of_isotopic o R A (hG.bandIsotopic_opens hU ?_ ?_).isotopic
  · rw [h0, bandSet_append, ← hLc, bandSet_coreBand T (Γ 0) (hδ1 0 z0).1 (hρ0 0)]
  · rw [h1, bandSet_append, ← hLc, bandSet_coreBand T (Γ 1) (hδ1 1 z1).1 (hρ0 1)]

end Skein
