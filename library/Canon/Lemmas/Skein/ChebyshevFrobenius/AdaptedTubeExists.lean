/-
Existence of a tube around a band adapted to a ball which the band passes along a strip.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.AdaptedTube
import Canon.Lemmas.Skein.ChebyshevFrobenius.BandReparam
import Canon.Lemmas.Skein.ChebyshevFrobenius.Reparametrisation
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThinSqueeze
import Canon.Lemmas.Skein.ChebyshevFrobenius.TubeWeight

/-!
# Existence of tubes adapted to a ball

Let a band `c` in an oriented three-manifold `M` pass an oriented ball `φ` along a strip
`(t, s) ↦ (t, s / 4, h t)`, and let its core meet the ball only there.  Then inside any
neighbourhood of the core there is a tube around the band which is adapted to the ball
(`Skein.KCF.IsAdaptedTube`), with the frame `Skein.KCF.alongFirst h`.

The band is first reparametrised so that the window of the ball is the window `|x - 1/2| ≤ 5/16`
of the first coordinate.  The extension of the reparametrised band to `ℝ³` of
`Skein.CoreTube.exists_preservesAt_axis` is replaced near the axis over the window by the vertical
extension in the chart (`Skein.KCF.adaptMap`), and the normal plane is squeezed into a thin tube
about the axis (`Skein.KCF.thinSqueeze`), on which the map is orientation-preserving and injective
modulo the period.

## Main results

* `Skein.KCF.exists_isAdaptedTube_alongFirst`: the adapted tube of a band which passes the ball
  along a strip in the direction of the first axis.
-/

open Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Skein.KCF

open Skein.CoreTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **A tube adapted to a ball.**  A band `c` which passes the ball `φ` along the strip
`(t, s) ↦ (t, s / 4, h t)`, and whose core meets the ball only there, has inside any
neighbourhood `V` of its core a tube adapted to the ball along the frame
`Skein.KCF.alongFirst h`; the reparametrisation `S` of the band is the affine one on the
window. -/
theorem exists_isAdaptedTube_alongFirst [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ)
    {c : ℝ × ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ c) (hper : ∀ s t, c (s + 1, t) = c (s, t))
    (hinj : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I c (s, 0)))
    (hcore : ∀ s s', c (s, 0) = c (s', 0) → ∃ k : ℤ, s' = s + k)
    (hint : ∀ s, I.IsInteriorPoint (c (s, 0))) {t₀ c₀ e : ℝ} (hc₀ : c₀ ≠ 0) (he : |e| = 1)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hh1 : ∀ t, |h t| ≤ 1)
    (hstrip : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      c (t₀ + c₀ * t, e * s) = φ !₂[t, s / 4, h t])
    (hout : ∀ s, c (s, 0) ∈ φ '' standardBall → ∃ k : ℤ, |s - t₀ - k| ≤ 3 * |c₀|)
    {V : Set M} (hV : IsOpen V) (hcV : ∀ s, c (s, 0) ∈ V) :
    ∃ (S : ℝ → ℝ) (r : ℝ) (π : EuclideanSpace ℝ (Fin 3) → M),
      IsAdaptedTube o φ (alongFirst h) c S (32 * e) r π ∧ range π ⊆ V ∧
        ∀ x, |x - 1 / 2| ≤ 5 / 16 → S x = t₀ + c₀ * (8 * (x - 1 / 2)) := by
  have hφi : InjOn φ standardBall := hφ.2.2
  -- the reparametrised band
  have h6 : 6 * |c₀| < 1 := six_mul_abs_lt_one_of_strip hφi hper hh1 hstrip
  obtain ⟨S, hS, hS', ⟨m, hm, hSm⟩, haff⟩ := exists_reparametrisation (t₀ := t₀) hc₀ h6
  have he0 : 32 * e ≠ 0 := by
    refine mul_ne_zero (by norm_num) fun h0 => ?_
    rw [h0, abs_zero] at he
    exact zero_ne_one he
  obtain ⟨hbs, hbper, hbinj, hbcore, hbint⟩ :=
    isBand_reparamBand hc hper hinj hcore hint hS hS' ⟨m, hm, hSm⟩ he0
  set b : ℝ × ℝ → M := reparamBand c S (32 * e) with hb
  -- a globally injective chart of the ball
  obtain ⟨ι, hιball, hιinj, hιφ⟩ := hφ.exists_injective
  obtain ⟨hιs, hιo, -⟩ := hιball
  have hopen : IsOpen (range ι) := isOpen_range_of_preserves hιs hιo
  have hleft : ∀ y, Function.invFunOn ι univ (ι y) = y := fun y =>
    hιinj.injOn.leftInvOn_invFunOn (mem_univ y)
  have hcube : ∀ x y z : ℝ, |x| ≤ 3 → |y| ≤ 3 → |z| ≤ 3 →
      (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
    intro x y z hx hy hz k
    fin_cases k <;> simpa
  -- the band over the window, in the chart
  have hwin0 : ∀ x u : ℝ, |x - 1 / 2| ≤ 1 / 3 → |u| ≤ 1 / 32 →
      b (x, u) = ι !₂[8 * (x - 1 / 2), 8 * u, h (8 * (x - 1 / 2))] := by
    intro x u hx hu
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    obtain ⟨hu1, hu2⟩ := abs_le.1 hu
    have h1 : b (x, u) = c (t₀ + c₀ * (8 * (x - 1 / 2)), e * (32 * u)) := by
      rw [hb, reparamBand, haff x hx, show 32 * e * (x, u).2 = e * (32 * u) by ring]
    have h2 : (!₂[8 * (x - 1 / 2), 32 * u / 4, h (8 * (x - 1 / 2))] :
        EuclideanSpace ℝ (Fin 3)) = !₂[8 * (x - 1 / 2), 8 * u, h (8 * (x - 1 / 2))] := by
      rw [show 32 * u / 4 = 8 * u by ring]
    rw [h1, hstrip (8 * (x - 1 / 2)) ⟨by linarith, by linarith⟩ (32 * u)
      ⟨by linarith, by linarith⟩, h2, hιφ]
    exact hcube _ _ _ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
      ((hh1 _).trans (by norm_num))
  have hwin : ∀ (k : ℤ) (x u : ℝ), |x - 1 / 2 - k| ≤ 1 / 3 → |u| ≤ 1 / 32 →
      b (x, u) = ι !₂[8 * (x - (1 / 2 + k)), 8 * u, h (8 * (x - (1 / 2 + k)))] := by
    intro k x u hx hu
    have h1 : b (x, u) = b (x - k, u) := by
      rw [← apply_add_int_of_periodic hbper k (x - k) u, sub_add_cancel]
    rw [h1, hwin0 (x - k) u (by rwa [sub_right_comm]) hu,
      show x - k - 1 / 2 = x - (1 / 2 + k) by ring]
  -- the extension of the band, and the radius on which it stays in the chart over the window
  obtain ⟨Ψ, hΨ, hΨper, hΨb, hΨpres⟩ := exists_preservesAt_axis o hE hbs hbper hbinj hbint
  have hcos3 : Real.cos (2 * Real.pi * (1 / 3)) = -(1 / 2) := by
    rw [show 2 * Real.pi * (1 / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  obtain ⟨ρ₀, hρ₀, hρ₀box⟩ := exists_pos_forall_mem_of_window (O := Ψ ⁻¹' range ι)
    (hopen.preimage hΨ.continuous) (fun q => by rw [mem_preimage, mem_preimage, hΨper])
    (s₀ := 1 / 2) (δ := 1 / 3) (fun s hs => by
      rw [hcos3] at hs
      obtain ⟨k, hk⟩ := exists_int_abs_le_of_neg_half_le_cos hs
      have h1 : b (s, 0) ∈ range ι := by
        rw [hwin k s 0 hk (by norm_num)]
        exact mem_range_self _
      rw [mem_preimage, hΨb _ (by simp)]
      simpa using h1)
  rw [hcos3] at hρ₀box
  set ρ : ℝ := min (ρ₀ / 2) (1 / 64) with hρ
  have hρpos : 0 < ρ := lt_min (half_pos hρ₀) (by norm_num)
  have hρ1 : 2 * ρ ≤ ρ₀ := by
    have := min_le_left (ρ₀ / 2) (1 / 64)
    linarith
  have hρ2 : ρ ≤ 1 / 64 := min_le_right _ _
  have hmem : ∀ q : EuclideanSpace ℝ (Fin 3),
      -(1 / 2) ≤ Real.cos (2 * Real.pi * (q 0 - 1 / 2)) → |q 1| ≤ 2 * ρ → |q 2| ≤ 2 * ρ →
      Ψ q ∈ range ι ∧ b (q 0, q 1) ∈ range ι := by
    intro q h0 h1 h2
    refine ⟨hρ₀box q h0 (h1.trans hρ1) (h2.trans hρ1), ?_⟩
    obtain ⟨k, hk⟩ := exists_int_abs_le_of_neg_half_le_cos h0
    rw [hwin k (q 0) (q 1) hk (by linarith)]
    exact mem_range_self _
  have hsupp : ∀ q ∈ tsupport (tubeWeight ρ), Ψ q ∈ range ι ∧ b (q 0, q 1) ∈ range ι := by
    intro q hq
    obtain ⟨h0, h1, h2⟩ := tsupport_tubeWeight_subset hρpos hq
    exact hmem q h0 h1 h2
  have hpos : ∀ s : ℝ, tubeWeight ρ !₂[s, 0, 0] ≠ 0 →
      0 < ⟪Knot.cross (fderiv ℝ (Function.invFunOn ι univ ∘ b) (s, 0) (1, 0))
        (fderiv ℝ (Function.invFunOn ι univ ∘ b) (s, 0) (0, 1)),
          (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    intro s hs
    have h0 : -(1 / 2) < Real.cos (2 * Real.pi * (s - 1 / 2)) := by
      simpa using neg_half_lt_cos_of_tubeWeight_ne_zero hs
    obtain ⟨k, hk⟩ := exists_int_abs_lt_of_neg_half_lt_cos h0
    have heq : Function.invFunOn ι univ ∘ b =ᶠ[𝓝 (s, 0)] fun p : ℝ × ℝ =>
        (!₂[8 * (p.1 - (1 / 2 + k)), 8 * p.2, h (8 * (p.1 - (1 / 2 + k)))] :
          EuclideanSpace ℝ (Fin 3)) := by
      have ho1 : IsOpen ({p : ℝ × ℝ | |p.1 - 1 / 2 - k| < 1 / 3} ∩
          {p : ℝ × ℝ | |p.2| < 1 / 32}) :=
        (isOpen_lt (by fun_prop) continuous_const).inter
          (isOpen_lt (by fun_prop) continuous_const)
      filter_upwards [ho1.mem_nhds (show (s, (0 : ℝ)) ∈ {p : ℝ × ℝ | |p.1 - 1 / 2 - k| < 1 / 3} ∩
        {p : ℝ × ℝ | |p.2| < 1 / 32} from ⟨hk, by norm_num⟩)] with p hp
      show Function.invFunOn ι univ (b (p.1, p.2)) = _
      rw [hwin k p.1 p.2 hp.1.le hp.2.le, hleft]
    rw [heq.fderiv_eq, inner_cross_fderiv_frame hh (1 / 2 + k) s]
    norm_num
  -- the adapted extension
  set Ψ' : EuclideanSpace ℝ (Fin 3) → M := adaptMap ι Ψ b (tubeWeight ρ) with hΨ'
  have hΨ's : ContMDiff (𝓡 3) I ∞ Ψ' :=
    contMDiff_adaptMap hιs hιinj hιo hΨ hbs (contDiff_tubeWeight ρ) hsupp
  have hΨ'per : ∀ q, Ψ' (q + EuclideanSpace.single 0 1) = Ψ' q :=
    adaptMap_add_single hΨper hbper (tubeWeight_add_single ρ)
  have hΨ'b : ∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → Ψ' q = b (q 0, q 1) := fun q hq =>
    adaptMap_of_plane hΨb hq
  have hax : ∀ s : ℝ, Ψ' !₂[s, 0, 0] = b (s, 0) := fun s => by
    rw [hΨ'b _ (by simp)]
    simp
  have hΨ'pres : ∀ s, (Manifold.Orientation.euclidean 3).PreservesAt o Ψ' !₂[s, 0, 0] :=
    fun s => preservesAt_adaptMap_axis hιs hιinj hιo hΨ hbs hΨb (contDiff_tubeWeight ρ)
      (tubeWeight_mem_Icc ρ) hsupp s (hΨpres s) (hpos s)
  have hbV : ∀ s, b (s, 0) ∈ V := fun s => by
    rw [hb, reparamBand]
    simpa using hcV (S s)
  obtain ⟨r₁, hr₁, hbox, hinjbox⟩ :=
    exists_pos_forall_preservesAt_box hΨ's hΨ'per hax hΨ'pres hbcore hV hbV
  -- near the axis over the window the adapted extension is the chart in the frame of the strip
  have hball : ∀ x u z : ℝ, |x - 1 / 2| ≤ 1 / 3 → |u| ≤ ρ → |z| ≤ ρ →
      alongFirst h x u z ∈ standardBall := by
    intro x u z hx hu hz
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    obtain ⟨hu1, hu2⟩ := abs_le.1 hu
    obtain ⟨hz1, hz2⟩ := abs_le.1 hz
    obtain ⟨hh1', hh2'⟩ := abs_le.1 (hh1 (8 * (x - 1 / 2)))
    exact hcube _ _ _ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)
  have hadapt : ∀ x u z : ℝ, |x - 1 / 2| ≤ 1 / 3 →
      -(2 / 5) ≤ Real.cos (2 * Real.pi * (x - 1 / 2)) → |u| ≤ ρ → |z| ≤ ρ →
      Ψ' !₂[x, u, z] = ι (alongFirst h x u z) := by
    intro x u z hx hcos hu hz
    have hw1 : tubeWeight ρ !₂[x, u, z] = 1 :=
      tubeWeight_eq_one hρpos (by simpa using hcos) (by simpa using hu) (by simpa using hz)
    have hq := hmem !₂[x, u, z] (by simpa using by linarith) (by simpa using by linarith)
      (by simpa using by linarith)
    rw [hΨ', adaptMap_of_eq_one hq hw1]
    have h1 : b ((!₂[x, u, z] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[x, u, z] : EuclideanSpace ℝ (Fin 3)) 1) = b (x, u) := by simp
    rw [h1, hwin0 x u hx (by linarith), hleft]
    congr 1
    ext k
    fin_cases k <;> simp [alongFirst]
  -- off the window the adapted extension misses the inner cube near the axis
  have hK : IsClosed (φ '' innerCube) :=
    ((isCompact_centredCube (r := 5 / 2) (by norm_num)).image hφ.1.continuous).isClosed
  set δ : ℝ := Real.arccos (2 / 5) / (2 * Real.pi) with hδ
  have hcosδ : Real.cos (2 * Real.pi * δ) = 2 / 5 := by
    rw [hδ, mul_div_cancel₀ _ (by positivity), Real.cos_arccos (by norm_num) (by norm_num)]
  have hneg : ∀ x : ℝ,
      Real.cos (2 * Real.pi * (x - 0)) = -Real.cos (2 * Real.pi * (x - 1 / 2)) := fun x => by
    rw [show 2 * Real.pi * (x - 1 / 2) = 2 * Real.pi * (x - 0) - Real.pi by ring,
      Real.cos_sub_pi, neg_neg]
  obtain ⟨ρ₂, hρ₂, hoff⟩ := exists_pos_forall_mem_of_window
    (O := {q | Ψ' q ∉ φ '' innerCube}) (hK.isOpen_compl.preimage hΨ's.continuous)
    (fun q => by rw [mem_ofPred_eq, mem_ofPred_eq, hΨ'per]) (s₀ := 0) (δ := δ) (fun s hs => by
      rw [hcosδ, hneg] at hs
      rw [mem_ofPred_eq, hax]
      intro hmemK
      obtain ⟨k, hk⟩ := exists_int_abs_le_of_mem_innerCube hφi hper hc₀ hh1 hstrip hout hS hS'
        ⟨m, hm, hSm⟩ haff (x := s) (by simpa [hb, reparamBand] using hmemK)
      have h1 := neg_two_fifths_lt_cos (x := s - k) (by rwa [sub_right_comm])
      rw [show 2 * Real.pi * (s - k - 1 / 2) = 2 * Real.pi * (s - 1 / 2) - k * (2 * Real.pi) by
        ring, Real.cos_sub_int_mul_two_pi] at h1
      linarith)
  rw [hcosδ] at hoff
  -- the squeeze into a thin tube
  set a : ℝ := min (min r₁ ρ) ρ₂ / 2 with ha
  have hapos : 0 < a := half_pos (lt_min (lt_min hr₁ hρpos) hρ₂)
  have ha1 : 2 * a ≤ r₁ := by
    have := (min_le_left (min r₁ ρ) ρ₂).trans (min_le_left r₁ ρ)
    linarith
  have ha2 : 2 * a ≤ ρ := by
    have := (min_le_left (min r₁ ρ) ρ₂).trans (min_le_right r₁ ρ)
    linarith
  have ha3 : 2 * a ≤ ρ₂ := by
    have := min_le_right (min r₁ ρ) ρ₂
    linarith
  obtain ⟨hcover, hpres⟩ := isLatticeCover_comp_thinSqueeze hΨ's hΨ'per
    (fun q h1 h2 => (hbox q h1 h2).1) hinjbox hapos ha1
  have hsq : ∀ x u z : ℝ, ∃ u' z' : ℝ,
      thinSqueeze a !₂[x, u, z] = !₂[x, u', z'] ∧ |u'| ≤ 2 * a ∧ |z'| ≤ 2 * a := by
    intro x u z
    obtain ⟨h1, h2⟩ := abs_thinSqueeze_le hapos !₂[x, u, z]
    refine ⟨thinSqueeze a !₂[x, u, z] 1, thinSqueeze a !₂[x, u, z] 2, ?_, h1, h2⟩
    ext k
    fin_cases k <;> simp [thinSqueeze_apply_zero]
  refine ⟨S, a, Ψ' ∘ thinSqueeze a, ⟨hapos, ?_, hcover, hpres, hS, hS', ⟨m, hm, hSm⟩, ?_, ?_, ?_⟩,
    ?_, fun x hx => haff x (by linarith)⟩
  · rw [abs_mul, he, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    linarith
  · intro x u hu
    rw [Function.comp_apply, thinSqueeze_of_abs_le hapos (by simpa using hu)
      (by simpa using hapos.le), hΨ'b _ (by simp)]
    simp [hb, reparamBand]
  · intro x u z hx hu hz
    rw [Function.comp_apply, thinSqueeze_of_abs_le hapos (by simpa using hu) (by simpa using hz),
      hadapt x u z (by linarith) (neg_two_fifths_lt_cos hx).le (by linarith) (by linarith)]
    exact hιφ _ (hball x u z (by linarith) (by linarith) (by linarith))
  · intro x u z hx1 hx2
    obtain ⟨u', z', hq', hu', hz'⟩ := hsq x u z
    rw [Function.comp_apply, hq']
    by_cases hcos : Real.cos (2 * Real.pi * (x - 1 / 2)) ≤ -(2 / 5)
    · refine hoff !₂[x, u', z'] ?_ (by simpa using hu'.trans ha3) (by simpa using hz'.trans ha3)
      have := hneg x
      simp only [Fin.isValue, Matrix.cons_val_zero]
      linarith
    · rw [not_le] at hcos
      have hx3 := abs_lt_of_neg_half_lt_cos hx2 (by linarith)
      rw [hadapt x u' z' hx3.le hcos.le (hu'.trans ha2) (hz'.trans ha2)]
      rintro ⟨P, hP, hPeq⟩
      have hPs : P ∈ standardBall := fun k => (hP k).trans (by norm_num)
      have hPP : P = alongFirst h x u' z' := hιinj (by rw [hιφ P hPs, hPeq])
      have h0 := hP 0
      rw [hPP] at h0
      have h0' : |8 * (x - 1 / 2)| ≤ 5 / 2 := by simpa [alongFirst] using h0
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h0'
      linarith
  · rintro _ ⟨q, rfl⟩
    obtain ⟨h1, h2⟩ := abs_thinSqueeze_le hapos q
    exact (hbox _ (h1.trans ha1) (h2.trans ha1)).2

end Skein.KCF
