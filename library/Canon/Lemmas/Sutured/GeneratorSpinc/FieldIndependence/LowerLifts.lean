/-
Lifts of two compatible fields that correspond where their segment has no zero.
-/
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.InvariantLog
import Canon.Lemmas.Sutured.GeneratorSpinc.LowerSpinor

/-!
# Corresponding lifts over the lower side

Two fields with the boundary condition have lifts to spinors over the lower side.  On a closed set
that the flow carries downwards, that holds no saddle and where the segment of the fields has no
zero, the second lift can be made the projection of the first.

## Main results

* `EulerVect.snap_ne_zero_of_segment`: the projection along a segment without zeros is not zero.
* `Sutured.BalancedDiagram.exists_lifts_eq_snap`: the lifts.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function PoleDegree EulerVect ContinuousLog ComplexConjugate
open FloerAnalysis.SpinClass (snap isSpinor_snap continuousOn_snap snap_eq_self)

noncomputable section

namespace EulerVect

/-- The projection of a spinor to the end of a segment without zeros is not zero. -/
theorem project_ne_zero_of_segment {n n' : ℝ × ℂ} {s : ℂ × ℂ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • n + t • n' ≠ 0) (hs : IsSpinor n s) (hs0 : s ≠ 0) :
    project n' s ≠ 0 := by
  have hn : n ≠ 0 := by simpa using hseg 0 (by simp)
  have hn' : n' ≠ 0 := by simpa using hseg 1 (by simp)
  intro hp
  obtain ⟨c, hc, e⟩ := FloerAnalysis.SpinClass.exists_pos_smul_of_project_eq_zero (u := -n)
    (neg_ne_zero.2 hn) hn' (by rwa [neg_neg]) hs0 hp
  refine hseg (1 / (1 + c)) ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩ ?_
  rw [e, smul_neg, smul_neg, smul_smul, ← sub_eq_add_neg, ← sub_smul,
    show 1 - 1 / (1 + c) - 1 / (1 + c) * c = 0 by field_simp; ring, zero_smul]

/-- The projection of a spinor along a segment without zeros is not zero. -/
theorem snap_ne_zero_of_segment {n n' : ℝ × ℂ} {s : ℂ × ℂ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • n + t • n' ≠ 0) (hs : IsSpinor n s) (hs0 : s ≠ 0) :
    snap n' s ≠ 0 := fun h => by
  have hn' : n' ≠ 0 := by simpa using hseg 1 (by simp)
  have hl : ((2 * len n' : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (by have := len_pos hn'; positivity))
  simp only [snap, Prod.mk_eq_zero, mul_eq_zero, hl, false_or] at h
  exact project_ne_zero_of_segment hseg hs hs0 (Prod.ext h.1 h.2)

/-- Over two vectors of the closed upper half space the projections of `(1, 0)` differ by a factor
in the slit plane. -/
theorem spinorFactor_project_north_mem_slitPlane {n n' : ℝ × ℂ} (hn : 0 ≤ n.1) (hn' : 0 ≤ n'.1)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • n + t • n' ≠ 0) :
    spinorFactor (project n' (1, 0)) (snap n' (project n (1, 0))) ∈ Complex.slitPlane := by
  have h0 : n ≠ 0 := by simpa using hseg 0 (by simp)
  have h0' : n' ≠ 0 := by simpa using hseg 1 (by simp)
  have ha : 0 < len n + n.1 := add_pos_of_pos_of_nonneg (len_pos h0) hn
  have ha' : 0 < len n' + n'.1 := add_pos_of_pos_of_nonneg (len_pos h0') hn'
  have hb : ‖n.2‖ ≤ len n + n.1 := by linarith [Sutured.norm_snd_le_len n]
  have hb' : ‖n'.2‖ ≤ len n' + n'.1 := by linarith [Sutured.norm_snd_le_len n']
  have hσ : project n' (1, 0) ≠ 0 :=
    Sutured.project_north_ne_zero (Sutured.neg_fst_lt_norm_snd hn' h0')
  have hS : snap n' (project n (1, 0)) ≠ 0 := snap_ne_zero_of_segment hseg (isSpinor_project _ _)
    (Sutured.project_north_ne_zero (Sutured.neg_fst_lt_norm_snd hn h0))
  set lam := spinorFactor (project n' (1, 0)) (snap n' (project n (1, 0)))
  have e : snap n' (project n (1, 0)) =
      (lam * (project n' (1, 0)).1, lam * (project n' (1, 0)).2) :=
    eq_spinorFactor h0' (isSpinor_project n' (1, 0)) hσ (isSpinor_snap n' (project n (1, 0)))
  have hne : lam ≠ 0 := fun h => hS (e.trans (by simp [h]))
  have hl := len_pos h0'
  have hval : lam * ((len n' + n'.1 : ℝ) : ℂ) = ((2 * len n' : ℝ) : ℂ)⁻¹ *
      (((len n' + n'.1) * (len n + n.1) : ℝ) + conj n'.2 * n.2) := by
    have e1 := congrArg Prod.fst e
    simp only [project, snap, mul_one, mul_zero, add_zero] at e1
    rw [← e1]
    push_cast
    ring
  have hre : 0 ≤ lam.re := by
    have h1 := congrArg Complex.re hval
    rw [Complex.re_mul_ofReal, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.add_re,
      Complex.ofReal_re] at h1
    have h2 : -(conj n'.2 * n.2).re ≤ (len n' + n'.1) * (len n + n.1) := by
      refine ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul hb' hb (norm_nonneg _) ha'.le
    exact nonneg_of_mul_nonneg_left (h1 ▸ mul_nonneg (by positivity) (by linarith)) ha'
  rw [Complex.mem_slitPlane_iff]
  rcases hre.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr fun him => hne (Complex.ext h.symm him)

end EulerVect

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ) {e : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q}
  (he : ∀ i, Continuous fun q => (⟨q, e q i⟩ : TangentBundle (𝓡∂ 3) M))
  (hpos : ∀ q, D.height q ≤ 0 → IsPositiveFrame o q (e q))
  (hbot : ∀ q ∈ (𝓡∂ 3).boundary M, D.height q ≤ 0 →
    0 < (show EuclideanSpace ℝ (Fin 3) from e q 0) 0 ∧
      (show EuclideanSpace ℝ (Fin 3) from e q 1) 0 = 0 ∧
      (show EuclideanSpace ℝ (Fin 3) from e q 2) 0 = 0)
  {u u' : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  (hu : γ.IsBoundaryCompatible u) (hu' : γ.IsBoundaryCompatible u')

include he hpos in
/-- The coordinates of a continuous field are continuous on the lower side. -/
theorem continuousOn_lowerCoordinates
    (hc : Continuous fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M)) :
    ContinuousOn (fun q => frameCoordinates (e q) (u q)) {q | D.height q ≤ 0} :=
  ContinuousOn.comp (f := fun q : M => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M))
    (continuousOn_frameCoordinates (o := o) (K := {q : M | D.height q ≤ 0}) he hpos)
    hc.continuousOn fun _ hq => hq

include hpos in
/-- The coordinates of a vector that is not zero are not zero. -/
theorem lowerCoordinates_ne_zero {q : M} (hq : D.height q ≤ 0) {w : TangentSpace (𝓡∂ 3) q}
    (hw : w ≠ 0) : frameCoordinates (e q) w ≠ 0 := fun h =>
  hw (injective_frameCoordinates (hpos q hq)
    (h.trans (LinearMap.map_zero (frameCoordinates (e q))).symm))

include he hpos hbot hu hu' in
/-- **Corresponding lifts.**  Over the lower side two fields with the boundary condition have
lifts such that on a closed set, carried down by the flow and without saddles, on which their
segment has no zero, the second is the projection of the first. -/
theorem exists_lifts_eq_snap {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Θ : ℝ → M → M}
    (H : Slides.IsSideFlow D.inclusion D.lower D.lowerZero v D.height Θ) {Z : Set M}
    (hZ : IsClosed Z) (hZg : ∀ q ∈ Z, D.height q ≤ 0)
    (hdown : ∀ q ∈ Z, ∀ t ≤ (0 : ℝ), Θ t q ∈ Z) (hZa : ∀ i, D.lowerZero i ∉ Z)
    (hseg : ∀ q ∈ Z, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u q + t • u' q ≠ 0) :
    ∃ s t : M → ℂ × ℂ, ContinuousOn s {q | D.height q ≤ 0} ∧
      ContinuousOn t {q | D.height q ≤ 0} ∧
      (∀ q, D.height q ≤ 0 → IsSpinor (frameCoordinates (e q) (u q)) (s q) ∧ s q ≠ 0) ∧
      (∀ q, D.height q ≤ 0 → IsSpinor (frameCoordinates (e q) (u' q)) (t q) ∧ t q ≠ 0) ∧
      ∀ q ∈ Z, t q = snap (frameCoordinates (e q) (u' q)) (s q) := by
  obtain ⟨s, hs, hsp, hsb⟩ := D.exists_lift_lowerFrame he hpos hbot hu
  obtain ⟨t, ht, htp, htb⟩ := D.exists_lift_lowerFrame he hpos hbot hu'
  set n : M → ℝ × ℂ := fun q => frameCoordinates (e q) (u q)
  set n' : M → ℝ × ℂ := fun q => frameCoordinates (e q) (u' q)
  have hn' := D.continuousOn_lowerCoordinates he hpos hu'.1
  have hsegn : ∀ q ∈ Z, ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • n q + τ • n' q ≠ 0 := fun q hq τ hτ => by
    simp only [n, n', ← map_smul, ← map_add]
    exact D.lowerCoordinates_ne_zero hpos (hZg q hq) (hseg q hq τ hτ)
  have hS : ∀ q ∈ Z, snap (n' q) (s q) ≠ 0 := fun q hq =>
    snap_ne_zero_of_segment (hsegn q hq) (hsp q (hZg q hq)).1 (hsp q (hZg q hq)).2
  set f : M → ℂ := fun q => spinorFactor (t q) (snap (n' q) (s q))
  have hn'0 : ∀ q ∈ Z, n' q ≠ 0 := fun q hq => by simpa using hsegn q hq 1 (by simp)
  have hfe : ∀ q ∈ Z, snap (n' q) (s q) = (f q * (t q).1, f q * (t q).2) := fun q hq =>
    eq_spinorFactor (hn'0 q hq) (htp q (hZg q hq)).1 (htp q (hZg q hq)).2 (isSpinor_snap _ _)
  have hf0 : ∀ q ∈ Z, f q ≠ 0 := fun q hq e => hS q hq (by rw [hfe q hq, e]; simp)
  have hf : ContinuousOn f Z := continuousOn_spinorFactor (ht.mono hZg)
    (continuousOn_snap (hn'.mono hZg) (hs.mono hZg) hn'0) fun q hq => (htp q (hZg q hq)).2
  have hnn : ∀ {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}, γ.IsBoundaryCompatible w → ∀ q ∈ Z,
      q ∈ (𝓡∂ 3).boundary M → 0 ≤ (frameCoordinates (e q) (w q)).1 := fun {w} hw q hq hqb => by
    obtain ⟨h₀, h₁, h₂⟩ := hbot q hqb (hZg q hq)
    refine nonneg_of_mul_nonneg_left ?_ h₀
    rw [frameCoordinates_fst_mul (hpos q (hZg q hq)) h₁ h₂ (w q)]
    exact (D.normal_nonpos_of_height_nonneg hqb (hw.2.2.1 q)).2 (hZg q hq)
  have hsl : ∀ q ∈ Z ∩ (𝓡∂ 3).boundary M, f q ∈ Complex.slitPlane := fun q hq => by
    simp only [f]
    rw [htb q hq.2 (hZg q hq.1), hsb q hq.2 (hZg q hq.1)]
    exact spinorFactor_project_north_mem_slitPlane (hnn hu q hq.1 hq.2) (hnn hu' q hq.1 hq.2)
      (hsegn q hq.1)
  obtain ⟨l, hl, hle⟩ := H.flow.hasLogOn_of_boundary H.mem_range hZ hZg hdown hZa hf hf0
    ⟨fun q => Complex.log (f q), (hf.mono inter_subset_left).clog hsl,
      fun q hq => (Complex.exp_log (Complex.slitPlane_ne_zero (hsl q hq))).symm⟩
  obtain ⟨L, hL⟩ := (ContinuousMap.mk (Z.domRestrict l) hl.domRestrict).exists_restrict_eq hZ
  have hLZ : ∀ q ∈ Z, L q = l q := fun q hq => DFunLike.congr_fun hL ⟨q, hq⟩
  refine ⟨s, fun q => (Complex.exp (L q) * (t q).1, Complex.exp (L q) * (t q).2), hs,
    (L.continuous.cexp.continuousOn.mul ht.fst).prodMk (L.continuous.cexp.continuousOn.mul ht.snd),
    hsp, fun q hq => ⟨(htp q hq).1.mul _, fun h => (htp q hq).2 ?_⟩, fun q hq => ?_⟩
  · simp only [Prod.mk_eq_zero, mul_eq_zero, Complex.exp_ne_zero, false_or] at h
    exact Prod.ext h.1 h.2
  · simp only
    rw [hfe q hq, hle q hq, hLZ q hq]

end Sutured.BalancedDiagram
