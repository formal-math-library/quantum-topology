/-
Threading along smooth families of bands, and along bands with a reparametrised width.
-/
import Canon.Lemmas.Skein.CableInvariance
import Canon.Lemmas.Skein.Threading
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Threading along smooth families of bands

Threading polynomials along a family of bands gives an element of the skein module which does
not change when the bands move in a smooth one-parameter family, with any number of components
and a polynomial for each, or when the width of the bands is reparametrised.  In a thickened
surface this applies to vertical bands over moving systems of immersed curves with heights.

## Main results

* `Skein.thread_eq_of_family`: the threadings along the two ends of a smooth one-parameter family
  of families of bands agree.
* `Skein.thread_comp_fibre`: reparametrising the width of the bands does not change the
  threading.
* `Skein.thread_verticalBand_eq_of_family`: threadings along vertical bands over a smooth family
  of systems of immersed curves with heights, in a thickened surface.
-/

open scoped Manifold ContDiff
open Set Polynomial

namespace Skein

section Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {R : Type*} [CommRing R] (o : Manifold.Orientation I M) (A : Rˣ)

/-- **Threading is invariant under isotopies of bands.**  For a smooth one-parameter family
`B u` of families of bands, `u ∈ [0, 1]`, threading polynomials along `B 0` and along `B 1`
gives the same element of the skein module. -/
theorem thread_eq_of_family [T2Space M] {n : ℕ} {B : ℝ → Fin n → ℝ × ℝ → M}
    (hB : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => B p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (B u)) (P : Fin n → R[X]) :
    threadFamily o A P (B 0) = threadFamily o A P (B 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  unfold threadFamily
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact SkeinModule.mk_eq_of_isotopic o R A
    (FramedLink.bandIsotopic_of_cableBands_family hB hband k _ _
      (coe_cable_eq_bandSet_cableBands (hband 0 h0) k)
      (coe_cable_eq_bandSet_cableBands (hband 1 h1) k)).isotopic

/-- **Threading does not depend on the parametrisation of the width.**  Let `b` be a family of
bands and let the functions `ψ i` be smooth, of period `1` in the first variable, with values in
`[-1, 1]` on the strip `|t| ≤ 1` and increasing in the second variable there.  Threading along
the bands `(s, t) ↦ b i (s, ψ i (s, t))` is threading along `b`. -/
theorem thread_comp_fibre [T2Space M] {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {ψ : Fin n → ℝ × ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hper : ∀ i s t, ψ i (s + 1, t) = ψ i (s, t))
    (hmem : ∀ i s t, |t| ≤ 1 → |ψ i (s, t)| ≤ 1)
    (hder : ∀ i s t, |t| ≤ 1 → 0 < fderiv ℝ (ψ i) (s, t) (0, 1)) (P : Fin n → R[X]) :
    threadFamily o A P (fun i p => b i (p.1, ψ i p)) = threadFamily o A P b := by
  unfold threadFamily
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact SkeinModule.mk_eq_of_isotopic o R A
    (FramedLink.bandIsotopic_cableBands_comp_fibre hb hψ hper hmem hder k _ _
      (coe_cable_eq_bandSet_cableBands (hb.comp_fibre hψ hper hmem hder) k)
      (coe_cable_eq_bandSet_cableBands hb k)).isotopic

end Module

section Vertical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] {R : Type*} [CommRing R]
  (o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (A : Rˣ)

/-- **Threading along vertical bands over moving curves.**  In a thickened surface `F × ℝ`, let
`γ u i` be systems of closed curves of period `1` in the interior of `F`, with heights `h u i` of
period `1` and half-heights `r u i`, all depending smoothly on `u`.  Suppose that for every `u`
in `[0, 1]` the curves are immersed, the half-heights are positive, and whenever two parameters
give the same point of `F`, either they are parameters of the same curve differing by an integer
or the heights there differ by more than `r u i + r u j`.  Then threading polynomials along the
vertical bands at `u = 0` and at `u = 1` gives the same element of the skein module.  The curves
may have double points, and different curves may cross, as long as the heights keep the bands
apart. -/
theorem thread_verticalBand_eq_of_family [T2Space F] {n : ℕ} {γ : ℝ → Fin n → ℝ → F}
    {h : ℝ → Fin n → ℝ → ℝ} {r : ℝ → Fin n → ℝ}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => γ q.1 i q.2)
    (hh : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => h q.1 i q.2)
    (hr : ∀ i, ContDiff ℝ ∞ fun u : ℝ => r u i)
    (hrpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, 0 < r u i)
    (hγp : ∀ u i, Function.Periodic (γ u i) 1) (hhp : ∀ u i, Function.Periodic (h u i) 1)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ u i) t ≠ 0)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j t t', γ u i t = γ u j t' →
      (i = j ∧ ∃ k : ℤ, t' = t + k) ∨ r u i + r u j < |h u i t - h u j t'|)
    (hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, I.IsInteriorPoint (γ u i t)) (P : Fin n → R[X]) :
    threadFamily o A P (fun i => verticalBand (γ 0 i) (h 0 i) (r 0 i)) =
      threadFamily o A P fun i => verticalBand (γ 1 i) (h 1 i) (r 1 i) := by
  have hι : ∀ u : ℝ, ContDiff ℝ ∞ fun t : ℝ => (u, t) := fun u =>
    contDiff_const.prodMk contDiff_id
  refine thread_eq_of_family o A
    (B := fun u i => verticalBand (γ u i) (h u i) (r u i)) (fun i => ?_) (fun u hu => ?_) P
  · exact contMDiff_verticalBand_family (γ := fun q : ℝ × ℝ => γ q.1 i q.2) (hγ i)
      (h := fun q : ℝ × ℝ => h q.1 i q.2) (hh i) (r := fun u => r u i) (hr i)
  · exact isBandFamily_verticalBand (hrpos u hu)
      (fun i => (hγ i).comp (contMDiff_iff_contDiff.2 (hι u)))
      (fun i => (hh i).comp (hι u)) (hγp u) (hhp u) (himm u hu) (hsep u hu) (hint u hu)

end Vertical

end Skein
