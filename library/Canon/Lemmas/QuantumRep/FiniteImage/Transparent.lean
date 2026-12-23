/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumRep.FiniteImage.BelowPlane
import Canon.Lemmas.QuantumRep.FiniteImage.CrossingChange
import Canon.Lemmas.QuantumRep.FiniteImage.OneBand
import Canon.Lemmas.QuantumRep.FiniteImage.UnderBand
import Canon.Lemmas.QuantumRep.FiniteImage.UnderDiagram
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.Skein.ChebyshevFrobenius.CentralityGeneral
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.ThreadFamily
import Canon.Lemmas.Skein.TwicePuncturedDiscAlgebra

/-!
# The threading of `T_N² - 4` lies in the radical

Let `A ^ 4` be a primitive `N`-th root of unity and `T_N` the Chebyshev polynomial with
`T_N (x + x⁻¹) = x ^ N + x⁻¹ ^ N`.  In the skein module of `ℝ³` the threading of `T_N² - 4` along
one band of a family of bands vanishes, whatever is threaded along the other bands: the
polynomial `T_N²` is transparent, so the crossings of the band over the other bands can be
changed until it passes under all of them; it can then be moved below a horizontal plane under
the other bands, where the threading is a multiple of the threading along a single band of
`ℝ³`, which is zero.

Hence for a simple closed curve `γ` of an oriented surface the element `T_N (γ)² - 4` of the
skein algebra lies in the radical: in every embedding of the thickened surface into `ℝ³`, with
any framed link in the complement, it is such a threading.

## Main results

* `Skein.KauffmanSphere.thread_update_chebyshev_sq_sub_four`: the vanishing in `ℝ³`.
* `Skein.SkeinModule.unionRight_thread`: the union with a framed link of the complement maps a
  threading to a threading.
* `QuantumRep.aeval_chebyshev_sq_sub_four_mem_radical`: `T_N (γ)² - 4` lies in the radical.
-/

open scoped Manifold ContDiff
open Polynomial Set Function Diagram

noncomputable section

namespace Skein.KauffmanSphere

/-- **Threading `T_N² - 4` along a band of a link of `ℝ³` gives zero.**  Let `A ^ 4` be a
primitive `N`-th root of unity, `N > 0`.  For a family of bands of `ℝ³`, the threading of the
polynomial `T_N² - 4` along one of the bands and of arbitrary polynomials along the others
vanishes in the skein module of `ℝ³` at `A`. -/
theorem thread_update_chebyshev_sq_sub_four {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) (i₀ : Fin n) (A : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((A : ℂ) ^ 4) N) (Q : Fin n → ℂ[X]) :
    threadFamily (Manifold.Orientation.euclidean 3) A (update Q i₀ (Chebyshev.C ℂ N ^ 2 - 4)) b = 0 := by
  have hcomm : Commute (aeval (Punctured.slopeClass KCF.torusOr ℂ A (1, 0))
      (Chebyshev.C ℂ N ^ 2 - 4)) (Punctured.slopeClass KCF.torusOr ℂ A (0, 1)) := by
    rw [map_sub, map_ofNat]
    exact (KCF.commute_chebyshev_sq_slopeClass A hN hξ).sub_left (Commute.ofNat_left 4 _)
  -- the band `i₀` is brought under the other bands by crossing changes
  obtain ⟨bm, hbm, D, hD, hun, e⟩ := exists_isDiagramOf_under_of_crossingChange i₀
    (fun b => threadFamily (Manifold.Orientation.euclidean 3) A
      (update Q i₀ (Chebyshev.C ℂ N ^ 2 - 4)) b)
    (fun _ hb _ _ hD _ _ _ hne hx hov hc' hov' =>
      exists_thread_eq_of_crossingChange hb hD hne hx hov hc' hov' A hcomm Q) hb
  -- and then below a horizontal plane under the other bands
  obtain ⟨b', c, hb', hlo, hhi, e'⟩ := exists_thread_eq_of_under (R := ℂ) hbm hD i₀ hun
  rw [e, e' A]
  exact thread_update_eq_zero_of_lt hb' i₀ hlo hhi A
    (fun a ha => thread_chebyshev_sq_sub_four_knot A hN hξ ha) Q

end Skein.KauffmanSphere

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I ∞ M] [IsManifold I' ∞ M'] [T2Space M] [T2Space M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- **The union with a framed link of the complement maps a threading to a threading.**  Let
`j` be a smooth injective orientation-preserving map between oriented manifolds and `L'` a
framed link of the target swept out by a family of bands `c` disjoint from the range of `j`.
The map of skein modules `x ↦ j (x) ∪ L'` sends the threading of polynomials `P` along a family
of bands `a` to the threading of `P` along the images of the bands `a` and of `X` along the
bands `c`. -/
theorem SkeinModule.unionRight_thread {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j) (ho : o.Preserves o' j) {m : ℕ} {c : Fin m → ℝ × ℝ → M'}
    (hc : IsBandFamily I' c) (hdisj : Disjoint (range j) (bandSet c)) (L' : FramedLink I' M')
    (hL' : (L' : Set M') = bandSet c) {k : ℕ} {a : Fin k → ℝ × ℝ → M} (ha : IsBandFamily I a)
    (P : Fin k → R[X]) :
    SkeinModule.unionRight o o' R A j L' (threadFamily o A P a) =
      threadFamily o' A (Fin.append P fun _ => X) (Fin.append (fun i p => j (a i p)) c) := by
  rw [thread_eq_threadSum, thread_eq_threadSum, map_threadSum]
  have key : ∀ κ : Fin k → ℕ,
      SkeinModule.unionRight o o' R A j L' (SkeinModule.mk o R A (cable I a κ)) =
        threadSum (fun _ : Fin m => (X : R[X])) fun μ => SkeinModule.mk o' R A
          (cable I' (Fin.append (fun i p => j (a i p)) c) (Fin.append κ μ)) := fun κ => by
    rw [threadSum_X, ← KCF.unionRight_mk_cable hj hinj ho hc hdisj ha κ 1,
      show cable I' c 1 = L' from cable_one hc L' hL']
  simp only [key]
  rw [← threadSum_append P (fun _ => X) fun κ μ => SkeinModule.mk o' R A
    (cable I' (Fin.append (fun i p => j (a i p)) c) (Fin.append κ μ))]
  congr 1
  funext K
  congr 2
  funext i
  induction i using Fin.addCases with
  | left i => simp
  | right i => simp

end Skein

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **`T_N (γ)² - 4` lies in the radical.**  Let `A ^ 4` be a primitive `N`-th root of unity,
`N > 0`, and `γ` a simple closed curve of an oriented surface.  The value of the polynomial
`T_N² - 4` at the class of `γ`, framed vertically, in the skein algebra of the surface at `A`
lies in the radical: it vanishes in every embedding of the thickened surface into `ℝ³`, whatever
framed link is put in the complement. -/
theorem aeval_chebyshev_sq_sub_four_mem_radical (o : Manifold.Orientation I S) (A : ℂˣ) {N : ℕ}
    (hN : 0 < N) (hξ : IsPrimitiveRoot ((A : ℂ) ^ 4) N) {γ : ℝ → S}
    (hγ : Skein.KCF.IsLoop I γ) :
    aeval (Skein.curveClass o ℂ A (range γ)) (Chebyshev.C ℂ N ^ 2 - 4) ∈
      radical (Skein.thickenedOrientation o) A := by
  rw [mem_radical_iff]
  intro j L' hj hinj ho hdisj
  obtain ⟨m, c, hc, hL'c⟩ := L'.exists_bands
  have hL'c : (L' : Set (EuclideanSpace ℝ (Fin 3))) = Skein.bandSet c := hL'c
  have ha : Skein.IsBandFamily (I.prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => Skein.verticalBand γ (fun _ => (0 : ℝ)) 1 :=
    Skein.isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => γ) (m := fun _ => 0)
      (r := fun _ => 1) (fun _ => one_pos) (fun _ => hγ.contMDiff) (fun _ => hγ.periodic)
      (fun _ => hγ.mfderiv_ne_zero) (fun _ => hγ.eq_add_int)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) fun _ => hγ.isInteriorPoint
  have hdisj' : Disjoint (range j) (Skein.bandSet c) := hL'c ▸ hdisj
  have hB := (ha.comp_append hj hinj ho hc hdisj').1
  rw [← Skein.thread_verticalBand_const o A hγ.contMDiff hγ.periodic hγ.mfderiv_ne_zero
      hγ.eq_add_int hγ.isInteriorPoint 0 one_pos,
    Skein.SkeinModule.unionRight_thread hj hinj ho hc hdisj' L' hL'c ha]
  have hupd : Fin.append (fun _ : Fin 1 => Chebyshev.C ℂ N ^ 2 - 4)
      (fun _ : Fin m => (X : ℂ[X])) =
      update (Fin.append (fun _ : Fin 1 => Chebyshev.C ℂ N ^ 2 - 4) fun _ : Fin m => (X : ℂ[X]))
        (Fin.castAdd m 0) (Chebyshev.C ℂ N ^ 2 - 4) :=
    (update_eq_self_iff.2 (by rw [Fin.append_left])).symm
  rw [hupd]
  exact Skein.KauffmanSphere.thread_update_chebyshev_sq_sub_four hB _ A hN hξ _

end QuantumRep
