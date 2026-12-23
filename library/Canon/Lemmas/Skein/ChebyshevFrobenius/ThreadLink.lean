/-
Threading one polynomial along all the components of a framed link.
-/
import Canon.Lemmas.Skein.CableInvariance
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.ThreadIsotopy
import Canon.Lemmas.Skein.Threading
import Canon.Skein.ChebyshevFrobeniusB

/-!
# Threading one polynomial along a framed link

The element `Skein.threadLink o A p L` of the skein module is the threading of the polynomial `p`
along every component of the framed link `L`.  It does not depend on the parametrisation of the
bands of `L` and is an isotopy invariant.  A linear map between skein modules is a
Chebyshev-Frobenius map when it sends the class of every framed link `L` to
`threadLink o ζ (T_N) L`, and such a map exists as soon as `L ↦ threadLink o ζ (T_N) L` satisfies
the two skein relations at the parameter `ε`.

## Main results

* `Skein.threadLink_eq`: `threadLink` is `Skein.threadFamily` for every family of bands of the link.
* `Skein.threadLink_eq_of_isotopic`: isotopy invariance.
* `Skein.exists_isChebyshevFrobenius_of_threadLink`: the universal property of the skein module
  applied to `threadLink`.
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) {R : Type*} [CommRing R] (A : Rˣ)

/-- Threading the polynomial `p` along every component of the framed link `L`: the element
`Skein.threadFamily o A (fun _ => p) b` for a family of bands `b` sweeping out `L`.  In a Hausdorff
manifold the choice of `b` does not matter (`Skein.threadLink_eq`). -/
def threadLink [T2Space M] (p : R[X]) (L : FramedLink I M) : SkeinModule o R A :=
  threadFamily o A (fun _ => p) L.exists_bands.choose_spec.choose

variable [T2Space M]

/-- `threadLink` is the threading along any family of bands sweeping out the link. -/
theorem threadLink_eq (p : R[X]) {L : FramedLink I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hL : (L : Set M) = bandSet b) :
    threadLink o A p L = threadFamily o A (fun _ => p) b := by
  obtain ⟨hb', hL'⟩ := L.exists_bands.choose_spec.choose_spec
  exact thread_const_eq_of_bandSet_eq o A hb hb' (hL.symm.trans hL') p

/-- Threading along the empty link gives the class of the empty link. -/
theorem threadLink_empty (p : R[X]) :
    threadLink o A p (∅ : FramedLink I M) = SkeinModule.mk o R A ∅ := by
  have hb : IsBandFamily I (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → M)) :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hS : ((∅ : FramedLink I M) : Set M) = bandSet fun i : Fin 0 => (i.elim0 : ℝ × ℝ → M) := by
    ext x
    simp only [FramedLink.coe_empty, Set.mem_empty_iff_false, bandSet, Set.mem_ofPred_eq, false_iff]
    rintro ⟨i, -⟩
    exact i.elim0
  rw [threadLink_eq o A p hb hS, thread_fin_zero]

/-- Threading along the two ends of an isotopy of bands gives the same element. -/
theorem thread_const_eq_of_family (p : R[X]) {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 i q.2)
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (F u)) :
    threadFamily o A (fun _ => p) (F 0) = threadFamily o A (fun _ => p) (F 1) := by
  have hF0 : IsBandFamily I (F 0) := hfam 0 (left_mem_Icc.2 zero_le_one)
  have hF1 : IsBandFamily I (F 1) := hfam 1 (right_mem_Icc.2 zero_le_one)
  unfold threadFamily
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact SkeinModule.mk_eq_of_isotopic o R A (Relation.EqvGen.rel _ _
    (FramedLink.bandIsotopic_of_cableBands_family hF hfam k _ _
      (coe_cable_eq_bandSet_cableBands hF0 _) (coe_cable_eq_bandSet_cableBands hF1 _)))

/-- **Threading one polynomial along a framed link is an isotopy invariant.** -/
theorem threadLink_eq_of_isotopic (p : R[X]) {L L' : FramedLink I M} (h : L.IsotopicB L') :
    threadLink o A p L = threadLink o A p L' := by
  induction h with
  | rel L L' h =>
    obtain ⟨n, F, hF, hfam, h0, h1⟩ := h
    rw [threadLink_eq o A p (hfam 0 (left_mem_Icc.2 zero_le_one)) h0,
      threadLink_eq o A p (hfam 1 (right_mem_Icc.2 zero_le_one)) h1]
    exact thread_const_eq_of_family o A p hF hfam
  | refl L => rfl
  | symm L L' _ ih => exact ih.symm
  | trans L L' L'' _ _ ih ih' => exact ih.trans ih'

variable {o}

/-- **The Chebyshev-Frobenius map from the skein relations.**  If threading the Chebyshev
polynomial `T_N` along framed links, with values in the skein module at `ζ`, satisfies the skein
relation and the trivial-component relation at the parameter `ε`, then there is a
Chebyshev-Frobenius map of degree `N` from the skein module at `ε` to the skein module at `ζ`. -/
theorem exists_isChebyshevFrobenius_of_threadLink {ε ζ : Rˣ} (N : ℕ)
    (hskein : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      threadLink o ζ (Chebyshev.C R N) Lp =
        (ε : R) • threadLink o ζ (Chebyshev.C R N) L0 +
          ((ε⁻¹ : Rˣ) : R) • threadLink o ζ (Chebyshev.C R N) Li)
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
      threadLink o ζ (Chebyshev.C R N) L' =
        -(((ε : R) * (ε : R) + ((ε⁻¹ : Rˣ) : R) * ((ε⁻¹ : Rˣ) : R)) •
          threadLink o ζ (Chebyshev.C R N) L)) :
    ∃ Ch : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ, IsChebyshevFrobenius N Ch := by
  refine ⟨SkeinModule.lift o R ε (threadLink o ζ (Chebyshev.C R N))
    (fun L L' h => threadLink_eq_of_isotopic o ζ _ h) hskein htriv, fun n b L hb hL => ?_⟩
  rw [SkeinModule.lift_mk, threadLink_eq o ζ _ hb hL, thread]

/-- A Chebyshev-Frobenius map sends the class of a framed link to the threading of `T_N`. -/
theorem IsChebyshevFrobenius.map_mk {ε ζ : Rˣ} {N : ℕ}
    {Ch : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ} (h : IsChebyshevFrobenius N Ch)
    (L : FramedLink I M) :
    Ch (SkeinModule.mk o R ε L) = threadLink o ζ (Chebyshev.C R N) L := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  rw [h n b L hb hL, threadLink_eq o ζ _ hb hL, thread]

end Skein
