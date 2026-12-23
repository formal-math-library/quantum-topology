/-
The parity of an isotopy with a framed link is the sum over the components.
-/
import Canon.Lemmas.Checks.Skein.IsotopyParity
import Canon.Lemmas.Skein.Transparency.IntersectionNumber
import Canon.Lemmas.Skein.Wall.AmbientFinite

/-!
# The parity of an isotopy with a framed link

An isotopy of a framed knot that is transverse to a framed link has a parity with the link.  It is
the sum of the mod 2 intersection numbers of the isotopy with the components of the link, which are
defined without transversality.

## Main results

* `Skein.isTransverseIntersectionParity_iff_sum`
-/

open Function Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- **The parity with a framed link is the sum of the mod 2 intersection numbers with its
components.**  Let `F` be an isotopy of framed knots of an oriented three-manifold, its two ends
disjoint from the framed link of the bands `b`, and transverse to this link. -/
theorem isTransverseIntersectionParity_iff_sum (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {m : ℕ} {b : Fin m → ℝ × ℝ → M} {F : ℝ → ℝ × ℝ → M}
    (h1 : AreDisjointFramedLinks I b fun _ : Fin 1 => F 1)
    (h2 : AreDisjointFramedLinks I b fun _ : Fin 1 => F 2)
    (hF : IsFramedLinkIsotopy I fun t (_ : Fin 1) => F t)
    (htr : ∀ i, Manifold.IsTransverseOn 𝓘(ℝ, ℝ × ℝ) I 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ => F p.2 (p.1, 0))
      (fun y : ℝ => b i (y, 0)) (univ ×ˢ Icc 1 2))
    {K : Fin m → Knot.Link I M 1} (hK : ∀ i x, K i 0 x = b i (x / (2 * Real.pi), 0)) (d : ZMod 2) :
    IsTransverseIntersectionParity I F b d ↔ ∃ n : Fin m → ZMod 2,
      (∀ i, Knot.IsMod2IntersectionNumber I (fun x t => F t (x / (2 * Real.pi), 0)) (K i) (n i)) ∧
        ∑ i, n i = d := by
  have hb (i) : IsBandFamily I fun _ : Fin 1 => b i :=
    h1.1.reindex (σ := fun _ : Fin 1 => i) (injective_of_subsingleton _)
  have hfin (i) : (isotopyIntersectionSet F fun _ : Fin 1 => b i).Finite :=
    Checks.IsotopyParity.finite_isotopyIntersectionSet hE (hF.1 0) (hb i) fun _ => htr i
  have hn (i) : Knot.IsMod2IntersectionNumber I (fun x t => F t (x / (2 * Real.pi), 0)) (K i)
      ((isotopyIntersectionSet F fun _ : Fin 1 => b i).ncard : ZMod 2) := by
    obtain ⟨K₁, K₂, h⟩ := hF.2.2 0
    have hdisj : Disjoint (range (K i 0)) (K₁ ∪ K₂) := by
      rw [← h.2.2.1, ← h.2.2.2]
      refine Knot.disjoint_range_union_range (F := fun x t => F t (x / (2 * Real.pi), 0)) ?_
      rintro x t (rfl | rfl) ⟨θ, hθ⟩ <;> rw [hK] at hθ
      · exact disjoint_left.1 h1.2.2 ⟨i, _, 0, by simp, rfl⟩ ⟨0, _, 0, by simp, hθ.symm⟩
      · exact disjoint_left.1 h2.2.2 ⟨i, _, 0, by simp, rfl⟩ ⟨0, _, 0, by simp, hθ.symm⟩
    have hn := Knot.isMod2IntersectionNumber_of_diffeotopy (c := b i) (Φ := fun _ x => x) (hF.1 0)
      (fun t ht s => (hF.2.1 t ht).2.1 0 s 0) (hK i) isInteriorDiffeotopy_id
      (fun _ _ => ⟨rfl, rfl⟩) (htr i) (by simpa [isotopyIntersectionSet] using hfin i)
      ⟨K₁, K₂, h, hdisj⟩
    simpa [isotopyIntersectionSet] using hn
  have hsum : ((isotopyIntersectionSet F b).ncard : ZMod 2) =
      ∑ i, ((isotopyIntersectionSet F fun _ : Fin 1 => b i).ncard : ZMod 2) := by
    have hU : isotopyIntersectionSet F b = ⋃ i, isotopyIntersectionSet F fun _ : Fin 1 => b i := by
      ext p
      simp [isotopyIntersectionSet]
    rw [hU, ncard_iUnion_of_finite hfin, finsum_eq_sum_of_fintype, Nat.cast_sum]
    refine fun i j hij => disjoint_left.2 ?_
    rintro p ⟨-, -, _, y, hy⟩ ⟨-, -, _, z, hz⟩
    exact hij (h1.1.2.2.2.1 i j y 0 z 0 (by simp) (by simp) (hy.symm.trans hz)).1
  refine ⟨fun h => ⟨_, hn, hsum.symm.trans h.2.2⟩, ?_⟩
  rintro ⟨n, hn', rfl⟩
  refine ⟨htr, Checks.IsotopyParity.finite_isotopyIntersectionSet hE (hF.1 0) h1.1 htr,
    hsum.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  exact isMod2IntersectionNumber_unique o hE (hb i) (hK i) (hn i) (hn' i)

end Skein
