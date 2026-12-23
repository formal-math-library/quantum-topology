/-
The mod 2 intersection number of an isotopy of framed knots with a framed knot.
-/
import Canon.Lemmas.Knot.AnnulusIsotopies
import Canon.Lemmas.Knot.Mod2Intersection
import Canon.Lemmas.Skein.BandCoreKnot
import Canon.Lemmas.Skein.Transparency.HitSet
import Canon.Lemmas.Skein.TwoCores.Regular

/-!
# The intersection number of an isotopy of framed knots

An isotopy between two framed knots is pushed to general position with a third framed knot by a
diffeotopy that does not move its two ends.  Then it meets the third knot finitely often, and the
number of these hits is, modulo 2, the intersection number of the isotopy with the knot.

## Main results

* `Skein.exists_push_isMod2IntersectionNumber`: the push, and the number of hits.
* `Skein.isMod2IntersectionNumber_unique`: an isotopy has at most one mod 2 intersection number
  with the core of a band.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {b : Fin 3 → ℝ × ℝ → M} {F : ℝ → ℝ × ℝ → M}
  {K : Knot.Link I M 1}

/-- **The push to general position, and the number of hits.**  Let `F` be an isotopy of bands from
`b 1` to `b 2`, and `K` the core of `b 0`, for three disjoint bands.  A diffeotopy that fixes `b 1`
and `b 2` carries the cores of `F` to a surface transverse to `K`; it meets `K` finitely often, and
the number of these hits is a mod 2 intersection number of the core of `F` with `K`. -/
theorem exists_push_isMod2IntersectionNumber (o : Manifold.Orientation I M)
    (hdim : Module.finrank ℝ E = 3) (hb : IsBandFamily I b)
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 q.2)
    (hband : ∀ u ∈ Icc (1 : ℝ) 2, IsBandFamily I fun _ : Fin 1 => F u) (h1 : F 1 = b 1)
    (h2 : F 2 = b 2) (hK : ∀ x, K 0 x = b 0 (x / (2 * Real.pi), 0)) :
    ∃ Φ : ℝ → M → M, IsInteriorDiffeotopy I Φ ∧
      (∀ u (i : Fin 2) s t, |t| ≤ 1 → Φ u (b i.succ (s, t)) = b i.succ (s, t)) ∧
      Manifold.IsTransverseOn 𝓘(ℝ, ℝ × ℝ) I 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => Φ 1 (F q.2 (q.1, 0)))
        (fun y : ℝ => b 0 (y, 0)) univ ∧
      Knot.IsMod2IntersectionNumber I (fun x t => F t (x / (2 * Real.pi), 0)) K
        ({p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Icc (1 : ℝ) 2 ∧
          ∃ y, Φ 1 (F p.2 (p.1, 0)) = b 0 (y, 0)}.ncard : ZMod 2) := by
  have hb0 : IsBandFamily I (fun _ : Fin 1 => b 0) :=
    hb.reindex (σ := fun _ : Fin 1 => (0 : Fin 3)) (injective_of_subsingleton _)
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  -- the two ends of the isotopy
  have hb12 : IsBandFamily I (fun i : Fin 2 => b i.succ) := hb.reindex (Fin.succ_injective 2)
  have hSc : IsClosed (bandSet fun i : Fin 2 => b i.succ) := by
    rw [← FramedLink.coe_ofSet_bandSet hb12]
    exact (FramedLink.isCompact_coe _).isClosed
  have hSb : ∀ s, b 0 (s, 0) ∉ bandSet fun i : Fin 2 => b i.succ := by
    rintro s ⟨i, s', t', ht', h⟩
    exact (Fin.succ_ne_zero i) (hb.2.2.2.1 _ _ _ _ _ _ ht' h0 h).1
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => F q.2 (q.1, 0) :=
    hF.comp (contMDiff_iff_contDiff.2 (by fun_prop :
      ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2, (p.1, (0 : ℝ)))))
  obtain ⟨Φ, hΦ, hΦS, htr⟩ := exists_diffeotopy_isTransverseOn o hdim hb0 hSc hSb hg
  have hfix : ∀ u (i : Fin 2) s t, |t| ≤ 1 → Φ u (b i.succ (s, t)) = b i.succ (s, t) :=
    fun u i s t ht => hΦS u _ ⟨i, s, t, ht, rfl⟩
  -- the hits are finitely many
  have hfin : {p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Icc (1 : ℝ) 2 ∧
      ∃ y, Φ 1 (F p.2 (p.1, 0)) = b 0 (y, 0)}.Finite := by
    refine (Transparency.finite_hits hdim ((hΦ.contMDiff_apply 1).comp hg)
      ((hb.1 0).comp (contMDiff_iff_contDiff.2 (by fun_prop :
        ContDiff ℝ ∞ fun y : ℝ => (y, (0 : ℝ))))) (fun s => hb.2.1 0 s 0) (a := 1) (b := 2)
      fun θ u _ s h => (htr (θ, u) trivial s h).2.2).subset ?_
    rintro p ⟨hp1, hp2, y, hy⟩
    exact ⟨⟨hp1, hp2⟩, y, hy.symm⟩
  refine ⟨Φ, hΦ, hfix, htr, Knot.isMod2IntersectionNumber_of_diffeotopy hF
    (fun t ht s => (hband t ht).2.1 0 s 0) hK hΦ (fun u s => ?_) (fun q _ => htr q trivial)
      hfin ⟨_, _, ⟨Knot.contMDiffOn_prod_of_contMDiffOn_self (ContMDiff.contMDiffOn ?_),
        fun t ht => ?_, rfl, rfl⟩,
      Knot.disjoint_range_union_range (F := fun x t => F t (x / (2 * Real.pi), 0)) ?_⟩⟩
  · rw [h1, h2]
    exact ⟨hfix u 0 s 0 h0, hfix u 1 s 0 h0⟩
  · exact hg.comp (contMDiff_iff_contDiff.2 (by fun_prop :
      ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 / (2 * Real.pi), p.2)))
  · obtain ⟨L, hL⟩ := (hband t ht).exists_coreKnot 0
    exact ⟨L, funext hL⟩
  · rintro x t ht ⟨θ, hθ⟩
    rw [hK] at hθ
    rcases ht with rfl | rfl
    · rw [h1] at hθ
      exact absurd (hb.2.2.2.1 _ _ _ _ _ _ h0 h0 hθ).1 (by decide)
    · rw [h2] at hθ
      exact absurd (hb.2.2.2.1 _ _ _ _ _ _ h0 h0 hθ).1 (by decide)

/-- **Uniqueness for framed knots.**  Let `K` be the core of a band of an oriented three-manifold.
An isotopy has at most one mod 2 intersection number with `K`. -/
theorem isMod2IntersectionNumber_unique (o : Manifold.Orientation I M)
    (hdim : Module.finrank ℝ E = 3) {c : ℝ × ℝ → M} (hc : IsBandFamily I fun _ : Fin 1 => c)
    (hK : ∀ x, K 0 x = c (x / (2 * Real.pi), 0)) {f : ℝ → ℝ → M} {n n' : ZMod 2}
    (hn : Knot.IsMod2IntersectionNumber I f K n) (hn' : Knot.IsMod2IntersectionNumber I f K n') :
    n = n' := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hrange : range (K 0) = range fun y : ℝ => c (y, 0) := by
    ext x
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨θ / (2 * Real.pi), (hK θ).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y * (2 * Real.pi), by rw [hK, mul_div_cancel_right₀ y hpi]⟩
  exact hn.unique hdim (hrange ▸ isTubedCircle_of_isBandFamily o hdim hc) hn'

end Skein
