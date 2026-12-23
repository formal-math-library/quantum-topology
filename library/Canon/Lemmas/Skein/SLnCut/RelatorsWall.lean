import Canon.Lemmas.Skein.SLnCut.RelatorsBall

/-!
# The sums over lifts vanish on the relators at a wall

The webs of a relator at a wall are isotopic to webs with lifts which differ by the same pictures
in a half-ball off the seam, with consecutive ends.  Their lifts with the same states at the
crossings form relators at a wall of the cut surface, so the sums over lifts satisfy the relation
in its stated skein algebra.

## Main results

* `Skein.SLnCut.exists_sumLifts_wallRelators`: the relators at a wall.
-/

open scoped Manifold ContDiff
open Set

universe u

noncomputable section

namespace Skein.SLnCut

open FramedWeb SLnCounit

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {n : ℕ} {a b : Set S₀}

/-- **The relators at a wall.**  For every relator at a wall there are isotopic webs with lifts
on whose sums over lifts it vanishes. -/
theorem exists_sumLifts_wallRelators (h : Surface.IsEdgeGluing o₀ o a b pr) (hn : 0 < n)
    {R : Type*} [CommRing R] {v : Rˣ}
    (hinv : ∀ W W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' → (W.lifts pr).Nonempty →
      (W'.lifts pr).Nonempty → ∑ᶠ U ∈ W.lifts pr, StatedSLnSkein.mk o₀ R v U =
        ∑ᶠ U ∈ W'.lifts pr, StatedSLnSkein.mk o₀ R v U)
    {c : FramedWeb (𝓡∂ 2) S n →₀ R} (hc : c ∈ wallRelators n o v) :
    ∃ φ : FramedWeb (𝓡∂ 2) S n → FramedWeb (𝓡∂ 2) S n,
      (∀ W ∈ c.support, W.Isotopic (φ W) ∧ ((φ W).lifts pr).Nonempty) ∧
      (c.sum fun W r => r • ∑ᶠ U ∈ (φ W).lifts pr, StatedSLnSkein.mk o₀ R v U) = 0 := by
  classical
  have := h.t2Space
  have := h.t2Space_source
  have key : ∀ {ι : Type} [Fintype ι] (W : ι → FramedWeb (𝓡∂ 2) S n)
      (P : ι → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)))
      (V : ι → Set (EuclideanHalfSpace 2 × ℝ))
      (T : ι → Fin n → Set (EuclideanHalfSpace 2 × ℝ)) (coef : ι → R),
      IsWallMove o W P V T →
      (∀ W₀ : ι → FramedWeb (𝓡∂ 2) S₀ n, IsWallMove o₀ W₀ P V T →
        ∑ i, Finsupp.single (W₀ i) (coef i) ∈ wallRelators n o₀ v) →
      c = ∑ i, Finsupp.single (W i) (coef i) →
      ∃ φ : FramedWeb (𝓡∂ 2) S n → FramedWeb (𝓡∂ 2) S n,
        (∀ U ∈ c.support, U.Isotopic (φ U) ∧ ((φ U).lifts pr).Nonempty) ∧
        (c.sum fun U r => r • ∑ᶠ T ∈ (φ U).lifts pr, StatedSLnSkein.mk o₀ R v T) = 0 := by
    intro ι _ W P V T coef hmove hmem hceq
    obtain ⟨ψ, f, W₁, hψ, hf, hoff, hiso, hpic, hout, hno⟩ :=
      hmove.exists_off_wall h.isWallCurve
    obtain ⟨W', hW', hout'⟩ := h.isCutMap.exists_isotopic_lifts_nonempty_of_hasPicture hn
      (fun L hL => h.exists_isWallChart_subset_source hL) uniqueMDiffOn_standardHalfBall
      ((hψ.1.prodMap hf.1.contMDiff).mdifferentiable (by simp))
      ((TwoPunctures.isCompact_standardHalfDisc.prod isCompact_Icc).image
        (hψ.1.continuous.prodMap hf.1.continuous)) hoff hpic hout
    have hno' : ∀ i, NoEndBetween (𝓡∂ 2) ((W' i).carrier \ Prod.map ψ f '' standardHalfBall)
        (ψ 0) {(ψ 0, f (-1))} {(ψ 0, f 1)} := fun i p hp hpb =>
      hno i p ⟨((hW' i).2.2.2 p hpb).1 hp.1, hp.2⟩ hpb
    rw [hceq]
    refine exists_sumLifts_of_family hinv
      (fun i => ⟨.trans _ _ _ (hiso i) (hW' i).1, (hW' i).2.1⟩) ?_
    refine h.isCutMap.sum_smul_finsum_lifts_eq_zero (fun i => (hW' i).2.1)
      (fun i j => (hout' i j).crossings_eq hoff) fun W₀ hW₀ hst => ?_
    have hmove₀ := h.isCutMap.isWallMove_of_mem_lifts h.2.2.2.2.1 hψ hf hoff
      (fun i => (hW' i).2.2.1) hout' hno' hW₀ hst
    have h0 := StatedSLnSkein.linearCombination_mk_eq_zero (v := v)
      (Or.inr (hmem W₀ hmove₀) : _ ∈ interiorRelators n o₀ (v ^ 2) ∪ wallRelators n o₀ v)
    rw [← Finsupp.linearCombination_apply] at h0
    simpa only [map_sum, Finsupp.linearCombination_single] using h0
  rcases hc with ((⟨e, W₀, W, hW, rfl⟩ | ⟨e, i, j, W, hW, rfl⟩) | ⟨e, W₀, W, hW, rfl⟩) |
    ⟨e, i, j, W, hW, rfl⟩
  · refine key (fun i : Option (Equiv.Perm (Fin n)) => i.elim W₀ W) _ _ _
      (fun i => i.elim 1 fun σ => -(((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : Rˣ) *
        (-((v ^ (2 * n) : Rˣ) : R)) ^ Garside.Perm.invCount σ)) hW
      (fun U hU => .inl (.inl (.inl ⟨e, U none, fun σ => U (some σ), ?_, ?_⟩))) ?_
    · convert hU using 1
      funext i
      cases i <;> rfl
    all_goals simp [Fintype.sum_option, sub_eq_add_neg]
  · refine key W _ _ _ ![1, -(if i = Fin.rev j then (arcConstant n v i : R) else 0)] hW
      (fun W₀ hW₀ => .inl (.inl (.inr ⟨e, i, j, W₀, hW₀, ?_⟩))) ?_ <;>
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  · refine key (fun i : Option (Fin n) => i.elim W₀ W) _ _ _
      (fun i => i.elim 1 fun k => -(((arcConstant n v (Fin.rev k))⁻¹ : Rˣ) : R)) hW
      (fun U hU => .inl (.inr ⟨e, U none, fun k => U (some k), ?_, ?_⟩)) ?_
    · convert hU using 1
      funext i
      cases i <;> rfl
    all_goals simp [Fintype.sum_option, sub_eq_add_neg]
  · refine key W _ _ _ ![1, -(if j < i then ((v ^ 2)⁻¹ : Rˣ) *
        (((v ^ (2 * n) : Rˣ) : R) - (((v ^ (2 * n))⁻¹ : Rˣ) : R)) else 0),
      -(if i = j then (((v ^ 2)⁻¹ * v ^ (2 * n) : Rˣ) : R) else (((v ^ 2)⁻¹ : Rˣ) : R))] hW
      (fun W₀ hW₀ => .inr ⟨e, i, j, W₀, hW₀, ?_⟩) ?_ <;>
    simp [Fin.sum_univ_three, sub_eq_add_neg]

end Skein.SLnCut
