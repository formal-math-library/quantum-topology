/-
Unmatched annuli on a sphere with four cone points.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.CurveClasses
import Canon.Manifold3.SeifertInvariants.Proofs.BaseBasisPunctured
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CurvePairs.Detection
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CurvePairs.Rings

/-!
# Unmatched annuli on a sphere with four cones

In a chart with four cone points at `0, 1, 2, 3` the ring round `0, 1` and the ring round `1, 2`
have, in the orbifold group of the four points, the classes of two overlapping pairs of cones.

## Main results

* `Manifold3.SeifertIsotopy.exists_isUnmatchedPair_sphere`
-/

open Set Function Topology Metric FundamentalGroup
open NormalSurfaces.SeifertClass (centresCompl centresMap OrbifoldGroup cone Gen baseWord
  surfaceWord)
open Canon.AxisPunctures (complement base lasso span span_trans)
open scoped Manifold

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S : SeifertFibration M} [T2Space (Quotient S.fibres)] [ConnectedSpace (Quotient S.fibres)]
  [ChartedSpace ℂ (Quotient S.fibres)]

/-- **A sphere with four cones.** -/
theorem exists_isUnmatchedPair_sphere (hT : Surface.IsOfType (Quotient S.fibres) 0 0 0)
    {V : Fin (3 + 1) → S.FibredTube}
    (hV : Pairwise fun i j => Disjoint (range (V i).toFun) (range (V j).toFun))
    (hc : Injective fun k => S.fibreMk (V k).centre) (hα : ∀ k, 2 ≤ (V k).α) :
    ∃ e₁ e₂, IsUnmatchedPair S e₁ e₂ := by
  obtain ⟨J, hJ, hJV, hout⟩ := NormalSurfaces.SeifertClass.exists_discChart hc
  let cm := centresMap hJ.continuous hJ.injective 3
  have hconn : IsConnected (centresCompl J 3) := ⟨⟨_, (cm (base 4)).2⟩,
    Surface.isPreconnected_compl_of_finite
      (fun x => NormalSurfaces.SeifertClass.isPlanarAt_of_charted x) (finite_range _)⟩
  obtain ⟨ψ, hψ, hψlast⟩ := NormalSurfaces.SeifertClass.exists_basis_centresCompl_orientable hT hJ
    (hout (((3 : ℕ) : ℝ) + 2) (by norm_num))
  let α : Fin 4 → ℕ := fun k => (V k).α
  let F : FreeGroup (Gen true 0 3) →* OrbifoldGroup true 0 α :=
    FreeGroup.lift (Sum.elim (fun i : Fin 3 => PresentedGroup.of (cone i.castSucc))
      fun p => p.1.elim0)
  let θ := F.comp ψ.toMonoidHom
  let x : Fin 4 → OrbifoldGroup true 0 α := fun k => PresentedGroup.of (cone k)
  have hrel : x 0 * x 1 * x 2 * x 3 = 1 := by
    have h : PresentedGroup.mk (NormalSurfaces.SeifertClass.orbifoldRels true 0 α)
        (baseWord true 0 4) = 1 := PresentedGroup.one_of_mem (Set.mem_insert _ _)
    simpa [baseWord, surfaceWord, List.finRange_succ, x, PresentedGroup.of, mul_assoc] using h
  have hlasso : ∀ k : Fin 4, θ (map cm _ (lasso 4 k)) = x k := fun k => by
    induction k using Fin.lastCases with
    | last =>
      show F (ψ _) = _
      rw [hψlast]
      simp only [map_inv, surfaceWord, List.finRange_zero, List.map_nil, List.prod_nil,
        one_mul, inv_one, mul_one, baseWord]
      simp only [List.finRange_succ, List.map_cons, List.finRange_zero, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, map_mul]
      exact inv_eq_of_mul_eq_one_right (by simpa [F, x, mul_assoc] using hrel)
    | cast i =>
      show F (ψ _) = _
      rw [hψ i]
      simp [F, x]
  have hθ : ∀ k : Fin 4, ∃ g, θ g ^ (V k).α = 1 ∧
      RepresentsLoop g (cm.comp (centreCircle k)) := fun k => by
    obtain ⟨g, hg⟩ := exists_representsLoop_centreCircle k
    refine ⟨_, ?_, hg.map cm⟩
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hlasso, conj_pow,
      show x k ^ (V k).α = 1 from PresentedGroup.one_of_mem (Set.mem_insert_of_mem _ ⟨k, rfl⟩),
      mul_one, mul_inv_cancel]
  have hmem : ∀ c : ℝ, c = 1 / 2 ∨ c = 3 / 2 → ∀ s ∈ Ioo (1 / 2 : ℝ) (3 / 2), ∀ z : Circle,
      (c : ℂ) + (s : ℂ) * z ∈ complement 4 := fun c hc s hs z =>
    add_mul_circle_mem_complement (by linarith [hs.1]) (fun k => by
      rcases hc with rfl | rfl <;> fin_cases k <;> norm_num <;> intro e <;>
        linarith [hs.1, hs.2]) z
  have hring : ∀ c : ℝ, c = 1 / 2 ∨ c = 3 / 2 → ∀ (v : ℝ) (z : Circle),
      (c : ℂ) + ringWidth 1 1 v * (z : ℂ) ∈ complement 4 := fun c hc v z => by
    refine hmem c hc _ ?_ z
    have := ringWidth_mem (a := 1) one_pos v
    norm_num at this ⊢
    exact this
  have hspan : ∀ i j : ℕ, i = j + 2 → ∀ c : ℝ, c = ((i : ℝ) + j - 1) / 2 →
      ∀ hc : c = 1 / 2 ∨ c = 3 / 2, RepresentsLoop (map cm _ (span 4 i j))
        (annulusLoop (cm.comp (circleRing (c : ℂ) 1 1 (hring c hc))) 0 1) := fun i j hij c hc hc' =>
    (representsLoop_span_circleRing (by omega) (by rw [hc]) (hring c hc') fun s hs z => by
      have : s = 1 := by
        subst hij
        simpa using hs
      exact hmem c hc' s (by rw [this]; norm_num) z).map cm
  have hcm : IsOpenEmbedding cm := IsOpenEmbedding.of_comp _
    (finite_range _).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
    (hJ.comp Canon.AxisPunctures.isOpen_complement.isOpenEmbedding_subtypeVal)
  refine ⟨_, _, isUnmatchedPair_of_detection hV hJ hJV hconn θ hθ
    (hcm.comp (isOpenEmbedding_circleRing one_pos (by norm_num) (hring (1 / 2) (Or.inl rfl))))
    (hcm.comp (isOpenEmbedding_circleRing one_pos (by norm_num) (hring (3 / 2) (Or.inr rfl))))
    (hspan 2 0 rfl (1 / 2) (by norm_num) (Or.inl rfl))
    (hspan 3 1 rfl (3 / 2) (by norm_num) (Or.inr rfl)) fun n m h => ?_⟩
  refine NormalSurfaces.SeifertClass.eq_zero_of_isConj_zpow_sphere (α := α) le_rfl hα ?_
  rw [show span 4 2 0 = lasso 4 0 * lasso 4 1 from (span_trans 2 1 0).symm,
    show span 4 3 1 = lasso 4 1 * lasso 4 2 from (span_trans 3 2 1).symm,
    map_mul, map_mul, map_mul, map_mul, hlasso, hlasso, hlasso] at h
  exact h

end Manifold3.SeifertIsotopy

end
