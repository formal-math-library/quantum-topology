import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CircleHomology
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Scaling
import Canon.Other.Proofs.Manifold.Torsion.Turaev

/-!
# Reversing the homology orientation

The opposite homology orientation gives the opposite torsion.
-/

noncomputable section

namespace Canon

open AlgebraicTopology CategoryTheory Topology Module

variable {X : Type} [TopologicalSpace X]

theorem finrank_realHomology_pos [T2Space X] [CWComplex (Set.univ : Set X)] (x : X)
    (b : Basis (Fin (Module.finrank ℝ (TotalRealHomology X))) ℝ (TotalRealHomology X)) :
    0 < Module.finrank ℝ (TotalRealHomology X) := by
  by_contra h
  have : IsEmpty (Fin (Module.finrank ℝ (TotalRealHomology X))) := by
    rw [Nat.eq_zero_of_not_pos h]
    infer_instance
  have hsub : Subsingleton (TotalRealHomology X) := b.repr.toEquiv.subsingleton
  obtain ⟨z, hz⟩ := ChainHomology.exists_iCycles_eq (singularChainsOver ℝ X) 0
    (c := simplexChain ℝ (CircleHomology.pointSimplex x))
    (by rw [(singularChainsOver ℝ X).shape _ _ (by simp)]; rfl)
  have h0 : ((singularChainsOver ℝ X).homologyπ 0).hom z = 0 :=
    DirectSum.of_injective (β := fun n => (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
      (ModuleCat.of ℝ ℝ)).obj (TopCat.of X))) 0 (Subsingleton.elim _ _)
  obtain ⟨w, hw⟩ := (ChainHomology.homologyπ_eq_zero_iff _ 0 z).mp h0
  exact one_ne_zero (α := ℝ) (CircleHomology.eq_zero_of_smul_point
    ((hw.trans hz).trans (one_smul ℝ _).symm))

variable [T2Space X] [CWComplex (Set.univ : Set X)] {x : X}

namespace CellularChainComplex

variable {P : MaximalAbelianCover X x} (K : CellularChainComplex P)

theorem realChain_neg (i : ℕ) (v : Fin (K.complex.rank i) → ℝ) :
    K.realChain i (-v) = -K.realChain i v := by
  simp [realChain, Finset.sum_neg_distrib]

theorem Represents.neg {i : ℕ} {v : Fin (K.complex.rank i) → ℝ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj (ModuleCat.of ℝ ℝ)).obj
      (TopCat.of X)} (h : K.Represents i v c) : K.Represents i (-v) (-c) := by
  obtain ⟨z, rfl, hz, w, hw, hd⟩ := h
  refine ⟨-z, map_neg _ _, ?_, -w, Submodule.neg_mem _ hw, ?_⟩
  · rw [map_neg]
    exact Submodule.neg_mem _ hz
  · rw [map_neg, map_neg, realChain_neg]
    convert Submodule.neg_mem _ hd using 1
    abel

theorem exists_neg_positive {ω : HomologyOrientation X} {hb : K.realComplex.HomologyBasis}
    (hp : K.IsPositiveBasis ω hb) :
    ∃ hb', K.IsPositiveBasis (-ω) hb' ∧
      K.realComplex.signRefinedTorsion hb' = -K.realComplex.signRefinedTorsion hb := by
  classical
  obtain ⟨hN, b, hω, h⟩ := hp
  obtain ⟨⟨i₀, j₀⟩, hij⟩ := (finSigmaFinEquiv.trans (finCongr hN)).surjective
    ⟨0, finrank_realHomology_pos x b⟩
  let hb' : K.realComplex.HomologyBasis :=
    Function.update hb i₀ ((hb i₀).unitsSMul (Function.update 1 j₀ (-1)))
  refine ⟨hb', ⟨hN, b.unitsSMul (Function.update 1 ⟨0, finrank_realHomology_pos x b⟩ (-1)),
    by rw [Basis.orientation_neg_single, hω], fun i j => ?_⟩,
    K.realComplex.signRefinedTorsion_of_neg_class i₀ j₀
      (fun i hi => Function.update_of_ne hi _ _)
      (fun j hj => by simp [hb', Basis.unitsSMul_apply, Function.update_of_ne hj])
      (by simp [hb', Basis.unitsSMul_apply])⟩
  obtain ⟨z, c, hz, hr, hbc⟩ := h i j
  by_cases he : (⟨i, j⟩ : Σ i : Fin (K.realComplex.length + 1), Fin (K.realComplex.betti i))
      = ⟨i₀, j₀⟩
  · obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.mp he
    obtain rfl := eq_of_heq hj
    refine ⟨-z, -c, ?_, hr.neg K, ?_⟩
    · simp [hb', Basis.unitsSMul_apply, hz]
    · rw [Basis.unitsSMul_apply, map_neg, ← hbc]
      simp only [Equiv.trans_apply] at hij
      rw [hij, Function.update_self]
      simp
  · refine ⟨z, c, ?_, hr, ?_⟩
    · by_cases hi : i = i₀
      · subst hi
        have hj : j ≠ j₀ := fun e => he (e ▸ rfl)
        simp [hb', Basis.unitsSMul_apply, Function.update_of_ne hj, hz]
      · simp [hb', Function.update_of_ne (fun e : (i : ℕ) = i₀ => hi (Fin.ext e)), hz]
    · rw [Basis.unitsSMul_apply, Function.update_of_ne, Pi.one_apply, one_smul, hbc]
      rw [← hij, Equiv.trans_apply]
      exact fun e => he (finSigmaFinEquiv.injective ((finCongr hN).injective e))

end CellularChainComplex

variable [RelCWComplex.Finite (Set.univ : Set X)]

/-- The opposite homology orientation gives the opposite torsion. -/
theorem IsTuraevTorsion.neg [ConnectedSpace X] {F : Type*} [Field F]
    {φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (ht : IsTuraevTorsion φ e ω t) : IsTuraevTorsion φ e (-ω) (-t) := by
  obtain ⟨P, x₀, s, K, hse, hc, hval⟩ := ht
  refine ⟨P, x₀, s, K, hse, hc, ?_⟩
  rcases hval with ⟨hn, rfl⟩ | ⟨hac, hb, hp, rfl⟩
  · exact Or.inl ⟨hn, neg_zero⟩
  · obtain ⟨hb', hp', hsign⟩ := K.exists_neg_positive hp
    refine Or.inr ⟨hac, hb', hp', ?_⟩
    rw [hsign, Left.sign_neg]
    cases SignType.sign (K.realComplex.signRefinedTorsion hb) <;> simp

end Canon

end
