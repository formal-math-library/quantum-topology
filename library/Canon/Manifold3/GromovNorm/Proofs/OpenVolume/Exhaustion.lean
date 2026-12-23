/-
Locally finite fundamental cycles from exhausting finite chains, and the reverse.
-/
import Canon.Lemmas.SingularHomology.ConsistentFamily
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Manifold3.GromovNorm.Proofs.OpenVolume.Chains
import Canon.TopManifold.OpenSimplicialVolume

/-!
# Locally finite cycles and finite chains

A sequence of finite chains that is stable, and has boundary zero and the right classes, near
each compact set eventually defines a locally finite fundamental cycle.  Conversely a locally
finite cycle gives over each compact set a finite chain.

## Main results

* `Manifold3.OpenVolume.openSimplicialVolume_le_of_exhaustion`: an upper bound.
* `Manifold3.OpenVolume.exists_chain_of_cycle`: the chain over a compact set.
* `Manifold3.OpenVolume.openSimplicialVolume_eq`: independence of the orientation.
-/

noncomputable section

open AlgebraicTopology Set SingularSubdivision TopManifold
open Manifold3.GromovThurston

universe u

namespace Manifold3.OpenVolume

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- The change of coefficients of a local class, as the class of a chain. -/
theorem exists_localChain (x : X)
    (γ : relativeHomology ℤ (univ : Set X) {x}ᶜ (subset_univ _) (n + 1)) :
    ∃ c₁ : (singularChainComplexB ℤ (univ : Set X)).X (n + 1),
      IsCycleModulo ℤ univ {x}ᶜ (subset_univ _) (n + 1) c₁ ∧
      relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) (n + 1) c₁ = γ ∧
      relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1)
          (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set X) (n + 1) c₁) =
        relativeHomology.changeCoeff (Int.castRingHom ℝ) univ {x}ᶜ (subset_univ _) (n + 1) γ := by
  obtain ⟨c₁, hc₁, rfl⟩ := exists_ofChain_eq γ
  exact ⟨c₁, hc₁, rfl, ofChain_changeCoeff _ hc₁⟩

/-- **An exhausting sequence bounds the volume.** -/
theorem openSimplicialVolume_le_of_exhaustion (ν : ROrientation ℤ (n + 1) X)
    (D : ℕ → (singularChainComplexB ℝ (univ : Set X)).X (n + 1)) (r : ℝ)
    (hstab : ∀ K : Set X, IsCompact K → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      D (N + 1) - D N ∈ chainsOn Kᶜ (n + 1) ∧
      ((singularChainComplexB ℝ (univ : Set X)).d (n + 1) n).hom (D N) ∈ chainsOn Kᶜ n ∧
      ∀ x ∈ K, relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1) (D N) =
        relativeHomology.changeCoeff (Int.castRingHom ℝ) univ {x}ᶜ (subset_univ _) (n + 1)
          (ν.toFun x).val)
    (hnorm : ∀ N, relativeChainNorm univ ∅ (n + 1) (D N) ≤ r) :
    openSimplicialVolume ν ≤ ENNReal.ofReal r := by
  classical
  choose N₀ hN₀ using hstab
  let co : ℕ → C(Splx (n + 1), X) → ℝ := fun N σ => chainCoefficient (n + 1) (D N) σ
  let st : C(Splx (n + 1), X) → ℕ := fun σ => N₀ (range σ) (isCompact_range σ.continuous)
  let c : C(Splx (n + 1), X) → ℝ := fun σ => co (st σ) σ
  have hconst : ∀ (K : Set X) (hK : IsCompact K) (σ : C(Splx (n + 1), X)),
      (range σ ∩ K).Nonempty → ∀ N, N₀ K hK ≤ N → co N σ = co (N₀ K hK) σ := by
    intro K hK σ hσ N hN
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ N hN ih =>
      rw [← ih]
      by_contra hne
      have h0 : chainCoefficient (n + 1) (D (N + 1) - D N) σ ≠ 0 := by
        simpa [chainCoefficient, sub_eq_zero, co] using hne
      obtain ⟨y, hy, hyK⟩ := hσ
      exact range_subset_of_mem (hN₀ K hK N hN).1 h0 hy hyK
  have hceq : ∀ (K : Set X) (hK : IsCompact K) (σ : C(Splx (n + 1), X)),
      (range σ ∩ K).Nonempty → ∀ N, N₀ K hK ≤ N → c σ = co N σ := by
    intro K hK σ hσ N hN
    have hself : (range σ ∩ range σ).Nonempty := by
      rw [inter_self]; exact range_nonempty σ
    rw [show c σ = co (max (st σ) (N₀ K hK)) σ from
        (hconst _ (isCompact_range σ.continuous) σ hself _ (le_max_left _ _)).symm,
      hconst K hK σ hσ _ (le_max_right _ _), hconst K hK σ hσ N hN]
  refine iInf₂_le_of_le c ⟨fun K hK => ?_, fun τ => ?_, fun x => ?_⟩ ?_
  · refine (finite_chainCoefficient_ne_zero (n + 1) (D (N₀ K hK))).subset fun σ hσ => ?_
    show co (N₀ K hK) σ ≠ 0
    rw [← hceq K hK σ hσ.2 _ le_rfl]
    exact hσ.1
  · have hK := isCompact_range τ.continuous
    set N := N₀ (range τ) hK
    have h0 : chainCoefficient n
        (((singularChainComplexB ℝ (univ : Set X)).d (n + 1) n).hom (D N)) τ = 0 := by
      by_contra hne
      exact range_subset_of_mem (hN₀ _ hK N le_rfl).2.1 hne
        (mem_range_self (stdSimplex.vertex 0)) (mem_range_self _)
    rw [chainCoefficient_d] at h0
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h0
    refine congrArg _ (finsum_mem_congr rfl fun σ hσ => hceq _ hK σ ?_ N le_rfl)
    refine ⟨τ (stdSimplex.vertex 0), ⟨stdFace i (stdSimplex.vertex 0), ?_⟩, mem_range_self _⟩
    exact ContinuousMap.congr_fun hσ _
  · obtain ⟨c₁, hc₁, hν, hR⟩ := exists_localChain x (ν.toFun x).val
    refine ⟨c₁, hc₁, hν, ?_⟩
    have hK := isCompact_singleton (x := x)
    set N := N₀ {x} hK
    rw [hR, ← (hN₀ _ hK N le_rfl).2.2 x rfl, ← ofChain_finsum_through x (D N)]
    refine congrArg _ (finsum_mem_congr rfl fun σ hσ => ?_)
    rw [hceq _ hK σ ⟨x, hσ, rfl⟩ N le_rfl]
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    refine ENNReal.ofReal_le_ofReal ?_
    set N := F.sup st
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun σ hσ => ?_))
      ((sum_abs_le_chainNorm (D N) F).trans (hnorm N))
    rw [hceq _ (isCompact_range σ.continuous) σ (by rw [inter_self]; exact range_nonempty σ) N
      (Finset.le_sup (f := st) hσ)]

/-- **The finite chain over a compact set** of a locally finite fundamental cycle. -/
theorem exists_chain_of_cycle {ν : ROrientation ℤ (n + 1) X}
    {c : C(Splx (n + 1), X) → ℝ} (hc : IsLocallyFiniteFundamentalCycle ν c) {K : Set X}
    (hK : IsCompact K) :
    ∃ C : (singularChainComplexB ℝ (univ : Set X)).X (n + 1),
      IsCycleModulo ℝ univ Kᶜ (subset_univ _) (n + 1) C ∧
      (∀ x ∈ K, relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1) C =
        relativeHomology.changeCoeff (Int.castRingHom ℝ) univ {x}ᶜ (subset_univ _) (n + 1)
          (ν.toFun x).val) ∧
      ENNReal.ofReal (relativeChainNorm univ Kᶜ (n + 1) C) ≤ ∑' σ, ENNReal.ofReal |c σ| := by
  classical
  let c' : C(Splx (n + 1), X) → ℝ := fun σ => if (range σ ∩ K).Nonempty then c σ else 0
  have hfin : {σ | c' σ ≠ 0}.Finite := (hc.1 K hK).subset fun σ hσ => by
    have hσ' : (range σ ∩ K).Nonempty := by
      by_contra hne
      exact hσ (if_neg hne)
    exact ⟨fun h => hσ (by simp only [c', h, ite_self]), hσ'⟩
  set C := ∑ᶠ σ, c' σ • singularChainComplexB.ofSimplex ℝ (n + 1)
    (corestrict σ (univ : Set X) fun _ => mem_univ _) with hC
  have hco : chainCoefficient (n + 1) C = c' := chainCoefficient_finsum (n + 1) c' hfin
  refine ⟨C, isCycleModulo_iff.2 (mem_chainsOn fun τ hτ => ?_), fun x hx => ?_, ?_⟩
  · by_contra hne
    obtain ⟨_, ⟨t, rfl⟩, hyK⟩ := not_subset.1 hne
    have hyK' : τ t ∈ K := not_not.1 hyK
    apply hτ
    rw [chainCoefficient_d, hco]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (hc.2.1 τ)
    refine congrArg _ (finsum_mem_congr rfl fun σ hσ => if_pos ⟨τ t, ⟨stdFace i t, ?_⟩, hyK'⟩)
    exact ContinuousMap.congr_fun hσ t
  · obtain ⟨c₁, hc₁, hν, hR⟩ := hc.2.2 x
    rw [← hν, ← ofChain_changeCoeff _ hc₁, ← hR, ← ofChain_finsum_through x C, hco]
    refine congrArg _ (finsum_mem_congr rfl fun σ hσ => ?_)
    rw [show c' σ = c σ from if_pos ⟨x, hσ, hx⟩]
  · rw [relativeChainNorm_eq_sum (A := Kᶜ) C (F := hfin.toFinset)
      fun σ hσ => hfin.mem_toFinset.2 (by rwa [hco] at hσ)]
    refine le_trans ?_ (ENNReal.sum_le_tsum hfin.toFinset)
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun σ _ => ?_)
    rw [hco]
    split_ifs with h
    · exact abs_nonneg _
    · show |c' σ| ≤ |c σ|
      simp only [c']
      split_ifs <;> simp

/-- Opposite orientations have the same volume. -/
theorem openSimplicialVolume_le_of_neg {ν ν' : ROrientation ℤ (n + 1) X}
    (h : ∀ x, (ν'.toFun x).val = -(ν.toFun x).val) :
    openSimplicialVolume ν' ≤ openSimplicialVolume ν := by
  refine le_iInf₂ fun c hc => iInf₂_le_of_le (fun σ => -c σ)
    ⟨fun K hK => ?_, fun τ => ?_, fun x => ?_⟩ (by simp only [abs_neg, le_refl])
  · simpa only [neg_ne_zero] using hc.1 K hK
  · simpa only [finsum_neg_distrib, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] using hc.2.1 τ
  · obtain ⟨c₁, hc₁, hν, hR⟩ := hc.2.2 x
    refine ⟨-c₁, ?_, ?_, ?_⟩
    · unfold IsCycleModulo
      rw [map_neg]
      exact IsCycle.neg ℤ _ hc₁
    · rw [h x, ← hν, ofChain_neg]
    · simp only [neg_smul, finsum_neg_distrib, map_neg, ofChain_neg, hR]

/-- **Independence of the orientation.**  A connected space with Euclidean charts has the same
volume for all its orientations. -/
theorem openSimplicialVolume_eq [T2Space X] [PreconnectedSpace X]
    (hchart : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (n + 1))), x ∈ e.source)
    (ν ν' : ROrientation ℤ (n + 1) X) : openSimplicialVolume ν = openSimplicialVolume ν' := by
  rcases isEmpty_or_nonempty X with he | ⟨⟨x₀⟩⟩
  · exact le_antisymm (openSimplicialVolume_le_of_neg fun x => he.elim x)
      (openSimplicialVolume_le_of_neg fun x => he.elim x)
  have hchart' : ∀ x : X, ∃ e : OpenPartialHomeomorph X
      (ULift.{u} (EuclideanSpace ℝ (Fin (n + 1)))), x ∈ e.source := fun x => by
    obtain ⟨e, he⟩ := hchart x
    exact ⟨e.transHomeomorph Homeomorph.ulift.symm, by simpa using he⟩
  obtain ⟨e, he⟩ := hchart' x₀
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e he
    (n := n + 1) (by rw [(ULift.moduleEquiv (R := ℝ)
      (M := EuclideanSpace ℝ (Fin (n + 1)))).finrank_eq, finrank_euclideanSpace_fin])
  obtain ⟨u, hu⟩ := (span_singleton_eq_top_iff_exists_units_smul
    ((span_singleton_eq_top_iff_bijective_smul h₀ _).1 (ν.toFun x₀).span_eq_top) _).1
      (ν'.toFun x₀).span_eq_top
  rcases Int.units_eq_one_or u with rfl | rfl
  · have h : ∀ x, (ν'.toFun x).val = (ν.toFun x).val := IsLocallyConsistent.eq_of_eq hchart'
      ν'.isLocallyConsistent ν.isLocallyConsistent
      (hu.trans ((int_smul_eq_zsmul _ _ _).trans (one_zsmul _)))
    obtain ⟨ω, hω⟩ := ν.exists_neg
    exact le_antisymm
      ((openSimplicialVolume_le_of_neg fun x => by rw [hω x, neg_neg]).trans
        (openSimplicialVolume_le_of_neg fun x => by rw [hω x, h x]))
      ((openSimplicialVolume_le_of_neg fun x => by rw [hω x, neg_neg, h x]).trans
        (openSimplicialVolume_le_of_neg hω))
  · have h : ∀ x, (ν'.toFun x).val = -(ν.toFun x).val := IsLocallyConsistent.eq_of_eq hchart'
      ν'.isLocallyConsistent ν.isLocallyConsistent.neg
      (hu.trans ((int_smul_eq_zsmul _ _ _).trans (neg_one_zsmul _)))
    exact le_antisymm (openSimplicialVolume_le_of_neg fun x => by rw [h x, neg_neg])
      (openSimplicialVolume_le_of_neg h)

end Manifold3.OpenVolume
