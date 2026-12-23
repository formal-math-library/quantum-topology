/-
The Euler characteristic and the intersection form of a compact four-manifold with boundary.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Lemmas.BordismPresentation.Signature.Wall.Duality
import Canon.Lemmas.Geometry.Manifold.SmoothHomologyBoundary
import Canon.Lemmas.Manifold.LefschetzDimension
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Lemmas.RelativeCohomology.PairDimension

/-!
# The Euler characteristic of a compact four-manifold with boundary

Let `W` be a compact oriented manifold of dimension four, with or without boundary.  The radical of
its intersection form on `H²(W, ∂W; ℝ)` is the kernel of the map to `H²(W; ℝ)`, by duality.  With
the exact sequence of `(W, ∂W)` this expresses the Euler characteristic of `W` by the rank of the
form and the Betti numbers of `W` and `∂W` in degrees zero and one.

## Main results

* `Manifold.radical_eq_ker_forget`: the radical of the intersection form.
* `Manifold.eulerCharacteristic_eq_of_isFundamentalCycle`: the Euler characteristic.
-/

open Set Module AlgebraicTopology QuadraticMap QuadraticForm
open scoped Manifold ContDiff
open BordismPresentation.SignatureLayer (exists_isVanishingOn_sub_of_forall_cup_eq_zero)

noncomputable section

namespace Manifold

section Pair

variable {X : Type} [TopologicalSpace X] {S : Set X} {z : singularChain X (2 + 2)}

/-- The pairing of two relative cocycles of degree two is symmetric. -/
theorem IntersectionForm.cupPairing_comm
    (hz : singularChainBoundary X (2 + 2) z ∈ singularChainsIn X S 3)
    (φ ψ : relativeCocycles ℝ X ℝ S 2) : cupPairing S z φ ψ = cupPairing S z ψ φ := by
  have h := cochainCupAux_sub_mem_relativeCoboundaries (LinearMap.mul ℝ ℝ) φ.2 ψ.2
  obtain ⟨χ, hχ, hd⟩ := mem_relativeCoboundaries_succ_iff.1 h
  have h0 : chainEval z (singularCoboundary ℝ X ℝ 3 χ) = 0 := by
    refine (linearCombination_singularChainBoundary_real 3 χ z).symm.trans ?_
    exact linearCombination_eq_zero_of_mem_relativeCochains hχ hz
  rw [hd, map_sub, sub_eq_zero, show (-1 : ℤ) ^ (2 * 2) = 1 by norm_num, one_smul,
    show (LinearMap.mul ℝ ℝ).flip = LinearMap.mul ℝ ℝ by ext; simp] at h0
  exact h0

/-- The radical of the form on relative classes of degree two. -/
theorem IntersectionForm.mk_mem_radical_iff
    (hz : singularChainBoundary X (2 + 2) z ∈ singularChainsIn X S 3)
    {Q : QuadraticForm ℝ (relativeCohomology ℝ X ℝ S 2)}
    (hQ : ∀ φ : relativeCocycles ℝ X ℝ S 2, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z)
    (φ : relativeCocycles ℝ X ℝ S 2) :
    Submodule.Quotient.mk φ ∈ Q.radical ↔ ∀ ψ, cupPairing S z φ ψ = 0 := by
  have hB : ∀ φ, Q (Submodule.Quotient.mk φ) = cupPairing S z φ φ := hQ
  rw [mem_radical_iff']
  refine ⟨fun h ψ => ?_, fun h => ⟨(hB φ).trans (h φ), fun y => ?_⟩⟩
  · have h1 := h.2 (Submodule.Quotient.mk ψ)
    rw [← Submodule.Quotient.mk_add, hB, hB, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, ← hB φ, h.1, cupPairing_comm hz ψ φ] at h1
    linarith
  · obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_add, hB, hB, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, h, h, cupPairing_comm hz ψ φ, h, zero_add, zero_add, zero_add]

end Pair

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] {o : Orientation (𝓡∂ 4) W}

/-- **The radical of the intersection form.**  A class of a compact four-manifold relative to the
boundary is orthogonal to all of them exactly when it is zero as a class of the manifold. -/
theorem radical_eq_ker_forget {z : singularChain W (2 + 2)} (hz : IsFundamentalCycle o z)
    {Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ ((𝓡∂ 4).boundary W) 2)}
    (hQ : ∀ φ : relativeCocycles ℝ W ℝ ((𝓡∂ 4).boundary W) 2, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z) :
    Q.radical = LinearMap.ker (relativeCohomology.forget ℝ W ℝ ((𝓡∂ 4).boundary W) 2) := by
  ext c
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hf : relativeCohomology.forget ℝ W ℝ ((𝓡∂ 4).boundary W) 2 (Submodule.Quotient.mk φ) = 0 ↔
      ∃ η, singularCoboundary ℝ W ℝ 1 η = φ.1 :=
    Submodule.Quotient.mk_eq_zero
      ((singularCoboundariesB ℝ W ℝ 2).submoduleOf (singularCocyclesB ℝ W ℝ 2))
  rw [IntersectionForm.mk_mem_radical_iff hz.2.1 hQ, LinearMap.mem_ker, hf]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨G, r, hG, -, h0, h1⟩ := exists_homotopy_interior (n := 4) (X := W)
    let F : C(unitInterval × (univ : Set W), (univ : Set W)) :=
      ⟨fun p => ⟨G (p.1, p.2), mem_univ _⟩, (hG.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    have hχ : ∀ χ ∈ compactSupportCocycles (interiorOpens 4 W : Set W) 2,
        Finsupp.linearCombination ℤ
          (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4 φ.1 (realCochain χ)) z = 0 := fun χ hχ => by
      obtain ⟨⟨K, -, hK, hv⟩, hd⟩ := hχ
      refine h ⟨realCochain χ, mem_relativeCocycles_iff.2
        ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩⟩
      · have h2 : χ σ = 0 := hv σ fun t ht =>
          disjoint_left.1 (𝓡∂ 4).disjoint_interior_boundary (hK ht) (hσ t)
        show ((χ σ : ℚ) : ℝ) = 0
        rw [h2, Rat.cast_zero]
      · rw [realCochain, singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ,
          LinearMap.mem_ker.1 hd]
        exact funext fun τ => Rat.cast_zero
    obtain ⟨β, hβ⟩ := exists_isVanishingOn_sub_of_forall_cup_eq_zero hz (by norm_num)
      (m := 1) (q := 1) rfl (interiorOpens 4 W) (fun x hx => hx) φ.2.2 hχ F
      (fun x => Subtype.ext (h0 x)) fun x => by
        show G (1, x) ∈ _
        rw [h1 x]
        exact (r x).2
    rw [isVanishingOn_univ_iff, sub_eq_zero] at hβ
    exact ⟨β, hβ.symm⟩
  · rintro ⟨η, hη⟩ ψ
    rw [IntersectionForm.cupPairing_apply, ← hη]
    refine IntersectionForm.linearCombination_cochainCupAux_coboundary_left (p := 1) (q := 2) rfl
      hz.2.1 η ψ.2.2 fun σ hσ => ?_
    rw [cochainCupAux_apply, IntersectionForm.apply_eq_zero_of_mem_relativeCochains ψ.2.1 _
      fun s => by
        rw [IntersectionForm.toMap_map]
        exact hσ _, map_zero]

/-- **The Euler characteristic of a compact four-manifold.**  With the rank of the intersection
form, the sum of the numbers of its positive and negative squares, it is
`2 b₀(W) - 2 b₁(W) + b₁(∂W) - b₀(∂W) + rank`. -/
theorem eulerCharacteristic_eq_of_isFundamentalCycle {z : singularChain W (2 + 2)}
    (hz : IsFundamentalCycle o z)
    {Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ ((𝓡∂ 4).boundary W) 2)}
    (hQ : ∀ φ : relativeCocycles ℝ W ℝ ((𝓡∂ 4).boundary W) 2, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z) :
    eulerCharacteristic W = 2 * (bettiNumber 0 W).toNat - 2 * (bettiNumber 1 W).toNat +
      (bettiNumber 1 ((𝓡∂ 4).boundary W)).toNat - (bettiNumber 0 ((𝓡∂ 4).boundary W)).toNat +
        (sigPos Q + sigNeg Q) := by
  have hcl : IsClosed ((𝓡∂ 4).boundary W) := (𝓡∂ 4).isClosed_boundary (n := ∞) (by simp)
  have hfin : ∀ R : Set W, IsClosed R → R ⊆ (𝓡∂ 4).boundary W →
      (∀ x ∈ R, ∀ᶠ y in nhds x, y ∈ (𝓡∂ 4).boundary W → y ∈ R) →
        ∀ n, FiniteDimensional ℝ (relativeCohomology ℝ W ℝ R n) := fun R h1 h2 h3 n => by
    obtain ⟨e, -⟩ := DeRhamPeriods.exists_relativeDeRham_equiv h1 h2 h3 n
    have := LocalCohomology.finiteDimensional_relative h1 h2 h3 n
    exact Module.Finite.equiv e
  have hS := hfin _ hcl subset_rfl fun x _ => .of_forall fun _ h => h
  have hW := hfin ∅ isClosed_empty (empty_subset _) fun x hx => hx.elim
  have hdual : ∀ p q, p + q = 4 → finrank ℝ (relativeCohomology ℝ W ℝ ((𝓡∂ 4).boundary W) p) =
      (bettiNumber q W).toNat := fun p q hpq =>
    (finrank_relativeCohomology_eq_of_add_eq (k := 3) o hcl isClosed_empty (disjoint_empty _)
      (union_empty _).symm hpq).trans (finrank_relativeCohomology_empty W q)
  have hseq := finrank_range_forget_two_add _ hW hS
  have hsum := sigPos_add_sigNeg_add_radical (Q := Q)
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (relativeCohomology.forget ℝ W ℝ ((𝓡∂ 4).boundary W) 2)
  rw [radical_eq_ker_forget hz hQ] at hsum
  rw [hdual 2 2 rfl, hdual 1 3 rfl, hdual 0 4 rfl] at hseq
  rw [hdual 2 2 rfl] at hsum hrank
  have hhigh : ∀ n, 4 < n → (bettiNumber n W).toNat = 0 := fun n hn => by
    obtain ⟨e, -⟩ := DeRhamPeriods.exists_relativeDeRham_equiv (n := 4) (M := W) isClosed_empty
      (empty_subset _) (fun x hx => hx.elim) n
    have : Subsingleton (LocalCohomology.cocyclesOn (I := 𝓡∂ 4)
        (LocalCohomology.tangentialZero (∅ : Set W)) univ n) :=
      ⟨fun η θ => Subtype.ext (funext fun x => (LocalCohomology.eq_zero_of_finrank_lt
        (by simpa using hn) _).trans (LocalCohomology.eq_zero_of_finrank_lt
          (by simpa using hn) _).symm)⟩
    rw [← finrank_relativeCohomology_empty, ← e.finrank_eq]
    exact finrank_zero_of_subsingleton
  have hχ : eulerCharacteristic W =
      ∑ n ∈ Finset.range 5, (-1) ^ n * ((bettiNumber n W).toNat : ℤ) :=
    finsum_eq_sum_of_support_subset _ fun n hn => by
      by_contra h
      exact hn (mul_eq_zero_of_right _ (by
        rw [hhigh n (Nat.lt_of_succ_le (by simpa using h)), Nat.cast_zero]))
  rw [hχ]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  push_cast
  omega

end Manifold
