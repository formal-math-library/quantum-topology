/-
More twisted classes than the second Betti number are dependent.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Family.Cycles
import Canon.Lemmas.TopologicalTheories.Rho.Solution.NerveMatrices
import Canon.Lemmas.TopologicalTheories.Rho.Solution.Fractions
import Canon.Lemmas.TopologicalFour.LTwoSignature.PolyTorsionFree

/-!
# More twisted classes than the second Betti number are dependent

On a compact topological manifold with second homology of rank at most `D`, over the group
algebra of a poly-torsion-free-abelian group more than `D` twisted two-cocycles satisfy a relation
with coefficients on the right modulo coboundaries.  Semicontinuity on the finite complex of a
nerve compares the twisted classes with the values on `D` detecting cycles.

## Main results

* `FarTopology.Rank.exists_relation_of_rank_lt`.
-/

open CategoryTheory Simplicial AlgebraicTopology MulOpposite Matrix
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rank

variable {X : Type} [MetricSpace X] {ε : ℝ} (N : Nerve X ε) {Γ : Type} [Group Γ]
  {a : singularCochain X Γ 1} (c : X → X → Γ) {n : ℕ}

omit [Group Γ] in
/-- Coefficients on which a group acts trivially: the coboundary is the untwisted one. -/
theorem cobdry_one_eq {G : Type} [Group G] {Y : Type} [TopologicalSpace Y]
    (b : singularCochain Y G 1) (φ : singularCochain Y ℂ n) :
    Twisted.cobdry (1 : G →* AddMonoid.End ℂ) b φ = singularCoboundary ℂ Y ℂ n φ := by
  funext σ
  rw [singularCoboundary_apply_eq_sum, Twisted.cobdry, Twisted.bdryOne, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, Twisted.ev_single]
  rfl

/-- Extension from the nerve with trivial action commutes with scalars. -/
theorem extendCochain_one_smul (s : ℂ) (φ : N.Tuple n → ℂ) :
    N.extendCochain (1 : Γ →* AddMonoid.End ℂ) c a (s • φ) =
      s • N.extendCochain (1 : Γ →* AddMonoid.End ℂ) c a φ := by
  funext σ
  simp [Nerve.extendCochain, Twisted.smallCochain, pullback, Twisted.ev,
    Finsupp.linearCombination_apply, Finsupp.mul_sum, mul_left_comm]

variable [CompactSpace X]

/-- **More twisted classes than the second Betti number are dependent.** -/
theorem exists_relation_of_rank_lt (hX : IsTopologicalManifold 4 X)
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a) {D : ℕ}
    (hD : Module.rank ℤ ((singularChainComplexB ℤ X).homology 2) ≤ D)
    (φ : Fin (D + 1) → singularCochain X (MonoidAlgebra ℂ Γ) 2)
    (hφ : ∀ i, equivariantCoboundary a (φ i) = 0) :
    ∃ r : Fin (D + 1) → MonoidAlgebra ℂ Γ, r ≠ 0 ∧
      ∃ w, equivariantCoboundary a w = ∑ i, op (r i) • φ i := by
  classical
  have ha' := isCocycle_of_isGroupCocycle ha
  cases isEmpty_or_nonempty X with
  | inl hE =>
    exact ⟨1, one_ne_zero, 0, funext fun σ =>
      isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))⟩
  | inr hne =>
  obtain ⟨ρ, hρ, c, hc, hac⟩ := exists_pairCocycle hX ha'
  obtain ⟨N⟩ := exists_nerve hX (show 0 < ρ / 8 by positivity)
  have hε : 0 < ρ / 8 := by positivity
  have hρ8 : 8 * (ρ / 8) ≤ ρ := by linarith
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  obtain ⟨K, _, f, hf, hden⟩ := exists_fractions ℂ hΓ
  obtain ⟨r, cyc, hr, -, hdet⟩ := exists_detecting_cycles hD
  set act := groupAlgebraAct Γ
  have hact : ∀ g m, act g m = MonoidAlgebra.single g 1 * m := fun _ _ => rfl
  let D₀ := twist c N.tuplePos N.tuplePos (Rho.coefficientMatrix (N.tupleBdry 1))
  let D₁ := twist c N.tuplePos N.tuplePos (Rho.coefficientMatrix (N.tupleBdry 2))
  let E := twist c N.tuplePos N.tuplePos (Rho.coefficientMatrix (N.toTuples 2 ∘ₗ N.ofTuples 2))
  let E₀ := twist c N.tuplePos N.tuplePos (Rho.coefficientMatrix (N.toTuples 1 ∘ₗ N.ofTuples 1))
  have hD₀ : ∀ x, D₀ *ᵥ x = N.tupleCobdry act c x := fun x =>
    (pullback_eq_twist_mulVec c _ act hact x).symm
  have hD₁ : ∀ x, D₁ *ᵥ x = N.tupleCobdry act c x := fun x =>
    (pullback_eq_twist_mulVec c _ act hact x).symm
  have hE : ∀ x, E *ᵥ x =
      N.restrictCochain act c (N.extendCochain act c a x) := fun x => by
    rw [N.restrictCochain_extendCochain hε hρ8 hc hac ha']
    exact (pullback_eq_twist_mulVec c _ act hact x).symm
  have hE₀ : ∀ x, E₀ *ᵥ x =
      N.restrictCochain act c (N.extendCochain act c a x) := fun x => by
    rw [N.restrictCochain_extendCochain hε hρ8 hc hac ha']
    exact (pullback_eq_twist_mulVec c _ act hact x).symm
  let act₁ : Γ →* AddMonoid.End ℂ := 1
  let Lf : Fin r → (N.Tuple 2 → ℂ) →ₗ[ℂ] ℂ := fun j =>
    { toFun := fun x => Finsupp.linearCombination ℤ (N.extendCochain act₁ c a x) (cyc j)
      map_add' := fun x y => by
        rw [← linearCombination_add_cochain]
        refine congrArg (Finsupp.linearCombination ℤ · (cyc j)) ?_
        simp only [Nerve.extendCochain, ← Twisted.smallCochain_add]
        exact congrArg _ (funext fun σ => congrFun (pullback_add_cochain _ _ _ x y) _)
      map_smul' := fun s x => by
        rw [RingHom.id_apply, extendCochain_one_smul, linearCombination_smul_cochain] }
  let Λ : Matrix (Fin r) (N.Tuple 2) (MonoidAlgebra ℂ Γ) :=
    (Matrix.of fun j i => Lf j (Pi.single i 1)).map (algebraMap ℂ (MonoidAlgebra ℂ Γ))
  let z : Matrix (N.Tuple 2) (Fin (D + 1)) (MonoidAlgebra ℂ Γ) :=
    Matrix.of fun i p => N.restrictCochain act c (φ p) i
  have hφ' : ∀ i, Twisted.cobdry act a (φ i) = 0 := fun i =>
    (equivariantCoboundary_eq_cobdry ha _).symm.trans (hφ i)
  choose ψ hψ using fun p => N.exists_extendCochain_restrictCochain (act := act) (n := 1) hε hρ8
    hc hac ha' (hφ' p)
  let h : Matrix (N.Tuple 1) (Fin (D + 1)) (MonoidAlgebra ℂ Γ) :=
    Matrix.of fun i p => N.restrictCochain act c (ψ p) i
  have hres0 : ∀ {m : ℕ}, N.restrictCochain act c (0 : Twisted.Simplex X m → _) = 0 := fun {m} =>
    pullback_zero_cochain _ _ _
  have haug : ∀ x, D₁.map (MonoidAlgebra.lift ℂ ℂ Γ 1) *ᵥ x = 0 →
      Λ.map (MonoidAlgebra.lift ℂ ℂ Γ 1) *ᵥ x = 0 →
      ∃ w, E.map (MonoidAlgebra.lift ℂ ℂ Γ 1) *ᵥ x =
        D₀.map (MonoidAlgebra.lift ℂ ℂ Γ 1) *ᵥ w := by
    intro x hx hΛ
    simp only [D₁, D₀, E, Rho.map_twist,
      ← Rho.pullback_one_eq_mulVec c N.tuplePos N.tuplePos] at hx ⊢
    simp only [Λ, Rho.map_algebraMap_map_lift] at hΛ
    set ξ : singularCochain X ℂ 2 := N.extendCochain act₁ c a x
    have hξ : singularCoboundary ℂ X ℂ 2 ξ = 0 := by
      rw [← cobdry_one_eq a, N.cobdry_extendCochain hε hρ8 hc hac ha',
        show N.tupleCobdry act₁ c x = 0 from hx]
      funext σ
      simp [Nerve.extendCochain, Twisted.smallCochain, pullback_zero_cochain, Twisted.ev,
        Finsupp.linearCombination_apply]
    obtain ⟨w, hw⟩ := hdet ℂ ξ hξ fun j => by
      have h1 : ∑ i, Lf j (Pi.single i 1) * x i = 0 := congrFun hΛ j
      rw [show Finsupp.linearCombination ℤ ξ (cyc j) = Lf j x from rfl]
      conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
      simpa [map_smul, mul_comm] using h1
    refine ⟨N.restrictCochain act₁ c w, ?_⟩
    rw [← N.restrictCochain_extendCochain hε hρ8 hc hac ha']
    show N.restrictCochain act₁ c ξ = N.tupleCobdry act₁ c (N.restrictCochain act₁ c w)
    rw [← N.restrictCochain_cobdry hε hρ8 hc hac ha', cobdry_one_eq, ← hw]
  obtain ⟨s, hs, w, hw⟩ := Rho.exists_groupAlgebra_dependence
    (augmentationInjective_of_isPolyTorsionFreeAbelian ℂ hΓ)
    (hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ) hf hden
    (D₀ := D₀) (D₁ := D₁) (Λ := Λ) (E := E) (E₀ := E₀)
    (Matrix.ext_of_mulVec_single fun i => by
      rw [← Matrix.mulVec_mulVec, hD₀, hD₁, N.tupleCobdry_tupleCobdry hε hρ8 hc,
        Matrix.zero_mulVec])
    (Matrix.ext_of_mulVec_single fun i => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE, hE₀, hD₀, hD₀,
        ← N.cobdry_extendCochain hε hρ8 hc hac ha', N.restrictCochain_cobdry hε hρ8 hc hac ha'])
    haug (z := z)
    (Matrix.ext fun i p => by
      show (D₁ *ᵥ N.restrictCochain act c (φ p)) i = 0
      rw [hD₁, ← N.restrictCochain_cobdry hε hρ8 hc hac ha', hφ', hres0]
      rfl)
    (h := h)
    (Matrix.ext fun i p => by
      show (E *ᵥ N.restrictCochain act c (φ p)) i = N.restrictCochain act c (φ p) i +
        (D₀ *ᵥ N.restrictCochain act c (ψ p)) i
      rw [hE, hD₀, hψ, ← N.restrictCochain_cobdry hε hρ8 hc hac ha']
      simp only [Nerve.restrictCochain]
      rw [show (φ p + Twisted.cobdry act a (ψ p)) ∘ SingularSimplex.ofMap =
        φ p ∘ SingularSimplex.ofMap + Twisted.cobdry act a (ψ p) ∘ SingularSimplex.ofMap from rfl,
        pullback_add_cochain]
      rfl)
    (by simp only [Fintype.card_fin]; omega)
  refine ⟨s, hs, N.extendCochain act c a w - ∑ p, op (s p) • ψ p, ?_⟩
  have hsum : z *ᵥ s = ∑ p, fun i => N.restrictCochain act c (φ p) i * s p := by
    funext i
    simp [z, Matrix.mulVec, dotProduct, Finset.sum_apply]
  have h1 := congrArg (N.extendCochain act c a) hw
  rw [hsum, hD₀, ← N.cobdry_extendCochain hε hρ8 hc hac ha', Rho.extendCochain_sum] at h1
  simp only [act, Rho.extendCochain_mul_right] at h1
  simp only [← twistedCoboundary_apply, map_sub, map_sum, map_smul]
  rw [twistedCoboundary_apply, equivariantCoboundary_eq_cobdry ha, ← h1, sub_eq_iff_eq_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [twistedCoboundary_apply, equivariantCoboundary_eq_cobdry ha, ← smul_add, ← hψ p]
  rfl

end FarTopology.Rank

end
