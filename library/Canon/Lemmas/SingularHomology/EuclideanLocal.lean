import Canon.Lemmas.SingularHomology.LocalHomologyFree

/-!
# The homology of Euclidean space modulo the complement of the origin

For a commutative ring `R`, the relative singular homology `H_k(ℝⁿ, ℝⁿ − 0; R)` vanishes in
every degree `k ≠ n` and is free of rank one in degree `n`.  The pair `(ℝⁿ, ℝⁿ − 0)` is compared
by excision with the open unit ball modulo the punctured open unit ball, which is the cell pair
of the inclusion of the closed unit ball.

## Main results

* `AlgebraicTopology.relativeHomology.isZero_pi_compl_zero`: vanishing outside degree `n`.
* `AlgebraicTopology.relativeHomology.not_isZero_pi_compl_zero`: over a nontrivial ring the
  module in degree `n` is not zero.
* `AlgebraicTopology.relativeHomology.nonempty_linearEquiv_pi_compl_zero`: the module in degree
  `n` is isomorphic to `R`.
-/

open CategoryTheory Limits Metric

namespace AlgebraicTopology

universe v

variable (R : Type v) [CommRing R]

/-- The pair `(ℝⁿ, ℝⁿ − 0)` has the relative homology of the cell pair of a map `Ψ` from the
closed unit ball which is injective and open on the open unit ball: the inclusion of the closed
unit ball, whose cell pair is the open unit ball modulo the punctured open unit ball.  The
comparison is excision of the complement of the open unit ball. -/
theorem relativeHomology.exists_cell_iso_pi_compl_zero (n k : ℕ) :
    ∃ (Ψ : C(closedBall (0 : Fin n → ℝ) 1, Fin n → ℝ))
      (_ : ∀ x y : closedBall (0 : Fin n → ℝ) 1, ‖(x : Fin n → ℝ)‖ < 1 →
        ‖(y : Fin n → ℝ)‖ < 1 → Ψ x = Ψ y → x = y)
      (_ : ∀ U : Set (closedBall (0 : Fin n → ℝ) 1), IsOpen U →
        (∀ x ∈ U, ‖(x : Fin n → ℝ)‖ < 1) → IsOpen (Ψ '' U))
      (h' : Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}} ⊆
        Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1}),
      Nonempty (relativeHomology R (Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1})
          (Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}}) h' k ≅
        relativeHomology R (Set.univ : Set (Fin n → ℝ)) {0}ᶜ (Set.subset_univ _) k) := by
  let Ψ : C(closedBall (0 : Fin n → ℝ) 1, Fin n → ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hΨ : ∀ S : Set (Fin n → ℝ), S ⊆ ball (0 : Fin n → ℝ) 1 →
      Ψ '' {x | (x : Fin n → ℝ) ∈ S} = S := fun S hS =>
    Set.Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx)
      fun y hy => ⟨⟨y, ball_subset_closedBall (hS hy)⟩, hy, rfl⟩
  have hball : Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1} = ball 0 1 :=
    hΨ _ subset_rfl
  have hpunct : Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}} = ball 0 1 \ {0} :=
    hΨ _ Set.sdiff_subset
  have h' : Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}} ⊆
      Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1} :=
    Set.image_mono fun x hx => hx.1
  have hB : Set.MapsTo (ContinuousMap.id (Fin n → ℝ))
      (Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}}) ({0} : Set (Fin n → ℝ))ᶜ := by
    rw [hpunct]
    exact fun y hy => hy.2
  have hiso := relativeHomology.isIso_map_excision' R
    (Set.subset_univ ({0} : Set (Fin n → ℝ))ᶜ) h' (Z := (ball (0 : Fin n → ℝ) 1)ᶜ)
    (by rw [hball, Set.sdiff_compl, Set.univ_inter])
    (by rw [hpunct, Set.sdiff_compl, Set.inter_comm]; rfl)
    isOpen_compl_singleton
    (by
      rw [isOpen_ball.isClosed_compl.closure_eq, Set.inter_univ]
      intro y hy hy0
      exact hy (by rw [Set.mem_singleton_iff.1 hy0]; exact mem_ball_self one_pos))
    Set.inter_subset_left (Set.mapsTo_univ _ _) hB k
  exact ⟨Ψ, fun x y _ _ h => Subtype.ext h,
    fun U hU hUb => isOpen_image_val_of_subset_ball U hU hUb, h',
    ⟨asIso (relativeHomology.map R (ContinuousMap.id (Fin n → ℝ)) h'
      (Set.subset_univ ({0} : Set (Fin n → ℝ))ᶜ) (Set.mapsTo_univ _ _) hB k)⟩⟩

/-- `H_k(ℝⁿ, ℝⁿ − 0; R) = 0` for `k ≠ n`. -/
theorem relativeHomology.isZero_pi_compl_zero {n k : ℕ} (hk : k ≠ n) :
    IsZero (relativeHomology R (Set.univ : Set (Fin n → ℝ)) {0}ᶜ (Set.subset_univ _) k) := by
  obtain ⟨Ψ, hinj, hopen, h', ⟨e⟩⟩ := relativeHomology.exists_cell_iso_pi_compl_zero R n k
  exact (relativeHomology.isZero_cell_diff_zero R Ψ hinj hopen h' hk).of_iso e.symm

/-- Over a nontrivial ring, `H_n(ℝⁿ, ℝⁿ − 0; R) ≠ 0`. -/
theorem relativeHomology.not_isZero_pi_compl_zero [Nontrivial R] (n : ℕ) :
    ¬ IsZero (relativeHomology R (Set.univ : Set (Fin n → ℝ)) {0}ᶜ (Set.subset_univ _) n) := by
  obtain ⟨Ψ, hinj, hopen, h', ⟨e⟩⟩ := relativeHomology.exists_cell_iso_pi_compl_zero R n n
  exact fun hz => relativeHomology.not_isZero_cell_diff_zero R Ψ hinj hopen h' (hz.of_iso e)

/-- `H_n(ℝⁿ, ℝⁿ − 0; R) ≅ R`. -/
theorem relativeHomology.nonempty_linearEquiv_pi_compl_zero (n : ℕ) :
    Nonempty (R ≃ₗ[R]
      relativeHomology R (Set.univ : Set (Fin n → ℝ)) {0}ᶜ (Set.subset_univ _) n) := by
  obtain ⟨Ψ, hinj, hopen, h', ⟨e⟩⟩ := relativeHomology.exists_cell_iso_pi_compl_zero R n n
  obtain ⟨c⟩ := relativeHomology.nonempty_linearEquiv_cell_diff_zero R Ψ hinj hopen h'
  exact ⟨c.trans e.toLinearEquiv⟩

end AlgebraicTopology
