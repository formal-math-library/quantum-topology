/-
A system solvable up to multiples of a relation in finite solvable quotients is so at the stages.
-/
import Canon.Lemmas.TwistedAlexander.Detection.ProductCriterion

/-!
# Systems up to a relation

Rows `P` may be combinations of the columns of `J` only up to left multiples of one relation `R`,
as the Fox rows of a surface group are defined up to those of the relator.  As for systems, this
passes from the finite solvable quotients to the abelian stages.

* `TwistedAlexanderB.Detection.exists_solution_blockMat_relator`
-/

noncomputable section

open MonoidAlgebra Matrix

namespace TwistedAlexanderB.Detection

variable {G : Type} [Group G] [Group.FG G] {K : Subgroup G} [K.Normal] [Fintype (G ⧸ K)]
  [DecidableEq (G ⧸ K)] {d : ℕ}

/-- If the system has solutions up to multiples of `R` in every finite solvable quotient, its
blocks have one over the group ring of the abelianisation. -/
theorem exists_solution_blockMat_relator (hd : derivedSeries G d ≤ K) (s : G ⧸ K → G)
    (hs : ∀ a, (s a : G ⧸ K) = a) {l m n : Type*} [Fintype l] [DecidableEq l] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (J : Matrix m n (MonoidAlgebra ℤ G))
    (P : Matrix m l (MonoidAlgebra ℤ G)) (R : l → MonoidAlgebra ℤ G)
    (hsolve : ∀ (S : Type) [Group S] [Finite S] [Group.IsSolvable S] (β : G →* S),
      ∃ (w : n → l → MonoidAlgebra ℤ S) (z : m → MonoidAlgebra ℤ S), ∀ r i,
        mapDomainRingHom ℤ β (P r i) =
          ∑ j, mapDomainRingHom ℤ β (J r j) * w j i + z r * mapDomainRingHom ℤ β (R i)) :
    ∃ (W : Matrix (n × (G ⧸ K)) (l × (G ⧸ K)) (MonoidAlgebra ℤ (Abelianization K)))
      (Z : Matrix (m × (G ⧸ K)) (Unit × (G ⧸ K)) (MonoidAlgebra ℤ (Abelianization K))),
      blockMat Abelianization.of s hs ℤ P = blockMat Abelianization.of s hs ℤ J * W +
        Z * blockMat Abelianization.of s hs ℤ (Matrix.of fun _ : Unit => R) := by
  classical
  have : K.FiniteIndex := K.finiteIndex_of_finite_quotient
  have : Group.FG (Abelianization K) :=
    Group.fg_of_surjective (f := Abelianization.of) QuotientGroup.mk_surjective
  let H := Abelianization K
  set B := blockMat (Abelianization.of : K →* H) s hs ℤ J with hB
  set C := blockMat (Abelianization.of : K →* H) s hs ℤ (Matrix.of fun _ : Unit => R) with hC
  let L : (Matrix (n × (G ⧸ K)) (l × (G ⧸ K)) (MonoidAlgebra ℤ H) ×
      Matrix (m × (G ⧸ K)) (Unit × (G ⧸ K)) (MonoidAlgebra ℤ H)) →ₗ[MonoidAlgebra ℤ H]
        ((m × (G ⧸ K)) × (l × (G ⧸ K)) → MonoidAlgebra ℤ H) :=
    { toFun := fun WZ x => (B * WZ.1 + WZ.2 * C) x.1 x.2
      map_add' := fun WZ WZ' => by
        funext x
        simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
          Pi.add_apply]
        abel
      map_smul' := fun c WZ => by
        funext x
        simp [Matrix.mul_smul, Matrix.smul_mul, mul_add] }
  have hmem : (fun x => blockMat (Abelianization.of : K →* H) s hs ℤ P x.1 x.2) ∈
      LinearMap.range L := by
    refine mem_of_forall_finite_mem_span _ _ fun A _ _ χ => ?_
    obtain ⟨S, _, _, _, β, Γ, hΓ⟩ :=
      exists_blockRep_factor hd s hs (χ.comp (Abelianization.of : K →* H))
    obtain ⟨w, z, hwz⟩ := hsolve S β
    have e : mapDomainRingHom ℤ χ ∘
        (fun x => blockMat (Abelianization.of : K →* H) s hs ℤ P x.1 x.2)
        = ∑ pq : (n × (G ⧸ K)) × (l × (G ⧸ K)), Γ (w pq.1.1 pq.2.1) pq.1.2 pq.2.2 •
            (mapDomainRingHom ℤ χ ∘ L (Matrix.single pq.1 pq.2 1, 0)) +
          ∑ po : (m × (G ⧸ K)) × (Unit × (G ⧸ K)), Γ (z po.1.1) po.1.2 po.2.2 •
            (mapDomainRingHom ℤ χ ∘ L (0, Matrix.single po.1 po.2 1)) := by
      funext ⟨⟨r, a⟩, i, b⟩
      have h := congrFun (congrFun (congrArg Γ (hwz r i)) a) b
      simp only [map_add, map_sum, map_mul, hΓ, Matrix.add_apply, Matrix.sum_apply,
        Matrix.mul_apply, blockRep_comp, Matrix.map_apply] at h
      simp only [Function.comp_apply, L, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        zero_add, blockMat_apply, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one,
        mul_zero, ite_mul, one_mul, zero_mul, map_sum, apply_ite (mapDomainRingHom ℤ χ), map_zero,
        Finset.mul_sum, hB, hC, Matrix.of_apply]
      simp only [Fintype.sum_prod_type, h, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Prod.mk.injEq]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => mul_comm _ _
      · simp
    rw [e]
    exact add_mem (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
      (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
  obtain ⟨⟨W, Z⟩, hWZ⟩ := hmem
  refine ⟨W, Z, ?_⟩
  ext p q : 1
  exact (congrFun hWZ (p, q)).symm

end TwistedAlexanderB.Detection
