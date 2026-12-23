/-
Singular cohomology of totally disconnected spaces in positive degrees.
-/
import Canon.Lemmas.SingularCohomology.ComponentCut
import Canon.Lemmas.SingularCohomology.Zero

/-!
# Singular cohomology of a totally disconnected space

Every singular simplex of a totally disconnected space is constant, so all its faces are equal
and the cochain complex is a product of copies of that of a point, one for each point.

* `AlgebraicTopology.subsingleton_singularCohomology_of_totallyDisconnectedSpace`: `H^n(X; A) = 0`
  for `n ≠ 0`.
-/

open CategoryTheory Simplicial Opposite

universe u v w

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X] (A : Type v)
  [AddCommGroup A] [Module R A] [TotallyDisconnectedSpace X]

variable {X} in
/-- Two simplices of a totally disconnected space with a common value are equal. -/
theorem SingularSimplex.ext_of_totallyDisconnectedSpace {n : ℕ}
    {σ τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} (s t : stdSimplex ℝ (Fin (n + 1)))
    (h : SingularSimplex.toMap σ s = SingularSimplex.toMap τ t) : σ = τ := by
  have hc : ∀ (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (a b : stdSimplex ℝ (Fin (n + 1))),
      SingularSimplex.toMap ρ a = SingularSimplex.toMap ρ b := fun ρ a b => by
    have := SingularSimplex.toMap_mem_connectedComponent ρ a b
    rwa [connectedComponent_eq_singleton, Set.mem_singleton_iff] at this
  apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).injective
  refine ContinuousMap.ext fun a => ?_
  exact (hc σ a s).trans (h.trans (hc τ t a))

/-- On a totally disconnected space all faces of a simplex are equal. -/
theorem face_eq_of_totallyDisconnectedSpace {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i σ = (TopCat.toSSet.obj (TopCat.of X)).δ 0 σ := by
  refine SingularSimplex.ext_of_totallyDisconnectedSpace (stdSimplex.vertex 0)
    (stdSimplex.vertex 0) ?_
  have := SingularSimplex.toMap_mem_connectedComponent σ
    (stdSimplex.map (SimplexCategory.δ i).toOrderHom (stdSimplex.vertex 0))
    (stdSimplex.map (SimplexCategory.δ 0).toOrderHom (stdSimplex.vertex 0))
  rwa [connectedComponent_eq_singleton, Set.mem_singleton_iff] at this

/-- On a totally disconnected space the coboundary of an `n`-cochain `φ` is zero for even `n`,
and for odd `n` its value on a simplex is the value of `φ` on any face. -/
theorem singularCoboundary_apply_of_totallyDisconnectedSpace (n : ℕ) (φ : singularCochain X A n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    singularCoboundary R X A n φ σ =
      if Even n then 0 else φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) := by
  rw [singularCoboundary_apply_eq_sum]
  simp only [face_eq_of_totallyDisconnectedSpace X σ, ← Finset.sum_smul,
    Fin.sum_neg_one_pow ℤ (n + 2), Nat.even_add, even_two, iff_true]
  split_ifs <;> simp

/-- The singular cohomology of a totally disconnected space vanishes in positive degrees. -/
theorem subsingleton_singularCohomology_of_totallyDisconnectedSpace {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (singularCohomologyB R X A n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨fun a b => ?_⟩
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  rw [singularCohomologyB.mk_eq_mk_iff, mem_singularCoboundaries_succ_iff]
  have hd : ∀ {k : ℕ} (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌),
      (TopCat.toSSet.obj (TopCat.of X)).δ 0 ((TopCat.toSSet.obj (TopCat.of X)).σ 0 ρ) = ρ :=
    fun {k} ρ => by
      refine SingularSimplex.ext_of_totallyDisconnectedSpace (stdSimplex.vertex 0)
        (stdSimplex.vertex 0) ?_
      have := SingularSimplex.toMap_mem_connectedComponent ρ
        (stdSimplex.map (SimplexCategory.σ (n := k) 0).toOrderHom
          (stdSimplex.map (SimplexCategory.δ 0).toOrderHom (stdSimplex.vertex 0)))
        (stdSimplex.vertex 0)
      rwa [connectedComponent_eq_singleton, Set.mem_singleton_iff] at this
  by_cases hm : Even m
  · refine ⟨0, ?_⟩
    rw [map_zero]
    funext τ
    have hφψ : singularCoboundary R X A (m + 1) ((φ : singularCochain X A (m + 1)) - ψ) = 0 := by
      rw [map_sub, mem_singularCocycles_iff.1 φ.2, mem_singularCocycles_iff.1 ψ.2, sub_zero]
    have := congrFun hφψ ((TopCat.toSSet.obj (TopCat.of X)).σ 0 τ)
    rw [singularCoboundary_apply_of_totallyDisconnectedSpace,
      if_neg (by simpa [Nat.even_add_one] using hm), hd] at this
    rw [Pi.zero_apply] at this ⊢
    exact this.symm
  · refine ⟨fun ρ => ((φ : singularCochain X A (m + 1)) - ψ)
      ((TopCat.toSSet.obj (TopCat.of X)).σ 0 ρ), ?_⟩
    funext τ
    rw [singularCoboundary_apply_of_totallyDisconnectedSpace, if_neg hm]
    refine congrArg _ (SingularSimplex.ext_of_totallyDisconnectedSpace (stdSimplex.vertex 0)
      (stdSimplex.vertex 0) ?_)
    have := SingularSimplex.toMap_mem_connectedComponent τ
      (stdSimplex.map (SimplexCategory.δ (n := m) 0).toOrderHom
        (stdSimplex.map (SimplexCategory.σ (n := m) 0).toOrderHom (stdSimplex.vertex 0)))
      (stdSimplex.vertex 0)
    rw [connectedComponent_eq_singleton, Set.mem_singleton_iff] at this
    exact this

end AlgebraicTopology
