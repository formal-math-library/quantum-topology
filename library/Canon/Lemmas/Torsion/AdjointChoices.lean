/-
The adjoint torsion under changes of lifts, orders, parallel vectors and orientations.
-/
import Canon.Torsion.Adjoint
import Canon.Lemmas.Torsion.ConjugateBlocks

/-!
# The choices in the adjoint torsion on one triangulation

Fix a triangulation with edge loops in some surfaces.  Other lifts of the vertices change the
twisted complex by block diagonal matrices of adjoint matrices, which have determinant one;
another order of the bases permutes them; a multiple of a parallel vector multiplies the classes
of the loop and of the surface by the same scalar, whose effects on the torsion cancel; another
orientation of a surface negates its class.  So none of these choices changes the torsion by
more than its sign.

* `Hyperbolic.det_adjointPSL`: adjoint matrices have determinant one.
* `TriangulationB.torsion_eq_or_neg_of_choices`: the comparison.
-/

noncomputable section

open CategoryTheory Matrix
open scoped MatrixGroups

namespace Hyperbolic

/-- Adjoint matrices have determinant one. -/
theorem det_adjointPSL (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    (adjointPSL g : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := by
  induction g using QuotientGroup.induction_on with
  | H g =>
    show (adjointMatrixHom g).det = 1
    have hg := g.2
    rw [Matrix.det_fin_two] at hg
    calc (adjointMatrixHom g).det = (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 3 := by
          simp [adjointMatrixHom, Matrix.det_fin_three]
          ring
      _ = 1 := by rw [hg, one_pow]

end Hyperbolic

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {x₀ : X} (T : TriangulationB X)

/-- A vertex of a closed simplex lies in it. -/
theorem vertex_mem_carrier {s : Finset (Fin T.numVertices)} {x : Fin T.numVertices} (hx : x ∈ s) :
    T.vertex x ∈ T.carrier s :=
  ⟨T.complex.vertex x, by
    show (T.complex.vertex x : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s
    rw [AbstractSimplicialComplex.coe_vertex]
    exact AbstractSimplicialComplex.single_mem_closedFace hx, rfl⟩

/-- The change of lifts multiplies the coefficient at every simplex by the matrix of the loop
class at its least vertex. -/
theorem liftChangeMatrix_mulVec {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ γ' : ∀ x, Path.Homotopic.Quotient x₀ x) {n : ℕ} (y : T.Simplex n × Fin k → F)
    (q : T.Simplex n) (a : Fin k) :
    (T.liftChangeMatrix ρ γ γ' n *ᵥ y) (q, a) =
      ∑ b, (ρ (liftChange γ γ' (T.vertex (q.vertex 0))) : Matrix (Fin k) (Fin k) F) a b *
        y (q, b) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, liftChangeMatrix]
  rw [Finset.sum_eq_single q (fun q' _ hq' => by simp [Ne.symm hq']) (by simp)]
  simp

variable {ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 3) ℂ}
  {γ γ' : ∀ x, Path.Homotopic.Quotient x₀ x} {n : ℕ} {A : Fin n → Set X}

/-- **The torsion does not see the choices, up to sign.**  On one triangulation, with the same
edge loops `v i` in the `A i`, take lifts, orders, homology bases, vectors and signs twice.  If the
vectors of the second choice, carried to the lifts of the first, are multiples of those of the
first and the signs agree up to one sign on each `A i`, the torsions agree up to sign. -/
theorem torsion_eq_or_neg_of_choices {N N' : ℕ → ℕ} (e : ∀ k, T.Simplex k × Fin 3 ≃ Fin (N k))
    (e' : ∀ k, T.Simplex k × Fin 3 ≃ Fin (N' k))
    (h : ∀ k, Module.Basis (Fin (if k = 1 ∨ k = 2 then n else 0)) ℂ
      ((T.twistedChainComplex ρ γ).homology k))
    (h' : ∀ k, Module.Basis (Fin (if k = 1 ∨ k = 2 then n else 0)) ℂ
      ((T.twistedChainComplex ρ γ').homology k))
    (u u' : Fin n → Fin T.numVertices → Fin 3 → ℂ) {m : Fin n → ℕ}
    (v : ∀ i, Fin (m i + 1) → Fin T.numVertices) (ε ε' : Fin n → T.Simplex 2 → ℤ)
    (s : Fin n → ℂ) (σ : Fin n → ℤˣ)
    (hρ : ∀ g, (ρ g : Matrix (Fin 3) (Fin 3) ℂ).det = 1)
    (hv : ∀ i k, T.carrier {v i k, v i (k + 1)} ⊆ A i)
    (hε : ∀ i, T.IsTriangleSigning (A i) (ε i))
    (hu : ∀ i x, T.vertex x ∈ A i →
      (ρ (liftChange γ γ' (T.vertex x)) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
        u' i x = s i • u i x)
    (hσ : ∀ i q, ε' i q = (σ i : ℤ) * ε i q)
    (z₁ : Fin n → (T.twistedChainComplex ρ γ).cycles 1)
    (z₂ : Fin n → (T.twistedChainComplex ρ γ).cycles 2)
    (z₁' : Fin n → (T.twistedChainComplex ρ γ').cycles 1)
    (z₂' : Fin n → (T.twistedChainComplex ρ γ').cycles 2)
    (hz : ∀ i,
      ((T.twistedChainComplex ρ γ).iCycles 1).hom (z₁ i) =
          T.edgeLoopChain (v i) (u i) ∧
        ((T.twistedChainComplex ρ γ).homologyπ 1).hom (z₁ i) =
          h 1 (Fin.cast (by simp) i) ∧
      ((T.twistedChainComplex ρ γ).iCycles 2).hom (z₂ i) =
          (fun q => (ε i q.1 : ℂ) * u i (q.1.vertex 0) q.2) ∧
        ((T.twistedChainComplex ρ γ).homologyπ 2).hom (z₂ i) =
          h 2 (Fin.cast (by simp) i))
    (hz' : ∀ i,
      ((T.twistedChainComplex ρ γ').iCycles 1).hom (z₁' i) =
          T.edgeLoopChain (v i) (u' i) ∧
        ((T.twistedChainComplex ρ γ').homologyπ 1).hom (z₁' i) =
          h' 1 (Fin.cast (by simp) i) ∧
      ((T.twistedChainComplex ρ γ').iCycles 2).hom (z₂' i) =
          (fun q => (ε' i q.1 : ℂ) * u' i (q.1.vertex 0) q.2) ∧
        ((T.twistedChainComplex ρ γ').homologyπ 2).hom (z₂' i) =
          h' 2 (Fin.cast (by simp) i)) :
    Torsion.torsion (T.twistedChainComplex ρ γ')
        (T.twistedBasis ρ γ' e') h' =
      Torsion.torsion (T.twistedChainComplex ρ γ)
        (T.twistedBasis ρ γ e) h ∨
    Torsion.torsion (T.twistedChainComplex ρ γ')
        (T.twistedBasis ρ γ' e') h' =
      -Torsion.torsion (T.twistedChainComplex ρ γ)
        (T.twistedBasis ρ γ e) h := by
  classical
  obtain rfl : N = N' := funext fun k => by
    simpa using Fintype.card_congr ((e k).symm.trans (e' k))
  set P := fun k => T.liftChangeMatrix ρ γ γ' k with hP
  have hdet : ∀ k, ((P k).submatrix (e k).symm (e' k).symm).det = 1 ∨
      ((P k).submatrix (e k).symm (e' k).symm).det = -1 := fun k => by
    have h1 : (P k).det = 1 := by
      rw [hP, T.det_liftChangeMatrix]
      exact Finset.prod_eq_one fun q _ => hρ _
    simpa only [h1] using Torsion.det_submatrix_equiv_eq_or_neg (P k) (e k).symm (e' k).symm
  have hm : ∀ k, T.numVertices + 2 < k → N k = 0 := fun k hk =>
    T.eq_zero_of_numVertices_lt e k (by omega)
  obtain ⟨h'', hh, hτ⟩ := Torsion.exists_torsion_eq_or_neg_of_det_eq
    (hM := T.twistedBoundary_mul_twistedBoundary ρ γ')
    (hM' := T.twistedBoundary_mul_twistedBoundary ρ γ) P
    (fun k => (T.liftChangeMatrix_mul_twistedBoundary ρ γ γ' k).symm) e' e hdet h'
    (T.numVertices + 2) hm
  change ∀ k, Module.Basis _ ℂ ((T.twistedChainComplex ρ γ).homology k) at h''
  set f : T.twistedChainComplex ρ γ' ⟶ T.twistedChainComplex ρ γ :=
    Torsion.matrixComplexMap (hM := T.twistedBoundary_mul_twistedBoundary ρ γ')
      (hM' := T.twistedBoundary_mul_twistedBoundary ρ γ) P
      (fun k => (T.liftChangeMatrix_mul_twistedBoundary ρ γ γ' k).symm) with hf
  have hclass : ∀ k (z' : (T.twistedChainComplex ρ γ').cycles k)
      (z : (T.twistedChainComplex ρ γ).cycles k) (a : ℂ),
      P k *ᵥ ((T.twistedChainComplex ρ γ').iCycles k).hom z' =
        a • ((T.twistedChainComplex ρ γ).iCycles k).hom z →
      (HomologicalComplex.homologyMap f k).hom
          (((T.twistedChainComplex ρ γ').homologyπ k).hom z') =
        a • ((T.twistedChainComplex ρ γ).homologyπ k).hom z := by
    intro k z' z a he
    have h1 : (HomologicalComplex.cyclesMap f k).hom z' = a • z := by
      refine Torsion.iCycles_injective _ k ?_
      rw [Torsion.iCycles_cyclesMap_apply f, map_smul]
      exact he
    rw [← map_smul, ← h1]
    exact congrArg (fun φ => φ.hom z') (HomologicalComplex.homologyπ_naturality f k)
  have hentry : ∀ i x, T.vertex x ∈ A i → ∀ a,
      ∑ b, (ρ (liftChange γ γ' (T.vertex x)) : Matrix (Fin 3) (Fin 3) ℂ) a b * u' i x b =
        s i * u i x a := fun i x hx a => congrFun (hu i x hx) a
  have h1 : ∀ i, h'' 1 (Fin.cast (by simp) i) = s i • h 1 (Fin.cast (by simp) i) := by
    intro i
    refine ((hh 1 _).trans (congrArg _ (hz' i).2.1.symm)).trans
      ((hclass 1 _ (z₁ i) _ ?_).trans (congrArg (s i • ·) (hz i).2.1))
    rw [(hz' i).1, (hz i).1]
    funext ⟨q, a⟩
    refine (T.liftChangeMatrix_mulVec ρ γ γ' _ q a).trans ?_
    show _ = s i * T.edgeLoopChain (v i) (u i) (q, a)
    simp only [edgeLoopChain, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hq : q.1 = {v i k, v i (k + 1)}
    · simp only [if_pos hq]
      have hx : T.vertex (q.vertex 0) ∈ A i :=
        hv i k (T.vertex_mem_carrier (hq ▸ q.vertex_mem 0))
      rw [← mul_assoc, mul_comm (s i), mul_assoc, ← hentry i _ hx a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    · simp [hq]
  have h2 : ∀ i, h'' 2 (Fin.cast (by simp) i) =
      (((σ i : ℤ) : ℂ) * s i) • h 2 (Fin.cast (by simp) i) := by
    intro i
    refine ((hh 2 _).trans (congrArg _ (hz' i).2.2.2.symm)).trans
      ((hclass 2 _ (z₂ i) _ ?_).trans (congrArg ((((σ i : ℤ) : ℂ) * s i) • ·) (hz i).2.2.2))
    rw [(hz' i).2.2.1, (hz i).2.2.1]
    funext ⟨q, a⟩
    refine (T.liftChangeMatrix_mulVec ρ γ γ' _ q a).trans ?_
    show _ = ((σ i : ℤ) : ℂ) * s i * ((ε i q : ℂ) * u i (q.vertex 0) a)
    simp only [hσ, Int.cast_mul]
    by_cases hq : T.carrier q.1 ⊆ A i
    · have hx : T.vertex (q.vertex 0) ∈ A i := hq (T.vertex_mem_carrier (q.vertex_mem 0))
      have e1 := hentry i _ hx a
      rw [show ((σ i : ℤ) : ℂ) * s i * ((ε i q : ℂ) * u i (q.vertex 0) a) =
        ((σ i : ℤ) : ℂ) * (ε i q : ℂ) * (s i * u i (q.vertex 0) a) by ring, ← e1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    · simp [(hε i q).2 hq]
  have hne : ∀ i, s i ≠ 0 := fun i hs => (h'' 1).ne_zero _ (by rw [h1 i, hs, zero_smul])
  have hd : ∀ k (c : Fin (if k = 1 ∨ k = 2 then n else 0) → ℂ),
      (∀ j, h'' k j = c j • h k j) → (h k).det (h'' k) = ∏ j, c j := by
    intro k c hc
    rw [show ⇑(h'' k) = fun j => c j • h k j from funext hc]
    exact ((h k).det.toMultilinearMap.map_smul_univ c (h k)).trans (by
      rw [AlternatingMap.coe_multilinearMap, Module.Basis.det_self, smul_eq_mul, mul_one])
  have hd1 : (h 1).det (h'' 1) = ∏ i, s i := by
    rw [hd 1 (fun j => s (Fin.cast (by simp) j)) fun j => h1 (Fin.cast (by simp) j)]
    exact Fintype.prod_equiv (finCongr (by simp)) _ _ fun j => rfl
  have hd2 : (h 2).det (h'' 2) = (∏ i, ((σ i : ℤ) : ℂ)) * ∏ i, s i := by
    rw [hd 2 (fun j => ((σ (Fin.cast (by simp) j) : ℤ) : ℂ) * s (Fin.cast (by simp) j))
      fun j => h2 (Fin.cast (by simp) j), ← Finset.prod_mul_distrib]
    exact Fintype.prod_equiv (finCongr (by simp)) _ _ fun j => rfl
  have hsign : (∏ i, ((σ i : ℤ) : ℂ)) = 1 ∨ (∏ i, ((σ i : ℤ) : ℂ)) = -1 := by
    rw [← Int.cast_prod, ← Units.coe_prod]
    rcases Int.units_eq_one_or (∏ i, σ i) with hs | hs <;> rw [hs] <;> simp
  have hbase : Torsion.torsion (T.twistedChainComplex ρ γ) (T.twistedBasis ρ γ e) h'' =
      (∏ i, ((σ i : ℤ) : ℂ))⁻¹ *
        Torsion.torsion (T.twistedChainComplex ρ γ) (T.twistedBasis ρ γ e) h := by
    rw [Torsion.torsion_homology_basis_change _ _ h h'' (T.numVertices + 2) hm]
    congr 1
    rw [← Finset.prod_subset (s₁ := ({1, 2} : Finset ℕ)) (by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Finset.mem_range]
        omega) (by
        intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        have : IsEmpty (Fin (if k = 1 ∨ k = 2 then n else 0)) := by
          rw [if_neg hk]
          infer_instance
        rw [hd k (fun _ => 1) (fun j => isEmptyElim j), Finset.prod_const_one, one_zpow]),
      Finset.prod_pair (by norm_num), hd1, hd2]
    have : (∏ i, s i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hne i
    norm_num [mul_comm]
    field_simp
  change Torsion.torsion (T.twistedChainComplex ρ γ) (T.twistedBasis ρ γ e) h'' =
      Torsion.torsion (T.twistedChainComplex ρ γ') (T.twistedBasis ρ γ' e') h' ∨
    Torsion.torsion (T.twistedChainComplex ρ γ) (T.twistedBasis ρ γ e) h'' =
      -Torsion.torsion (T.twistedChainComplex ρ γ') (T.twistedBasis ρ γ' e') h' at hτ
  rcases hτ with ht | ht <;> rcases hsign with hs | hs <;> rw [hs, ht] at hbase
  · exact Or.inl (by simpa using hbase)
  · exact Or.inr (by simpa using hbase)
  · exact Or.inr (neg_eq_iff_eq_neg.1 (by simpa using hbase))
  · exact Or.inl (neg_inj.1 (by simpa using hbase))

end TriangulationB

end
