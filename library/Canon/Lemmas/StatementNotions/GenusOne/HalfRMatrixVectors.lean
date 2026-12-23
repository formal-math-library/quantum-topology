/-
The R-matrix with one leg in the quantum group on weight vectors.
-/
import Canon.Lemmas.StatementNotions.GenusOne.HalfRMatrix

/-!
# The R-matrix with one leg in the quantum group on weight vectors

Lemmas only: the matrix of `R₂₁ R` on an object is a sum over two indices of the dual bases and a
weight, with finitely many terms that are not `0`.

## Main results

* `StatementNotions.GenusOne.HalfRMatrix.raise_mem`, `HalfRMatrix.lower_mem`: the elements of the dual
  bases move the weights by their degrees.
* `StatementNotions.GenusOne.HalfRMatrix.matrix_eq_finsum`: the matrix of `R₂₁ R`.
-/

open TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace StatementNotions.GenusOne.HalfRMatrix

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} (P : HalfRMatrix G q) (V : FreeLusztigRep G ℂ q)

/-- The sum of the simple roots of a degree. -/
abbrev shift (n : P.ι) : Λ :=
  Finsupp.linearCombination ℕ G.root (P.deg n)

theorem deg_eq_of_shift_eq {m n : P.ι} (h : P.shift m = P.shift n) : P.deg m = P.deg n :=
  (G.weightDatum.linearIndependent_root G.isFiniteType).restrict_scalars (R := ℕ)
    (fun a b h => by simpa using h) h

variable {V}

/-- The elements `raise n` raise the weights by their degrees. -/
theorem raise_mem (n : P.ι) {x : Λ} {v : V.obj.V} (hv : v ∈ V.obj.weight x) :
    V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise n)) v ∈ V.obj.weight (x + P.shift n) := by
  let L : RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q →ₗ[ℂ] V.obj.V :=
    LinearMap.applyₗ v ∘ₗ (V.obj.ρ.comp (RestrictedUq.ofRootLattice _ ℂ q)).toLinearMap
  have h : P.raise n ∈ Submodule.span ℂ (P.raise '' {m | P.deg m = P.deg n}) :=
    Submodule.subset_span ⟨n, rfl, rfl⟩
  rw [P.span_raise] at h
  refine (Submodule.span_le (p := (V.obj.weight (x + P.shift n)).comap L)).2 ?_ h
  rintro _ ⟨w, hw, rfl⟩
  rw [shift, ← hw]
  clear h hw
  induction w with
  | nil => simpa [L] using hv
  | cons p w ih =>
    have h := V.obj.E_mem p.1 p.2 _ _ ih
    rw [← RestrictedUq.ofRootLattice_E] at h
    simpa [L, add_comm, add_left_comm] using h

/-- The elements `lower n` lower the weights by their degrees. -/
theorem lower_mem (n : P.ι) {x : Λ} {v : V.obj.V} (hv : v ∈ V.obj.weight x) :
    V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower n)) v ∈ V.obj.weight (x - P.shift n) := by
  let L : RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q →ₗ[ℂ] V.obj.V :=
    LinearMap.applyₗ v ∘ₗ (V.obj.ρ.comp (RestrictedUq.ofRootLattice _ ℂ q)).toLinearMap
  have h : P.lower n ∈ Submodule.span ℂ (P.lower '' {m | P.deg m = P.deg n}) :=
    Submodule.subset_span ⟨n, rfl, rfl⟩
  rw [P.span_lower] at h
  refine (Submodule.span_le (p := (V.obj.weight (x - P.shift n)).comap L)).2 ?_ h
  rintro _ ⟨w, hw, rfl⟩
  rw [shift, ← hw]
  clear h hw
  induction w with
  | nil => simpa [L] using hv
  | cons p w ih =>
    have h := V.obj.F_mem p.1 p.2 _ _ ih
    rw [← RestrictedUq.ofRootLattice_F] at h
    simpa [L, sub_sub, add_comm] using h

variable (V)

/-- A family of operators that move the weights, with the projections to the weights, has only
finitely many members that are not `0`. -/
private theorem finite_of_mem {A : P.ι → Module.End ℂ V.obj.V} {τ : P.ι → Λ}
    (hA : ∀ n x, ∀ v ∈ V.obj.weight x, A n v ∈ V.obj.weight (x + τ n))
    (hτ : ∀ m n, τ m = τ n → P.deg m = P.deg n) :
    {p : P.ι × Λ | A p.1 * V.obj.proj p.2 ≠ 0}.Finite := by
  have hW : {x | V.obj.weight x ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep V.obj.iSupIndep_weight
  have hz (z : Λ) : {n | τ n = z}.Finite := by
    obtain h | ⟨n, hn⟩ := {n | τ n = z}.eq_empty_or_nonempty
    · rw [h]
      exact Set.finite_empty
    · exact (P.finite_deg (P.deg n)).subset fun m hm => hτ m n (hm.trans hn.symm)
  refine (hW.biUnion fun x _ => hW.biUnion fun y _ => (hz (y - x)).prod (Set.finite_singleton x)
    ).subset fun p hp => ?_
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 hp
  have hu' : A p.1 (V.obj.proj p.2 u) ≠ 0 := hu
  refine Set.mem_biUnion ((Submodule.ne_bot_iff _).2 ⟨_, V.obj.proj_mem p.2 u, fun h => hu' ?_⟩)
    (Set.mem_biUnion ((Submodule.ne_bot_iff _).2 ⟨_, hA p.1 p.2 _ (V.obj.proj_mem p.2 u), hu'⟩)
      ⟨?_, rfl⟩)
  · rw [h, map_zero]
  · exact (add_sub_cancel_left _ _).symm

/-- Only finitely many summands of the matrix of `R` are not `0`. -/
theorem finite_lower : {p : P.ι × Λ | V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower p.1)) *
    V.obj.proj p.2 ≠ 0}.Finite :=
  P.finite_of_mem V (A := fun n => V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower n)))
    (τ := fun n => -P.shift n) (fun n x _ hv => sub_eq_add_neg x _ ▸ P.lower_mem n hv)
    fun _ _ h => P.deg_eq_of_shift_eq (neg_injective h)

/-- Only finitely many summands of the matrix of `R₂₁` are not `0`. -/
theorem finite_raise : {p : P.ι × Λ | V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise p.1)) *
    V.obj.proj p.2 ≠ 0}.Finite :=
  P.finite_of_mem V (A := fun n => V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise n)))
    (fun n _ _ hv => P.raise_mem n hv) fun _ _ h => P.deg_eq_of_shift_eq h

/-- The product of the operators of the dual bases that belongs to two indices and a weight. -/
abbrev operator (p : P.ι × P.ι × Λ) : Module.End ℂ V.obj.V :=
  V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise p.1)) *
    (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower p.2.1)) * V.obj.proj p.2.2)

variable {V} in
/-- The weight in the middle of such a product. -/
theorem operator_eq (p : P.ι × P.ι × Λ) : P.operator V p =
    V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise p.1)) *
      V.obj.proj (p.2.2 - P.shift p.2.1) *
        (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower p.2.1)) * V.obj.proj p.2.2) :=
  LinearMap.ext fun u => congrArg (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise p.1)))
    (V.obj.proj_of_mem (P.lower_mem _ (V.obj.proj_mem p.2.2 u))).symm

variable {V} in
/-- Such a product vanishes at other weights in the middle. -/
theorem mul_proj_mul_eq_zero {n m : P.ι} {x y : Λ} (h : y ≠ x - P.shift m) :
    V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise n)) * V.obj.proj y *
      (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower m)) * V.obj.proj x) = 0 :=
  LinearMap.ext fun u => (congrArg (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise n)))
    (V.obj.proj_of_mem_of_ne (P.lower_mem _ (V.obj.proj_mem x u)) h.symm)).trans (map_zero _)

/-- **The matrix of `R₂₁ R`.** -/
theorem matrix_eq_finsum : {p | P.operator V p ≠ 0}.Finite ∧
    P.matrix V = ∑ᶠ p : P.ι × P.ι × Λ, P.operator V p ⊗ₜ[ℂ]
      (P.f p.1 * Uq.latticeSpecialization.K ℂ G.weightDatum q (P.shift p.2.1 - p.2.2) *
        (P.e p.2.1 * Uq.latticeSpecialization.K ℂ G.weightDatum q (-p.2.2))) := by
  classical
  let A (p : P.ι × Λ) : Module.End ℂ V.obj.V :=
    V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise p.1)) * V.obj.proj p.2
  let B (p : P.ι × Λ) : Module.End ℂ V.obj.V :=
    V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower p.1)) * V.obj.proj p.2
  let a (p : P.ι × Λ) := P.f p.1 * Uq.latticeSpecialization.K ℂ G.weightDatum q (-p.2)
  let b (p : P.ι × Λ) := P.e p.1 * Uq.latticeSpecialization.K ℂ G.weightDatum q (-p.2)
  let F (x : (P.ι × Λ) × (P.ι × Λ)) := (A x.1 * B x.2) ⊗ₜ[ℂ] (a x.1 * b x.2)
  let γ (p : P.ι × P.ι × Λ) : (P.ι × Λ) × (P.ι × Λ) := ((p.1, p.2.2 - P.shift p.2.1), p.2)
  have hγ : γ.Injective := fun p p' h =>
    Prod.ext (congrArg (fun x => x.1.1) h :) (congrArg (fun x => x.2) h :)
  have hA : {p | A p ≠ 0}.Finite := P.finite_raise V
  have hB : {p | B p ≠ 0}.Finite := P.finite_lower V
  have hF : F.support ⊆ (hA.toFinset ×ˢ hB.toFinset : Finset _) := fun x hx => by
    rw [Finset.coe_product]
    refine ⟨hA.mem_toFinset.2 fun h => hx ?_, hB.mem_toFinset.2 fun h => hx ?_⟩ <;>
      simp [F, h]
  refine ⟨((hA.prod hB).preimage hγ.injOn).subset fun p hp => ⟨fun h => hp ?_, fun h => hp ?_⟩, ?_⟩
  · rw [operator_eq]
    exact (congrArg (· * B p.2) h).trans (zero_mul _)
  · exact (congrArg _ h).trans (mul_zero _)
  · have h1 : P.matrix V = ∑ᶠ x, F x := by
      rw [finsum_eq_sum_of_support_subset F hF, Finset.sum_product, matrix, upperMatrix, lowerMatrix,
        finsum_eq_sum_of_support_subset (s := hA.toFinset), finsum_eq_sum_of_support_subset
          (s := hB.toFinset), Finset.sum_mul_sum]
      · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Algebra.TensorProduct.tmul_mul_tmul _ _ _ _
      · exact fun p hp => hB.mem_toFinset.2 fun h => hp (by simp [B, h])
      · exact fun p hp => hA.mem_toFinset.2 fun h => hp (by simp [A, h])
    have h2 : F.support ⊆ Set.range γ := fun x hx => by
      by_contra h
      refine hx ?_
      have h3 : A x.1 * B x.2 = 0 := P.mul_proj_mul_eq_zero fun h4 =>
        h ⟨(x.1.1, x.2), Prod.ext (Prod.ext rfl h4.symm) rfl⟩
      simp [F, h3]
    rw [h1, ← Set.indicator_eq_self.2 h2, ← finsum_mem_def, finsum_mem_range hγ]
    refine finsum_congr fun p => ?_
    simp only [F, γ, A, B, a, b, operator_eq, neg_sub]

end StatementNotions.GenusOne.HalfRMatrix
end
