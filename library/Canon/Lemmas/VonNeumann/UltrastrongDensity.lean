import Canon.Lemmas.VonNeumann.Bicommutant
import Canon.Lemmas.Subfactor.StandardRep

/-!
# Ultrastrong density in the bicommutant

Von Neumann's bicommutant theorem gives approximation of an operator of `S''` by elements of the
unital `*`-subalgebra `S` on finitely many vectors.  Here we upgrade this to square-summable
families of vectors: for `x ∈ S''` and `Ξ ∈ ℓ²(ι, H)` the sum `∑ i, ‖(x - a) Ξ_i‖ ^ 2` is
arbitrarily small for suitable `a ∈ S`.  For a trace written as a sum of vector functionals this
is approximation in the trace norm `‖x‖₂ = √τ(x⋆ x)`.

## Main statements

* `Bicommutant.ampCLM_mem_centralizer_centralizer`: the amplification `x ⊕ x ⊕ ⋯` of an operator
  of `S''` lies in the bicommutant of the amplification of `S`.
* `Bicommutant.exists_norm_ampApply_sub_lt`: ultrastrong density of `S` in `S''`.

## Proof

An operator `T` on `ℓ²(ι, H)` commuting with the amplification of `S` has matrix entries
commuting with `S`; these commute with `x`, so `T` commutes with the amplification of `x` on the
families with one nonzero entry, hence everywhere.  The bicommutant theorem for one vector of
`ℓ²(ι, H)` then applies.
-/

open scoped InnerProductSpace

namespace Bicommutant

variable (ι : Type*) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The amplification `x ↦ x ⊕ x ⊕ ⋯` to `ℓ²(ι, H)` as a homomorphism of `*`-algebras. -/
noncomputable def ampStarAlgHom :
    (H →L[ℂ] H) →⋆ₐ[ℂ] (lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2) where
  toFun := VonNeumannAlgebra.ampCLM
  map_one' := VonNeumannAlgebra.ampCLM_one
  map_mul' := VonNeumannAlgebra.ampCLM_mul
  map_zero' := by
    ext v i
    rfl
  map_add' := VonNeumannAlgebra.ampCLM_add
  commutes' := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change VonNeumannAlgebra.ampCLM (c • (1 : H →L[ℂ] H)) = _
    rw [VonNeumannAlgebra.ampCLM_smul, VonNeumannAlgebra.ampCLM_one]
  map_star' := fun x => by
    change VonNeumannAlgebra.ampCLM (star x) =
      ContinuousLinearMap.adjoint (VonNeumannAlgebra.ampCLM x)
    rw [ContinuousLinearMap.eq_adjoint_iff]
    exact VonNeumannAlgebra.inner_ampCLM_star x

variable {ι} [DecidableEq ι]

/-- The matrix entry `T i j` of an operator on `ℓ²(ι, H)`. -/
noncomputable def lpEntry (T : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2) (i j : ι) :
    H →L[ℂ] H :=
  (lp.evalCLM ℂ (fun _ : ι => H) 2 i).comp
    (T.comp (lp.singleContinuousLinearMap ℂ (fun _ : ι => H) 2 j))

omit [CompleteSpace H] in
/-- The matrix entry `T i j` sends `w` to the `i`-th coordinate of `T` applied to the family
concentrated at `j` with value `w`. -/
theorem lpEntry_apply (T : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2) (i j : ι) (w : H) :
    lpEntry T i j w = T (lp.single 2 j w) i := rfl

omit [CompleteSpace H] in
/-- The amplification of `a` maps the family concentrated at `j` with value `w` to the one with
value `a w`. -/
theorem ampCLM_single (a : H →L[ℂ] H) (j : ι) (w : H) :
    VonNeumannAlgebra.ampCLM a (lp.single 2 j w : lp (fun _ : ι => H) 2) = lp.single 2 j (a w) := by
  ext i
  change a ((lp.single 2 j w : lp (fun _ : ι => H) 2) i) = _
  by_cases h : i = j
  · subst h
    rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, map_zero]

/-- The entries of an operator commuting with the amplification of `S` commute with `S`. -/
theorem lpEntry_mem_centralizer (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2}
    (hT : T ∈ Set.centralizer ((S.map (ampStarAlgHom ι) : StarSubalgebra ℂ _) : Set _))
    (i j : ι) : lpEntry T i j ∈ Set.centralizer (S : Set (H →L[ℂ] H)) := by
  intro a ha
  have hcomm : VonNeumannAlgebra.ampCLM a * T = T * VonNeumannAlgebra.ampCLM a :=
    hT _ ⟨a, ha, rfl⟩
  ext w
  rw [mul_apply_eq_comp, mul_apply_eq_comp, lpEntry_apply, lpEntry_apply, ← ampCLM_single a j w]
  exact congrArg (fun R : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2 =>
    (R (lp.single 2 j w)) i) hcomm

/-- The amplification of an operator of the bicommutant of `S` lies in the bicommutant of the
amplification of `S`. -/
theorem ampCLM_mem_centralizer_centralizer (S : StarSubalgebra ℂ (H →L[ℂ] H)) {x : H →L[ℂ] H}
    (hx : x ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H)))) :
    (VonNeumannAlgebra.ampCLM x : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2) ∈
      Set.centralizer (Set.centralizer
        ((S.map (ampStarAlgHom ι) : StarSubalgebra ℂ _) : Set _)) := by
  intro T hT
  have hsingle : ∀ (j : ι) (w : H), T (VonNeumannAlgebra.ampCLM x (lp.single 2 j w)) =
      VonNeumannAlgebra.ampCLM x (T (lp.single 2 j w)) := by
    intro j w
    ext i
    rw [ampCLM_single]
    have h := congrArg (fun R : H →L[ℂ] H => R w) (hx _ (lpEntry_mem_centralizer S hT i j))
    simp only [mul_apply_eq_comp, lpEntry_apply] at h
    exact h
  ext v : 1
  change T (VonNeumannAlgebra.ampCLM x v) = VonNeumannAlgebra.ampCLM x (T v)
  have hsum := lp.hasSum_single (p := 2) (by norm_num) v
  have h1 := (T.comp (VonNeumannAlgebra.ampCLM x)).hasSum hsum
  have h2 := ((VonNeumannAlgebra.ampCLM x).comp T).hasSum hsum
  have heq : (fun j => (T.comp (VonNeumannAlgebra.ampCLM x)) (lp.single 2 j (v j))) =
      fun j => ((VonNeumannAlgebra.ampCLM x).comp T) (lp.single 2 j (v j)) := by
    funext j
    exact hsingle j (v j)
  rw [heq] at h1
  exact h1.unique h2

omit [DecidableEq ι] in
/-- **Ultrastrong density.** An operator `x` of the bicommutant of a unital `*`-subalgebra `S`
is approximated by elements of `S` simultaneously on a square-summable family of vectors:
`∑ i, ‖(x - a) Ξ_i‖ ^ 2` is arbitrarily small for suitable `a ∈ S`. -/
theorem exists_norm_ampApply_sub_lt (S : StarSubalgebra ℂ (H →L[ℂ] H)) {x : H →L[ℂ] H}
    (hx : x ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (Ξ : lp (fun _ : ι => H) 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ S, ‖VonNeumannAlgebra.ampApply Ξ (x - a)‖ < ε := by
  classical
  have key := exists_norm_apply_sub_lt (H := lp (fun _ : ι => H) 2)
    ((S.map (ampStarAlgHom ι) : StarSubalgebra ℂ
      (lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2)))
    (ampCLM_mem_centralizer_centralizer S hx) Ξ hε
  obtain ⟨b, hb, hlt⟩ := key
  obtain ⟨a, ha, rfl⟩ := hb
  refine ⟨a, ha, ?_⟩
  rw [VonNeumannAlgebra.ampApply_sub]
  exact hlt

end Bicommutant
