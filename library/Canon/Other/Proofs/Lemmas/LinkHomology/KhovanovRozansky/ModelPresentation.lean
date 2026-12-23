import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CubeStates
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.KoszulPresentation
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.NeighbourMapLevel
import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.StateModel

/-!
# Presentations of resolutions by models of states

If the variables of a model of a bimodule are matched with the marks of a diagram so that its
relations become the second column of a resolution, the Koszul factorization of the resolution
presents the bimodule. A map at a crossing represents the stabilisation of a map of bimodules that
the models carry to multiplication by its entry at the empty set.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open Canon.Lemmas.LinkHomology (StateModel)
open MatrixFactorization

variable {ι σ τ : Type} (e : τ ≃ ι ⊕ σ)

/-- The polynomials in all variables, as polynomials in internal over external ones. -/
def splitVariables : MvPolynomial τ ℚ ≃ₐ[ℚ] MvPolynomial ι (MvPolynomial σ ℚ) :=
  (renameEquiv ℚ e).trans (sumAlgEquiv ℚ ι σ)

lemma splitVariables_X (v : τ) :
    splitVariables e (X v) = Sum.elim (fun i => X i) (fun i => C (X i)) (e v) := by
  rcases h : e v with i | i <;> simp [splitVariables, h]

lemma splitVariables_symm_C_X (i : σ) :
    (splitVariables e).symm (C (X i)) = X (e.symm (Sum.inr i)) := by
  rw [AlgEquiv.symm_apply_eq, splitVariables_X, e.apply_symm_apply]
  rfl

lemma splitVariables_symm_monomial (a : ι →₀ ℕ) :
    (splitVariables e).symm (monomial a 1) =
      monomial (a.mapDomain fun i => e.symm (Sum.inl i)) 1 := by
  rw [AlgEquiv.symm_apply_eq]
  induction a using Finsupp.induction with
  | zero => simp [monomial_zero']
  | single_add i j a hi hj ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, monomial_single_add, monomial_single_add,
      map_mul, ← ih, map_pow, splitVariables_X, e.apply_symm_apply]
    rfl

variable {n : ℕ} {B : GradedBimodule ℚ n} {top bottom : Fin n → τ} {N : ℕ}
  {column : Fin N → MvPolynomial τ ℚ} {offset : ℤ} (M : StateModel τ B top bottom N column offset)

/-- The surjection of a model, on the polynomials in internal over external variables. -/
def modelProj : MvPolynomial ι (MvPolynomial σ ℚ) →+ B.carrier :=
  M.proj.toAddMonoidHom.comp (splitVariables e).symm.toAlgHom.toAddMonoidHom

lemma modelProj_apply (u : MvPolynomial ι (MvPolynomial σ ℚ)) :
    modelProj e M u = M.proj ((splitVariables e).symm u) := rfl

variable {e}

/-- The external variables act through their sides. -/
lemma modelProj_C_mul {side : σ → Fin n ⊕ Fin n}
    (hside : ∀ i, e.symm (Sum.inr i) = Sum.elim top bottom (side i)) (p : MvPolynomial σ ℚ)
    (u : MvPolynomial ι (MvPolynomial σ ℚ)) :
    modelProj e M (C p * u) = sideAction side p • modelProj e M u := by
  induction p using MvPolynomial.induction_on generalizing u with
  | C c =>
    rw [show sideAction side (C c) = algebraMap ℚ _ c from AlgHom.commutes _ c, algebraMap_smul,
      modelProj_apply, modelProj_apply,
      show (C (C c) : MvPolynomial ι (MvPolynomial σ ℚ)) * u = c • u from
        (Algebra.smul_def c u).symm, map_smul, map_smul]
  | add p q hp hq => simp only [map_add, add_mul, add_smul, hp, hq]
  | mul_X p i hp =>
    rw [map_mul C, mul_assoc, hp, map_mul (sideAction side), mul_smul]
    congr 1
    rw [modelProj_apply, map_mul, splitVariables_symm_C_X, hside, sideAction, aeval_X]
    rcases side i with q | q
    · simp only [Sum.elim_inl]
      rw [M.proj_top, GradedBimodule.smul_eq_tmul_one_smul]
      rfl
    · simp only [Sum.elim_inr]
      rw [M.proj_bottom]
      rfl

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D) (n' : ℕ) {ε : Fin b → Bool}
  (hε : D.isInward = ε) {e : τ ≃ μ.InternalMark ⊕ Fin b} (s : Finset (Fin D.numCrossings))
  {side : Fin b → Fin n ⊕ Fin n}
  (hside : ∀ i, e.symm (Sum.inr i) = Sum.elim top bottom (side i)) (hN : μ.numRows = N)
  (hcol : ∀ r, μ.second s r = splitVariables e (column (r.cast hN)))
  (hoff : -(s.card : ℤ) + quantumShift D n' s = offset)

/-- The presentation of a bimodule by the factorization of a resolution whose second column is
that of a model. -/
def presentation : Presentation side n' (boundaryPotential n' ε) :=
  Presentation.koszul (μ.first n' s) (μ.second s) (μ.rowDegree n' s)
    (-(s.card : ℤ) + quantumShift D n' s) (hε ▸ μ.sum_first_mul_second n' s)
    (fun r => (μ.hasTotalDegree_rows n' s r).1) (fun r => (μ.hasTotalDegree_rows n' s r).2)
    (by
      subst hN
      rw [show μ.second s = fun r => (splitVariables e).toRingEquiv (column r) from funext hcol]
      exact M.isRegular.map_equiv _)
    (μ.stateFactorization_hasFiniteCohomology n' hε s) B (modelProj e M)
    (modelProj_C_mul M hside)
    (fun a => by
      rw [modelProj_apply, splitVariables_symm_monomial, hoff,
        ← Finsupp.degree_mapDomain (f := fun i => e.symm (Sum.inl i)) a]
      exact M.proj_monomial_mem _)
    (M.surjective.comp (splitVariables e).symm.surjective)
    (fun u => by
      subst hN
      rw [modelProj_apply, M.proj_eq_zero_iff,
        show μ.second s = (splitVariables e).toRingEquiv.toRingHom ∘ column from funext hcol,
        Set.range_comp, ← Ideal.map_span,
        Ideal.mem_map_iff_of_surjective (splitVariables e).toRingEquiv.toRingHom
          (splitVariables e).surjective]
      refine ⟨fun h => ⟨_, h, (splitVariables e).apply_symm_apply u⟩, fun ⟨v, hv, hvu⟩ => ?_⟩
      subst hvu
      exact ((splitVariables e).symm_apply_apply v).symm ▸ hv)

/-- A map at a crossing represents the stabilisation of `k` times a map of bimodules that the
models carry to multiplication by the entry of the map at the empty set. -/
theorem stabilisation_map_stateEdge {B' : GradedBimodule ℚ n}
    {column' : Fin N → MvPolynomial τ ℚ} {offset' : ℤ}
    (M' : StateModel τ B' top bottom N column' offset') (t : Finset (Fin D.numCrossings))
    (c : Fin D.numCrossings) (hc : EndsAt D t c)
    {hcol₁ : ∀ r, μ.second (symmDiff t {c}) r = splitVariables e (column (r.cast hN))}
    {hoff₁ : -((symmDiff t {c}).card : ℤ) + quantumShift D n' (symmDiff t {c}) = offset}
    {hcol₂ : ∀ r, μ.second t r = splitVariables e (column' (r.cast hN))}
    {hoff₂ : -(t.card : ℤ) + quantumShift D n' t = offset'}
    (f : μ.presentation M n' hε (symmDiff t {c}) hside hN hcol₁ hoff₁ ⟶
      μ.presentation M' n' hε t hside hN hcol₂ hoff₂) (k : ℤ) (a : MvPolynomial τ ℚ)
    (ha : splitVariables e a =
      if c ∈ t then μ.cornerVariable c 0 - μ.cornerVariable c 2 else 1)
    (hf : ∀ u, GradedBimodule.Hom.toLinearMap f (M.proj u) = k • M'.proj (a * u)) :
    (Presentation.stabilisation side n' (boundaryPotential n' ε)).map f =
      k • HMF.mapOfHom (μ.stateFactorization_hasFiniteCohomology n' hε _)
        (μ.stateFactorization_hasFiniteCohomology n' hε t) (μ.stateEdge n' hε t c hc) := by
  refine Eq.trans ?_ (map_zsmul (HMF.mapOfHomAdd _ _) k (μ.stateEdge n' hε t c hc))
  refine Presentation.stabilisation_map_koszul f (k • μ.stateEdge n' hε t c hc) ?_ ?_
  · intro S d T h
    have h' : μ.neighbourMap n' t c (Pi.single S (monomial d 1)) T ≠ 0 := fun h0 => h (by
      show k • μ.neighbourMap n' t c (Pi.single S (monomial d 1)) T = 0
      rw [h0, smul_zero])
    obtain ⟨S', hS', hle⟩ := μ.exists_card_le_of_neighbourMap_ne_zero n' t c _ h'
    obtain rfl : S' = S := by
      by_contra hne
      exact hS' (Pi.single_eq_of_ne hne _)
    exact hle
  · intro d
    show modelProj e M' (k • μ.neighbourMap n' t c (Pi.single ∅ (monomial d 1)) ∅) = _
    rw [μ.neighbourMap_empty, Pi.single_eq_same, map_zsmul, ← ha, modelProj_apply, map_mul,
      AlgEquiv.symm_apply_apply]
    exact (hf _).symm

end Marking

end Canon.LinkHomology.KhovanovRozansky
