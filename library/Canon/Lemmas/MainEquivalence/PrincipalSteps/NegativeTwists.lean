import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramGlue
import Canon.Lemmas.MainEquivalence.Reduced.CoordinateChange
import Canon.Lemmas.MainEquivalence.Reduced.FundamentalRep
import Canon.Lemmas.MainEquivalence.Reduced.SubgroupDegrees

/-!
# Twists without sections

A representation of an affine group with a split torus has coordinates in which the torus is
diagonal. In these coordinates its bundles for a torsor with given degrees are triangular, so for
finitely many degrees there are no sections in all small twists.

## Main results

* `FDComod.IsComatrix.exists_diagonal`
* `HopfAlgebra.CellDatum.exists_forall_sections_eq_bot`
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra TensorProduct
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

/-- **Coordinates in which a torus is diagonal.** -/
theorem FDComod.IsComatrix.exists_diagonal {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] (τ : H →ₐc[k] AddMonoidAlgebra k X) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) :
    ∃ (c' : Fin n → Fin n → H) (χ : Fin n → X) (A A' : Matrix (Fin n) (Fin n) k),
      FDComod.IsComatrix (k := k) c' ∧
      (∀ p q, τ (c' p q) = if p = q then AddMonoidAlgebra.single (χ p) 1 else 0) ∧
      Matrix.of c * A.map (algebraMap k H) = A.map (algebraMap k H) * Matrix.of c' ∧
      A * A' = 1 := by
  classical
  let M := FDComod.ofMatrix c hc
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (FDComod.iSupIndep_weightSpace τ M) (FDComod.iSup_weightSpace τ M)
  let b₀ := hint.collectedBasis fun χ ↦ Module.finBasis k _
  have := Module.Finite.finite_basis b₀
  have := Fintype.ofFinite (Σ χ, Fin (Module.finrank k (FDComod.weightSpace τ M χ)))
  let e := Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b₀).symm.trans
    ((Module.finrank_pi k).trans (Fintype.card_fin n)))
  let b : Module.Basis (Fin n) k M := b₀.reindex e
  refine ⟨FDComod.coeff M b, fun i ↦ (e.symm i).1, .of fun i j ↦ (b j : Fin n → k) i,
    (b : Module.Basis (Fin n) k (Fin n → k)).toMatrix (Pi.basisFun k (Fin n)),
    FDComod.isComatrix_coeff M b, CellDatum.torus_coeff τ M b fun p ↦ ?_, ?_,
    Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun k (Fin n)) b⟩
  · rw [Module.Basis.reindex_apply]
    exact hint.collectedBasis_mem _ (e.symm p)
  · ext l j
    have h := congrArg M.coact (pi_eq_sum_univ' (b j : Fin n → k))
    have h' := congrArg (FDComod.coordTensor (Pi.basisFun k (Fin n)) H l)
      ((FDComod.coact_basis M b j).symm.trans h)
    simp only [map_sum, map_smul] at h'
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      (h'.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_))
    · rw [← Algebra.commutes, ← Algebra.smul_def]
      refine congrArg ((b j : Fin n → k) i • ·) ?_
      rw [FDComod.ofMatrix_coact_single c hc i, map_sum]
      have h1 (q : Fin n) : FDComod.coordTensor (M := M) (Pi.basisFun k (Fin n)) H l
          ((Pi.single q (1 : k) : Fin n → k) ⊗ₜ c q i) = if l = q then c q i else 0 :=
        Pi.basisFun_apply k (Fin n) q ▸ FDComod.coordTensor_basis_tmul (M := M) _ l q (c q i)
      exact ((Finset.sum_congr rfl fun q _ ↦ h1 q).trans (Fintype.sum_ite_eq l _)).symm
    · refine (FDComod.coordTensor_tmul (M := M) _ l (b i) _).trans ?_
      rw [Algebra.smul_def]
      rfl

/-- If a bundle has no sections in some coordinates, it has none in all. -/
theorem ClassicalLanglands.BunG.TwoChartTorsor.sections_eq_bot_of_mul_eq {k H : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] {n : ℕ} {c c' : Fin n → Fin n → H}
    {A A' : Matrix (Fin n) (Fin n) k} {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
    (T : TwoChartTorsor H C R)
    (h : Matrix.of c * A.map (algebraMap k H) = A.map (algebraMap k H) * Matrix.of c')
    (hA : A * A' = 1) {m : ℤ} (hT : T.sections c' m = ⊥) : T.sections c m = ⊥ := by
  have key {P : Type u} [CommRing P] [Algebra k P] {v : Fin n → P}
      (hv : Matrix.vecMul v (A.map (algebraMap k P)) = 0) : v = 0 := by
    rw [← Matrix.vecMul_one v, ← Matrix.map_one (algebraMap k P) (map_zero _) (map_one _), ← hA,
      Matrix.map_mul, ← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul]
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  have hx' := BunG.mem_sections_iff.1 hx
  have h1 := (Submodule.eq_bot_iff _).1 hT (⟨_, T.P₀.vecMul_mem_rows h x.1.2⟩,
    ⟨_, T.P₁.vecMul_mem_rows h x.2.2⟩) (BunG.mem_sections_iff.2 fun l ↦ by
      simp [Matrix.vecMul, dotProduct, hx', Finset.mul_sum, mul_assoc])
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
  exact Prod.ext (Subtype.ext (key (congrArg Subtype.val h2)))
    (Subtype.ext (key (congrArg Subtype.val h3)))

/-- **Small twists without sections** for the torsors with finitely many degrees. -/
theorem HopfAlgebra.CellDatum.exists_forall_sections_eq_bot {k H Λ F : Type u} {ι Y : Type*}
    [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ] [AddCommGroup Y]
    [Finite ι] {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b : D.P.Base} [Field F] [Algebra k F]
    [IsCurveField k F] {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F}
    (hψ : TwoChartCurve.IsFunctionField ψ) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) {S : Set (Λ →+ ℤ)} (hS : S.Finite) :
    ∃ M : ℤ, ∀ m ≤ M, ∀ (T : TwoChartTorsor H C k) (μ : Λ →+ ℤ), μ ∈ S →
      D.HasDegrees b (BialgHom.id k H) ψ T μ → T.sections c m = ⊥ := by
  obtain ⟨c', χ, A, A', hc', hχ, hA, hAA'⟩ := hc.exists_diagonal D.torus
  obtain ⟨B, hB⟩ := ((hS.prod (Set.finite_univ (α := Fin n))).image fun p ↦ p.1 (χ p.2)).bddBelow
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have hδ := (poleDivisor_spec (k := k) hψ.transcendental).2.2
  refine ⟨min (B - 1) 0, fun m hm T μ hμ h ↦ T.sections_eq_bot_of_mul_eq hA hAA' ?_⟩
  refine h.sections_eq_bot hc' hχ (e := id) Function.injective_id hψ hc' fun p ↦ ?_
  have h1 : B ≤ μ (χ p) := hB ⟨(μ, p), ⟨hμ, Set.mem_univ p⟩, rfl⟩
  have h2 := le_min_iff.1 hm
  exact (mul_le_of_one_le_right h2.2 hδ).trans_lt (lt_of_lt_of_le (by omega) h1)

end
