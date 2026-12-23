/-
The two sides of the endpoint: invariance, and omega through the types at the cut.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Degree
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.TypeCuts
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.LevelFlags

/-!
# The two sides of the endpoint

The level flags of a pair are carried to those of the pair in new coordinates, and a Schur
coefficient of `omega` is, for all pairs of one dimension, one linear combination of the numbers
of their invariant subspaces with given types.

## Main results

* `SkeinStructure.PlaneCurve.subspaceChi_levelFlags_conj`.
* `SkeinStructure.PlaneCurve.exists_repr_omega_eq_typeCuts`.
-/

open Set Module
open SkeinStructure.Constructible
open SymmetricFunction (complete partWeight schurBasis)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι κ : Type}

/-- A linear equivalence carries the level flags of a pair to those of the image pair. -/
theorem map_mem_levelFlags {μ : YoungDiagram} {σ : ℤ} (e : (ι → ℂ) ≃ₗ[ℂ] κ → ℂ)
    {a : End ℂ (ι → ℂ)} {η : Dual ℂ (ι → ℂ)} {F : μ.cells → Submodule ℂ (ι → ℂ)}
    (hF : tupleSubspace F ∈ levelFlags μ σ (fun _ => ⊤) a η) :
    tupleSubspace (fun q => (F q).map e.toLinearMap) ∈
      levelFlags μ σ (fun _ => ⊤) (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap)
        (η ∘ₗ e.symm.toLinearMap) := by
  obtain ⟨b, -, hrel, hη, hP⟩ := hF
  obtain rfl := tupleSubspace_injective hP
  have hlevel : ∀ c,
      levelSpan μ σ (b.map e) c = (levelSpan μ σ b c).map e.toLinearMap := fun c => by
    rw [levelSpan, levelSpan, Submodule.map_span, Basis.coe_map, Set.image_comp]
    rfl
  refine ⟨b.map e, fun _ => Submodule.mem_top, fun p => ?_, fun p hp => ?_,
    congrArg tupleSubspace (funext fun q => (hlevel _).symm)⟩
  · rw [hlevel]
    refine ⟨_, hrel p, ?_⟩
    unfold goodNext
    split <;> simp
  · simpa using hη p hp

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Pairs carried into one another have level flags of one Euler characteristic. -/
theorem subspaceChi_levelFlags_conj {μ : YoungDiagram} {σ : ℤ} (ε : κ ≃ ι) (a : End ℂ (ι → ℂ))
    (η : Dual ℂ (ι → ℂ)) :
    subspaceChi (levelFlags μ σ (fun _ => ⊤)
        ((LinearEquiv.funCongrLeft ℂ ℂ ε).toLinearMap ∘ₗ a ∘ₗ
          (LinearEquiv.funCongrLeft ℂ ℂ ε).symm.toLinearMap)
        (η ∘ₗ (LinearEquiv.funCongrLeft ℂ ℂ ε).symm.toLinearMap)) =
      subspaceChi (levelFlags μ σ (fun _ => ⊤) a η) := by
  classical
  set e := LinearEquiv.funCongrLeft ℂ ℂ ε
  set E := LinearEquiv.funCongrLeft ℂ ℂ ((Equiv.refl μ.cells).prodCongr ε)
  have hmap : ∀ F : μ.cells → Submodule ℂ (ι → ℂ), (tupleSubspace F).map E.toLinearMap =
      tupleSubspace fun q => (F q).map e.toLinearMap := fun F => by
    ext v
    simp only [tupleSubspace, Submodule.mem_map_equiv, Submodule.mem_iInf, Submodule.mem_comap]
    exact forall_congr' fun q => Iff.rfl
  have hc : IsConstructible (subspaceCoord '' levelFlags μ σ (fun _ => ⊤) a η) := by
    have h := isConstructible_levelFlags (μ := μ) (σ := σ) (fun _ : ι => (0 : ZMod 1))
      (fun _ => 0) a η
    simpa [gradePiece] using h
  rw [← subspaceChi_image_linearEquiv E hc]
  congr 1
  ext P
  constructor
  · rintro ⟨b, hb⟩
    have hP := hb.2.2.2
    have h0 : tupleSubspace (fun q : μ.cells => levelSpan μ σ b (σ * content q.1)) ∈
        levelFlags μ σ (fun _ => ⊤) (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap)
          (η ∘ₗ e.symm.toLinearMap) :=
      ⟨b, fun _ => Submodule.mem_top, hb.2.1, hb.2.2.1, rfl⟩
    have h := map_mem_levelFlags e.symm h0
    refine ⟨tupleSubspace fun q : μ.cells =>
      (levelSpan μ σ b (σ * content q.1)).map e.symm.toLinearMap, ?_, ?_⟩
    · convert h using 2 <;>
        exact LinearMap.ext fun v => by simp
    · show Submodule.map E.toLinearMap _ = P
      rw [hmap, hP]
      congr 1
      funext q
      rw [← Submodule.map_comp, LinearEquiv.comp_symm, Submodule.map_id]
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨b, hb⟩ := id hP
    show P.map E.toLinearMap ∈ _
    rw [hb.2.2.2, hmap]
    exact map_mem_levelFlags e (hb.2.2.2 ▸ hP)

/-- **A coefficient of omega through the types.** -/
theorem exists_repr_omega_eq_typeCuts (μ : YoungDiagram) :
    ∃ c : MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ →₀ ℤ,
      ∀ (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)),
        schurSign μ * (schurBasis ℤ).repr (omega a η) μ =
          c.sum fun xy k => k * subspaceChi (typeCutSet a η xy.1 xy.2) := by
  classical
  set T := Finset.range (Fintype.card ι + 1) ×ˢ
    (typeSet (Fintype.card ι) ×ˢ typeSet (Fintype.card ι)) with hT
  let coef : ℕ × MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ → ℤ := fun q =>
    if MvPolynomial.IsWeightedHomogeneous partWeight q.2.1 q.1 then
      schurSign μ * (schurBasis ℤ).repr ((-1) ^ q.1 * elementaryHom q.2.1 * q.2.2) μ else 0
  refine ⟨∑ q ∈ T, Finsupp.single q.2 (coef q), fun a η => ?_⟩
  rw [show ((∑ q ∈ T, Finsupp.single q.2 (coef q)).sum fun xy k =>
      k * subspaceChi (typeCutSet a η xy.1 xy.2)) =
    Finsupp.linearCombination ℤ (fun xy : MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ =>
      subspaceChi (typeCutSet a η xy.1 xy.2)) (∑ q ∈ T, Finsupp.single q.2 (coef q)) from rfl,
    map_sum, omega_eq_sum_typeCuts, map_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finsupp.linearCombination_single, map_zsmul, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  -- the members have the degree of the type below as their dimension
  have hdim : ∀ U ∈ typeCutSet a η q.2.1 q.2.2,
      MvPolynomial.IsWeightedHomogeneous partWeight q.2.1 (finrank ℂ U) := by
    rintro U ⟨-, h, hx, -⟩
    rw [← hx]
    exact isWeightedHomogeneous_blockProd isWeightedHomogeneous_completeFn _
  by_cases hd : MvPolynomial.IsWeightedHomogeneous partWeight q.2.1 q.1
  · have hx : q.2.1 ≠ 0 := by
      obtain ⟨e, -, he⟩ := Finset.mem_image.1 (Finset.mem_product.1 (Finset.mem_product.1 hq).2).1
      rw [← he]
      refine Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ ?_
      rw [complete, if_neg (by lia), if_neg (by lia)]
      exact MvPolynomial.X_ne_zero _
    have hset : typeCutSet a η q.2.1 q.2.2 ∩ {U | finrank ℂ U = q.1} =
        typeCutSet a η q.2.1 q.2.2 :=
      inter_eq_left.2 fun U hU => (hdim U hU).inj_right hx hd
    rw [hset]
    simp only [coef, if_pos hd]
    ring
  · have hset : typeCutSet a η q.2.1 q.2.2 ∩ {U | finrank ℂ U = q.1} = ∅ :=
      eq_empty_of_forall_notMem fun U ⟨hU, hUd⟩ => hd (hUd ▸ hdim U hU)
    rw [hset, subspaceChi, image_empty, chi_empty]
    simp [coef, if_neg hd]

end SkeinStructure.PlaneCurve

end
