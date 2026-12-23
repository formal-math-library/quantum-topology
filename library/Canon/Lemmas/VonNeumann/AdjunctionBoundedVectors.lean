import Canon.Lemmas.VonNeumann.AdjunctionExpectation

/-!
# The bounded vectors of a fusion with an adjoint

Let `X` and `Y` be adjoint bimodules and `u : L²M → X ⊠ Y` the adjoint of the counit. Every
bounded vector of `X ⊠ Y`, that is every map from `L²M` that commutes with the right actions, is
`(q ⊠ 1) u` for an operator `q` on `X` in the commutant of the right action, and `q` commutes with
the left action of each element with which the bounded vector commutes. Consequently a bounded
vector that commutes with a set whose commutant among these operators is the left algebra has its
range in the range of `u`.

## Main results

* `VonNeumannAlgebra.Bimodule.Adjunction.exists_eq_mapFirst`: the operator of a bounded vector.
* `VonNeumannAlgebra.Bimodule.Adjunction.exists_eq_comp_rep`: the range of a central bounded
  vector.
-/

universe u

open CategoryTheory
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open StandardForm

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

namespace Bimodule.Adjunction

variable {S : StandardForm M} {T : StandardForm N} {X : Bimodule M N} {Y : Bimodule N M}
  (a : Adjunction S T X Y)

/-- The bounded vector `C_ξ⋆ j` of `Y` of a bounded vector `j` of `X ⊠ Y` and one `ξ` of `X`. -/
def contract (j : S.boundedVectors a.fusion.toBimodule) (ξ : T.boundedVectors X) :
    S.boundedVectors Y :=
  S.boundedVectorsComp (ContinuousLinearMap.adjoint (a.fusion.creation ξ))
    (a.fusion.adjoint_creation_comp_right ξ) j

/-- Translating `ξ` translates the contraction on the other side, when `j` commutes with the
translation. -/
theorem contract_left (j : S.boundedVectors a.fusion.toBimodule) (ξ : T.boundedVectors X)
    (b : M.toStarSubalgebra)
    (hj : j.1 ∘L S.rep (star b) = a.fusion.toBimodule.left (star b) ∘L j.1) :
    (a.contract j (T.boundedVectorsComp (X.left b) (ConnesFusion.left_comp_right X b) ξ)).1 =
      (a.contract j ξ).1 ∘L S.rep (star b) := by
  have hc : a.fusion.creation (T.boundedVectorsComp (X.left b)
      (ConnesFusion.left_comp_right X b) ξ) =
        a.fusion.toBimodule.left b ∘L a.fusion.creation ξ :=
    ContinuousLinearMap.ext fun y => (a.fusion.left_tmul_comp b ξ y).symm
  simp only [contract, coe_boundedVectorsComp]
  rw [hc, ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hj]

/-- **The operator of a bounded vector.** A bounded vector of `X ⊠ Y` is `(q ⊠ 1) u`, with `q` in
the commutant of the right action, and `q` commutes with whatever the bounded vector commutes
with. -/
theorem exists_eq_mapFirst (j : S.boundedVectors a.fusion.toBimodule) :
    ∃ (q : X.space →L[ℂ] X.space)
      (hq : ∀ y, q ∘L (X.right y).unop = (X.right y).unop ∘L q),
      (∀ b, j.1 ∘L S.rep b = a.fusion.toBimodule.left b ∘L j.1 →
        q ∘L X.left b = X.left b ∘L q) ∧
      j.1 = a.fusion.mapFirst a.fusion q hq ∘L ContinuousLinearMap.adjoint a.counit.toCLM := by
  obtain ⟨FX⟩ := S.nonempty_relativeTensorProduct a.fusion.toBimodule X
  obtain ⟨LX⟩ := S.nonempty_relativeTensorProduct S.toBimodule X
  obtain ⟨V, -, hV, -, -, -, -⟩ := a.triangle.exists_zigzag FX
  obtain ⟨lam, -, hlam⟩ := LX.exists_leftUnitor
  have hjc : ∀ z, ContinuousLinearMap.adjoint j.1 ∘L (a.fusion.toBimodule.right z).unop =
      (S.toBimodule.right z).unop ∘L ContinuousLinearMap.adjoint j.1 :=
    adjoint_comp_right (X := S.toBimodule) (X' := a.fusion.toBimodule) (mem_boundedVectors.1 j.2)
  set W := lam.hom.toCLM ∘L FX.mapFirst LX (ContinuousLinearMap.adjoint j.1) hjc with hW
  set G := W ∘L V.toCLM with hG
  have hGc : ∀ y, G ∘L (X.right y).unop = (X.right y).unop ∘L G := fun y =>
    ContinuousLinearMap.ext fun x =>
      ((congrArg W (DFunLike.congr_fun (V.comp_right y) x)).trans
        (congrArg lam.hom.toCLM (DFunLike.congr_fun
          (FX.mapFirst_comp_right LX (ContinuousLinearMap.adjoint j.1) hjc y) (V.toCLM x)))).trans
        (DFunLike.congr_fun (lam.hom.comp_right y) _)
  -- on a bounded vector the operator is an adjoint creation operator after the unit
  have hGξ : ∀ ξ : T.boundedVectors X, G ∘L ξ.1 =
      ContinuousLinearMap.adjoint (a.fusion'.creation (a.contract j ξ)) ∘L a.unit.toCLM := by
    intro ξ
    have h : W ∘L a.fusion'.mapFirst FX (a.fusion.creation ξ) (a.fusion.creation_comp_right ξ) =
        ContinuousLinearMap.adjoint (a.fusion'.creation (a.contract j ξ)) :=
      a.fusion'.ext_tmul fun η x => by
        rw [ContinuousLinearMap.comp_apply, RelativeTensorProduct.mapFirst_tmul,
          ← RelativeTensorProduct.creation_apply a.fusion' η x,
          ← ContinuousLinearMap.comp_apply (ContinuousLinearMap.adjoint _),
          RelativeTensorProduct.adjoint_creation_comp, hW, ContinuousLinearMap.comp_apply]
        erw [RelativeTensorProduct.mapFirst_tmul]
        refine hlam _ _ x ?_
        simp only [contract, rep_innerN, coe_boundedVectorsComp, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
        rfl
    refine ContinuousLinearMap.ext fun v => ?_
    rw [← h, hG]
    show W (V.toCLM (ξ.1 v)) = W _
    exact congrArg W (hV ξ v)
  refine ⟨ContinuousLinearMap.adjoint G, adjoint_comp_right hGc, fun b hb => ?_, ?_⟩
  · -- commutation with the left action
    have h : G ∘L X.left (star b) = X.left (star b) ∘L G := by
      refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2
        (topologicalClosure_boundedRange_eq_top T X)) ?_
      rintro _ ⟨ξ, v, rfl⟩
      have e := DFunLike.congr_fun (hGξ (T.boundedVectorsComp (X.left (star b))
        (ConnesFusion.left_comp_right X (star b)) ξ)) v
      have e' := DFunLike.congr_fun (hGξ ξ) v
      have hcb : a.fusion'.creation (a.contract j (T.boundedVectorsComp (X.left (star b))
          (ConnesFusion.left_comp_right X (star b)) ξ)) =
          a.fusion'.creation (a.contract j ξ) ∘L X.left b :=
        ContinuousLinearMap.ext fun x => a.fusion'.tmul_balanced (a.contract j ξ) _ b x (by
          have := a.contract_left j ξ (star b) (by rwa [star_star])
          rwa [star_star] at this)
      refine e.trans ?_
      rw [hcb, ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint (X.left b),
        ← map_star]
      exact (congrArg (X.left (star b)) e').symm
    have h' := congrArg ContinuousLinearMap.adjoint h
    simp only [ContinuousLinearMap.adjoint_comp, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_adjoint] at h'
    exact h'.symm
  · -- the triangle equation on `Y`
    refine ContinuousLinearMap.ext fun w => a.fusion.eq_of_inner_tmul fun ξ y => ?_
    obtain ⟨Z, hZ, hZw⟩ := a.triangle' (a.contract j ξ)
    set ξ' := T.boundedVectorsComp G hGc ξ with hξ'
    have hZC : ContinuousLinearMap.adjoint (a.fusion.creation ξ') = Z :=
      a.fusion.ext_tmul fun ζ y' => by
        rw [hZ ζ (innerN ξ' ζ) y' fun v => ?_, ← RelativeTensorProduct.creation_apply a.fusion ζ y',
          ← ContinuousLinearMap.comp_apply (ContinuousLinearMap.adjoint _),
          RelativeTensorProduct.adjoint_creation_comp]
        show T.rep (innerN ξ' ζ) v = ContinuousLinearMap.adjoint a.unit.toCLM _
        refine ext_inner_left ℂ fun v' => ?_
        have e : (ξ' : T.space →L[ℂ] X.space) v' = ContinuousLinearMap.adjoint
            (a.fusion'.creation (a.contract j ξ)) (a.unit.toCLM v') :=
          DFunLike.congr_fun (hGξ ξ) v'
        rw [inner_rep_innerN, e, ContinuousLinearMap.adjoint_inner_left,
          RelativeTensorProduct.creation_apply]
        exact (ContinuousLinearMap.adjoint_inner_right a.unit.toCLM v'
          (a.fusion'.tmul (a.contract j ξ) (ζ.1 v))).symm
    show ⟪a.fusion.tmul ξ y, j.1 w⟫_ℂ = ⟪a.fusion.tmul ξ y,
      a.fusion.mapFirst a.fusion (ContinuousLinearMap.adjoint G) (adjoint_comp_right hGc)
        ((Bimodule.Hom.adjoint a.counit).toCLM w)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_adjoint
        (a.fusion.mapFirst a.fusion (ContinuousLinearMap.adjoint G) (adjoint_comp_right hGc)),
      ContinuousLinearMap.adjoint_inner_right, RelativeTensorProduct.adjoint_mapFirst,
      a.fusion.mapFirst_congr a.fusion (ContinuousLinearMap.adjoint_adjoint G) _ hGc,
      RelativeTensorProduct.mapFirst_tmul, ← hξ']
    refine Eq.trans ?_ ((ContinuousLinearMap.adjoint_inner_right (a.fusion.creation ξ') y _).trans
      (by rw [RelativeTensorProduct.creation_apply]))
    rw [hZC]
    refine Eq.trans ?_ (congrArg (fun t => ⟪y, t⟫_ℂ) (hZw w)).symm
    simp only [contract, coe_boundedVectorsComp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, RelativeTensorProduct.creation_apply]

/-- **The range of a central bounded vector.** If the operators that commute with the right action
of `X` and with the left action of a set `B` are left actions, a bounded vector of `X ⊠ Y` that
commutes with `B` is the adjoint of the counit after an element of `M`. -/
theorem exists_eq_comp_rep (B : Set M.toStarSubalgebra)
    (hB : ∀ q : X.space →L[ℂ] X.space, (∀ y, q ∘L (X.right y).unop = (X.right y).unop ∘L q) →
      (∀ b ∈ B, q ∘L X.left b = X.left b ∘L q) → ∃ c, X.left c = q)
    (j : S.boundedVectors a.fusion.toBimodule)
    (hj : ∀ b ∈ B, j.1 ∘L S.rep b = a.fusion.toBimodule.left b ∘L j.1) :
    ∃ c, j.1 = ContinuousLinearMap.adjoint a.counit.toCLM ∘L S.rep c := by
  obtain ⟨q, hq, hqb, hju⟩ := a.exists_eq_mapFirst j
  obtain ⟨c, rfl⟩ := hB q hq fun b hb => hqb b (hj b hb)
  refine ⟨c, hju.trans ?_⟩
  rw [a.fusion.mapFirst_left]
  exact ((Bimodule.Hom.adjoint a.counit).comp_left c).symm

end Bimodule.Adjunction

end VonNeumannAlgebra
