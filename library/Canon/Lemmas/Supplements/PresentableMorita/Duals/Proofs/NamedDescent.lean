import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainRealisation
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.GroundPart

/-!
# Adjoints in closed sets of edges of a Segal diagram

For a reversal on the ground of a Segal diagram whose points in a closed set of edges have duals
there, a pinned edge in the set whose reversal lies in it is a right adjoint, and all edges of the
simplex that shows this lie in the set.

## Main results

* `HigherCat.GammaFibred.IsClosedSet.exists_isTriangleData`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

open PointedMorita Bridge

variable {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})} (hA : IsSegalDiagram A)

/-- A chain with a unit and a counit gives such data in the pinned space, on a simplex whose edges
are the totals of the edges of the chain up to paths. -/
theorem exists_isTriangleData_of_isZigzagChain
    (hW : IsPinned (Bridge.pinned (A.obj ((1 : ℕ) : SegalGamma))))
    (x : WeakCalculus.Family (weakCalculus hA) 4) (η ε : WeakCalculus.FamilyHom (weakCalculus hA) 1)
    (h : (weakCalculus hA).families.IsZigzagChain x η ε)
    (hx : x.restrict (vtx ![2, 3, 4]) = x.restrict (vtx ![0, 1, 2]))
    (M₀ : WeakCalculus.Family (groundCalculus hA) 1)
    (h₂₃ : x.restrict (vtx ![2, 3]) = (groundHom hA).family M₀)
    (c : levelPoint (Bridge.pinned (A.obj ((1 : ℕ) : SegalGamma))) 1)
    (hc : SSet.π₀.mk (mapPoint (pinnedι (A.obj ((1 : ℕ) : SegalGamma))) c) =
      SSet.π₀.mk (totalPoint hA (M₀.pt (𝟙 _)))) :
    ∃ (ω : levelPoint (Bridge.pinned (A.obj ((1 : ℕ) : SegalGamma))) 4)
      (a : hW.Cell (edgeOf _ ω 1 2) (edgeOf _ ω 3 4))
      (b : hW.Cell (edgeOf _ ω 0 1) (edgeOf _ ω 2 3)) (_ : IsIso a) (_ : IsIso b)
      (η' : hW.Cell (edgeOf _ ω 1 1) (edgeOf _ ω 1 3))
      (ε' : hW.Cell (edgeOf _ ω 0 2) (edgeOf _ ω 2 2)), hW.IsTriangleData a b η' ε' ∧
        SSet.π₀.mk (edgeOf (Bridge.pinned (A.obj ((1 : ℕ) : SegalGamma))) ω 2 3) =
          SSet.π₀.mk c ∧
        ∀ (θ : ⦋1⦌ ⟶ ⦋4⦌) (W : WeakCalculus.Family (groundCalculus hA) 1),
          x.restrict θ = (groundHom hA).family W →
            SSet.π₀.mk (levelMap θ (mapPoint (pinnedι (A.obj ((1 : ℕ) : SegalGamma))) ω)) =
              SSet.π₀.mk (totalPoint hA (W.pt (𝟙 _))) := by
  obtain ⟨X, hX⟩ := groundChainsMap_ob_surjective hA _ (x.pt (𝟙 _))
  obtain ⟨q, η₀, ε₀, hq⟩ := WeakCalculus.isZigzag_of_isZigzagChain h hx
  rw [← hX] at hq
  obtain ⟨e, η', ε', hz⟩ := exists_isLevelZigzag hA X hq
  have edge : ∀ (θ : ⦋1⦌ ⟶ ⦋4⦌) (W : WeakCalculus.Family (groundCalculus hA) 1),
      x.restrict θ = (groundHom hA).family W →
        SSet.π₀.mk (levelMap θ (totalPoint hA X)) =
          SSet.π₀.mk (totalPoint hA (W.pt (𝟙 _))) :=
    fun θ W hW' => (π₀_totalPoint_res hA θ X).symm.trans (π₀_totalPoint_eq_of_isPath hA
      (x.isPath_cmp θ (𝟙 _))
      ((x.src_cmp θ (𝟙 _)).trans ((congrArg ((chains hA).res θ) hX.symm).trans
        ((groundChainsMap hA).ob_res θ X).symm))
      ((x.tgt_cmp θ (𝟙 _)).trans ((congrArg x.pt ((Category.comp_id θ).trans
        (Category.id_comp θ).symm)).trans
          (congrArg (fun F : WeakCalculus.Family (weakCalculus hA) 1 => F.pt (𝟙 _)) hW'))))
  obtain ⟨ω, a, b, ha, hb, η₁, ε₁, hω, hπ, hl, hr⟩ :=
    hz.exists_pinned (hA.row _) hA.column c (hc.trans ((edge _ M₀ h₂₃).symm.trans
      (congrArg (fun t => SSet.π₀.mk (levelMap t (totalPoint hA X))) (by decide))))
  obtain ⟨ε₂, hd⟩ := hW.exists_isTriangleData a b η₁ ε₁ hl hr
  exact ⟨ω, a, b, ha, hb, η₁, ε₂, hd, hπ, fun θ W hθ => hω.symm ▸ edge θ W hθ⟩

variable {P : Set (SSet.π₀ (((A.obj ((1 : ℕ) : SegalGamma)) _⦋1⦌) _⦋0⦌))} (hP : IsClosedSet A P)

/-- The families with total edges in a given set. -/
abbrev HasTotalsIn (P : Set (SSet.π₀ (((A.obj ((1 : ℕ) : SegalGamma)) _⦋1⦌) _⦋0⦌))) {n : ℕ}
    (x : WeakCalculus.Family (groundCalculus hA) n) : Prop :=
  (groundCalculus hA).families.HasEdges (n := n)
    (fun x : WeakCalculus.Family (groundCalculus hA) 1 =>
      SSet.π₀.mk (totalPoint hA (x.pt (𝟙 _))) ∈ P) x

/-- The family of a point has total edges in a set when the edges of the point lie in it. -/
theorem hasTotalsIn_groundFamily_iff {n : ℕ} (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) n) :
    HasTotalsIn hA P (groundFamily hA z) ↔ ∀ θ, SSet.π₀.mk (levelMap θ z) ∈ P := by
  refine forall_congr' fun θ => ?_
  change SSet.π₀.mk (totalPoint hA (((groundFamily hA z).restrict θ).pt (𝟙 _))) ∈ P ↔ _
  rw [restrict_groundFamily, π₀_totalPoint_groundFamily]

/-- Restrictions of families compose. -/
theorem restrict_restrict_eq {E : WeakCalculus.{u}} {l m n : ℕ} {ψ : ⦋l⦌ ⟶ ⦋m⦌} {θ : ⦋m⦌ ⟶ ⦋n⦌}
    {χ : ⦋l⦌ ⟶ ⦋n⦌} (h : ψ ≫ θ = χ) (x : WeakCalculus.Family E n) :
    (x.restrict θ).restrict ψ = x.restrict χ := by
  subst h
  exact E.families.res_res ψ θ x

/-- The restriction of the family of a point along an edge has total edges in a set when they are
the totals of a family with total edges in the set. -/
theorem hasTotalsIn_restrict {z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) 4}
    {x : WeakCalculus.Family (weakCalculus hA) 4}
    (hz : ∀ (θ : ⦋1⦌ ⟶ ⦋4⦌) (W : WeakCalculus.Family (groundCalculus hA) 1),
      x.restrict θ = (groundHom hA).family W →
        SSet.π₀.mk (levelMap θ z) = SSet.π₀.mk (totalPoint hA (W.pt (𝟙 _))))
    (θ : ⦋1⦌ ⟶ ⦋4⦌) {W : WeakCalculus.Family (groundCalculus hA) 1}
    (hθ : x.restrict θ = (groundHom hA).family W) (h : HasTotalsIn hA P W) :
    HasTotalsIn hA P ((groundFamily hA z).restrict θ) := by
  intro ψ
  have e := hz (ψ ≫ θ) (W.restrict ψ) (((restrict_restrict_eq rfl x).symm.trans
    (congrArg (WeakCalculus.Family.restrict ψ) hθ)).trans ((groundHom hA).families.ob_res ψ W).symm)
  change SSet.π₀.mk (totalPoint hA ((((groundFamily hA z).restrict θ).restrict ψ).pt (𝟙 _))) ∈ P
  rw [restrict_restrict_eq rfl, restrict_groundFamily, π₀_totalPoint_groundFamily, e]
  exact h ψ

include hP in
/-- A chain of four edges in a closed set has all its edges in the set. -/
theorem IsClosedSet.hasTotalsIn_of_edges (z : WeakCalculus.Family (groundCalculus hA) 4)
    (h₁ : HasTotalsIn hA P (z.restrict (vtx ![0, 1])))
    (h₂ : HasTotalsIn hA P (z.restrict (vtx ![1, 2])))
    (h₃ : HasTotalsIn hA P (z.restrict (vtx ![2, 3])))
    (h₄ : HasTotalsIn hA P (z.restrict (vtx ![3, 4]))) : HasTotalsIn hA P z := by
  have hC : IsCover (n := 4) (vtx (m := 2) ![0, 1, 2]) (vtx (m := 2) ![2, 3, 4])
      (vtx (m := 0) ![2]) (vtx (m := 0) ![0]) := by
    have h := IsCover.interval 2 0 2
    convert h using 1 <;> decide
  have two : ∀ (θ : ⦋2⦌ ⟶ ⦋4⦌) (φ ψ : ⦋1⦌ ⟶ ⦋4⦌), vtx ![0, 1] ≫ θ = φ → vtx ![1, 2] ≫ θ = ψ →
      HasTotalsIn hA P (z.restrict φ) → HasTotalsIn hA P (z.restrict ψ) →
        HasTotalsIn hA P (z.restrict θ) := fun θ φ ψ e e' h h' =>
    (hP.isPart hA).hasEdges_of_cover isCover_two
      ((congrArg (HasTotalsIn hA P) (restrict_restrict_eq e z)).mpr h)
      ((congrArg (HasTotalsIn hA P) (restrict_restrict_eq e' z)).mpr h')
  exact (hP.isPart hA).hasEdges_of_cover hC
    (two _ _ _ (by decide) (by decide) h₁ h₂) (two _ _ _ (by decide) (by decide) h₃ h₄)

include hP in
/-- **Adjoints in a closed set of edges**, for a reversal whose points in the set have duals
there. -/
theorem IsClosedSet.exists_isTriangleData (R : (gammaGround hA).Reversal)
    (hdata : ∀ O : (hP.isPart hA).part.Ob 0, R.IsPoint O.1 →
      ∃ D : (Ground.part (hP.isPart hA)).Duals O,
        D.σB.1 = R.σ.ob O.1 ∧ D.duals.e = R.cap O.1)
    (hW : IsPinned (Bridge.pinned (A.obj ((1 : ℕ) : SegalGamma))))
    (c : levelPoint (Bridge.pinned (A.obj ((1 : ℕ) : SegalGamma))) 1)
    (hR : R.IsPoint (n := 1) (groundFamily hA (mapPoint (pinnedι _) c)))
    (hM : HasTotalsIn hA P (groundFamily hA (mapPoint (pinnedι _) c)))
    (hσ : HasTotalsIn hA P (n := 1) (R.σ.ob (n := 1) (groundFamily hA (mapPoint (pinnedι _) c)))) :
    ∃ (ω : levelPoint (Bridge.pinned (A.obj ((1 : ℕ) : SegalGamma))) 4)
      (a : hW.Cell (edgeOf _ ω 1 2) (edgeOf _ ω 3 4))
      (b : hW.Cell (edgeOf _ ω 0 1) (edgeOf _ ω 2 3)) (_ : IsIso a) (_ : IsIso b)
      (η : hW.Cell (edgeOf _ ω 1 1) (edgeOf _ ω 1 3))
      (ε : hW.Cell (edgeOf _ ω 0 2) (edgeOf _ ω 2 2)), hW.IsTriangleData a b η ε ∧
        SSet.π₀.mk (edgeOf (Bridge.pinned (A.obj ((1 : ℕ) : SegalGamma))) ω 2 3) =
          SSet.π₀.mk c ∧
        ∀ θ : ⦋1⦌ ⟶ ⦋4⦌,
          SSet.π₀.mk (levelMap θ (mapPoint (pinnedι (A.obj ((1 : ℕ) : SegalGamma))) ω)) ∈ P := by
  obtain ⟨Y, x, η, ε, hY, h₁₂, h₂₃, hx, h⟩ := R.exists_zigzagChain_part
    (hasTwists_weakCalculus hA).squareCalculus hdata hR hM hσ
  obtain ⟨ω, a, b, ha, hb, η', ε', hd, hπ, hω⟩ := exists_isTriangleData_of_isZigzagChain hA hW x η ε
    h hx _ h₂₃ c (π₀_totalPoint_groundFamily hA _).symm
  refine ⟨ω, a, b, ha, hb, η', ε', hd, hπ, (hasTotalsIn_groundFamily_iff hA _).1 ?_⟩
  have e₀₁ : WeakCalculus.Family.restrict (vtx ![0, 1]) x =
      WeakCalculus.Family.restrict (vtx ![2, 3]) x :=
    ((restrict_restrict_eq (θ := vtx ![0, 1, 2]) (ψ := vtx ![0, 1]) (by decide) x).symm.trans
      (congrArg (WeakCalculus.Family.restrict (vtx ![0, 1])) hx.symm)).trans
        (restrict_restrict_eq (by decide) x)
  have e₃₄ : WeakCalculus.Family.restrict (vtx ![3, 4]) x =
      WeakCalculus.Family.restrict (vtx ![1, 2]) x :=
    ((restrict_restrict_eq (θ := vtx ![2, 3, 4]) (ψ := vtx ![1, 2]) (by decide) x).symm.trans
      (congrArg (WeakCalculus.Family.restrict (vtx ![1, 2])) hx)).trans
        (restrict_restrict_eq (by decide) x)
  exact hP.hasTotalsIn_of_edges hA _ (hasTotalsIn_restrict hA hω _ (e₀₁.trans h₂₃) hM)
    (hasTotalsIn_restrict hA hω _ h₁₂ hY) (hasTotalsIn_restrict hA hω _ h₂₃ hM)
    (hasTotalsIn_restrict hA hω _ (e₃₄.trans h₁₂) hY)

end HigherCat.GammaFibred
