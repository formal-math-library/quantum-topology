/-
The contraction of colours without multiplicities.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.Frame
import Canon.Lemmas.TensorCat.Shadow.Perfect

/-!
# Contractions without multiplicities

If the colours at each singular edge have one vector up to scalars, then the contraction of the
symbols needs no sum: it is a product of 6j-symbols.

## Main results

* `StatementNotions.ShadowLinks.vertexEdgeFactor_eq_finprod`: the contraction as a product.
-/

namespace StatementNotions.ShadowLinks

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork Geometry
  Geometry.SimplicialComplex FurtherTheory.ShadowFrames

universe w v u

/-- In a space of dimension at most one, a vector and a covector that pair to `1` are dual
families. -/
theorem isDualPair_unit {k κ X Y : Type*} [Field k] [Fintype κ] [AddCommGroup X] [Module k X]
    [Module.Finite k X] [AddCommGroup Y] [Module k Y] {p : X →ₗ[k] Y →ₗ[k] k} {b : κ → X}
    {b' : κ → Y} (h : IsDualPair p b b') (hX : Module.finrank k X ≤ 1) {f : X} {g : Y}
    (hfg : p f g = 1) : IsDualPair p (fun _ : Unit => f) fun _ => g := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hfg
  have hx : ∀ x, p x g • f = x := fun x => by
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one
      (hX.antisymm (Module.finrank_pos_iff.2 ⟨f, 0, hf⟩)) hf x
    rw [map_smul, LinearMap.smul_apply, hfg, smul_eq_mul, mul_one]
  refine ⟨fun x => by simpa using hx x, fun y => ?_⟩
  have hy : ∀ i, p (b i) y = p f y * p (b i) g := fun i => by
    conv_lhs => rw [← hx (b i), map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  rw [Fintype.sum_unique, ← h.2 y]
  simp only [hy, mul_smul, ← Finset.smul_sum, h.2 g, map_smul, hfg, smul_eq_mul, mul_one]

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C) {V : ι → C}
  {r : ι → k} {ε : T.RegionOrientation}

/-- **The contraction without multiplicities.**  Let the vectors `u e` and `u' e` at the two ends of
each singular edge `e` pair to `1`, and likewise those at each vertex of valence two.  If the
colours have no other vectors, the contraction is the product of the 6j-symbols of these vectors. -/
theorem vertexEdgeFactor_eq_finprod (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    (F : T.GermFrame) {col : Finset E → ι} (u : ∀ e, firstSpace V ε F col e)
    (u' : ∀ e, secondSpace V ε F col e)
    (hu : ∀ e, Module.finrank k (firstSpace V ε F col e) ≤ 1 ∧
      multiplicityPairing k θ V (u e) (u' e) = 1)
    (hp : ∀ w, (T.branches w).ncard = 2 →
      pairValueOf k θ V ε F col (germVectorOf k V r ε F col u u') w = 1) :
    vertexEdgeFactor k θ V r ε F col = ∏ᶠ w : {w : E // (T.branches w).ncard = 4},
      quadValueOf k θ V ε F col (germVectorOf k V r ε F col u u') w := by
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := finite_firstEnds hT F
  have := finite_nodes hT
  have : Finite {w : E // (T.branches w).ncard = 2} :=
    Finite.of_injective (Sum.inl : _ → Nodes T) Sum.inl_injective
  have : Finite {w : E // (T.branches w).ncard = 4} :=
    Finite.of_injective (Sum.inr : _ → Nodes T) Sum.inr_injective
  let _ := Fintype.ofFinite (FirstEnds F)
  let _ := Fintype.ofFinite {w : E // (T.branches w).ncard = 2}
  let _ := Fintype.ofFinite {w : E // (T.branches w).ncard = 4}
  choose c' hc' _ using fun e : FirstEnds F => exists_dual_multiplicityPairing V k θ
    (Module.Free.chooseBasis k (firstSpace V ε F col e))
  rw [vertexEdgeFactor_eq_sum hval (κ := fun _ => Unit) (fun e _ => u e) (fun e _ => u' e) fun e =>
    isDualPair_unit (hc' e) (hu e).1 ((multiplicityPairing_eq_pairForm ..).symm.trans (hu e).2),
    Fintype.sum_unique, Fintype.prod_sum_type, finprod_eq_prod_of_fintype]
  exact (congrArg (· * _) (Finset.prod_eq_one fun w _ => hp w.1 w.2)).trans (one_mul _)

end StatementNotions.ShadowLinks
