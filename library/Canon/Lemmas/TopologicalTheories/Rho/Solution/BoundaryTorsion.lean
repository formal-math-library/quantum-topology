/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rank.Family.Loops
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Additivity
import Canon.Lemmas.TopologicalTheories.Rho.Solution.Interior
import Canon.Lemmas.TopologicalTheories.Rho.Solution.LoopTorsion
import Canon.Lemmas.SingularCohomology.FirstCohomology
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Torsion on the boundary of an `H₁`-bordism

Let `M` be the boundary of an `H₁`-bordism `W`, with infinite cyclic first homology, and `a` a
cocycle on `W` with values in a solvable group, not trivial on some loop.  As `H₁(M)` maps onto
`H₁(W)`, the cocycle is not trivial on the loops of `M`, and a loop of nonzero degree detects the
twisted cohomology of `M`, which is thus torsion in degree one and, by non-degeneracy, in degree two.
So a twisted cocycle of `W` is, up to a nonzero factor and a coboundary, a cocycle relative to the
boundary.

## Main results

* `FarTopology.Rho.exists_loop_ne_one`: the cocycle is not trivial on the boundary.
* `FarTopology.Rho.exists_mul_eq_coboundary_two`: torsion in degree two.
* `FarTopology.Rho.exists_relative_cocycle`: absolute cocycles are relative up to torsion.
-/

open CategoryTheory Simplicial AlgebraicTopology SingularSimplex
open MulOpposite TopManifold TopManifold.IsEquivariantL2Signature
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rho

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {Γ : Type} [Group Γ]

/-- If the first homology is infinite cyclic and a cocycle is not trivial on loops, some loop of
nonzero degree, where the cocycle is not trivial, detects the complex first cohomology. -/
theorem exists_detecting_loop [PathConnectedSpace M] {x : M}
    (E : Abelianization (FundamentalGroup M x) ≃* Multiplicative ℤ) {b : singularCochain M Γ 1}
    (hb : IsGroupCocycle b) (hne : ∃ γ : Path x x, b (ofPath γ) ≠ 1) :
    ∃ γ : Path x x, b (ofPath γ) ≠ 1 ∧ ∀ η : singularCochain M ℂ 1,
      singularCoboundary ℂ M ℂ 1 η = 0 → η (ofPath γ) = 0 →
        ∃ v, singularCoboundary ℂ M ℂ 0 v = η := by
  let deg : Path x x → ℤ := fun γ => Multiplicative.toAdd
    (E (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))
  have hadd : ∀ γ δ, deg (γ.trans δ) = deg δ + deg γ := fun γ δ => by
    simp only [deg, ← toAdd_mul, ← map_mul]
    rfl
  obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (E.symm (Multiplicative.ofAdd 1))
  obtain ⟨γ₁, hγ₁⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p)
  have h₁ : deg γ₁ = 1 := by
    simp only [deg, hγ₁]
    exact (congrArg (fun q => Multiplicative.toAdd (E q)) hp).trans (by simp)
  obtain ⟨γ, hγ, hdeg⟩ : ∃ γ, b (ofPath γ) ≠ 1 ∧ deg γ ≠ 0 := by
    obtain ⟨γ₀, h₀⟩ := hne
    by_cases hd : deg γ₀ = 0
    · by_cases h : b (ofPath γ₁) = 1
      · exact ⟨γ₁.trans γ₀, by rwa [(isCocycle_of_isGroupCocycle hb).ofPath_trans, h, one_mul],
          by rw [hadd, hd, h₁]; decide⟩
      · exact ⟨γ₁, h, by rw [h₁]; decide⟩
    · exact ⟨γ₀, h₀, hd⟩
  refine ⟨γ, hγ, fun η hη hηγ => ?_⟩
  let φ : SingularCochain.oneCocycles M ℂ := ⟨η, fun s => by
    have h := congrFun hη s
    rw [singularCoboundary_apply, Fin.sum_univ_three] at h
    simpa [sub_eq_add_neg] using h⟩
  let g : Abelianization (FundamentalGroup M x) →* Multiplicative ℂ :=
    Abelianization.lift (SingularCochain.loopHom x φ).toMultiplicativeRight
  let f : ℤ →+ ℂ := AddMonoidHom.mk'
    (fun n => Multiplicative.toAdd (g (E.symm (Multiplicative.ofAdd n))))
    fun m n => by simp [ofAdd_add]
  have hval : ∀ δ : Path x x, η (ofPath δ) = deg δ • f 1 := fun δ => by
    rw [← map_zsmul f, smul_eq_mul, mul_one]
    change _ = Multiplicative.toAdd (g (E.symm (E _)))
    rw [E.symm_apply_apply]
    rfl
  have hf : f 1 = 0 := by
    have h := hval γ
    rw [hηγ, eq_comm, smul_eq_zero] at h
    exact h.resolve_left hdeg
  obtain ⟨ψ, hψ⟩ := SingularCochain.mem_oneCoboundaries_of_loopHom_eq_zero x φ <|
    AddMonoidHom.ext fun q => by
      obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath q.toMul)
      have h := hval δ
      rw [hf, smul_zero] at h
      change SingularCochain.pathValue φ (FundamentalGroup.toPath q.toMul) = 0
      rw [← hδ]
      exact h
  exact ⟨ψ, funext fun e => by
    rw [singularCoboundary_apply, Fin.sum_univ_two]
    simpa [sub_eq_add_neg] using (hψ e).symm⟩

variable {i : C(M, W)} {a : singularCochain W Γ 1}
variable [PathConnectedSpace M] [PathConnectedSpace W]

/-- A cocycle trivial on the loops of the boundary of an `H₁`-bordism has, on loops at its points,
values in every term of the derived series, as abelian characters are seen on the boundary. -/
theorem loopValue_mem_derivedSeries (hi : IsH1Bordism i) (ha : IsGroupCocycle a) (x : M)
    (h : (Rank.Linking.cocycleHom ha (i x)).comp (FundamentalGroup.map i x) = 1) (k : ℕ)
    (g : FundamentalGroup W (i x)) : Rank.Linking.cocycleHom ha (i x) g ∈ derivedSeries Γ k := by
  induction k generalizing g with
  | zero => simp
  | succ k IH =>
    let χ : FundamentalGroup W (i x) →* Abelianization (derivedSeries Γ k) :=
      Abelianization.of.comp ((Rank.Linking.cocycleHom ha (i x)).codRestrict _ IH)
    have h0 := Rank.eq_one_of_comp_map_eq_one i hi.2.2.2.2.2 x χ <| MonoidHom.ext fun p => by
      have hp : (Rank.Linking.cocycleHom ha (i x)).codRestrict _ IH (FundamentalGroup.map i x p) =
          1 := Subtype.ext (DFunLike.congr_fun h p)
      exact (congrArg Abelianization.of hp).trans (map_one _)
    rw [derivedSeries_succ, ← Subgroup.map_subtype_commutator]
    refine ⟨⟨_, IH g⟩, ?_, rfl⟩
    rw [← Abelianization.ker_of]
    exact DFunLike.congr_fun h0 g

/-- **A cocycle with values in a solvable group which is not trivial on the loops of an `H₁`-bordism
is not trivial on those of its boundary.** -/
theorem exists_loop_ne_one (hi : IsH1Bordism i) (ha : IsGroupCocycle a) {k : ℕ}
    (hk : derivedSeries Γ k = ⊥) {y : W} (γ : Path y y) (hγ : a (ofPath γ) ≠ 1) (x : M) :
    ∃ δ : Path x x, pullCochain i a (ofPath δ) ≠ 1 := by
  by_contra h
  push Not at h
  have hc := isCocycle_of_isGroupCocycle ha
  let p := PathConnectedSpace.somePath (i x) y
  have h1 := loopValue_mem_derivedSeries hi ha x (MonoidHom.ext fun g => by
    rw [MonoidHom.comp_apply, ← Rank.loopValue_pullCochain ha i x g]
    induction g using Quotient.inductionOn with
    | _ δ => exact inv_eq_one.2 (h δ)) k
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.trans γ).trans p.symm)))
  rw [hk, Subgroup.mem_bot, Rank.Linking.cocycleHom_mk, inv_eq_one, hc.ofPath_trans,
    hc.ofPath_trans, hc.ofPath_symm, mul_inv_eq_one, mul_eq_left] at h1
  exact hγ h1

variable [NoZeroDivisors (MonoidAlgebra ℂ Γ)]

omit [PathConnectedSpace M] [PathConnectedSpace W] in
/-- A twisted `2`-cocycle on a cycle with torsion first cohomology and non-degeneracy is, up to a
nonzero factor, a coboundary. -/
theorem exists_mul_eq_coboundary_two {b : singularCochain M Γ 1} (hb : IsGroupCocycle b)
    {zM : singularChain M 3} (hz : singularChainBoundary M 3 zM = 0)
    (h1 : ∀ η : singularCochain M (MonoidAlgebra ℂ Γ) 1, equivariantCoboundary b η = 0 →
      ∃ s : MonoidAlgebra ℂ Γ, s ≠ 0 ∧ ∃ v, equivariantCoboundary b v = op s • η)
    (hM : IsSeamNondegenerate b zM) {y : singularCochain M (MonoidAlgebra ℂ Γ) 2}
    (hy : equivariantCoboundary b y = 0) :
    ∃ t : MonoidAlgebra ℂ Γ, t ≠ 0 ∧ ∃ v, equivariantCoboundary b v = op t • y := by
  refine hM y hy fun η hη => ?_
  obtain ⟨s, hs, v, hv⟩ := h1 η hη
  have h := cupValue_singularChainBoundary hb 0 2 zM v y
  have h0 : cupValue b 0 2 2 (0 : singularChain M 2) v y = 0 := by simp [cupValue_apply]
  rw [hv, hy, hz, h0, map_zero, smul_zero, add_zero, cupValue_smul_left, unop_op] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (adjointElement_eq_zero.not.2 hs)

omit [PathConnectedSpace W] in
/-- The pull back of a cocycle to the boundary of an `H₁`-bordism has torsion first cohomology, if
that boundary has infinite cyclic first homology. -/
theorem exists_mul_eq_coboundary_one_boundary {x : M}
    (E : Abelianization (FundamentalGroup M x) ≃* Multiplicative ℤ)
    (hi : IsH1Bordism i) (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a) {k : ℕ}
    (hk : derivedSeries Γ k = ⊥) {y : W} (γ : Path y y) (hγ : a (ofPath γ) ≠ 1)
    {η : singularCochain M (MonoidAlgebra ℂ Γ) 1}
    (hη : equivariantCoboundary (pullCochain i a) η = 0) :
    ∃ s : MonoidAlgebra ℂ Γ, s ≠ 0 ∧ ∃ v, equivariantCoboundary (pullCochain i a) v = op s • η := by
  have hW := hi.1.1
  have := hi.1.2.1
  have := hi.2.1
  have := hW.t2Space
  have := hW.pathConnectedSpace
  have hM : IsTopologicalManifold 3 M := (hW.boundary (n := 3)).1.of_homeomorph
    (hi.2.2.1.toHomeomorph.trans (Homeomorph.setCongr hi.2.2.2.1)).symm
  have := compactSpace_of_range_eq_boundary (n := 3) hW hi.2.2.1 hi.2.2.2.1
  have := hi.2.2.1.t2Space
  have := hM.1
  let _ := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨δ, hδ, hdet⟩ := exists_detecting_loop E (isGroupCocycle_pullCochain ha i)
    (exists_loop_ne_one hi ha hk γ hγ x)
  exact exists_mul_eq_coboundary_one hM hΓ (isGroupCocycle_pullCochain ha i) δ hδ hdet hη

omit [PathConnectedSpace W] in
/-- **Absolute cocycles of an `H₁`-bordism are relative up to torsion**, if its boundary has infinite
cyclic first homology. -/
theorem exists_relative_cocycle {x₀ : M}
    (E : Abelianization (FundamentalGroup M x₀) ≃* Multiplicative ℤ)
    (hi : IsH1Bordism i) (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a) {k : ℕ}
    (hk : derivedSeries Γ k = ⊥) {w : W} (γ : Path w w) (hγ : a (ofPath γ) ≠ 1)
    {zM : singularChain M 3} (hz : singularChainBoundary M 3 zM = 0)
    (hM : IsSeamNondegenerate (pullCochain i a) zM)
    {y : singularCochain W (MonoidAlgebra ℂ Γ) 2} (hy : equivariantCoboundary a y = 0) :
    ∃ t : MonoidAlgebra ℂ Γ, t ≠ 0 ∧ ∃ x ∈ equivariantCocycles a (boundary 4 W),
      ∃ v, equivariantCoboundary a v = x - op t • y := by
  have hy' : equivariantCoboundary (pullCochain i a) (pullCochain i y) = 0 := by
    rw [equivariantCoboundary_pullCochain, hy]
    rfl
  obtain ⟨t, ht, v, hv⟩ := exists_mul_eq_coboundary_two (isGroupCocycle_pullCochain ha i) hz
    (fun _ => exists_mul_eq_coboundary_one_boundary E hi hΓ ha hk γ hγ) hM hy'
  refine ⟨t, ht, twistedCoboundary a 1 (-extendCochain i v) + op t • y, ⟨?_, ?_⟩,
    -extendCochain i v, by simp⟩
  · rw [← hi.2.2.2.1, mem_vanishingCochains_range_iff hi.2.2.1, map_neg, twistedCoboundary_apply]
    show -pullCochain i (equivariantCoboundary a (extendCochain i v)) + op t • pullCochain i y = 0
    rw [← equivariantCoboundary_pullCochain, pullCochain_extendCochain hi.2.2.1, hv,
      neg_add_cancel]
  · show twistedCoboundary a 2 (twistedCoboundary a 1 _ + _) = 0
    rw [map_add, map_smul, twistedCoboundary_apply, twistedCoboundary_apply,
      twistedCoboundary_apply, twistedCoboundary_twistedCoboundary ha, hy, smul_zero, add_zero]

end FarTopology.Rho
