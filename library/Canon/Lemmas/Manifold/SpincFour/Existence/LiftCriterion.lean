/-
The criterion for a mod two cocycle on nearby tuples to lift to an integral one.
-/
import Canon.Bordism.Lagrangian
import Canon.Lemmas.AlgebraicTopology.CochainCupComm
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.Manifold.SpincFour.Existence.SmallTuples
import Canon.Lemmas.SingularCohomology.FreeRank
import Canon.Lemmas.MixedLemmas.Duality.Closed
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Data.ZMod.Basic

/-!
# Integral lifts of mod two cocycles

On a closed oriented four-manifold a mod two cocycle of degree two lifts to an integral one when
its products with the torsion classes have even values on the fundamental cycle: the Bockstein
`z` has a cap product with the fundamental cycle which every character of the first homology
kills, so it is a boundary and `z` is a coboundary by duality.  The criterion is stated for
cochains on nearby tuples of a retract.

## Main results

* `BordismB.ClosedOrientedManifold.mem_coboundaries_of_forall_even`: the singular criterion.
* `BordismB.ClosedOrientedManifold.exists_int_cocycle_lift`: the criterion on nearby tuples.
-/

open AlgebraicTopology CechDeRham
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.ClosedOrientedManifold

variable {M : ClosedOrientedManifold (2 + 2)}

/-- A cocycle has the same value on two fundamental cycles. -/
theorem linearCombination_eq_of_isFundamentalCycle {A : Type*} [CommRing A]
    {φ : singularCochain M.carrier A (2 + 2)}
    (hφ : φ ∈ singularCocyclesB A M.carrier A (2 + 2)) {μ ν : singularChain M.carrier (2 + 2)}
    (hμ : Manifold.IsFundamentalCycle M.orientation μ)
    (hν : Manifold.IsFundamentalCycle M.orientation ν) :
    Finsupp.linearCombination ℤ φ μ = Finsupp.linearCombination ℤ φ ν := by
  obtain ⟨a, ha⟩ := M.exists_boundary_eq_sub hμ hν
  have h0 := linearCombination_singularCoboundary_eq (R := A) (2 + 2) φ a
  rw [mem_singularCocycles_iff.1 hφ, Finsupp.linearCombination_zero, LinearMap.zero_apply, ha,
    map_sub] at h0
  exact (sub_eq_zero.1 h0.symm).symm

/-- **The singular criterion**: if the coboundary of `e` is twice `z` and every product of `e`
with a torsion cocycle has an even value on a fundamental cycle, then `z` is a coboundary. -/
theorem mem_coboundaries_of_forall_even {μ : singularChain M.carrier (2 + 2)}
    (hμ : Manifold.IsFundamentalCycle M.orientation μ) {e : singularCochain M.carrier ℤ 2}
    {z : singularCochain M.carrier ℤ 3}
    (hez : singularCoboundary ℤ M.carrier ℤ 2 e = (2 : ℤ) • z)
    (h : ∀ t ∈ singularCocyclesB ℤ M.carrier ℤ 2,
      (∃ m : ℤ, m ≠ 0 ∧ m • t ∈ singularCoboundariesB ℤ M.carrier ℤ 2) →
        Even (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 t e) μ)) :
    z ∈ singularCoboundariesB ℤ M.carrier ℤ 3 := by
  have hμ0 := Manifold.IsFundamentalCycle.boundary_eq_zero hμ
  have hzc : z ∈ singularCocyclesB ℤ M.carrier ℤ 3 := by
    refine mem_singularCocycles_iff.2 (funext fun τ => ?_)
    have h2 := congrFun (congrArg (singularCoboundary ℤ M.carrier ℤ 3) hez) τ
    rw [singularCoboundary_sq_apply, map_zsmul, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h2
    simpa using h2.symm
  by_contra hne
  set γ := capChain 1 3 (2 + 2) z μ with hγ
  set B : Submodule ℤ (singularChain M.carrier 1) :=
    LinearMap.range (singularChainBoundary M.carrier 2) with hB
  have hγB : γ ∉ B := fun ⟨a, ha⟩ => hne (mem_singularCoboundaries_succ_iff.2
    (MixedLemmas.Duality.exists_singularCoboundary_eq hμ (p := 1) (q := 2) rfl
      (mem_singularCocycles_iff.1 hzc) ha))
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := Submodule.Quotient.mk (p := B) γ)
    fun h0 => hγB ((Submodule.Quotient.mk_eq_zero _).1 h0)
  choose θ hθ using fun σ => QuotientAddGroup.mk_surjective
    (χ (Submodule.Quotient.mk (p := B)
      (Finsupp.single σ 1)))
  -- the rational cochain lifts the character
  have hθd : ∀ d, ((Finsupp.linearCombination ℤ θ d : ℚ) : AddCircle (1 : ℚ)) =
      χ (Submodule.Quotient.mk (p := B) d) := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add c₁ c₂ h₁ h₂ =>
      rw [map_add, AddCircle.coe_add, h₁, h₂, Submodule.Quotient.mk_add, map_add]
    | single σ a =>
      rw [Finsupp.linearCombination_single, AddCircle.coe_zsmul,
        show ((θ σ : ℚ) : AddCircle (1 : ℚ)) = _ from hθ σ, ← map_zsmul, ← Submodule.Quotient.mk_smul,
        Finsupp.smul_single_one]
  have hint : ∀ τ, ∃ i : ℤ, (i : ℚ) = singularCoboundary ℤ M.carrier ℚ 1 θ τ := by
    intro τ
    rw [singularCoboundary_apply_eq_linearCombination]
    obtain ⟨i, hi⟩ := AddCircle.coe_eq_zero_iff (1 : ℚ) |>.1 ((hθd _).trans (by
      rw [(Submodule.Quotient.mk_eq_zero B).2 ⟨Finsupp.single τ 1, rfl⟩, map_zero]))
    exact ⟨i, by rw [← hi, zsmul_eq_mul, mul_one]⟩
  choose t ht using hint
  have htθ : (Int.castAddHom ℚ ∘ t : singularCochain M.carrier ℚ 2) =
      singularCoboundary ℤ M.carrier ℚ 1 θ := funext ht
  have htc : t ∈ singularCocyclesB ℤ M.carrier ℤ 2 := by
    refine mem_singularCocycles_iff.2 (funext fun τ => Int.cast_injective (α := ℚ) ?_)
    have h1 := congrFun (singularCoboundary_comp_addMonoidHom_ringChange ℤ ℤ (Int.castAddHom ℚ) t) τ
    rw [htθ, singularCoboundary_sq_apply] at h1
    simpa using h1.symm
  -- it vanishes on the cycles, so it is torsion
  have htor : ∃ m : ℤ, m ≠ 0 ∧ m • t ∈ singularCoboundariesB ℤ M.carrier ℤ 2 := by
    obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 (2 + 2)) M.carrier
    obtain ⟨m, hm, hmt⟩ := exists_zsmul_eq_zero_of_kronecker_eq_zero (n := 1) (hN.1 1)
      (c := Submodule.Quotient.mk ⟨t, htc⟩) (by
        refine LinearMap.ext fun y => ?_
        obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ 2 y
        rw [cycleClass_of_isCycle ℤ 2 x hx]
        refine (singularCohomologyB.kronecker_mk_homologyπ ℤ ⟨t, htc⟩ _).trans ?_
        refine (congrArg (singularChainEval ℤ 2 t) (iCycles_moduleCatCyclesIso_inv ℤ 2 x hx)).trans ?_
        refine ((congrArg (singularChainEval ℤ 2 t) (LinearEquiv.symm_apply_apply
          (singularChainLinearEquivFinsupp ℤ M.carrier 2) x).symm).trans
            (singularChainEval_symm_apply _ _)).trans ?_
        refine Int.cast_injective (α := ℚ) ((linearCombination_comp_addMonoidHom
          (Int.castAddHom ℚ) t _).symm.trans ?_)
        rw [htθ, linearCombination_singularCoboundary_eq,
          singularChainBoundary_eq_zero_of_isCycle x hx, map_zero]
        exact (Int.cast_zero (R := ℚ)).symm)
    refine ⟨m, hm, ?_⟩
    rw [← singularCohomologyB.mk_zsmul, singularCohomologyB.mk_eq_zero_iff] at hmt
    exact hmt
  -- its product with `e` is twice the value of `θ` on the cap product
  set eq : singularCochain M.carrier ℚ 2 := Int.castAddHom ℚ ∘ e with heq
  have hcup : (Int.castAddHom ℚ ∘ cochainCup (LinearMap.mul ℤ ℤ) 2 2 t e :
      singularCochain M.carrier ℚ (2 + 2)) =
      cochainCupAux (LinearMap.mul ℤ ℚ) 2 2 (1 + 2 + 1) (singularCoboundary ℤ M.carrier ℚ 1 θ) eq := by
    rw [← htθ]
    funext s
    simp only [heq, cochainCupAux_apply, Function.comp_apply, LinearMap.mul_apply']
    exact Int.cast_mul _ _
  have hde : singularCoboundary ℤ M.carrier ℚ 2 eq =
      (2 : ℤ) • (Int.castAddHom ℚ ∘ z : singularCochain M.carrier ℚ 3) := by
    rw [heq, singularCoboundary_comp_addMonoidHom_ringChange ℤ ℤ, hez]
    funext s
    simp
  have hcap : Finsupp.linearCombination ℤ θ γ = Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℤ ℚ) 1 3 (2 + 2) θ (Int.castAddHom ℚ ∘ z)) μ := by
    rw [hγ, linearCombination_capChain]
    congr 2
    funext s
    simp [cochainCupAux_apply, mul_comm]
  have hval : (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 t e) μ : ℚ) =
      2 * Finsupp.linearCombination ℤ θ γ := by
    have hl := singularCoboundary_cochainCupAux (R := ℤ) (LinearMap.mul ℤ ℚ) 1 2 θ eq
    rw [hde] at hl
    refine (linearCombination_comp_addMonoidHom (Int.castAddHom ℚ) _ μ).symm.trans ?_
    rw [hcup, eq_sub_of_add_eq hl.symm, linearCombination_sub_fun, linearCombination_zsmul_fun,
      linearCombination_singularCoboundary_eq, hμ0, map_zero, zero_sub, pow_one, neg_one_smul,
      neg_neg, map_smul, linearCombination_zsmul_fun, ← hcap, zsmul_eq_mul, Int.cast_ofNat]
  obtain ⟨r, hr⟩ := h t htc htor
  refine hχ (((hθd γ).symm).trans ?_)
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨r, ?_⟩
  rw [hr, Int.cast_add, ← two_mul] at hval
  rw [zsmul_eq_mul, mul_one]
  linarith

/-- **The lifting criterion on nearby tuples**: a mod two cocycle on nearby tuples whose products
with the torsion integral ones have zero value on fine fundamental cycles is on finer tuples the
reduction of an integral cocycle. -/
theorem exists_int_cocycle_lift (R : Retract (2 + 2) M.carrier) {δ : ℝ} (hδ : 0 < δ)
    (ε : (Fin 3 → M.carrier) → ZMod 2) (hε : ∀ v, R.Near δ v → coboundary ε v = 0)
    (h : ∀ δ', 0 < δ' → δ' ≤ δ → ∀ x : (Fin 3 → M.carrier) → ℤ,
      (∀ v, R.Near δ' v → coboundary x v = 0) →
        (∃ m : ℤ, m ≠ 0 ∧ ∃ y : (Fin 2 → M.carrier) → ℤ,
          ∀ v, R.Near δ' v → m * x v = coboundary y v) →
        ∃ δ'', 0 < δ'' ∧ δ'' ≤ δ' ∧ ∀ z : singularChain M.carrier (2 + 2),
          Manifold.IsFundamentalCycle M.orientation z →
            (∀ σ ∈ z.support, R.IsSmallSimplex δ'' σ) →
              Finsupp.linearCombination ℤ
                (toSingular (k := 4) (cupTwo ε fun v => (x v : ZMod 2))) z = 0) :
    ∃ δ', 0 < δ' ∧ δ' ≤ δ ∧ ∃ n : (Fin 3 → M.carrier) → ℤ,
      (∀ v, R.Near δ' v → coboundary n v = 0) ∧
        ∀ v, R.Near δ' v → (n v : ZMod 2) = ε v := by
  set δ₀ := min δ R.radius with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min hδ R.radius_pos
  obtain ⟨e₂, he₂, hea⟩ := R.exists_cocycle_eq_toSingular hδ₀pos ε
    fun v hv => hε v (hv.mono (min_le_left _ _))
  set e : singularCochain M.carrier ℤ 2 := fun σ => ((e₂ σ).val : ℤ) with he
  have hcast : (Int.castAddHom (ZMod 2) ∘ e : singularCochain M.carrier (ZMod 2) 2) = e₂ :=
    funext fun σ => by simp [he]
  have heven : ∀ τ, ∃ i : ℤ, singularCoboundary ℤ M.carrier ℤ 2 e τ = 2 * i := fun τ => by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    have h1 := congrFun
      (singularCoboundary_comp_addMonoidHom_ringChange ℤ (ZMod 2) (Int.castAddHom (ZMod 2)) e) τ
    rw [hcast, mem_singularCocycles_iff.1 he₂] at h1
    simpa using h1.symm
  choose z hz using heven
  have hez : singularCoboundary ℤ M.carrier ℤ 2 e = (2 : ℤ) • z :=
    funext fun τ => by rw [hz]; rfl
  obtain ⟨μ, hμ⟩ := M.exists_isFundamentalCycle
  have hzb : z ∈ singularCoboundariesB ℤ M.carrier ℤ 3 := by
    refine mem_coboundaries_of_forall_even hμ hez fun t ht ⟨m, hm, hmt⟩ => ?_
    obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1 hmt
    obtain ⟨δ'', hδ'', hle, hval⟩ := h δ₀ hδ₀pos (min_le_left _ _) (R.pull t)
      (fun v hv => R.coboundary_pull_eq_zero ht (hv.mono (min_le_right _ _)))
      ⟨m, hm, R.pull ψ, fun v hv => by
        rw [Retract.coboundary_pull R ψ (hv.mono (min_le_right _ _)), hψ]; rfl⟩
    obtain ⟨μ', hμ', hs⟩ := R.exists_isFundamentalCycle_small (k := 3) hδ'' hμ
    set t₂ : singularCochain M.carrier (ZMod 2) 2 := Int.castAddHom (ZMod 2) ∘ t
    have ht₂ : t₂ ∈ singularCocyclesB (ZMod 2) M.carrier (ZMod 2) 2 := by
      refine mem_singularCocycles_iff.2 ?_
      rw [singularCoboundary_comp_addMonoidHom_ringChange ℤ (ZMod 2),
        mem_singularCocycles_iff.1 ht]
      funext s
      simp
    obtain ⟨f, hf, hfa⟩ := R.exists_cocycle_eq_toSingular hδ'' (R.pull t₂)
      fun v hv => R.coboundary_pull_eq_zero ht₂ (hv.mono (hle.trans (min_le_right _ _)))
    have hsub := R.sub_mem_coboundaries_of_eq_toSingular_pull hδ''
      (hle.trans (min_le_right _ _)) ht₂ hf hfa
    have hμ'0 := Manifold.IsFundamentalCycle.boundary_eq_zero hμ'
    have hzero : ∀ φ ∈ singularCoboundariesB (ZMod 2) M.carrier (ZMod 2) (2 + 2),
        Finsupp.linearCombination ℤ φ μ' = 0 := by
      intro φ hφ
      obtain ⟨ζ, rfl⟩ := mem_singularCoboundaries_succ_iff.1 hφ
      rw [linearCombination_singularCoboundary_eq, hμ'0, map_zero]
    have hev : Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 t₂ e₂) μ' = 0 := by
      have h1 := hzero _ (cochainCup_sub_mem_singularCoboundaries
        (LinearMap.mul (ZMod 2) (ZMod 2)) ht₂ he₂)
      have h2 := hzero _ (cochainCup_mem_singularCoboundaries_right
        (LinearMap.mul (ZMod 2) (ZMod 2)) he₂ hsub)
      rw [map_sub, linearCombination_sub_fun, sub_eq_zero] at h2
      rw [linearCombination_sub_fun, LinearMap.flip_mul, linearCombination_zsmul_fun, sub_eq_zero,
        ← h2, R.linearCombination_cupTwo (fun σ hσ => hea σ (hσ.mono hle)) hfa hs] at h1
      rw [h1, show R.pull t₂ = fun v => ((R.pull t v : ℤ) : ZMod 2) from rfl, hval μ' hμ' hs,
        smul_zero]
    rw [Int.even_iff, ← Int.dvd_iff_emod_eq_zero]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    refine (linearCombination_comp_addMonoidHom (Int.castAddHom (ZMod 2)) _ μ).symm.trans ?_
    rw [show (Int.castAddHom (ZMod 2) ∘ cochainCup (LinearMap.mul ℤ ℤ) 2 2 t e :
        singularCochain M.carrier (ZMod 2) (2 + 2)) =
        cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 t₂ e₂ from ?_,
      linearCombination_eq_of_isFundamentalCycle
        (cochainCup_mem_singularCocycles _ ht₂ he₂) hμ hμ', hev]
    rw [← hcast]
    funext s
    exact Int.cast_mul _ _
  obtain ⟨c, hc⟩ := mem_singularCoboundaries_succ_iff.1 hzb
  set w : singularCochain M.carrier ℤ 2 := e - (2 : ℤ) • c with hw
  have hwc : w ∈ singularCocyclesB ℤ M.carrier ℤ 2 := by
    rw [mem_singularCocycles_iff, hw, map_sub, map_zsmul, hc, hez, sub_self]
  obtain ⟨δ₁, hδ₁, hδ₁r, hstr⟩ := R.exists_isSmallSimplex_straight hδ₀pos
  refine ⟨min δ₁ δ₀, lt_min hδ₁ hδ₀pos, (min_le_right _ _).trans (min_le_left _ _), R.pull w,
    fun v hv => R.coboundary_pull_eq_zero hwc (hv.mono ((min_le_left _ _).trans hδ₁r)),
    fun v hv => ?_⟩
  have h1 : ((R.pull w v : ℤ) : ZMod 2) = e₂ (R.straight v) := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp [hw, Retract.pull, he, h2]
  rw [h1, hea _ (hstr 2 v (hv.mono (min_le_left _ _)))]
  exact Retract.pull_toSingular R ε (hv.mono ((min_le_left _ _).trans hδ₁r))

end BordismB.ClosedOrientedManifold

end
