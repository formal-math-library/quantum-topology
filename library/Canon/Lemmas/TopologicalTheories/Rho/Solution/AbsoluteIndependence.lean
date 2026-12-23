/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.TopologicalTheories.Rho.Solution.Fractions
import Canon.Lemmas.TopologicalTheories.Rho.Solution.NerveMatrices
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.SmallCochains
import Canon.Lemmas.TopologicalFour.LTwoSignature.PolyTorsionFree

/-!
# Independence on the absolute cocycles

Let relative twisted cocycles of a compact four-manifold with vanishing third complex cohomology
have, after augmentation, duals for the cup product on a chain. Then no nonzero combination of the
rows of their intersection numbers vanishes on all absolute cocycles, over a poly-torsion-free
abelian group.

## Main results

* `FarTopology.Rho.lift_cupValue`: the augmentation of an intersection number.
* `FarTopology.Rho.eq_zero_of_forall_cupValue_eq_zero`: the independence.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing Matrix MulOpposite
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open TopologicalFour.LTwo
open Finsupp (linearCombination)

noncomputable section

namespace FarTopology.Rho

variable {Γ : Type} [Group Γ]

/-- The augmentation of the conjugate is the conjugate of the augmentation. -/
theorem lift_adjointElement (r : MonoidAlgebra ℂ Γ) :
    MonoidAlgebra.lift ℂ ℂ Γ 1 (adjointElement r) =
      starRingEnd ℂ (MonoidAlgebra.lift ℂ ℂ Γ 1 r) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [adjointElement_add, hx, hy]
  | single g c => simp [adjointElement_single]

/-- The augmentation of a cochain with values in the group algebra. -/
abbrev augmentCochain {X : Type} [TopologicalSpace X] {q : ℕ}
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) q) : singularCochain X ℂ q :=
  fun σ => MonoidAlgebra.lift ℂ ℂ Γ 1 (φ σ)

/-- The augmentation commutes with the coboundary. -/
theorem singularCoboundary_augmentCochain {X : Type} [TopologicalSpace X] {q : ℕ}
    (a : singularCochain X Γ 1) (φ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    singularCoboundary ℂ X ℂ q (augmentCochain φ) =
      augmentCochain (equivariantCoboundary a φ) := by
  funext σ
  simp [augmentCochain, equivariantCoboundary, singularCoboundary_apply, Fin.sum_univ_succ]

/-- The augmentation of an intersection number is the value of a cup product. -/
theorem lift_cupValue {X : Type} [TopologicalSpace X] {a : singularCochain X Γ 1} {p q n : ℕ}
    (c : singularChain X n) (φ : singularCochain X (MonoidAlgebra ℂ Γ) p)
    (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    MonoidAlgebra.lift ℂ ℂ Γ 1 (cupValue a p q n c φ ψ) =
      linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) p q n
        (fun σ => starRingEnd ℂ (augmentCochain φ σ)) (augmentCochain ψ)) c := by
  rw [cupValue_apply, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    map_finsuppSum]
  refine Finsupp.sum_congr fun σ _ => ?_
  rw [map_zsmul]
  simp [twistedCup, cochainCupAux_apply, lift_adjointElement]

variable {X : Type} [MetricSpace X] [CompactSpace X] {a : singularCochain X Γ 1} {S : Set X}

/-- **Independence on absolute cocycles.** -/
theorem eq_zero_of_forall_cupValue_eq_zero (hX : IsTopologicalManifold 4 X)
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a) {z : singularChain X 4}
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3) {k : ℕ}
    (x : Fin k → equivariantCocycles a S) {ψ : Fin k → singularCochain X ℂ 2}
    (hψ : ∀ l, singularCoboundary ℂ X ℂ 2 (ψ l) = 0)
    (hpair : ∀ j l, linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) 2 2 4
      (fun σ => starRingEnd ℂ (augmentCochain (x j).1 σ)) (ψ l)) z = if j = l then 1 else 0)
    (hthree : ∀ φ : singularCochain X ℂ 3, singularCoboundary ℂ X ℂ 3 φ = 0 →
      ∃ u, singularCoboundary ℂ X ℂ 2 u = φ)
    {r : Fin k → MonoidAlgebra ℂ Γ}
    (hr : ∀ y, equivariantCoboundary a y = 0 → ∑ j, r j * cupValue a 2 2 4 z (x j).1 y = 0) :
    r = 0 := by
  classical
  cases isEmpty_or_nonempty X with
  | inl hE =>
    have h0 : z = 0 := Finsupp.ext fun σ =>
      isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))
    exact funext fun j => by simpa [h0] using hpair j j
  | inr hne =>
  have ha' := isCocycle_of_isGroupCocycle ha
  obtain ⟨ρ, hρ, c, hc, hac⟩ := exists_pairCocycle hX ha'
  obtain ⟨N⟩ := exists_nerve hX (show 0 < ρ / 12 by positivity)
  have hε : 0 < ρ / 12 := by positivity
  have hρ12 : 12 * (ρ / 12) ≤ ρ := by linarith
  have hρ8 : 8 * (ρ / 12) ≤ ρ := by linarith
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  obtain ⟨K, _, f, hf, hden⟩ := exists_fractions ℂ hΓ
  set ε' := MonoidAlgebra.lift ℂ ℂ Γ 1
  set act := groupAlgebraAct Γ
  let act₁ : Γ →* AddMonoid.End ℂ := 1
  have hcob : ∀ {m : ℕ} (φ : singularCochain X ℂ m),
      Twisted.cobdry act₁ a φ = singularCoboundary ℂ X ℂ m φ := fun φ =>
    cobdry_one_eq_singularCoboundary _ a φ
  let D₁ := cobdryMatrix N 2 c
  let E := roundTripMatrix N 2 c
  let L : Fin k → (N.Tuple 2 → MonoidAlgebra ℂ Γ) →ₗ[(MonoidAlgebra ℂ Γ)ᵐᵒᵖ] MonoidAlgebra ℂ Γ :=
    fun j => cupValue a 2 2 4 z (x j).1 ∘ₗ extendLinearMap N 2 c a
  let Λ₀ : Matrix (Fin k) (N.Tuple 2) (MonoidAlgebra ℂ Γ) :=
    Matrix.of fun j t => L j (Pi.single t 1)
  have hΛ₀ : ∀ v j, (Λ₀ *ᵥ v) j = cupValue a 2 2 4 z (x j).1 (N.extendCochain act c a v) :=
    fun v j => (linearMap_apply_eq_dotProduct (L j) v).symm
  -- Stokes
  have hΛD : Λ₀ * cobdryMatrix N 1 c = 0 := Matrix.ext_of_mulVec_single fun t => funext fun j => by
    rw [← Matrix.mulVec_mulVec, cobdryMatrix_mulVec, Matrix.zero_mulVec, hΛ₀,
      ← N.cobdry_extendCochain hε hρ8 hc hac ha', ← equivariantCoboundary_eq_cobdry ha,
      cupValue_coboundary_eq_zero ha hz (x j).2]
    rfl
  let b : Matrix (Fin k) (N.Tuple 3) (MonoidAlgebra ℂ Γ) := Λ₀ * homotopyMatrix N 2 c
  have hΛE : Λ₀ * E * E = Λ₀ * E + b * D₁ := by
    rw [Matrix.mul_assoc, roundTripMatrix_mul_self N 1 hε hρ12 hc, Matrix.mul_add, Matrix.mul_add,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc Λ₀ (cobdryMatrix N 1 c), hΛD, Matrix.zero_mul,
      add_zero]
  -- the augmented functionals
  have haugL : ∀ v j, ((Λ₀.map ε') *ᵥ v) j = linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℂ ℂ) 2 2 4
        (fun σ => starRingEnd ℂ (augmentCochain (x j).1 σ)) (N.extendCochain act₁ c a v)) z := by
    intro v j
    let v' : N.Tuple 2 → MonoidAlgebra ℂ Γ := fun t => algebraMap ℂ _ (v t)
    have hv : ε' ∘ v' = v := funext fun t => ε'.commutes (v t)
    have h1 : ((Λ₀.map ε') *ᵥ v) j = ε' ((Λ₀ *ᵥ v') j) := by
      simp [Matrix.mulVec, dotProduct, v', ε']
    rw [h1, hΛ₀, lift_cupValue]
    have h2 := map_extendCochain N 2 (c := c) (act := act) (act' := act₁) ε'.toAddMonoidHom
      lift_one_groupAlgebraAct a v'
    rw [show (ε'.toAddMonoidHom : MonoidAlgebra ℂ Γ → ℂ) ∘ v' = v from hv] at h2
    rw [← h2]
    rfl
  have hx : ∀ j, singularCoboundary ℂ X ℂ 2
      (fun σ => starRingEnd ℂ (augmentCochain (x j).1 σ)) = 0 := fun j => by
    funext σ
    have h := congrArg (starRingEnd ℂ) (congrFun (singularCoboundary_augmentCochain a (x j).1) σ)
    rw [(x j).2.2] at h
    simpa [augmentCochain, singularCoboundary_apply] using h
  have hxS : ∀ j, IsVanishingOn (fun σ => starRingEnd ℂ (augmentCochain (x j).1 σ)) S :=
    fun j σ hσ => by simp [augmentCochain, mem_relativeCochains_iff_forall.1 (x j).2.1 σ hσ]
  refine eq_zero_of_vanish_on_cocycles (augmentationInjective_of_isPolyTorsionFreeAbelian ℂ hΓ)
    (hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ) hf hden (D₁ := D₁)
    (D₂ := cobdryMatrix N 3 c) (E := E) (E₁ := roundTripMatrix N 3 c) (Λ := Λ₀ * E) (b := b)
    (cobdryMatrix_mul_self N 2 hε hρ12 hc) (roundTripMatrix_mul_cobdryMatrix N 2 hε hρ12 hc) hΛE
    (fun w c' hwc => ?_) (c := r) fun v hv => ?_
  -- the duals separate the augmented rows
  · suffices hc0 : c' = 0 by
      refine ⟨hc0, ?_⟩
      -- the augmented third cohomology vanishes
      obtain ⟨u, hu⟩ := exists_vecMul_eq_of_forall ((cobdryMatrix N 3 c).map ε')
        (w ᵥ* (roundTripMatrix N 3 c).map ε') fun y hy => by
          rw [map_cobdryMatrix_mulVec] at hy
          obtain ⟨u, hu⟩ := hthree (N.extendCochain act₁ c a y) (by
            rw [← hcob, N.cobdry_extendCochain hε hρ8 hc hac ha', hy]
            exact funext fun σ => by simp [Nerve.extendCochain, Twisted.smallCochain,
              pullback_zero_cochain, Twisted.ev, Finsupp.linearCombination_apply])
          rw [← dotProduct_mulVec, map_roundTripMatrix_mulVec N 3 hε hρ12 hc hac ha', ← hu, ← hcob,
            N.restrictCochain_cobdry hε hρ8 hc hac ha', ← map_cobdryMatrix_mulVec,
            dotProduct_mulVec,
            hwc, hc0, zero_vecMul, zero_dotProduct]
      exact ⟨u, hu.symm⟩
    refine funext fun l => ?_
    let y := N.restrictCochain act₁ c (ψ l)
    obtain ⟨u₁, hu₁⟩ := N.exists_extendCochain_restrictCochain (act := act₁) (n := 1) hε hρ8 hc hac
      ha' (φ := ψ l) (by rw [hcob, hψ])
    rw [hcob] at hu₁
    have hy : D₁.map ε' *ᵥ y = 0 := by
      rw [map_cobdryMatrix_mulVec, ← N.restrictCochain_cobdry hε hρ8 hc hac ha', hcob, hψ]
      exact pullback_zero_cochain _ _ _
    have hext : singularCoboundary ℂ X ℂ 2 (N.extendCochain act₁ c a y) = 0 := by
      rw [hu₁, map_add, hψ, singularCoboundary_singularCoboundary, add_zero]
    obtain ⟨u₂, hu₂⟩ := N.exists_extendCochain_restrictCochain (act := act₁) (n := 1) hε hρ8 hc hac
      ha' (φ := N.extendCochain act₁ c a y) (by rw [hcob, hext])
    rw [hcob] at hu₂
    have h : (w ᵥ* D₁.map ε') ⬝ᵥ y = (c' ᵥ* (Λ₀ * E).map ε') ⬝ᵥ y := by rw [hwc]
    rw [← dotProduct_mulVec, ← dotProduct_mulVec, hy, dotProduct_zero] at h
    have hval : ∀ j, ((Λ₀ * E).map ε' *ᵥ y) j = if j = l then 1 else 0 := by
      intro j
      rw [Matrix.map_mul, ← Matrix.mulVec_mulVec,
        map_roundTripMatrix_mulVec N 2 hε hρ12 hc hac ha', haugL, hu₂, hu₁, map_add, map_add,
        linearCombination_add_cochain, linearCombination_add_cochain, hpair]
      suffices h0 : ∀ u : singularCochain X ℂ 1, linearCombination ℤ
          (cochainCupAux (LinearMap.mul ℂ ℂ) 2 2 4
            (fun σ => starRingEnd ℂ (augmentCochain (x j).1 σ))
            (singularCoboundary ℂ X ℂ 1 u)) z = 0 by
        rw [h0, h0, add_zero, add_zero]
      intro u
      have h1 := linearCombination_cochainCupAux_boundary (R := ℂ) (LinearMap.mul ℂ ℂ)
        (show 4 = 2 + 1 + 1 by norm_num) (fun σ => starRingEnd ℂ (augmentCochain (x j).1 σ)) u z
      rw [hx, ((hxS j).cochainCupAux_left (LinearMap.mul ℂ ℂ) 1 3 u).linearCombination_eq_zero hz]
        at h1
      have h00 : (cochainCupAux (LinearMap.mul ℂ ℂ) (2 + 1) 1 4
          (0 : singularCochain X ℂ (2 + 1)) u : singularCochain X ℂ 4) = 0 := by
        funext σ
        simp
      rw [h00] at h1
      simpa [linearCombination_zero_cochain] using h1.symm
    rw [funext hval] at h
    simpa [dotProduct] using h.symm
  · rw [← dotProduct_mulVec, ← Matrix.mulVec_mulVec]
    simp only [dotProduct, hΛ₀]
    refine hr _ ?_
    rw [equivariantCoboundary_eq_cobdry ha, N.cobdry_extendCochain hε hρ8 hc hac ha',
      ← cobdryMatrix_mulVec, Matrix.mulVec_mulVec,
      ← roundTripMatrix_mul_cobdryMatrix N 2 hε hρ12 hc,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    funext σ
    simp [Nerve.extendCochain, Twisted.smallCochain, pullback_zero_cochain, Twisted.ev,
      Finsupp.linearCombination_apply]

end FarTopology.Rho

end
