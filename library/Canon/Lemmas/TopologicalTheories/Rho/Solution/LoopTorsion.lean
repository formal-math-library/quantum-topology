/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rho.Solution.Fractions
import Canon.Lemmas.TopologicalTheories.Rho.Solution.NerveMatrices
import Canon.Lemmas.TopologicalFour.LTwoSignature.Gauge
import Canon.Lemmas.TopologicalFour.LTwoSignature.PolyTorsionFree

/-!
# Twisted first cohomology detected by a loop

Let the complex first cohomology of a compact manifold be detected by one loop on which a cocycle
with values in a group `Γ` is not trivial.  Then over `Γ` the twisted first cohomology is torsion.
On the nerve the value on the loop restricts on coboundaries to the multiple of the value at the
base point by a nonzero element with augmentation zero, and semicontinuity applies.

## Main results

* `FarTopology.Rho.exists_mul_eq_coboundary_one`: every twisted `1`-cocycle is, up to a nonzero
  factor, a coboundary.
-/

open CategoryTheory Simplicial AlgebraicTopology SingularSimplex SingularSubdivision
open Matrix MulOpposite TopManifold.IsEquivariantL2Signature TopologicalFour
open TopologicalFour.LTwo TopologicalFour.InfiniteRank
open MonoidAlgebra (lift)

noncomputable section

namespace FarTopology.Rho

variable {X : Type} [MetricSpace X] {Γ : Type} [Group Γ] {ε : ℝ} (N : Nerve X ε)
  {a : singularCochain X Γ 1} {c : X → X → Γ}

/-- The value at a point of a cochain extended from the vertices of the nerve. -/
theorem extendCochain_zero_apply (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    ∃ (g : Γ) (w : N.Tuple 0), ∀ ψ : N.Tuple 0 → MonoidAlgebra ℂ Γ,
      N.extendCochain (groupAlgebraAct Γ) c a ψ σ = MonoidAlgebra.single g 1 * ψ w := by
  classical
  have hsmall : IsSmall N.cover (toMap σ) := by
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.1
      (N.cover_interior.symm.subset (Set.mem_univ (toMap σ (stdSimplex.vertex 0))))
    refine ⟨U, hU, ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [Subsingleton.elim t (stdSimplex.vertex 0)]
    exact interior_subset hxU
  let w : N.Tuple 0 := ⟨N.near ∘ toMap σ ∘ SingularSubdivision.vertices 0,
    N.isSimplex_near hsmall⟩
  refine ⟨c (Twisted.simplexPos (toMap σ)) (N.tuplePos w), w, fun ψ => ?_⟩
  have h1 : Twisted.hopOne N.cover a σ = 0 := by
    rw [← Twisted.hop_single_one, Twisted.hop_of_isSmall (1 : Γ) hsmall]
  have h2 : N.toTuples 0 (Finsupp.single (toMap σ) 1) = Finsupp.single w 1 := by
    apply N.inclusion_injective 0
    rw [N.inclusion_toTuples, N.inclusion_single, Nerve.toNerve, LinearMap.comp_apply,
      toSmall_of_isSmall hsmall, Nerve.nearChain_single]
  simp only [Nerve.extendCochain, Twisted.smallCochain, Twisted.toSmallOne, h1, map_zero, sub_zero,
    Twisted.ev_single, LTwo.pullback, h2, Finsupp.sum_single_index, zero_smul, one_smul,
    groupAlgebraAct_apply, map_one]
  simp

/-- Some cochain with augmentation one takes the value one at a given point after extension,
restriction and extension. -/
theorem exists_apply_eq_one (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    ∃ u : N.Tuple 0 → MonoidAlgebra ℂ Γ, (∀ w, lift ℂ ℂ Γ 1 (u w) = 1) ∧
      N.extendCochain (groupAlgebraAct Γ) c a (N.restrictCochain (groupAlgebraAct Γ) c
        (N.extendCochain (groupAlgebraAct Γ) c a u)) σ = 1 := by
  classical
  obtain ⟨g, w, hg⟩ := extendCochain_zero_apply N (a := a) (c := c) σ
  obtain ⟨g', w', hg'⟩ :=
    extendCochain_zero_apply N (a := a) (c := c) (ofMap (N.realise w.1))
  obtain ⟨h, hh⟩ : ∃ h : Γ, ∀ ψ : Twisted.Simplex X 0 → MonoidAlgebra ℂ Γ,
      N.restrictCochain (groupAlgebraAct Γ) c ψ w =
        MonoidAlgebra.single h 1 * ψ (ofMap (N.realise w.1)) := by
    refine ⟨c (N.tuplePos w) (Twisted.simplexPos (N.realise w.1)), fun ψ => ?_⟩
    simp [Nerve.restrictCochain, LTwo.pullback, N.ofTuples_single]
  refine ⟨fun v => MonoidAlgebra.single (if v = w' then (g * h * g')⁻¹ else 1) 1,
    fun v => by simp, ?_⟩
  rw [hg, hh, hg']
  simp only [if_pos, MonoidAlgebra.single_mul_single, mul_one, ← mul_assoc]
  rw [MonoidAlgebra.one_def, mul_inv_cancel]

omit [Group Γ] in
/-- The edge value of a `1`-simplex is the value. -/
theorem edgeValue_zero_one {Y : Type} [TopologicalSpace Y] (b : singularCochain Y Γ 1)
    (e : (TopCat.toSSet.obj (TopCat.of Y)) _⦋1⦌) (h : (0 : Fin 2) ≤ 1) :
    edgeValue b 0 1 h e = b e := by
  have : SimplexCategory.mkOfLe (0 : Fin (1 + 1)) 1 h = 𝟙 (⦋1⦌ : SimplexCategory) := by
    ext i
    fin_cases i <;> rfl
  rw [edgeValue, this]
  simp

/-- On a loop a twisted coboundary is the value at the base point times the value of the cocycle
less one. -/
theorem equivariantCoboundary_ofPath {Y : Type} [TopologicalSpace Y] (b : singularCochain Y Γ 1)
    {x : Y} (γ : Path x x) (f : singularCochain Y (MonoidAlgebra ℂ Γ) 0) :
    equivariantCoboundary b f (ofPath γ) = (MonoidAlgebra.single (b (ofPath γ)) 1 - 1) *
      f ((TopCat.toSSet.obj (TopCat.of Y)).δ 0 (ofPath γ)) := by
  have h : (TopCat.toSSet.obj (TopCat.of Y)).δ 1 (ofPath γ) =
      (TopCat.toSSet.obj (TopCat.of Y)).δ 0 (ofPath γ) := by
    refine ext_toMap fun t => ?_
    rw [Subsingleton.elim t (stdSimplex.vertex 0), Twisted.toMap_δ_vertex, Twisted.toMap_δ_vertex,
      toMap_ofPath, toMap_ofPath]
    simp
  rw [equivariantCoboundary, sub_mul, one_mul, sub_eq_add_neg]
  erw [Fin.sum_univ_one]
  simp [h, edgeValue_zero_one]

variable [CompactSpace X] [NoZeroDivisors (MonoidAlgebra ℂ Γ)]

/-- **Twisted first cohomology detected by a loop is torsion.** -/
theorem exists_mul_eq_coboundary_one {m : ℕ} (hX : TopManifold.IsTopologicalManifold m X)
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a) {x : X} (γ : Path x x)
    (hγ : a (ofPath γ) ≠ 1)
    (hdet : ∀ η : singularCochain X ℂ 1, singularCoboundary ℂ X ℂ 1 η = 0 → η (ofPath γ) = 0 →
      ∃ v, singularCoboundary ℂ X ℂ 0 v = η)
    {y : singularCochain X (MonoidAlgebra ℂ Γ) 1} (hy : equivariantCoboundary a y = 0) :
    ∃ s : MonoidAlgebra ℂ Γ, s ≠ 0 ∧ ∃ v, equivariantCoboundary a v = op s • y := by
  classical
  have : Nonempty X := ⟨x⟩
  have ha' := isCocycle_of_isGroupCocycle ha
  have hδ : ∀ {n : ℕ} (φ : singularCochain X (MonoidAlgebra ℂ Γ) n),
      Twisted.cobdry (groupAlgebraAct Γ) a φ = equivariantCoboundary a φ :=
    fun φ => (equivariantCoboundary_eq_cobdry ha φ).symm
  obtain ⟨ρ, hρ, c, hc, hac⟩ := exists_pairCocycle hX ha'
  set ε := ρ / 12
  have hε : 0 < ε := by positivity
  have h8 : 8 * ε ≤ ρ := by simp only [ε]; linarith
  have h12 : 12 * ε ≤ ρ := by simp only [ε]; linarith
  obtain ⟨N⟩ := exists_nerve hX hε
  obtain ⟨K, _, φ, hφ, hden⟩ := exists_fractions ℂ hΓ
  set σ₀ := (TopCat.toSSet.obj (TopCat.of X)).δ 0 (ofPath γ)
  let Λ : N.Tuple 1 → MonoidAlgebra ℂ Γ := fun t => extendLinearMap N 1 c a (Pi.single t 1)
    (ofPath γ)
  let e : N.Tuple 0 → MonoidAlgebra ℂ Γ := fun t => extendLinearMap N 0 c a (Pi.single t 1) σ₀
  have hΛ : ∀ f, N.extendCochain (groupAlgebraAct Γ) c a f (ofPath γ) = Λ ⬝ᵥ f := fun f =>
    linearMap_apply_eq_dotProduct ((LinearMap.proj (ofPath γ)).comp (extendLinearMap N 1 c a)) f
  have he : ∀ f, N.extendCochain (groupAlgebraAct Γ) c a f σ₀ = e ⬝ᵥ f := fun f =>
    linearMap_apply_eq_dotProduct ((LinearMap.proj σ₀).comp (extendLinearMap N 0 c a)) f
  set r : MonoidAlgebra ℂ Γ := MonoidAlgebra.single (a (ofPath γ)) 1 - 1
  have hr : r ≠ 0 := fun h => hγ (MonoidAlgebra.single_left_injective one_ne_zero
    ((sub_eq_zero.1 h).trans MonoidAlgebra.one_def))
  set D₀ := cobdryMatrix N 0 c
  set D₁ := cobdryMatrix N 1 c
  set E := roundTripMatrix N 1 c
  set E₀ := roundTripMatrix N 0 c
  have hΛD : Λ ᵥ* D₀ = fun i => r * e i := funext fun i => by
    calc (Λ ᵥ* D₀) i = Λ ⬝ᵥ (D₀ *ᵥ Pi.single i 1) := by
          rw [dotProduct_mulVec, dotProduct_single_one]
      _ = r * (e ⬝ᵥ Pi.single i 1) := by
          rw [← hΛ, ← he, cobdryMatrix_mulVec,
            ← N.cobdry_extendCochain hε h8 hc hac ha', hδ, equivariantCoboundary_ofPath]
      _ = r * e i := by rw [dotProduct_single_one]
  have hscale : ∀ M : Matrix (N.Tuple 0) (N.Tuple 1) (MonoidAlgebra ℂ Γ),
      ((fun i => r * e i) ᵥ* M) = fun j => r * (e ᵥ* M) j := fun M => funext fun j => by
    simp [vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  have hE : E * D₀ = D₀ * E₀ := roundTripMatrix_mul_cobdryMatrix N 0 hε h12 hc
  obtain ⟨u, hu1, hu⟩ := exists_apply_eq_one N (a := a) (c := c) σ₀
  obtain ⟨ψ, hψ⟩ := N.exists_extendCochain_restrictCochain hε h8 hc hac ha'
    (act := groupAlgebraAct Γ) (φ := y) ((hδ y).trans hy)
  set z := N.restrictCochain (groupAlgebraAct Γ) c y
  obtain ⟨s, hs, w, hw⟩ := exists_mul_eq_coboundary_of_loop (Λ := Λ ᵥ* E)
    (q := e ᵥ* homotopyMatrix N 0 c) (b := Λ ᵥ* homotopyMatrix N 1 c) (e := e ᵥ* E₀) (u := u)
    (augmentationInjective_of_isPolyTorsionFreeAbelian ℂ hΓ)
    (hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ) hφ hden hr
    (cobdryMatrix_mul_self N 0 hε h12 hc) hE
    (fun i => by
      rw [vecMul_vecMul, hE, ← vecMul_vecMul, hΛD]
      simp [vecMul, dotProduct, Finset.mul_sum, mul_assoc])
    (by
      rw [← dotProduct_mulVec, ← he, roundTripMatrix_mulVec N 0 hε h12 hc hac ha']
      exact hu)
    (by
      simp only [hu1, map_cobdryMatrix_mulVec]
      have h1 := N.restrictCochain_cobdry (act := (1 : Γ →* AddMonoid.End ℂ)) hε h8 hc hac ha'
        (fun _ : Twisted.Simplex X 0 => (1 : ℂ))
      have h2 : singularCoboundary ℂ X ℂ 0 (fun _ => (1 : ℂ)) = 0 := funext fun τ => by
        simp [singularCoboundary_apply, Fin.sum_univ_two]
      have h3 : N.restrictCochain (1 : Γ →* AddMonoid.End ℂ) c (fun _ => (1 : ℂ)) =
          fun _ : N.Tuple 0 => (1 : ℂ) := funext fun v => by
        simp [Nerve.restrictCochain, LTwo.pullback, N.ofTuples_single]
      rw [cobdry_one_eq_singularCoboundary, h2, h3] at h1
      rw [← h1]
      funext v
      simp [Nerve.restrictCochain, LTwo.pullback])
    (fun j => by
      rw [vecMul_vecMul, roundTripMatrix_mul_self N 0 hε h12 hc, vecMul_add, vecMul_add,
        ← vecMul_vecMul Λ _ (cobdryMatrix N 1 c), ← vecMul_vecMul Λ (cobdryMatrix N 0 c), hΛD,
        hscale]
      simp only [Pi.add_apply]
      abel)
    (fun t ht hlt => by
      set η := N.extendCochain (1 : Γ →* AddMonoid.End ℂ) c a t
      have hη : singularCoboundary ℂ X ℂ 1 η = 0 := by
        rw [← cobdry_one_eq_singularCoboundary 1 a, N.cobdry_extendCochain hε h8 hc hac ha',
          ← map_cobdryMatrix_mulVec N 1 t, ht]
        funext τ
        simp [Nerve.extendCochain, Twisted.smallCochain, pullback_zero_cochain, Twisted.ev,
          Finsupp.linearCombination_apply]
      obtain ⟨ψ₁, hψ₁⟩ := N.exists_extendCochain_restrictCochain hε h8 hc hac ha'
        (act := (1 : Γ →* AddMonoid.End ℂ)) (φ := η)
        ((cobdry_one_eq_singularCoboundary 1 a η).trans hη)
      set f : N.Tuple 1 → MonoidAlgebra ℂ Γ := fun j => algebraMap ℂ (MonoidAlgebra ℂ Γ) (t j)
      have hf : (fun j => lift ℂ ℂ Γ 1 (f j)) = t := funext fun j => (lift ℂ ℂ Γ 1).commutes _
      have hEf : (fun j => lift ℂ ℂ Γ 1 ((E *ᵥ f) j)) =
          N.restrictCochain (1 : Γ →* AddMonoid.End ℂ) c η := by
        refine Eq.trans (funext fun j => ?_)
          (map_roundTripMatrix_mulVec N 1 hε h12 hc hac ha' t)
        rw [← hf]
        exact RingHom.map_mulVec (lift ℂ ℂ Γ 1).toRingHom E f j
      have hloop : η (ofPath γ) = 0 := by
        have h1 : lift ℂ ℂ Γ 1 ((Λ ᵥ* E) ⬝ᵥ f) = 0 := by
          rw [← hlt]
          exact ((lift ℂ ℂ Γ 1).toRingHom.map_dotProduct _ f).trans (congrArg _ hf)
        rw [← dotProduct_mulVec, ← hΛ] at h1
        have h2 := congrFun (map_extendCochain N 1 (c := c) (lift ℂ ℂ Γ 1).toAddMonoidHom
          lift_one_groupAlgebraAct a (E *ᵥ f)) (ofPath γ)
        have h3 : ⇑(lift ℂ ℂ Γ 1).toAddMonoidHom ∘ (E *ᵥ f) =
            N.restrictCochain (1 : Γ →* AddMonoid.End ℂ) c η := hEf
        rw [h3, hψ₁, cobdry_one_eq_singularCoboundary] at h2
        have h4 : singularCoboundary ℂ X ℂ 0 ψ₁ (ofPath γ) = 0 := by
          rw [singularCoboundary_apply, Fin.sum_univ_two]
          have hx : (TopCat.toSSet.obj (TopCat.of X)).δ 1 (ofPath γ) =
              (TopCat.toSSet.obj (TopCat.of X)).δ 0 (ofPath γ) := by
            refine ext_toMap fun p => ?_
            rw [Subsingleton.elim p (stdSimplex.vertex 0), Twisted.toMap_δ_vertex,
              Twisted.toMap_δ_vertex, toMap_ofPath, toMap_ofPath]
            simp
          simp [hx]
        rw [Pi.add_apply, h4, add_zero] at h2
        exact h2.symm.trans h1
      obtain ⟨v, hv⟩ := hdet η hη hloop
      refine ⟨N.restrictCochain (1 : Γ →* AddMonoid.End ℂ) c v, ?_⟩
      rw [map_roundTripMatrix_mulVec N 1 hε h12 hc hac ha', map_cobdryMatrix_mulVec,
        ← N.restrictCochain_cobdry hε h8 hc hac ha', cobdry_one_eq_singularCoboundary, hv])
    (z := z)
    (by
      rw [cobdryMatrix_mulVec, ← N.restrictCochain_cobdry hε h8 hc hac ha', hδ, hy]
      funext v
      simp [Nerve.restrictCochain, LTwo.pullback])
    (h := N.restrictCochain (groupAlgebraAct Γ) c ψ)
    (by
      rw [roundTripMatrix_mulVec N 1 hε h12 hc hac ha', hψ, cobdryMatrix_mulVec,
        ← N.restrictCochain_cobdry hε h8 hc hac ha']
      funext v
      simp only [Nerve.restrictCochain, z]
      exact congrFun (pullback_add_cochain _ _ _ _ _) v)
  refine ⟨s, hs, N.extendCochain (groupAlgebraAct Γ) c a w - op s • ψ, ?_⟩
  have h1 : N.extendCochain (groupAlgebraAct Γ) c a (op s • z) =
      equivariantCoboundary a (N.extendCochain (groupAlgebraAct Γ) c a w) := by
    rw [← hδ, N.cobdry_extendCochain hε h8 hc hac ha', ← cobdryMatrix_mulVec, ← hw]
    rfl
  rw [← extendLinearMap_apply, map_smul, extendLinearMap_apply, hψ, hδ, smul_add] at h1
  change twistedCoboundary a 0 _ = _
  rw [map_sub, map_smul]
  exact (eq_sub_of_add_eq h1).symm

end FarTopology.Rho
