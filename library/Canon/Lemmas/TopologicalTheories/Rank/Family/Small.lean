/-
Twisted classes from rational ones supported where the system is trivial.
-/
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.TopologicalTheories.Rank.Cut.Extension
import Canon.Lemmas.TopologicalTheories.Rank.Survival.Transfer
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.SmallCochains
import Canon.Lemmas.TopologicalFour.LTwoSignature.Twisted.LocalComparison

/-!
# Twisted classes from rational ones

Where a system is the quotient `(v x)⁻¹ * v y` on the short edges, a rational cocycle supported in
a compact set there gives a twisted cocycle with the same support, and the intersection numbers of
two of them are the rational ones at the unit.

## Main results

* `FarTopology.Rank.exists_twisted_classes`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing SingularSimplex Set Metric
open SingularSubdivision TopManifold TopManifold.IsEquivariantL2Signature
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rank

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {n : ℕ}

/-- A rational cochain as one with values in the group algebra, at the unit. -/
theorem equivariantCoboundary_single_one (ξ : singularCochain X ℚ n) :
    equivariantCoboundary (fun _ => (1 : Γ)) (fun σ => MonoidAlgebra.single (1 : Γ) (ξ σ : ℂ)) =
      fun σ => MonoidAlgebra.single (1 : Γ) (singularCoboundary ℚ X ℚ n ξ σ : ℂ) := by
  funext σ
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_succ]
  simp only [equivariantCoboundary, edgeValue, MonoidAlgebra.single_mul_single, one_mul,
    Fin.val_zero,
    pow_zero, one_smul, Rat.cast_add, Rat.cast_sum, MonoidAlgebra.single_add]
  congr 1
  rw [← MonoidAlgebra.singleAddHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd ((i : ℕ) + 1) with h | h <;> simp [h.neg_one_pow]

/-- The intersection numbers of rational cochains in the trivial system. -/
theorem cupValue_single_one (z : singularChain X 4) (ξ η : singularCochain X ℚ 2) :
    cupValue (fun _ => (1 : Γ)) 2 2 4 z (fun σ => MonoidAlgebra.single (1 : Γ) (ξ σ : ℂ))
        (fun σ => MonoidAlgebra.single (1 : Γ) (η σ : ℂ)) =
      MonoidAlgebra.single (1 : Γ)
        ((Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 ξ η) z :
          ℚ) : ℂ) := by
  rw [cupValue_apply, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, Rat.cast_sum, ← MonoidAlgebra.singleAddHom_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [twistedCup, edgeFromZero, edgeValue, adjointElement_single, inv_one,
    MonoidAlgebra.single_mul_single, one_mul, cochainCupAux_apply, LinearMap.mul_apply',
    MonoidAlgebra.singleAddHom_apply, zsmul_eq_mul]
  rw [map_ratCast]
  simp [MonoidAlgebra.intCast_def, MonoidAlgebra.single_mul_single]

/-- **Twisted classes from rational ones.** -/
theorem exists_twisted_classes {Y : Type} [MetricSpace Y] {a : singularCochain Y Γ 1}
    (ha : IsGroupCocycle a) {c : Y → Y → Γ} {ρ : ℝ} (hρ : 0 < ρ)
    (hac : Twisted.IsEdgeValue ρ c a) {U : Set Y} (hU : IsOpen U) {v : Y → Γ} {r : ℝ} (hr : 0 < r)
    (hv : ∀ x ∈ U, ∀ y ∈ U, dist x y < r → c x y = (v x)⁻¹ * v y) {K : Set Y} (hK : IsClosed K)
    (hKU : K ⊆ U) {z : singularChain Y 4} (hz : singularChainBoundary Y 4 z = 0) {ι : Type}
    (ξ : ι → singularCochain Y ℚ 2) (hξ : ∀ i, singularCoboundary ℚ Y ℚ 2 (ξ i) = 0)
    (hξK : ∀ i, IsVanishingOn (ξ i) Kᶜ) :
    ∃ ψ : ι → singularCochain Y (MonoidAlgebra ℂ Γ) 2,
      (∀ i, ψ i ∈ equivariantCocycles a Kᶜ) ∧
      ∀ i j, equivariantPairing a z (ψ i) (ψ j) = MonoidAlgebra.single (1 : Γ)
        ((Finsupp.linearCombination ℤ
          (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 (ξ i) (ξ j)) z : ℚ) : ℂ) := by
  set 𝒰 : Set (Set Y) := {Kᶜ} ∪ {W | W ⊆ U ∧ ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ ρ ∧ dist x y < r}
  have h𝒰 : ⋃ W ∈ 𝒰, interior W = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ K
    · set η := min ρ r / 3
      have hη : 0 < η := by positivity
      refine mem_biUnion (x := U ∩ ball x η) (Or.inr ⟨inter_subset_left, fun p hp q hq => ?_⟩) ?_
      · have h1 : dist p x < η := hp.2
        have h2 : dist q x < η := hq.2
        constructor <;> linarith [dist_triangle_right p q x, min_le_left ρ r, min_le_right ρ r,
          show η = min ρ r / 3 from rfl]
      · rw [(hU.inter isOpen_ball).interior_eq]
        exact ⟨hKU hx, mem_ball_self hη⟩
    · exact mem_biUnion (Or.inl rfl) (by rwa [hK.isOpen_compl.interior_eq])
  let b : singularCochain Y Γ 1 := Twisted.gauge v fun _ => 1
  let ξ' : ι → singularCochain Y (MonoidAlgebra ℂ Γ) 2 := fun i σ =>
    MonoidAlgebra.single 1 (ξ i σ : ℂ)
  let φ : ι → singularCochain Y (MonoidAlgebra ℂ Γ) 2 := fun i => Rho.gaugeCochain v (ξ' i)
  -- on small simplices in `U` the system is the gauge of the trivial one
  have hedge : ∀ {m : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋m⦌) (W : Set Y), W ⊆ U →
      (∀ x ∈ W, ∀ y ∈ W, dist x y ≤ ρ ∧ dist x y < r) → range (toMap σ) ⊆ W →
      ∀ (i j : Fin (m + 1)) (h : i ≤ j), edgeValue a i j h σ = edgeValue b i j h σ := by
    intro m σ W hWU hW hσ i j h
    set e := (TopCat.toSSet.obj (TopCat.of Y)).map (SimplexCategory.mkOfLe i j h).op σ
    have he : ∀ t, toMap e t ∈ W := fun t => by
      rw [toMap_map_op_apply]
      exact hσ (mem_range_self _)
    show a e = b e
    rw [← ofMap_toMap e, hac (toMap e) ⟨W, fun x hx y hy => (hW x hx y hy).1,
      range_subset_iff.2 he⟩, hv _ (hWU (he _)) _ (hWU (he _)) (hW _ (he _) _ (he _)).2]
    simp only [b, Twisted.gauge, ofMap_toMap, mul_one]
    rfl
  have hzero : ∀ {m : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋m⦌),
      range (toMap σ) ⊆ Kᶜ → ∀ (f : ⦋2⦌ ⟶ ⦋m⦌) i,
        φ i ((TopCat.toSSet.obj (TopCat.of Y)).map f.op σ) = 0 := by
    intro m σ hσ f i
    show MonoidAlgebra.single _ (1 : ℂ) * MonoidAlgebra.single 1 (ξ i _ : ℂ) = 0
    rw [hξK i _ fun t => hσ (by rw [toMap_map_op_apply]; exact mem_range_self _), Rat.cast_zero,
      MonoidAlgebra.single_zero, mul_zero]
  have hsmall : ∀ i σ, IsSmall 𝒰 (toMap σ) → equivariantCoboundary a (φ i) σ = 0 := by
    rintro i σ ⟨W, rfl | ⟨hWU, hW⟩, hσ⟩
    · simp only [equivariantCoboundary, SimplicialObject.δ_def]
      simp [hzero σ hσ]
    · have h := hedge σ W hWU hW hσ 0 1 (Fin.zero_le _)
      have h2 : equivariantCoboundary a (φ i) σ = equivariantCoboundary b (φ i) σ := by
        simp only [equivariantCoboundary, h]
      rw [h2, Rho.equivariantCoboundary_gaugeCochain, Rho.gaugeCochain,
        equivariantCoboundary_single_one,
        hξ i]
      simp
  choose ψ hψ hψφ using fun i => exists_cocycle_eq_on_small h𝒰 ha (φ i) (hsmall i)
  refine ⟨ψ, fun i => ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, hψ i⟩, fun i j => ?_⟩
  · have h1 : range (toMap σ) ⊆ Kᶜ := range_subset_iff.2 hσ
    rw [hψφ i σ ⟨Kᶜ, Or.inl rfl, h1⟩]
    show MonoidAlgebra.single _ (1 : ℂ) * MonoidAlgebra.single 1 (ξ i σ : ℂ) = 0
    rw [hξK i σ hσ, Rat.cast_zero, MonoidAlgebra.single_zero, mul_zero]
  -- the cycle is homologous to a small one
  obtain ⟨D, -, -, hD⟩ :=
    SingularSubdivision.exists_homotopy_operator (X := TopCat.of Y) (𝒰 := 𝒰) h𝒰
  set w : singularChain Y 5 := D 4 z
  have hz' : ∀ τ ∈ (z - singularChainBoundary Y 5 w).support, IsSmall 𝒰 (toMap τ) := by
    classical
    let S : Submodule ℤ (singularChain Y 4) :=
      Finsupp.supported ℤ ℤ {τ | IsSmall 𝒰 (toMap τ)}
    let F : singularChain Y 4 →ₗ[ℤ] singularChain Y 4 :=
      LinearMap.id - (singularChainBoundary Y 5).comp (D 4) - (D 3).comp (singularChainBoundary Y 4)
    have hall : LinearMap.range F ≤ S := by
      rw [LinearMap.range_eq_map, ← Finsupp.supported_univ, Finsupp.supported_eq_span_single,
        Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨σ, -, rfl⟩, rfl⟩ τ hτ
      exact hD 3 σ τ hτ
    intro τ hτ
    have h : F z ∈ S := hall ⟨z, rfl⟩
    simp only [F, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hz, map_zero,
      sub_zero] at h
    exact h hτ
  have hbd : ∀ (x y : singularCochain Y (MonoidAlgebra ℂ Γ) 2) (d : singularCochain Y Γ 1),
      IsGroupCocycle d → equivariantCoboundary d x = 0 → equivariantCoboundary d y = 0 →
      cupValue d 2 2 4 (singularChainBoundary Y 5 w) x y = 0 := fun x y d hd hx hy =>
    cupValue_boundary_eq_zero (P := univ) (p := 2) (q := 2) hd
      ((mem_singularChainsIn_iff _).2 fun _ _ _ => trivial)
      (hx ▸ (relativeCochains ℤ Y (MonoidAlgebra ℂ Γ) univ 3).zero_mem)
      (hy ▸ (relativeCochains ℤ Y (MonoidAlgebra ℂ Γ) univ 3).zero_mem)
  have hone : IsGroupCocycle (fun _ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋1⦌ => (1 : Γ)) :=
    fun _ => one_mul 1
  have hδ : ∀ k, equivariantCoboundary (fun _ => (1 : Γ)) (ξ' k) = 0 := fun k => by
    rw [equivariantCoboundary_single_one, hξ k]
    funext σ
    simp
  set z' := z - singularChainBoundary Y 5 w with hz'def
  have hzw : z = z' + singularChainBoundary Y 5 w := (sub_add_cancel _ _).symm
  rw [equivariantPairing_eq_cupValue, hzw, ← cupValue_single_one, cupValue_apply, cupValue_apply,
    map_add, map_add]
  simp only [← cupValue_apply]
  rw [hbd _ _ a ha (hψ i) (hψ j), hbd (ξ' i) (ξ' j) _ hone (hδ i) (hδ j),
    add_zero, add_zero,
    ← Rho.cupValue_gaugeCochain (a := fun _ => (1 : Γ)) v 2 2 z' rfl (ξ' i) (ξ' j)]
  rw [cupValue_apply, cupValue_apply, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun σ hσ => ?_
  obtain ⟨W, hW | ⟨hWU, hW⟩, hσW⟩ := hz' σ hσ
  · subst hW
    have h1 : ∀ f : ⦋2⦌ ⟶ ⦋4⦌, range (toMap ((TopCat.toSSet.obj (TopCat.of Y)).map f.op σ)) ⊆ Kᶜ :=
      fun f => range_subset_iff.2 fun t => hσW (by rw [toMap_map_op_apply]; exact mem_range_self _)
    simp only [twistedCup]
    rw [hψφ j _ ⟨Kᶜ, Or.inl rfl, h1 _⟩, hzero σ hσW _ j,
      show Rho.gaugeCochain v (ξ' j) _ = 0 from hzero σ hσW _ j]
    simp only [mul_zero]
  · have hs : ∀ f : ⦋2⦌ ⟶ ⦋4⦌, IsSmall 𝒰 (toMap ((TopCat.toSSet.obj (TopCat.of Y)).map f.op σ)) :=
      fun f => ⟨W, Or.inr ⟨hWU, hW⟩,
        range_subset_iff.2 fun t => hσW (by rw [toMap_map_op_apply]; exact mem_range_self _)⟩
    simp only [twistedCup, edgeFromZero, hedge σ W hWU hW hσW, hψφ _ _ (hs _)]
    rfl

end FarTopology.Rank

end
