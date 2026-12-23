/-
Classes on one side of a separating boundary are torsion after a change away from it.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Cut.Extension
import Canon.Lemmas.TopologicalTheories.Rank.Survival.Transfer
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Step

/-!
# Torsion on one side

Let a closed space be cut into `A` and `B`, let classes each supported off one of them have an
invertible intersection matrix, and let any further cocycle depend on them up to coboundaries.  A
cocycle of `A` whose restriction to the common part is torsion then becomes torsion after a change
by the classes: a multiple of it extends by zero to the whole space, where it depends on them, and
it is orthogonal to all.  So the dependence is needed on the closed space only.

## Main results

* `FarTopology.Rank.exists_torsion_of_restriction`: the torsion modification.
* `FarTopology.Rank.map_cupValue_self_of_subset`: the self-intersection on one side.
-/

open CategoryTheory Simplicial AlgebraicTopology GroupRing MulOpposite
open scoped Matrix
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rank

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1}

/-- The value on a sum of chains. -/
theorem cupValue_chain_add {p q n : ℕ} (c c' : singularChain X n)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) p) (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    cupValue a p q n (c + c') φ ψ = cupValue a p q n c φ ψ + cupValue a p q n c' φ ψ := by
  simp only [cupValue_apply, map_add]

omit [Group Γ] in
/-- A cocycle relative to `T` is one relative to every subset of `T`. -/
theorem mem_vanishingCochains_mono {S T : Set X} (h : S ⊆ T) {n : ℕ}
    {φ : singularCochain X (MonoidAlgebra ℂ Γ) n} (hφ : φ ∈ vanishingCochains T n) :
    φ ∈ vanishingCochains S n :=
  relativeCochains_le_of_subset h n hφ

variable {A B : Set X} {zA zB : singularChain X 4}

/-- **Torsion on one side.** A cochain `u` that is a cocycle on `A`, with a nonzero multiple
exact on the common part, is changed by classes supported off one side into one with a nonzero
multiple exact on `A`. -/
theorem exists_torsion_of_restriction [NoZeroDivisors (MonoidAlgebra ℂ Γ)] (c : Collapse A B)
    (ha : IsGroupCocycle a) (hzA : zA ∈ singularChainsIn X A 4)
    (hzB : zB ∈ singularChainsIn X B 4)
    (hdA : singularChainBoundary X 4 zA ∈ singularChainsIn X (A ∩ B) 3)
    (hdB : singularChainBoundary X 4 zB ∈ singularChainsIn X (A ∩ B) 3) {N : ℕ}
    (C : Fin N → singularCochain X (MonoidAlgebra ℂ Γ) 2)
    (hC : ∀ i, C i ∈ equivariantCocycles a A ∨ C i ∈ equivariantCocycles a B)
    (G : Matrix (Fin N) (Fin N) (MonoidAlgebra ℂ Γ))
    (hAG : Matrix.of (fun i j => equivariantPairing a (zA + zB) (C i) (C j)) * G = 1)
    (hGA : G * Matrix.of (fun i j => equivariantPairing a (zA + zB) (C i) (C j)) = 1)
    (hdep : ∀ φ : Fin (N + 1) → singularCochain X (MonoidAlgebra ℂ Γ) 2,
      (∀ i, equivariantCoboundary a (φ i) = 0) →
        ∃ r : Fin (N + 1) → MonoidAlgebra ℂ Γ, r ≠ 0 ∧
          ∃ w, equivariantCoboundary a w = ∑ i, op (r i) • φ i)
    {u : singularCochain X (MonoidAlgebra ℂ Γ) 2}
    (hu : equivariantCoboundary a u ∈ vanishingCochains A 3) {s₀ : MonoidAlgebra ℂ Γ} (hs₀ : s₀ ≠ 0)
    {w₀ : singularCochain X (MonoidAlgebra ℂ Γ) 1}
    (hw₀ : op s₀ • u - equivariantCoboundary a w₀ ∈ vanishingCochains (A ∩ B) 2) :
    ∃ u' : singularCochain X (MonoidAlgebra ℂ Γ) 2,
      equivariantCoboundary a u' ∈ vanishingCochains A 3 ∧
      u' - u ∈ vanishingCochains (A ∩ B) 2 ∧
        ∃ s : MonoidAlgebra ℂ Γ, s ≠ 0 ∧
          ∃ v, op s • u' - equivariantCoboundary a v ∈ vanishingCochains A 2 := by
  classical
  set M : Matrix (Fin N) (Fin N) (MonoidAlgebra ℂ Γ) :=
    Matrix.of fun i j => equivariantPairing a (zA + zB) (C i) (C j)
  have hCz : ∀ i, equivariantCoboundary a (C i) = 0 := fun i => (hC i).elim (·.2) (·.2)
  have hCS : ∀ i, C i ∈ vanishingCochains (A ∩ B) 2 := fun i => (hC i).elim
    (fun h => mem_vanishingCochains_mono Set.inter_subset_left h.1)
    (fun h => mem_vanishingCochains_mono Set.inter_subset_right h.1)
  set q : Fin N → MonoidAlgebra ℂ Γ := fun i =>
    if C i ∈ equivariantCocycles a B then cupValue a 2 2 4 zA (C i) u else 0
  set r₀ : Fin N → MonoidAlgebra ℂ Γ := G *ᵥ q
  set u' := u - ∑ j, op (r₀ j) • C j with hu'
  have hlin : ∀ i (r : Fin N → MonoidAlgebra ℂ Γ),
      cupValue a 2 2 4 (zA + zB) (C i) (∑ j, op (r j) • C j) = (M *ᵥ r) i := fun i r => by
    simp [map_sum, Matrix.mulVec, dotProduct, M, equivariantPairing_eq_cupValue]
  -- the classes off `B` meet `u'` on `A` in zero
  have horth : ∀ i, C i ∈ equivariantCocycles a B → cupValue a 2 2 4 zA (C i) u' = 0 := by
    intro i hi
    have h := hlin i r₀
    rw [Matrix.mulVec_mulVec, hAG, Matrix.one_mulVec, cupValue_chain_add,
      cupValue_eq_zero_of_left hzB hi.1, add_zero] at h
    rw [hu', map_sub, h, sub_eq_zero]
    exact (if_pos hi).symm
  have hδ : equivariantCoboundary a u' = equivariantCoboundary a u := by
    rw [hu', ← twistedCoboundary_apply, map_sub, map_sum]
    simp [hCz]
  have hd : u' - u ∈ vanishingCochains (A ∩ B) 2 := by
    rw [hu', sub_sub_cancel_left]
    exact (relativeCochains ℤ X (MonoidAlgebra ℂ Γ) (A ∩ B) 2).neg_mem
      (mem_relativeCochains_iff_forall.2 fun σ hσ => by
        simp [Finset.sum_apply, fun j => mem_relativeCochains_iff_forall.1 (hCS j) σ hσ])
  set U := op s₀ • u' - equivariantCoboundary a w₀ with hU
  have hUA : equivariantCoboundary a U ∈ vanishingCochains A 3 := by
    rw [hU, ← twistedCoboundary_apply, map_sub, map_smul, twistedCoboundary_apply,
      twistedCoboundary_apply, twistedCoboundary_twistedCoboundary ha, sub_zero, hδ]
    refine mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
    simp [mem_relativeCochains_iff_forall.1 hu σ hσ]
  have hUS : U ∈ vanishingCochains (A ∩ B) 2 := by
    refine mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
    have h1 := mem_relativeCochains_iff_forall.1 hw₀ σ hσ
    have h2 := sub_eq_zero.1 (mem_relativeCochains_iff_forall.1 hd σ hσ)
    simp only [U, Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop] at h1 ⊢
    rw [h2]
    exact h1
  obtain ⟨ψ, hψ, hψA, hψB⟩ := c.exists_extension ha U hUA hUS
  obtain ⟨r, hr, v, hv⟩ := hdep (Fin.cons ψ C) (Fin.cases (by simpa using hψ)
    fun i => by simpa using hCz i)
  rw [Fin.sum_univ_succ, Fin.cons_zero] at hv
  simp only [Fin.cons_succ] at hv
  have hz : singularChainBoundary X 4 (zA + zB) ∈ singularChainsIn X (A ∩ B) 3 := by
    rw [map_add]
    exact Submodule.add_mem _ hdA hdB
  have hψC : ∀ i, cupValue a 2 2 4 (zA + zB) (C i) ψ = 0 := fun i => by
    rw [cupValue_chain_add, cupValue_eq_zero_of_right hzB _ hψB, add_zero]
    by_cases hi : C i ∈ equivariantCocycles a B
    · rw [cupValue_congr_right hzA _ hψA, hU, map_sub, map_smul, horth i hi, smul_zero,
        cupValue_coboundary_eq_zero ha hdA ⟨hCS i, hCz i⟩, sub_zero]
    · exact cupValue_eq_zero_of_left hzA ((hC i).resolve_right hi).1 _
  have hM : M *ᵥ (fun j : Fin N => r j.succ) = 0 := funext fun i => by
    have h := cupValue_coboundary_eq_zero ha hz ⟨hCS i, hCz i⟩ v
    rwa [hv, map_add, map_smul, hψC, smul_zero, zero_add, hlin] at h
  have hr' : (fun j : Fin N => r j.succ) = 0 := by
    simpa [Matrix.mulVec_mulVec, hGA] using congrArg (G *ᵥ ·) hM
  have hr0 : r 0 ≠ 0 := fun h0 => hr (funext (Fin.cases h0 (congrFun hr')))
  have hψv : equivariantCoboundary a v = op (r 0) • ψ := by simpa [congrFun hr'] using hv
  refine ⟨u', hδ ▸ hu, hd, s₀ * r 0, mul_ne_zero hs₀ hr0, op (r 0) • w₀ + v,
    mem_relativeCochains_iff_forall.2 fun σ hσ => ?_⟩
  have h1 := sub_eq_zero.1 (mem_relativeCochains_iff_forall.1 hψA σ hσ)
  rw [← twistedCoboundary_apply, map_add, map_smul, twistedCoboundary_apply,
    twistedCoboundary_apply, hψv]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, h1, U]
  rw [sub_mul, mul_assoc]
  abel

/-- A chain in a subset comes from the subspace. -/
theorem exists_push_subtype {n : ℕ} {z : singularChain X n} (hz : z ∈ singularChainsIn X A n) :
    ∃ z' : singularChain A n,
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)))).app (Opposite.op ⦋n⦌)) z' = z := by
  obtain ⟨z', rfl⟩ := hz
  exact ⟨z', rfl⟩

/-- **The self-intersection on one side**: over a skew field it is `ᾱ c p⁻² α` for a cochain that
is a cocycle on `A`, is `ε α` on `S` and has a multiple exact on `A`. -/
theorem map_cupValue_self_of_subset (ha : IsGroupCocycle a) {S : Set X}
    (hzA : zA ∈ singularChainsIn X A 4)
    (hdA : singularChainBoundary X 4 zA ∈ singularChainsIn X S 3) {K : Type*} [DivisionRing K]
    {j : MonoidAlgebra ℂ Γ →+* K} (hj : Function.Injective j) {p c α : MonoidAlgebra ℂ Γ}
    (hp0 : p ≠ 0) (hp : adjointElement p = p) (hpc : p * c = c * p)
    {ε : singularCochain X (MonoidAlgebra ℂ Γ) 2} {w : singularCochain X (MonoidAlgebra ℂ Γ) 1}
    (hw : equivariantCoboundary a w - op (p * p) • ε ∈ vanishingCochains S 2)
    (hc : cupValue a 1 2 3 (singularChainBoundary X 4 zA) w ε = c)
    {u : singularCochain X (MonoidAlgebra ℂ Γ) 2}
    (hu : equivariantCoboundary a u ∈ vanishingCochains A 3)
    (huS : u - op α • ε ∈ vanishingCochains S 2) {s : MonoidAlgebra ℂ Γ} (hs : s ≠ 0)
    {v : singularCochain X (MonoidAlgebra ℂ Γ) 1}
    (hv : op s • u - equivariantCoboundary a v ∈ vanishingCochains A 2) :
    j (cupValue a 2 2 4 zA u u) = j (adjointElement α) * j c * (j p * j p)⁻¹ * j α := by
  set ι : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : Topology.IsEmbedding ι := Topology.IsEmbedding.subtypeVal
  have hrange : Set.range ι = A := Subtype.range_coe
  obtain ⟨z', hz'⟩ := exists_push_subtype hzA
  have hdz : singularChainBoundary A 4 z' ∈ singularChainsIn A (ι ⁻¹' S) 3 := by
    classical
    refine (mem_singularChainsIn_iff _).2 fun σ hσ t => ?_
    have h := (mem_singularChainsIn_iff _).1 hdA
      ((TopCat.toSSet.map (TopCat.ofHom ι)).app (Opposite.op ⦋3⦌) σ) ?_ t
    · exact h
    · rw [← hz', show Finsupp.mapDomain _ z' = singularChainPush 4 ι z' from rfl,
        singularChainBoundary_singularChainPush]
      rw [Finsupp.mem_support_iff] at hσ ⊢
      rwa [show singularChainPush 3 ι _ = Finsupp.mapDomain _ _ from rfl,
        Finsupp.mapDomain_apply (map_simplex_injective hι)]
  have hres : ∀ {n : ℕ} {φ : singularCochain X (MonoidAlgebra ℂ Γ) n},
      φ ∈ vanishingCochains A n → pullCochain ι φ = 0 := fun h =>
    (mem_vanishingCochains_iff_pullCochain hι).1 (by rwa [hrange])
  have h := map_cupValue_self (z := z') (S := ι ⁻¹' S) (a := pullCochain ι a)
    (fun σ => ha ((TopCat.toSSet.map (TopCat.ofHom ι)).app (Opposite.op ⦋2⦌) σ)) hdz hj hp0 hp hpc
    (ε := pullCochain ι ε) (w := pullCochain ι w) (α := α) (u := pullCochain ι u) (s := s)
    (v := pullCochain ι v) ?_ ?_ ?_ ?_ hs ?_
  · rwa [← cupValue_map, hz'] at h
  · rw [equivariantCoboundary_pullCochain]
    exact Rho.pullCochain_mem_vanishingCochains _ (Set.mapsTo_preimage _ _) hw
  · rw [← cupValue_map, ← hc]
    congr 3
    show singularChainPush 3 ι _ = _
    exact (singularChainBoundary_singularChainPush (n := 4) ι z').symm.trans (congrArg _ hz')
  · rw [equivariantCoboundary_pullCochain, hres hu]
  · exact Rho.pullCochain_mem_vanishingCochains _ (Set.mapsTo_preimage _ _) huS
  · rw [equivariantCoboundary_pullCochain]
    exact (sub_eq_zero.1 (hres hv)).symm

end FarTopology.Rank

end
