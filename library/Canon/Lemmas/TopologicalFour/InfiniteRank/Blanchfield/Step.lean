/-
The step on twisted cochains of a 4-manifold with boundary.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Linking
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.SubgroupProjection
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Matrix.Basic

/-!
# The step on cochains

On a space `X` with a chain `z` whose boundary is carried by `S`, let finitely many relative
cocycles have an invertible intersection matrix and span the twisted cohomology up to torsion.
Then a cocycle can be changed away from `S` until it is torsion.  If it restricts on `S` to
`ε (1 + p y)`, where `ε p²` is cobounded on `S` by a cochain whose linking with `ε` is `c`, then
computing the self-intersection of the changed cocycle on `∂z` puts `c` into `pR + Rp`.

## Main results

* `TopologicalFour.InfiniteRank.exists_torsion_modification`: a cocycle becomes torsion after a
  change by relative cocycles.
* `TopologicalFour.InfiniteRank.map_cupValue_self`: the self-intersection of a torsion cocycle.
* `TopologicalFour.InfiniteRank.exists_eq_add_of_extension`: the step.
* `TopologicalFour.InfiniteRank.not_exists_extension`: its contradiction over a subgroup.
-/

open CategoryTheory Simplicial AlgebraicTopology GroupRing MulOpposite
open scoped Matrix
open TopManifold TopManifold.IsEquivariantL2Signature

noncomputable section

namespace TopologicalFour.InfiniteRank

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1}
  {S : Set X} {z : singularChain X 4}

/-- On a boundary the twisted coboundary moves from one factor to the other. -/
theorem cupValue_coboundary_comm (ha : IsGroupCocycle a) (z : singularChain X 4)
    (φ ψ : singularCochain X (MonoidAlgebra ℂ Γ) 1) :
    cupValue a 2 1 3 (singularChainBoundary X 4 z) (equivariantCoboundary a φ) ψ =
      cupValue a 1 2 3 (singularChainBoundary X 4 z) φ (equivariantCoboundary a ψ) := by
  have h := cupValue_singularChainBoundary ha 1 1 (singularChainBoundary X 4 z) φ ψ
  rw [pow_one, neg_one_smul, ← sub_eq_add_neg, cupValue_apply,
    ← linearCombination_singularCoboundary_eq (R := ℤ),
    ← linearCombination_singularCoboundary_eq (R := ℤ), singularCoboundary_singularCoboundary,
    Finsupp.linearCombination_zero, LinearMap.zero_apply] at h
  exact sub_eq_zero.1 h.symm

/-- A relative cocycle has intersection zero with every coboundary. -/
theorem cupValue_coboundary_eq_zero (ha : IsGroupCocycle a)
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3)
    {φ : singularCochain X (MonoidAlgebra ℂ Γ) 2} (hφ : φ ∈ equivariantCocycles a S)
    (w : singularCochain X (MonoidAlgebra ℂ Γ) 1) :
    cupValue a 2 2 4 z φ (equivariantCoboundary a w) = 0 := by
  have h := cupValue_singularChainBoundary ha 2 1 z φ w
  rw [hφ.2, cupValue_eq_zero_of_left hz hφ.1] at h
  have h0 : cupValue a (2 + 1) 1 (2 + 1 + 1) z (0 : singularCochain X (MonoidAlgebra ℂ Γ) 3) w =
      0 := by
    rw [← sub_self (0 : singularCochain X (MonoidAlgebra ℂ Γ) 3), cupValue_sub_left, sub_self]
  rw [h0, zero_add] at h
  simpa using h.symm

/-- **A cocycle becomes torsion** after a change by relative cocycles, when these have an
invertible intersection matrix and any further cocycle depends on them modulo coboundaries. -/
theorem exists_torsion_modification (ha : IsGroupCocycle a)
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3) {N : ℕ}
    (C : Fin N → singularCochain X (MonoidAlgebra ℂ Γ) 2) (hC : ∀ i, C i ∈ equivariantCocycles a S)
    (B : Matrix (Fin N) (Fin N) (MonoidAlgebra ℂ Γ))
    (hAB : Matrix.of (fun i j => equivariantPairing a z (C i) (C j)) * B = 1)
    (hBA : B * Matrix.of (fun i j => equivariantPairing a z (C i) (C j)) = 1)
    (hdep : ∀ φ : Fin (N + 1) → singularCochain X (MonoidAlgebra ℂ Γ) 2,
      (∀ i, equivariantCoboundary a (φ i) = 0) →
        ∃ r : Fin (N + 1) → MonoidAlgebra ℂ Γ, r ≠ 0 ∧
          ∃ w, equivariantCoboundary a w = ∑ i, op (r i) • φ i)
    {u : singularCochain X (MonoidAlgebra ℂ Γ) 2} (hu : equivariantCoboundary a u = 0) :
    ∃ u' : singularCochain X (MonoidAlgebra ℂ Γ) 2, equivariantCoboundary a u' = 0 ∧
      u' - u ∈ vanishingCochains S 2 ∧ (∀ i, equivariantPairing a z (C i) u' = 0) ∧
        ∃ s : MonoidAlgebra ℂ Γ, s ≠ 0 ∧ ∃ w, equivariantCoboundary a w = op s • u' := by
  set A : Matrix (Fin N) (Fin N) (MonoidAlgebra ℂ Γ) :=
    Matrix.of fun i j => equivariantPairing a z (C i) (C j)
  set r₀ : Fin N → MonoidAlgebra ℂ Γ :=
    B *ᵥ fun i => equivariantPairing a z (C i) u
  set u' := u - ∑ j, op (r₀ j) • C j with hu'
  have hlin : ∀ i (r : Fin N → MonoidAlgebra ℂ Γ),
      cupValue a 2 2 4 z (C i) (∑ j, op (r j) • C j) = (A *ᵥ r) i := fun i r => by
    simp [map_sum, Matrix.mulVec, dotProduct, A, equivariantPairing_eq_cupValue]
  have horth : ∀ i, equivariantPairing a z (C i) u' = 0 := fun i => by
    rw [equivariantPairing_eq_cupValue, hu', map_sub, hlin]
    simp [r₀, Matrix.mulVec_mulVec, hAB, equivariantPairing_eq_cupValue]
  have hδ : equivariantCoboundary a u' = 0 := by
    rw [hu', ← twistedCoboundary_apply, map_sub, map_sum]
    simp [hu, (hC _).2]
  refine ⟨u', hδ, mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, horth, ?_⟩
  · simp [hu', Finset.sum_apply,
      fun j => mem_relativeCochains_iff_forall.1 (hC j).1 σ hσ]
  obtain ⟨r, hr, w, hw⟩ := hdep (Fin.cons u' C) (Fin.cases (by simpa using hδ)
    fun i => by simpa using (hC i).2)
  rw [Fin.sum_univ_succ, Fin.cons_zero] at hw
  simp only [Fin.cons_succ] at hw
  have hA : A *ᵥ (fun j : Fin N => r j.succ) = 0 := funext fun i => by
    have h := cupValue_coboundary_eq_zero ha hz (hC i) w
    rwa [hw, map_add, map_smul, ← equivariantPairing_eq_cupValue, horth, smul_zero, zero_add,
      hlin] at h
  have hr' : (fun j : Fin N => r j.succ) = 0 := by
    have h := congrArg (B *ᵥ ·) hA
    simpa [Matrix.mulVec_mulVec, hBA] using h
  refine ⟨r 0, fun h0 => hr (funext (Fin.cases h0 (congrFun hr'))), w, ?_⟩
  simpa [congrFun hr'] using hw

/-- **The self-intersection of a torsion cocycle** which restricts on `S` to `ε α`: over a skew
field it is `ᾱ c p⁻² α`, for `c` the linking number of `ε`. -/
theorem map_cupValue_self (ha : IsGroupCocycle a)
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3) {K : Type*} [DivisionRing K]
    {j : MonoidAlgebra ℂ Γ →+* K} (hj : Function.Injective j) {p c α : MonoidAlgebra ℂ Γ}
    (hp0 : p ≠ 0) (hp : adjointElement p = p) (hpc : p * c = c * p)
    {ε : singularCochain X (MonoidAlgebra ℂ Γ) 2} {w : singularCochain X (MonoidAlgebra ℂ Γ) 1}
    (hw : equivariantCoboundary a w - op (p * p) • ε ∈ vanishingCochains S 2)
    (hc : cupValue a 1 2 3 (singularChainBoundary X 4 z) w ε = c)
    {u : singularCochain X (MonoidAlgebra ℂ Γ) 2} (hu : equivariantCoboundary a u = 0)
    (huS : u - op α • ε ∈ vanishingCochains S 2) {s : MonoidAlgebra ℂ Γ} (hs : s ≠ 0)
    {v : singularCochain X (MonoidAlgebra ℂ Γ) 1}
    (hv : equivariantCoboundary a v = op s • u) :
    j (cupValue a 2 2 4 z u u) = j (adjointElement α) * j c * (j p * j p)⁻¹ * j α := by
  set d := cupValue a 2 1 3 (singularChainBoundary X 4 z) ε w
  set Z := cupValue a 1 2 3 (singularChainBoundary X 4 z) v ε
  set I := cupValue a 2 2 4 z u u
  have hP : adjointElement (p * p) = p * p := by rw [adjointElement_mul, hp]
  have hd : p * p * d = p * p * c := by
    have h := cupValue_coboundary_comm ha z w w
    rw [cupValue_congr_left hz hw, cupValue_congr_right hz w hw, cupValue_smul_left, map_smul,
      hc, MulOpposite.smul_eq_mul_unop, unop_op, hP] at h
    rw [h, ← mul_assoc, ← hpc, mul_assoc, ← hpc, mul_assoc]
  have hZP : Z * (p * p) = adjointElement s * (adjointElement α * d) := by
    have h := cupValue_coboundary_comm ha z v w
    rw [hv, cupValue_smul_left, cupValue_congr_left hz huS, cupValue_smul_left,
      cupValue_congr_right hz v hw, map_smul, MulOpposite.smul_eq_mul_unop] at h
    exact h.symm
  have hZα : Z * α = adjointElement s * I := by
    have h := cupValue_singularChainBoundary ha 1 2 z v u
    rw [hu, map_zero, smul_zero, add_zero, hv, cupValue_smul_left,
      cupValue_congr_right hz v huS, map_smul, MulOpposite.smul_eq_mul_unop] at h
    exact h
  have hjp : j p ≠ 0 := (map_ne_zero_iff _ hj).2 hp0
  have hjs : j (adjointElement s) ≠ 0 :=
    (map_ne_zero_iff _ hj).2 fun h => hs (adjointElement_eq_zero.1 h)
  have hdc : d = c := hj (mul_left_cancel₀ (mul_ne_zero hjp hjp) (by simp [← map_mul, hd]))
  rw [hdc] at hZP
  refine mul_left_cancel₀ hjs ?_
  rw [← map_mul, ← hZα, map_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [eq_mul_inv_iff_mul_eq₀ (mul_ne_zero hjp hjp), ← map_mul, ← map_mul, hZP, map_mul, map_mul,
    mul_assoc]

/-- A torsion cocycle which restricts on `S` to `ε (1 + p y)` puts the linking number `c` of `ε`
into `pR + Rp`. -/
theorem exists_eq_add_of_torsion_extension (ha : IsGroupCocycle a)
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3) {K : Type*} [DivisionRing K]
    {j : MonoidAlgebra ℂ Γ →+* K} (hj : Function.Injective j) {p c y : MonoidAlgebra ℂ Γ}
    (hp0 : p ≠ 0) (hp : adjointElement p = p) (hpc : p * c = c * p)
    {ε : singularCochain X (MonoidAlgebra ℂ Γ) 2} {w : singularCochain X (MonoidAlgebra ℂ Γ) 1}
    (hw : equivariantCoboundary a w - op (p * p) • ε ∈ vanishingCochains S 2)
    (hc : cupValue a 1 2 3 (singularChainBoundary X 4 z) w ε = c)
    {u : singularCochain X (MonoidAlgebra ℂ Γ) 2} (hu : equivariantCoboundary a u = 0)
    (huS : u - op (1 + p * y) • ε ∈ vanishingCochains S 2) {s : MonoidAlgebra ℂ Γ} (hs : s ≠ 0)
    {v : singularCochain X (MonoidAlgebra ℂ Γ) 1}
    (hv : equivariantCoboundary a v = op s • u) :
    ∃ x x' : MonoidAlgebra ℂ Γ, c = p * x + x' * p := by
  set I := cupValue a 2 2 4 z u u
  have hI : j I = j (adjointElement (1 + p * y)) * j c * (j p * j p)⁻¹ * j (1 + p * y) :=
    map_cupValue_self ha hz hj hp0 hp hpc hw hc hu huS hs hv
  have hjp : j p ≠ 0 := (map_ne_zero_iff _ hj).2 hp0
  have hcenter : j p * (j c * (j p * j p)⁻¹ * j p) = j c := by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, hpc, map_mul, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel_right₀ hjp, mul_assoc, inv_mul_cancel₀ hjp, mul_one]
  have key : p * I * p = (1 + p * adjointElement y) * c * (1 + y * p) := hj <| by
    have hl : p * adjointElement (1 + p * y) = (1 + p * adjointElement y) * p := by
      rw [adjointElement_add, adjointElement_one, adjointElement_mul, hp]
      noncomm_ring
    have hr : (1 + p * y) * p = p * (1 + y * p) := by noncomm_ring
    calc j (p * I * p)
        = j (p * adjointElement (1 + p * y)) * (j c * (j p * j p)⁻¹) * j ((1 + p * y) * p) := by
          simp only [map_mul, hI, mul_assoc]
      _ = j (1 + p * adjointElement y) * (j p * (j c * (j p * j p)⁻¹ * j p)) *
            j (1 + y * p) := by
          rw [hl, hr]
          simp only [map_mul, mul_assoc]
      _ = j ((1 + p * adjointElement y) * c * (1 + y * p)) := by
          rw [hcenter, map_mul, map_mul]
  refine ⟨I * p - adjointElement y * c - adjointElement y * c * y * p, -(c * y), ?_⟩
  rw [mul_sub, mul_sub, ← mul_assoc p I p, key]
  noncomm_ring

/-- **The step**: no cocycle restricts on `S` to `ε (1 + p y)` unless the linking number `c` of
`ε` lies in `pR + Rp`. -/
theorem exists_eq_add_of_extension (ha : IsGroupCocycle a)
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3) {K : Type*} [DivisionRing K]
    {j : MonoidAlgebra ℂ Γ →+* K} (hj : Function.Injective j) {N : ℕ}
    (C : Fin N → singularCochain X (MonoidAlgebra ℂ Γ) 2) (hC : ∀ i, C i ∈ equivariantCocycles a S)
    (B : Matrix (Fin N) (Fin N) (MonoidAlgebra ℂ Γ))
    (hAB : Matrix.of (fun i j => equivariantPairing a z (C i) (C j)) * B = 1)
    (hBA : B * Matrix.of (fun i j => equivariantPairing a z (C i) (C j)) = 1)
    (hdep : ∀ φ : Fin (N + 1) → singularCochain X (MonoidAlgebra ℂ Γ) 2,
      (∀ i, equivariantCoboundary a (φ i) = 0) →
        ∃ r : Fin (N + 1) → MonoidAlgebra ℂ Γ, r ≠ 0 ∧
          ∃ w, equivariantCoboundary a w = ∑ i, op (r i) • φ i)
    {p c y : MonoidAlgebra ℂ Γ} (hp0 : p ≠ 0) (hp : adjointElement p = p) (hpc : p * c = c * p)
    {ε : singularCochain X (MonoidAlgebra ℂ Γ) 2} {w : singularCochain X (MonoidAlgebra ℂ Γ) 1}
    (hw : equivariantCoboundary a w - op (p * p) • ε ∈ vanishingCochains S 2)
    (hc : cupValue a 1 2 3 (singularChainBoundary X 4 z) w ε = c)
    {u : singularCochain X (MonoidAlgebra ℂ Γ) 2} (hu : equivariantCoboundary a u = 0)
    (huS : u - op (1 + p * y) • ε ∈ vanishingCochains S 2) :
    ∃ x x' : MonoidAlgebra ℂ Γ, c = p * x + x' * p := by
  obtain ⟨u', hu', hd, -, s, hs, v, hv⟩ := exists_torsion_modification ha hz C hC B hAB hBA hdep hu
  refine exists_eq_add_of_torsion_extension (y := y) ha hz hj hp0 hp hpc hw hc hu' ?_ hs hv
  have := (relativeCochains ℤ X (MonoidAlgebra ℂ Γ) S 2).add_mem hd huS
  rwa [sub_add_sub_cancel] at this

/-- **No extension**: when `p` and `c` come from the algebra of an abelian subgroup, where `p`
does not divide `c`, no cocycle restricts on `S` to `ε (1 + p y)`. -/
theorem not_exists_extension (ha : IsGroupCocycle a)
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3) {K : Type*} [DivisionRing K]
    {j : MonoidAlgebra ℂ Γ →+* K} (hj : Function.Injective j) {N : ℕ}
    (C : Fin N → singularCochain X (MonoidAlgebra ℂ Γ) 2) (hC : ∀ i, C i ∈ equivariantCocycles a S)
    (B : Matrix (Fin N) (Fin N) (MonoidAlgebra ℂ Γ))
    (hAB : Matrix.of (fun i j => equivariantPairing a z (C i) (C j)) * B = 1)
    (hBA : B * Matrix.of (fun i j => equivariantPairing a z (C i) (C j)) = 1)
    (hdep : ∀ φ : Fin (N + 1) → singularCochain X (MonoidAlgebra ℂ Γ) 2,
      (∀ i, equivariantCoboundary a (φ i) = 0) →
        ∃ r : Fin (N + 1) → MonoidAlgebra ℂ Γ, r ≠ 0 ∧
          ∃ w, equivariantCoboundary a w = ∑ i, op (r i) • φ i)
    {H : Type*} [CommGroup H] {f : H →* Γ} (hf : Function.Injective f) {p c : MonoidAlgebra ℂ H}
    (hp : adjointElement (MonoidAlgebra.mapDomain f p) = MonoidAlgebra.mapDomain f p)
    (hpc : ¬ p ∣ c) (hp0 : p ≠ 0)
    {ε : singularCochain X (MonoidAlgebra ℂ Γ) 2} {w : singularCochain X (MonoidAlgebra ℂ Γ) 1}
    (hw : equivariantCoboundary a w -
      op (MonoidAlgebra.mapDomain f p * MonoidAlgebra.mapDomain f p) • ε ∈ vanishingCochains S 2)
    (hc : cupValue a 1 2 3 (singularChainBoundary X 4 z) w ε = MonoidAlgebra.mapDomain f c)
    (y : MonoidAlgebra ℂ Γ) {u : singularCochain X (MonoidAlgebra ℂ Γ) 2}
    (hu : equivariantCoboundary a u = 0) :
    u - op (1 + MonoidAlgebra.mapDomain f p * y) • ε ∉ vanishingCochains S 2 := fun huS => by
  have hne : MonoidAlgebra.mapDomain f p ≠ 0 := fun h => hp0 (by
    simpa [comapDomain_mapDomain hf] using congrArg (MonoidAlgebra.comapDomain f hf) h)
  obtain ⟨x, x', h⟩ := exists_eq_add_of_extension ha hz hj C hC B hAB hBA hdep hne hp
    (by rw [← MonoidAlgebra.mapDomain_mul, mul_comm, MonoidAlgebra.mapDomain_mul]) hw hc hu huS
  exact mapDomain_ne_add hf (fun q => Commute.all p q) hpc x x' h.symm

end TopologicalFour.InfiniteRank

end
