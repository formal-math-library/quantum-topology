/-
Pulling back and regauging the twisted intersection pairing.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Pairing
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.SmallCochains
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Nondegenerate
import Canon.Lemmas.TopologicalFour.LTwoSignature.Gauge

/-!
# Transport of twisted intersection pairings

A change of trivialisation carries twisted cochains to those of the changed cocycle and keeps all
intersection numbers, so it keeps the signature of the pairing; twisted cocycles pull back along
maps, and intersection numbers on a pushed forward chain are those of the pull backs.

## Main results

* `FarTopology.Rho.pathSimplex_eq_ofPath`: the two simplices of a path agree.
* `FarTopology.Rho.isGroupCocycle_of_isCocycle`: the two forms of the cocycle condition agree.
* `FarTopology.Rho.hasPairingSignature_gauge`: regauging keeps the signature.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rho

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {Γ : Type} [Group Γ]
  {a : singularCochain X Γ 1} {n : ℕ}

omit [TopologicalSpace Y] [Group Γ] in
/-- The simplex of a path in the definition of the rho invariant is the simplex of the path. -/
theorem pathSimplex_eq_ofPath {x y : X} (γ : Path x y) :
    IsRhoInvariant.pathSimplex γ = ofPath γ :=
  ext_toMap fun z => by
    rw [toMap_ofPath]
    rfl

/-- A cocycle in the sense of twisted chains is a group cocycle. -/
theorem isGroupCocycle_of_isCocycle (ha : Twisted.IsCocycle a) : IsGroupCocycle a := by
  intro σ
  rw [← label_toMap_vertex (a := a) σ 0 1 (by decide),
    ← label_toMap_vertex (a := a) σ 1 2 (by decide),
    ← label_toMap_vertex (a := a) σ 0 2 (by decide)]
  exact Twisted.label_mul _ ha _ _ _ _

/-- Cocycles pull back to cocycles. -/
theorem isGroupCocycle_pullCochain (ha : IsGroupCocycle a) (g : C(Y, X)) :
    IsGroupCocycle (pullCochain g a) :=
  fun σ => ha ((TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋2⦌) σ)

omit [Group Γ] in
/-- Cochains vanishing on a set pull back to cochains vanishing on the sets mapped into it. -/
theorem pullCochain_mem_vanishingCochains (g : C(Y, X)) {S : Set X} {T : Set Y}
    (hT : Set.MapsTo g T S) {φ : singularCochain X (MonoidAlgebra ℂ Γ) n}
    (hφ : φ ∈ vanishingCochains S n) : pullCochain g φ ∈ vanishingCochains T n :=
  mem_relativeCochains_iff_forall.2 fun _ hσ =>
    mem_relativeCochains_iff_forall.1 hφ _ fun s => hT (hσ s)

/-- A twisted cochain in the changed trivialisation. -/
def gaugeCochain (u : X → Γ) (φ : singularCochain X (MonoidAlgebra ℂ Γ) n) :
    singularCochain X (MonoidAlgebra ℂ Γ) n :=
  fun σ => MonoidAlgebra.single (u (toMap σ (stdSimplex.vertex 0)))⁻¹ 1 * φ σ

/-- The edge values of a regauged cocycle. -/
theorem edgeValue_gauge (u : X → Γ) (i j : Fin (n + 1)) (h : i ≤ j)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    edgeValue (Twisted.gauge u a) i j h σ =
      (u (toMap σ (stdSimplex.vertex i)))⁻¹ * edgeValue a i j h σ *
        u (toMap σ (stdSimplex.vertex j)) := by
  simp only [edgeValue, Twisted.gauge, toMap_map_op_apply, stdSimplex.map_vertex]
  rfl

/-- Regauging keeps the cocycle condition. -/
theorem isGroupCocycle_gauge (ha : IsGroupCocycle a) (u : X → Γ) :
    IsGroupCocycle (Twisted.gauge u a) :=
  isGroupCocycle_of_isCocycle ((isCocycle_of_isGroupCocycle ha).gauge u)

/-- Regauging commutes with the twisted coboundary. -/
theorem equivariantCoboundary_gaugeCochain (u : X → Γ)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) n) :
    equivariantCoboundary (Twisted.gauge u a) (gaugeCochain u φ) =
      gaugeCochain u (equivariantCoboundary a φ) := by
  funext σ
  simp only [equivariantCoboundary, gaugeCochain, Twisted.toMap_δ_vertex, edgeValue_gauge,
    mul_add, Finset.mul_sum, mul_smul_comm]
  rw [Fin.succAbove_zero, Fin.succ_zero_eq_one, ← mul_assoc, ← mul_assoc,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_inv_cancel_right,
    mul_one]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Fin.succ_succAbove_zero]

/-- Regauging keeps the cochains that vanish on a set. -/
theorem gaugeCochain_mem_vanishingCochains (u : X → Γ) {S : Set X}
    {φ : singularCochain X (MonoidAlgebra ℂ Γ) n} (hφ : φ ∈ vanishingCochains S n) :
    gaugeCochain u φ ∈ vanishingCochains S n :=
  mem_relativeCochains_iff_forall.2 fun σ hσ => by
    rw [gaugeCochain, mem_relativeCochains_iff_forall.1 hφ σ hσ, mul_zero]

/-- Regauging keeps the relative cocycles. -/
theorem gaugeCochain_mem_equivariantCocycles (u : X → Γ) {S : Set X}
    {φ : singularCochain X (MonoidAlgebra ℂ Γ) 2} (hφ : φ ∈ equivariantCocycles a S) :
    gaugeCochain u φ ∈ equivariantCocycles (Twisted.gauge u a) S :=
  ⟨gaugeCochain_mem_vanishingCochains u hφ.1, by
    rw [equivariantCoboundary_gaugeCochain, hφ.2]
    funext σ
    exact mul_zero _⟩

/-- Regauging there and back. -/
theorem gaugeCochain_gaugeCochain (u v : X → Γ) (φ : singularCochain X (MonoidAlgebra ℂ Γ) n) :
    gaugeCochain v (gaugeCochain u φ) = gaugeCochain (fun x => u x * v x) φ := by
  funext σ
  simp only [gaugeCochain, ← mul_assoc, MonoidAlgebra.single_mul_single, mul_inv_rev, mul_one]

/-- The values of products are unchanged by a change of trivialisation. -/
theorem cupValue_gaugeCochain (u : X → Γ) (p q : ℕ) (c : singularChain X n) (hpq : n = p + q)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) p) (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    cupValue (Twisted.gauge u a) p q n c (gaugeCochain u φ) (gaugeCochain u ψ) =
      cupValue a p q n c φ ψ := by
  rw [cupValue_apply, cupValue_apply]
  congr 1
  refine congrArg _ (funext fun σ => ?_)
  subst hpq
  have hf : (frontFace p (p + q)).toOrderHom 0 = 0 := Fin.ext (Nat.zero_min _)
  simp only [twistedCup, edgeFromZero, gaugeCochain, toMap_map_op_apply, stdSimplex.map_vertex,
    hf, edgeValue_gauge,
    adjointElement_mul, adjointElement_single, map_one, inv_inv]
  simp only [← mul_assoc]
  simp only [mul_assoc (adjointElement _), MonoidAlgebra.single_mul_single, mul_one]
  congr 3
  group

/-- Regauging keeps the intersection numbers. -/
theorem equivariantPairing_gauge (u : X → Γ) (z : singularChain X 4)
    (φ ψ : singularCochain X (MonoidAlgebra ℂ Γ) 2) :
    equivariantPairing (Twisted.gauge u a) z (gaugeCochain u φ) (gaugeCochain u ψ) =
      equivariantPairing a z φ ψ := by
  rw [equivariantPairing_eq_cupValue, equivariantPairing_eq_cupValue,
    cupValue_gaugeCochain u 2 2 z rfl]

/-- Regauging keeps the signature of the intersection pairing. -/
theorem hasPairingSignature_gauge (u : X → Γ) {z : singularChain X 4} {S : Set X}
    (hB : ∀ x y, cocyclePairing (Twisted.gauge u a) z S x y =
      adjointElement (cocyclePairing (Twisted.gauge u a) z S y x))
    {s : ℝ} (h : HasPairingSignature (cocyclePairing a z S) s) :
    HasPairingSignature (cocyclePairing (Twisted.gauge u a) z S) s := by
  refine HasPairingSignature.of_map
    (fun x => ⟨gaugeCochain u x.1, gaugeCochain_mem_equivariantCocycles u x.2⟩)
    (fun x x' => equivariantPairing_gauge u z x.1 x'.1) hB (fun y => ?_) h
  have hback : Twisted.gauge (fun x => (u x)⁻¹) (Twisted.gauge u a) = a := funext fun e => by
    simp [Twisted.gauge, mul_assoc]
  refine ⟨⟨gaugeCochain (fun x => (u x)⁻¹) y.1, ?_⟩, fun w => ?_⟩
  · have := gaugeCochain_mem_equivariantCocycles (fun x => (u x)⁻¹) y.2
    rwa [hback] at this
  · refine congrArg (fun φ => equivariantPairing (Twisted.gauge u a) z φ w.1) ?_
    show y.1 = gaugeCochain u (gaugeCochain (fun x => (u x)⁻¹) y.1)
    rw [gaugeCochain_gaugeCochain]
    funext σ
    simp [gaugeCochain, ← MonoidAlgebra.one_def]

end FarTopology.Rho
