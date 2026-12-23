/-
Twisted Poincaré–Lefschetz duality on compact four-manifolds, with coefficients in a ring.
-/
import Canon.Lemmas.TopManifold.EquivariantHomology.Coefficients.ClosedDuality
import Canon.Lemmas.TopManifold.EquivariantHomology.CompactDuality

/-!
# Twisted Poincaré–Lefschetz duality with coefficients

Let `S` be a ring with involution over the group algebra.  On a compact four-manifold `V` with a
relative fundamental cycle `z` every cycle of degree two with coefficients in `S` is homologous to
the cap product of `z` with a relative twisted cocycle with values in `S`.  The double of `V` is
closed and folds onto `V`; duality on the double gives a cocycle, and the difference of its
restrictions to the two copies of `V` vanishes on the boundary.

## Main definitions

* `TopManifold.EquivariantHomology.extendCocycles`: the relative cocycles with values in `S`.

## Main results

* `TopManifold.EquivariantHomology.exists_extendCap_sub_eq`: the surjectivity.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing Set Topology
open TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank

noncomputable section

namespace TopManifold.EquivariantHomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {Γ : Type} [Group Γ]
  {a : singularCochain X Γ 1} {n : ℕ} {S : Type} [Ring S] (ι : MonoidAlgebra ℂ Γ →+* S)

/-- The relative twisted `2`-cocycles with values in the ring `S`: they are zero on the simplices of
the subspace and on boundaries. -/
def extendCocycles (a : singularCochain X Γ 1) (B : Set X) : Set (singularCochain X S 2) :=
  {φ | φ ∈ relativeCochains ℤ X S B 2 ∧
    ∀ c, Finsupp.linearCombination S φ (extendBoundary ι a 2 c) = 0}

variable (S) in
/-- The chains with coefficients in `S` push forward along a continuous map. -/
def extendPush (f : C(Y, X)) (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌ →₀ S) →ₗ[S]
      ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ S) :=
  Finsupp.lmapDomain _ _ ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌))

/-- The value of a cochain on a pushed chain is that of the pulled back cochain. -/
theorem linearCombination_extendPush (f : C(Y, X)) (ψ : singularCochain X S n)
    (x : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌ →₀ S) :
    Finsupp.linearCombination S ψ (extendPush S f n x) =
      Finsupp.linearCombination S (pullCochain f ψ) x :=
  Finsupp.linearCombination_mapDomain _ _ _

/-- The boundary of a pushed chain. -/
theorem extendBoundary_extendPush (f : C(Y, X))
    (x : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n + 1⦌ →₀ S) :
    extendBoundary ι a n (extendPush S f (n + 1) x) =
      extendPush S f n (extendBoundary ι (pullCochain f a) n x) := by
  have h : ∀ c : CoverChain ℂ Y Γ n,
      extendChain ι (coverPush Γ f n c) = extendPush S f n (extendChain ι c) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c c' h h' => rw [map_add, map_add, map_add, map_add, h, h']
    | single τ r => simp [coverPush, extendPush, Finsupp.mapDomain_single]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [map_add, map_add, map_add, map_add, hx, hx']
  | single τ s =>
    have h1 := coverBoundary_coverPush (a := a) f (Finsupp.single τ (1 : MonoidAlgebra ℂ Γ))
    rw [coverPush, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, coverBoundary, coverBoundary,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul] at h1
    rw [extendPush, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, extendBoundary,
      extendBoundary, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul,
      ← h, h1]

/-- Pushing forward along a composite. -/
theorem extendPush_extendPush {Z : Type} [TopologicalSpace Z] (f : C(Y, X)) (g : C(X, Z))
    (x : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌ →₀ S) :
    extendPush S g n (extendPush S f n x) = extendPush S (g.comp f) n x :=
  (Finsupp.mapDomain_comp (f := _) (g := _)).symm

/-- Pushing forward along the identity. -/
theorem extendPush_id (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ S) :
    extendPush S (.id X) n x = x :=
  Finsupp.mapDomain_id

variable [StarRing S]

/-- The cap product with a pushed chain. -/
theorem extendCap_singularChainPush (f : C(Y, X)) (z : singularChain Y 4)
    (φ : singularCochain X S 2) :
    extendCap ι a 2 2 4 (singularChainPush 4 f z) φ =
      extendPush S f 2 (extendCap ι (pullCochain f a) 2 2 4 z (pullCochain f φ)) := by
  rw [extendCap, singularChainPush, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain,
    extendCap, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun τ _ => ?_
  rw [map_zsmul, extendPush, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

/-- The cap product is additive in the cochain. -/
theorem extendCap_sub (z : singularChain X 4) (φ φ' : singularCochain X S 2) :
    extendCap ι a 2 2 4 z (φ - φ') = extendCap ι a 2 2 4 z φ - extendCap ι a 2 2 4 z φ' := by
  simp only [extendCap, Finsupp.linearCombination_apply, Pi.sub_apply, star_sub, sub_mul,
    Finsupp.single_sub, smul_sub, Finsupp.sum_sub]

/-- **Twisted Poincaré–Lefschetz duality** with coefficients, as surjectivity of the cap product in
the middle degree: on a compact four-manifold a cycle of degree two with coefficients in the ring is
homologous to the cap product of the relative fundamental cycle with a relative twisted cocycle. -/
theorem exists_extendCap_sub_eq {ι : MonoidAlgebra ℂ Γ →+* S}
    (hι : ∀ r, ι (adjointElement r) = star (ι r)) [CompactSpace X]
    (hX : IsTopologicalManifold 4 X) (ha : IsGroupCocycle a) {z : singularChain X 4}
    (hz : IsRelativeFundamentalCycle z) {x : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ →₀ S}
    (hx : extendBoundary ι a 1 x = 0) :
    ∃ φ ∈ extendCocycles ι a (boundary 4 X),
      ∃ w, extendCap ι a 2 2 4 z φ - x = extendBoundary ι a 2 w := by
  have := hX.t2Space
  let i : C(boundary 4 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : IsEmbedding i := .subtypeVal
  have hb : range i = boundary 4 X := Subtype.range_coe
  obtain ⟨D, _, _, _, _, ⟨G⟩⟩ := FarTopology.Rho.exists_glued hX hX hi hi hb hb
  obtain ⟨zM, hzM⟩ := hz.1
  have he : singularChainBoundary X 4 z =
      singularChainPush 3 i zM + singularChainBoundary X 4 0 := by
    rw [map_zero, add_zero, ← hzM]
    rfl
  have hZ := G.isLocallyGenerating hX hX hb hb hz (zero_mem _) he hz (zero_mem _) he
  obtain ⟨r, hA, hB⟩ := exists_fold G
  let _ : MetricSpace D := TopologicalSpace.metrizableSpaceMetric D
  have hpull : ∀ {e : C(X, D)}, r.comp e = .id X → pullCochain e (pullCochain r a) = a :=
    fun {e} he => by
      show pullCochain (r.comp e) a = a
      rw [he]
      rfl
  have hpush : ∀ {e : C(X, D)}, r.comp e = .id X → ∀ φ : singularCochain D S 2,
      extendPush S r 2 (extendCap ι (pullCochain r a) 2 2 4 (singularChainPush 4 e z) φ) =
        extendCap ι a 2 2 4 z (pullCochain e φ) := fun {e} he φ => by
    rw [extendCap_singularChainPush, extendPush_extendPush, he, extendPush_id, hpull he]
  obtain ⟨φ, hφ, w, hw⟩ := exists_cocycle_extendCap_sub_eq hι G.exists_chart hZ
    (FarTopology.Rho.isGroupCocycle_pullCochain ha r) (x := extendPush S G.eA 2 x) (by
      rw [extendBoundary_extendPush, hpull hA, hx, map_zero])
  have hcoc : ∀ {e : C(X, D)}, r.comp e = .id X → ∀ c,
      Finsupp.linearCombination S (pullCochain e φ) (extendBoundary ι a 2 c) = 0 :=
    fun {e} he c => by
      rw [← linearCombination_extendPush, ← hφ (extendPush S e 3 c), extendBoundary_extendPush,
        hpull he]
  refine ⟨pullCochain G.eA φ - pullCochain G.eB φ, ⟨?_, fun c => ?_⟩, extendPush S r 3 w, ?_⟩
  · show pullCochain (G.eA.comp i) φ - pullCochain (G.eB.comp i) φ = 0
    rw [G.eA_comp, G.eB_comp, sub_self]
  · have h := (hcoc hA c).trans (hcoc hB c).symm
    simp only [Finsupp.linearCombination_apply, Pi.sub_apply, smul_sub, Finsupp.sum_sub] at h ⊢
    rw [h, sub_self]
  · have h : ∀ c c' : singularChain D 4, extendCap ι (pullCochain r a) 2 2 4 (c - c') φ =
        extendCap ι (pullCochain r a) 2 2 4 c φ - extendCap ι (pullCochain r a) 2 2 4 c' φ :=
      fun c c' => map_sub _ _ _
    rw [extendBoundary_extendPush, ← hw, map_sub, extendPush_extendPush, hA, extendPush_id,
      sub_zero, h, map_sub, hpush hA, hpush hB, extendCap_sub]

end TopManifold.EquivariantHomology

end
