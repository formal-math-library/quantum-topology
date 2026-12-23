/-
The intersection pairing of a closed manifold through the matrices of a nerve.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Duality.CupExtend
import Canon.Lemmas.TopologicalTheories.Rank.Duality.SmallCycle
import Canon.Lemmas.TopologicalTheories.Rho.Closed.MiddleDegree
import Canon.Lemmas.TopologicalTheories.Rho.Closed.Symmetry
import Canon.Lemmas.TopologicalTheories.Rho.Closed.TwistedDuality
import Canon.Lemmas.TopologicalTheories.Rho.Duality.Controlled
import Canon.Lemmas.TopologicalTheories.Rho.Solution.NerveMatrices

/-!
# The intersection pairing through a nerve

On a fine nerve of a closed four-manifold the twist of the symmetrised cup product restricted to
cocycles of degree two is the intersection pairing of their extensions, and every twisted cocycle
differs from an extension by a coboundary.  So the signature of the intersection pairing is that
of the twisted chain form of the symmetrised cup product.

## Main results

* `FarTopology.Rho.hasPairingSignature_cocyclePairing_chainForm`: the signature through the nerve.
-/

open Finsupp Matrix AlgebraicTopology GroupRing SingularSubdivision
open TopManifold TopManifold.IsEquivariantL2Signature
open TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank
open FarTopology.Rho.Duality (Idx idxPos coboundary cupMatrix cupBlock symmetrise smallCycle)

noncomputable section

open scoped Classical

namespace FarTopology.Rho

attribute [local instance] groupStarRing

variable {X : Type} [MetricSpace X] {ε : ℝ} (N : Nerve X ε) {Γ : Type} [Group Γ]

/-- The degree of a tuple of the nerve. -/
def idxDegree (i : Idx N 4) : ℕ := i.1

/-- The component of degree two of a column. -/
def middlePart (x : Idx N 4 → MonoidAlgebra ℂ Γ) : N.Tuple 2 → MonoidAlgebra ℂ Γ :=
  fun v => x ⟨⟨2, by norm_num⟩, v⟩

/-- A column with one component, in degree two. -/
def ofMiddle (u : N.Tuple 2 → MonoidAlgebra ℂ Γ) : Idx N 4 → MonoidAlgebra ℂ Γ :=
  fun i => if h : (i.1 : ℕ) = 2 then u (h ▸ i.2) else 0

/-- The component of a column with one component. -/
theorem middlePart_ofMiddle (u : N.Tuple 2 → MonoidAlgebra ℂ Γ) :
    middlePart N (ofMiddle N u) = u :=
  funext fun _ => by simp [middlePart, ofMiddle]

omit [Group Γ] in
/-- A sum over the tuples of a column with one component is a sum in degree two. -/
theorem sum_eq_sum_middle {M : Type*} [AddCommMonoid M] (f : Idx N 4 → M)
    (h : ∀ i, idxDegree N i ≠ 2 → f i = 0) :
    ∑ i, f i = ∑ v : N.Tuple 2, f ⟨⟨2, by norm_num⟩, v⟩ := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_eq_single (⟨2, by norm_num⟩ : Fin (4 + 2))
    (fun q _ hq => Finset.sum_eq_zero fun v _ => h _ fun e => hq (Fin.ext e))
    fun hn => absurd (Finset.mem_univ _) hn

variable (c : X → X → Γ)

/-- The twisted coboundary of the nerve raises the degree by one. -/
theorem idxDegree_of_coboundary (i j : Idx N 4)
    (h : ratTwist c (idxPos N 4) (coboundary N 4) i j ≠ 0) :
    idxDegree N i = idxDegree N j + 1 := by
  by_contra hne
  refine h ?_
  have h0 : coboundary N 4 i j = 0 :=
    congrFun (congrFun (Duality.upFam_of_ne (N := N) (fun l => Duality.opBlock (N.tupleBdry l))
      hne) i.2) j.2
  simp [ratTwist, twist, h0]

/-- The twisted symmetrised product pairs complementary degrees. -/
theorem idxDegree_of_symmetrise (z : singularChain X 4) (i j : Idx N 4)
    (h : ratTwist c (idxPos N 4) (symmetrise (cupMatrix N z)) i j ≠ 0) :
    idxDegree N i + idxDegree N j = 2 * 2 := by
  by_contra hne
  refine h ?_
  have h1 : cupMatrix N z i j = 0 := by_contra fun h' => hne (Duality.isSupported_cupMatrix i j h')
  have h2 : cupMatrix N z j i = 0 := by_contra fun h' =>
    hne ((add_comm _ _).trans (Duality.isSupported_cupMatrix j i h'))
  simp [ratTwist, twist, symmetrise, h1, h2]

/-- On a column of degree two the twisted coboundary is the coboundary of the nerve. -/
theorem mulVec_coboundary_middle {x : Idx N 4 → MonoidAlgebra ℂ Γ}
    (hx : ∀ i, idxDegree N i ≠ 2 → x i = 0) (w : N.Tuple 3) :
    ((ratTwist c (idxPos N 4) (coboundary N 4)) *ᵥ x) ⟨⟨3, by norm_num⟩, w⟩ =
      N.tupleCobdry (groupAlgebraAct Γ) c (middlePart N x) w := by
  rw [← cobdryMatrix_mulVec, mulVec, dotProduct,
    sum_eq_sum_middle N _ fun j hj => by rw [hx j hj, mul_zero]]
  refine Finset.sum_congr rfl fun v _ => congrArg (· * _) ?_
  show MonoidAlgebra.single _ ((algebraMap ℚ ℂ)
    (Duality.upFam N (fun l => Duality.opBlock (N.tupleBdry l)) 3 2 w v)) = _
  rw [Duality.upFam_self]
  simp [cobdryMatrix, twist, coefficientMatrix, Duality.opBlock, idxPos]

/-- The coboundary of a column of degree two vanishes outside degree three. -/
theorem mulVec_coboundary_eq_zero {x : Idx N 4 → MonoidAlgebra ℂ Γ}
    (hx : ∀ i, idxDegree N i ≠ 2 → x i = 0) {i : Idx N 4} (hi : idxDegree N i ≠ 3) :
    ((ratTwist c (idxPos N 4) (coboundary N 4)) *ᵥ x) i = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : idxDegree N j = 2
  · show ratTwist c (idxPos N 4) (coboundary N 4) i j * x j = 0
    rw [show ratTwist c (idxPos N 4) (coboundary N 4) i j = 0 from by_contra fun h => hi (by
      rw [idxDegree_of_coboundary N c i j h, hj]), zero_mul]
  · rw [hx j hj, mul_zero]

variable {a : singularCochain X Γ 1} {z : singularChain X 4} {ρ : ℝ}

/-- Every cochain vanishes on the empty set. -/
theorem mem_equivariantCocycles_empty {φ : singularCochain X (MonoidAlgebra ℂ Γ) 2}
    (hφ : equivariantCoboundary a φ = 0) : φ ∈ equivariantCocycles a ∅ :=
  ⟨mem_relativeCochains_iff_forall.2 fun _ hσ => (hσ (stdSimplex.vertex 0)).elim, hφ⟩

/-- On cocycles the small chain of a cycle has the values of the cycle. -/
theorem cupValue_smallCycle_of_cocycle (ha : IsGroupCocycle a)
    (hz : singularChainBoundary X 4 z = 0) {φ ψ : singularCochain X (MonoidAlgebra ℂ Γ) 2}
    (hφ : equivariantCoboundary a φ = 0) (hψ : equivariantCoboundary a ψ = 0) :
    cupValue a 2 2 4 (smallCycle N z) φ ψ = cupValue a 2 2 4 z φ ψ := by
  obtain ⟨w, hw⟩ := Rank.exists_smallCycle_sub_eq_boundary N (n := 3) hz
  have h := cupValue_singularChainBoundary ha 2 2 w φ ψ
  rw [hφ, hψ, map_zero, smul_zero, add_zero,
    show cupValue a (2 + 1) 2 (2 + 2 + 1) w (0 : singularCochain X (MonoidAlgebra ℂ Γ) 3) ψ = 0 by
      rw [← sub_self (0 : singularCochain X (MonoidAlgebra ℂ Γ) 3), cupValue_sub_left, sub_self],
    show singularChainBoundary X (2 + 2 + 1) w = smallCycle N z - z from hw, cupValue_apply,
    map_sub, sub_eq_zero] at h
  exact h

variable {c} (hε : 0 < ε) (hρ : 12 * ε ≤ ρ) (hc : IsLocalCocycle ρ c)
  (hac : Twisted.IsEdgeValue ρ c a) (ha : IsGroupCocycle a)
include hε hρ hc hac ha

/-- The extension of a cocycle of degree two of the nerve is a cocycle. -/
theorem extendCochain_middlePart_mem {x : Idx N 4 → MonoidAlgebra ℂ Γ}
    (hx : ∀ i, idxDegree N i ≠ 2 → x i = 0)
    (hdx : (ratTwist c (idxPos N 4) (coboundary N 4)) *ᵥ x = 0) :
    N.extendCochain (groupAlgebraAct Γ) c a (middlePart N x) ∈ equivariantCocycles a ∅ := by
  refine mem_equivariantCocycles_empty ?_
  rw [equivariantCoboundary_eq_cobdry ha,
    N.cobdry_extendCochain hε (by linarith) hc hac (isCocycle_of_isGroupCocycle ha),
    show N.tupleCobdry (groupAlgebraAct Γ) c (middlePart N x) = 0 from funext fun w => by
      rw [← mulVec_coboundary_middle N c hx w, hdx]
      rfl]
  exact map_zero (extendLinearMap N 3 c a)

/-- **The twisted product of the nerve is the intersection pairing** of the extensions. -/
theorem formPairing_symmetrise_eq (hz : singularChainBoundary X 4 z = 0)
    {x y : Idx N 4 → MonoidAlgebra ℂ Γ} (hx : ∀ i, idxDegree N i ≠ 2 → x i = 0)
    (hy : ∀ i, idxDegree N i ≠ 2 → y i = 0)
    (hdx : (ratTwist c (idxPos N 4) (coboundary N 4)) *ᵥ x = 0)
    (hdy : (ratTwist c (idxPos N 4) (coboundary N 4)) *ᵥ y = 0) :
    formPairing (ratTwist c (idxPos N 4) (symmetrise (cupMatrix N z))) x y =
      equivariantPairing a z (N.extendCochain (groupAlgebraAct Γ) c a (middlePart N x))
        (N.extendCochain (groupAlgebraAct Γ) c a (middlePart N y)) := by
  have hP : ∀ {x y : Idx N 4 → MonoidAlgebra ℂ Γ}, (∀ i, idxDegree N i ≠ 2 → x i = 0) →
      (∀ i, idxDegree N i ≠ 2 → y i = 0) →
      (ratTwist c (idxPos N 4) (coboundary N 4)) *ᵥ x = 0 →
      (ratTwist c (idxPos N 4) (coboundary N 4)) *ᵥ y = 0 →
      formPairing (ratTwist c (idxPos N 4) (cupMatrix N z)) x y =
        equivariantPairing a z (N.extendCochain (groupAlgebraAct Γ) c a (middlePart N x))
          (N.extendCochain (groupAlgebraAct Γ) c a (middlePart N y)) := by
    intro x y hx hy hdx hdy
    rw [equivariantPairing_eq_cupValue, ← cupValue_smallCycle_of_cocycle N ha hz
        (extendCochain_middlePart_mem N hε hρ hc hac ha hx hdx).2
        (extendCochain_middlePart_mem N hε hρ hc hac ha hy hdy).2,
      Rank.cupValue_extendCochain N (by linarith) hc hac, formPairing, dotProduct,
      sum_eq_sum_middle N _ fun i hi => by simp [hx i hi]]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mulVec, dotProduct, sum_eq_sum_middle N _ fun j hj => by rw [hy j hj, mul_zero],
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => congrArg₂ (· * ·) rfl (congrArg (· * _) ?_)
    show MonoidAlgebra.single _ ((algebraMap ℚ ℂ) (Duality.cupFam N z 2 2 v w)) = _
    rw [Duality.cupFam, if_pos rfl, Duality.cupSign_two_four.1, one_smul, eq_ratCast]
    rfl
  have hsym : ratTwist c (idxPos N 4) (symmetrise (cupMatrix N z)) =
      (1 / 2 : ℂ) • (ratTwist c (idxPos N 4) (cupMatrix N z) +
        (ratTwist c (idxPos N 4) (cupMatrix N z))ᴴ) := by
    rw [← ratTwist_conjTranspose hc (by linarith) (Duality.isLocal_cupMatrix N z) (by linarith),
      ← ratTwist_add, conjTranspose_eq_transpose_of_trivial, symmetrise]
    exact Matrix.ext fun i j => by
      simp [ratTwist, twist, MonoidAlgebra.smul_single]
  have hxs := extendCochain_middlePart_mem N hε hρ hc hac ha hx hdx
  have hys := extendCochain_middlePart_mem N hε hρ hc hac ha hy hdy
  have hrev : ∀ M : Matrix (Idx N 4) (Idx N 4) (MonoidAlgebra ℂ Γ),
      formPairing Mᴴ x y = star (formPairing M y x) := fun M => by
    rw [formPairing, formPairing, dotProduct_mulVec_star, conjTranspose_conjTranspose,
      Matrix.star_dotProduct]
  rw [hsym, formPairing, smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add]
  rw [show star x ⬝ᵥ (ratTwist c (idxPos N 4) (cupMatrix N z))ᴴ *ᵥ y = _ from hrev _,
    show star x ⬝ᵥ ratTwist c (idxPos N 4) (cupMatrix N z) *ᵥ y = _ from hP hx hy hdx hdy,
    hP hy hx hdy hdx]
  change (1 / 2 : ℂ) • (_ + adjointElement _) = _
  rw [← equivariantPairing_symm ha (S := ∅) (by rw [hz]; exact Submodule.zero_mem _) hxs hys,
    ← two_smul ℂ, smul_smul]
  norm_num

variable [NoZeroDivisors (MonoidAlgebra ℂ Γ)] (hΓ : HasFolnerSets Γ)
  (hz : singularChainBoundary X 4 z = 0)
include hΓ hz

/-- **The signature through the nerve.**  The intersection pairing on twisted cocycles has the
signature of the twisted chain form of the symmetrised cup product of a fine nerve. -/
theorem hasPairingSignature_cocyclePairing_chainForm :
    HasPairingSignature (cocyclePairing a z ∅)
      (l2Signature (chainForm (ratTwist c (idxPos N 4) (symmetrise (cupMatrix N z)))
        (ratTwist c (idxPos N 4) (coboundary N 4)))) := by
  have hloc : IsLocal (idxPos N 4) (idxPos N 4) (5 * ε) (symmetrise (cupMatrix N z)) :=
    Duality.isLocal_symmetrise (Duality.isLocal_cupMatrix N z)
  have hF : (ratTwist c (idxPos N 4) (symmetrise (cupMatrix N z))).IsHermitian := by
    rw [IsHermitian, ← ratTwist_conjTranspose hc (by linarith) hloc (by linarith),
      conjTranspose_eq_transpose_of_trivial, Duality.transpose_symmetrise]
  set F := ratTwist c (idxPos N 4) (symmetrise (cupMatrix N z))
  set d := ratTwist c (idxPos N 4) (coboundary N 4)
  have hmid := hasPairingSignature_middleCocycles hΓ (m := 2) (deg := idxDegree N) hF
    (idxDegree_of_symmetrise N c z) (idxDegree_of_coboundary N c)
    (hasPairingSignature_kerPairing_chainForm hΓ hF)
  have hz' : singularChainBoundary X 4 z ∈ singularChainsIn X (∅ : Set X) 3 := by
    rw [hz]; exact Submodule.zero_mem _
  let f : MiddleCocycles (idxDegree N) 2 d → equivariantCocycles a ∅ := fun x =>
    ⟨_, extendCochain_middlePart_mem N hε hρ hc hac ha x.2.2 x.2.1⟩
  have hval : ∀ x y : MiddleCocycles (idxDegree N) 2 d,
      cocyclePairing a z ∅ (f x) (f y) = formPairing F x.1 y.1 := fun x y =>
    (formPairing_symmetrise_eq N hε hρ hc hac ha hz x.2.2 y.2.2 x.2.1 y.2.1).symm
  have hsym : ∀ x y : equivariantCocycles a (∅ : Set X),
      cocyclePairing a z ∅ x y = adjointElement (cocyclePairing a z ∅ y x) := fun x y =>
    equivariantPairing_symm ha hz' x.2 y.2
  have hsurj : ∀ φ : equivariantCocycles a (∅ : Set X), ∃ x, ∀ w : equivariantCocycles a ∅,
      cocyclePairing a z ∅ φ w = cocyclePairing a z ∅ (f x) w := fun φ => by
    have hφ : Twisted.cobdry (groupAlgebraAct Γ) a φ.1 = 0 := by
      rw [← equivariantCoboundary_eq_cobdry ha]; exact φ.2.2
    have ha' := isCocycle_of_isGroupCocycle ha
    obtain ⟨η, hη⟩ := N.exists_extendCochain_restrictCochain (act := groupAlgebraAct Γ) (n := 1)
      hε (by linarith) hc hac ha' hφ
    set u := N.restrictCochain (groupAlgebraAct Γ) c φ.1
    have hu : ∀ i, idxDegree N i ≠ 2 → ofMiddle N u i = 0 := fun i hi => dif_neg hi
    have hdu : N.tupleCobdry (groupAlgebraAct Γ) c u = 0 := by
      rw [← N.restrictCochain_cobdry hε (by linarith) hc hac ha', hφ]
      exact pullback_zero_cochain _ _ _
    have hker : d *ᵥ ofMiddle N u = 0 := by
      funext i
      by_cases hi : idxDegree N i = 3
      · obtain ⟨⟨q, hq⟩, w⟩ := i
        obtain rfl : q = 3 := hi
        rw [mulVec_coboundary_middle N c hu w, middlePart_ofMiddle, hdu]
        rfl
      · exact mulVec_coboundary_eq_zero N c hu hi
    refine ⟨⟨ofMiddle N u, hker, hu⟩, fun w => ?_⟩
    rw [hsym, hsym _ w]
    refine congrArg adjointElement ?_
    show equivariantPairing a z w.1 φ.1 = equivariantPairing a z w.1
      (N.extendCochain (groupAlgebraAct Γ) c a (middlePart N (ofMiddle N u)))
    rw [middlePart_ofMiddle, hη, ← equivariantCoboundary_eq_cobdry ha,
      equivariantPairing_eq_cupValue, equivariantPairing_eq_cupValue, map_add,
      cupValue_coboundary_eq_zero ha hz' w.2, add_zero]
  exact HasPairingSignature.of_map
    (B := fun x y : MiddleCocycles (idxDegree N) 2 d => formPairing F x.1 y.1)
    (B' := cocyclePairing a z ∅) f hval hsym hsurj hmid

end FarTopology.Rho

end
