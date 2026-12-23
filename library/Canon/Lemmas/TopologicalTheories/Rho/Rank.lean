/-
The rank of the twisted intersection pairing of a compact manifold, and its signature.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Pairing
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.SmallCochains
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Step
import Canon.Lemmas.TopologicalFour.LTwoSignature.NerveCohomology
import Canon.Lemmas.TopologicalFour.LTwoSignature.PairCocycle

/-!
# Finite rank of the twisted intersection pairing

On a compact manifold, possibly with boundary, the intersection number of a relative cocycle with
another one depends only on the absolute class of the second, which is carried by the finitely
many tuples of a fine nerve.  So the pairing has finite rank over a group with Følner sets, and the
stable families in the definition of the signature are the spanning ones.

## Main results

* `FarTopology.Rho.exists_rank_bound`: the rank is finite.
* `FarTopology.Rho.isEquivariantL2Signature_iff`: the definition by stable families.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing MulOpposite
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rho

variable {Γ : Type} [Group Γ]

/-- Twisted values commute with right multiplication by a fixed element. -/
theorem ev_mul_right {X : Type} [TopologicalSpace X] {n : ℕ}
    (φ : Twisted.Simplex X n → MonoidAlgebra ℂ Γ) (r : MonoidAlgebra ℂ Γ)
    (c : Twisted.Chain X Γ n) :
    Twisted.ev (groupAlgebraAct Γ) (fun σ => φ σ * r) c =
      Twisted.ev (groupAlgebraAct Γ) φ c * r := by
  simp only [Twisted.ev, Finsupp.linearCombination_apply, Finsupp.sum_mul]
  refine Finsupp.sum_congr fun p _ => ?_
  simp only [groupAlgebraAct_apply, smul_mul_assoc, mul_assoc]

/-- Twisted pullbacks commute with right multiplication by a fixed element. -/
theorem pullback_mul_right {Z I J : Type} (c : Z → Z → Γ) (p : I → Z) (q : J → Z)
    (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) (φ : J → MonoidAlgebra ℂ Γ) (r : MonoidAlgebra ℂ Γ) (i : I) :
    pullback (groupAlgebraAct Γ) c p q D (fun j => φ j * r) i =
      pullback (groupAlgebraAct Γ) c p q D φ i * r := by
  simp only [pullback, Finsupp.sum_mul]
  refine Finsupp.sum_congr fun j _ => ?_
  simp only [groupAlgebraAct_apply, smul_mul_assoc, mul_assoc]

variable {X : Type} [MetricSpace X] {ε : ℝ} (N : Nerve X ε) {a : singularCochain X Γ 1}
  (c : X → X → Γ) {n : ℕ}

/-- Extension from the nerve commutes with right multiplication by a fixed element. -/
theorem extendCochain_mul_right (φ : N.Tuple n → MonoidAlgebra ℂ Γ) (r : MonoidAlgebra ℂ Γ) :
    N.extendCochain (groupAlgebraAct Γ) c a (fun w => φ w * r) =
      fun σ => N.extendCochain (groupAlgebraAct Γ) c a φ σ * r := by
  funext σ
  simp only [Nerve.extendCochain, Twisted.smallCochain, pullback_mul_right]
  exact ev_mul_right _ r _

/-- A function on a finite type is the sum of its values at the points. -/
theorem sum_single_mul {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → MonoidAlgebra ℂ Γ) :
    f = ∑ i, fun w => (if w = i then (1 : MonoidAlgebra ℂ Γ) else 0) * f i := by
  funext w
  simp [Finset.sum_apply, ite_mul]

/-- Extension from the nerve is additive over finite sums. -/
theorem extendCochain_sum {ι : Type} (s : Finset ι) (f : ι → N.Tuple n → MonoidAlgebra ℂ Γ) :
    N.extendCochain (groupAlgebraAct Γ) c a (∑ i ∈ s, f i) =
      ∑ i ∈ s, N.extendCochain (groupAlgebraAct Γ) c a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext σ
    simp [Nerve.extendCochain, Twisted.smallCochain, pullback_zero_cochain, Twisted.ev,
      Finsupp.linearCombination_apply]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simp only [Nerve.extendCochain]
    rw [← Twisted.smallCochain_add]
    refine congrArg _ (funext fun σ => ?_)
    exact congrFun (pullback_add_cochain _ _ _ _ _) _

variable [CompactSpace X]

/-- **Finite rank.**  On a compact four-manifold the rows of the intersection pairing of relative
twisted cocycles are dependent as soon as there are enough of them. -/
theorem exists_rank_bound (hX : IsTopologicalManifold 4 X) (hΓ : HasFolnerSets Γ)
    (ha : IsGroupCocycle a) {z : singularChain X 4} {S : Set X}
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3) :
    ∃ K : ℕ, ∀ x : Fin (K + 1) → equivariantCocycles a S,
      ¬RowsIndependent (cocyclePairing a z S) x := by
  classical
  have ha' := isCocycle_of_isGroupCocycle ha
  cases isEmpty_or_nonempty X with
  | inl hE =>
    refine ⟨0, fun x hx => ?_⟩
    have h0 : z = 0 := Finsupp.ext fun σ =>
      isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))
    have := congrFun (hx (fun _ => 1) fun w => by
      simp [cocyclePairing, equivariantPairing, h0]) 0
    exact one_ne_zero this
  | inr hne =>
    obtain ⟨ρ, hρ, c, hc, hac⟩ := exists_pairCocycle hX ha'
    obtain ⟨N⟩ := exists_nerve hX (show 0 < ρ / 8 by positivity)
    refine ⟨Fintype.card (N.Tuple 2), fun x hx => ?_⟩
    let e : N.Tuple 2 → singularCochain X (MonoidAlgebra ℂ Γ) 2 := fun t =>
      N.extendCochain (groupAlgebraAct Γ) c a (fun w => if w = t then 1 else 0)
    obtain ⟨r, hr0, hr⟩ := exists_vecMul_eq_zero hΓ (by simp)
      (Matrix.of fun i t => equivariantPairing a z (x i).1 (e t))
    refine hr0 (hx r fun y => ?_)
    obtain ⟨w, hw⟩ := N.exists_extendCochain_restrictCochain (act := groupAlgebraAct Γ) (n := 1)
      (show 0 < ρ / 8 by positivity) (by linarith) hc hac ha' (φ := y.1)
      (by rw [← equivariantCoboundary_eq_cobdry ha]; exact y.2.2)
    set f := N.restrictCochain (groupAlgebraAct Γ) c y.1
    have hy : ∀ i, cocyclePairing a z S (x i) y =
        ∑ t, equivariantPairing a z (x i).1 (e t) * f t := fun i => by
      have h1 : equivariantPairing a z (x i).1 (N.extendCochain (groupAlgebraAct Γ) c a f) =
          equivariantPairing a z (x i).1 y.1 := by
        rw [hw, ← equivariantCoboundary_eq_cobdry ha]
        simp only [equivariantPairing_eq_cupValue, map_add,
          cupValue_coboundary_eq_zero ha hz (x i).2, add_zero]
      rw [cocyclePairing, ← h1]
      conv_lhs => rw [sum_single_mul f, extendCochain_sum]
      simp only [equivariantPairing_eq_cupValue, map_sum, extendCochain_mul_right]
      refine Finset.sum_congr rfl fun t _ => ?_
      exact (cupValue a 2 2 4 z (x i).1).map_smul (op (f t)) (e t)
    simp only [hy, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [← Finset.sum_mul, show ∑ i, r i * equivariantPairing a z (x i).1 (e t) = 0 from
      congrFun hr t, zero_mul]

variable [NoZeroDivisors (MonoidAlgebra ℂ Γ)]

omit [MetricSpace X] [CompactSpace X] in
/-- The signature of a pairing is the one of its stable families. -/
theorem hasPairingSignature_iff_stable {α : Type}
    {B : α → α → MonoidAlgebra ℂ Γ} (hΓ : HasFolnerSets Γ)
    (hB : ∀ x y, B x y = adjointElement (B y x)) {K : ℕ}
    (hK : ∀ x : Fin (K + 1) → α, ¬RowsIndependent B x) {s : ℝ} :
    HasPairingSignature B s ↔ ∃ (k : ℕ) (y : Fin k → α), ∀ (l : ℕ) (ψ : Fin l → α),
      IsL2Signature (fun i j => B (Fin.append y ψ i) (Fin.append y ψ j)) s := by
  refine ⟨fun h => HasPairingSignature.stable hΓ hB h, fun ⟨k, y, h⟩ => ?_⟩
  obtain ⟨t, l, y', hy', ht⟩ := HasPairingSignature.exists_of_rank hB hK
  refine ⟨k + l, Fin.append y y', fun z => ?_, h l y'⟩
  obtain ⟨r, hr, d, hd⟩ := hy' z
  refine ⟨r, hr, Fin.append 0 d, fun w => ?_⟩
  simp [Fin.sum_univ_add, hd w]

omit [Group Γ] [NoZeroDivisors (MonoidAlgebra ℂ Γ)] [MetricSpace X] [CompactSpace X] in
/-- The value of an appended family of elements of a subtype. -/
theorem val_append {α : Type} {p : α → Prop} {k l : ℕ} (y : Fin k → Subtype p)
    (ψ : Fin l → Subtype p) (i : Fin (k + l)) :
    (Fin.append y ψ i).1 = Fin.append (fun i => (y i).1) (fun i => (ψ i).1) i := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- The definition by stable families is the signature of the pairing. -/
theorem isEquivariantL2Signature_iff (hX : IsTopologicalManifold 4 X)
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a) {z : singularChain X 4}
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X (boundary 4 X) 3)
    (hB : ∀ x y, cocyclePairing a z (boundary 4 X) x y =
      adjointElement (cocyclePairing a z (boundary 4 X) y x)) {s : ℝ} :
    IsEquivariantL2Signature a z s ↔
      HasPairingSignature (cocyclePairing a z (boundary 4 X)) s := by
  have hF := hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ
  obtain ⟨K, hK⟩ := exists_rank_bound hX hF ha hz
  rw [hasPairingSignature_iff_stable hF hB hK]
  constructor
  · rintro ⟨-, k, φ, hφ, h⟩
    refine ⟨k, fun i => ⟨φ i, hφ i⟩, fun l ψ => ?_⟩
    refine (congrArg (IsL2Signature · s) (Matrix.ext fun i j => ?_)).mpr
      (h l (fun i => (ψ i).1) fun i => (ψ i).2)
    show equivariantPairing a z _ _ = _
    rw [val_append, val_append]
  · rintro ⟨k, y, h⟩
    refine ⟨hΓ, k, fun i => (y i).1, fun i => (y i).2, fun l ψ hψ => ?_⟩
    refine (congrArg (IsL2Signature · s) (Matrix.ext fun i j => ?_)).mpr
      (h l fun i => ⟨ψ i, hψ i⟩)
    show _ = equivariantPairing a z _ _
    rw [val_append, val_append]

end FarTopology.Rho
