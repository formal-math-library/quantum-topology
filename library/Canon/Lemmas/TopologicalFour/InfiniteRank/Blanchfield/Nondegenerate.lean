/-
The linking number of a generator is prime to the annihilator.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Step

/-!
# The linking number at a root

On a closed space let the twisted cocycle `ε` generate the degree two cohomology modulo a prime
`q` and be annihilated by `p²`, `p = q q'`, but not by `p q'`.  If the pairing of degrees one and
two is non-degenerate modulo `q`, then `q` does not divide the linking number of `ε`.  Values of
twisted products commute with continuous maps, so this applies to the boundary of a piece.

## Main results

* `TopologicalFour.InfiniteRank.cupValue_map`: naturality of the values.
* `TopologicalFour.InfiniteRank.not_dvd_linking`: the linking number is prime to `q`.
-/

open CategoryTheory Simplicial AlgebraicTopology GroupRing MulOpposite
open TopManifold TopManifold.IsEquivariantL2Signature

noncomputable section

namespace TopologicalFour.InfiniteRank

section Naturality

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {Γ : Type} [Group Γ]
  {a : singularCochain X Γ 1} {n : ℕ}

/-- The pull back of a cochain along a continuous map. -/
abbrev pullCochain {A : Type} (g : C(Y, X)) (φ : singularCochain X A n) : singularCochain Y A n :=
  fun τ => φ ((TopCat.toSSet.map (TopCat.ofHom g)).app (Opposite.op ⦋n⦌) τ)

/-- The twisted coboundary commutes with continuous maps. -/
theorem equivariantCoboundary_pullCochain (g : C(Y, X))
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) n) :
    equivariantCoboundary (pullCochain g a) (pullCochain g φ) =
      pullCochain g (equivariantCoboundary a φ) := rfl

/-- The values of twisted products commute with continuous maps. -/
theorem cupValue_map (g : C(Y, X)) (p q : ℕ) (c : singularChain Y n)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) p) (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    cupValue a p q n
        (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom g)).app (Opposite.op ⦋n⦌)) c) φ ψ =
      cupValue (pullCochain g a) p q n c (pullCochain g φ) (pullCochain g ψ) := by
  rw [cupValue_apply, cupValue_apply, Finsupp.linearCombination_mapDomain]
  rfl

end Naturality

variable {X : Type} [TopologicalSpace X] {H : Type} [CommGroup H] {a : singularCochain X H 1}

/-- **The linking number is prime to `q`**: `w` cobounds `ε p²` with linking number `c`, the class
`ε` generates modulo `q`, the pairing is non-degenerate modulo `q`, and `ε p q'` is not exact. -/
theorem not_dvd_linking [NoZeroDivisors (MonoidAlgebra ℂ H)] (ha : IsGroupCocycle a)
    {zM : singularChain X 3} (hzM : singularChainBoundary X 3 zM = 0)
    {q q' c : MonoidAlgebra ℂ H} (hq : q ≠ 0) (hp : adjointElement (q * q') = q * q')
    {ε : singularCochain X (MonoidAlgebra ℂ H) 2} {w : singularCochain X (MonoidAlgebra ℂ H) 1}
    (hw : equivariantCoboundary a w = op (q * q' * (q * q')) • ε)
    (hc : cupValue a 1 2 3 zM w ε = c)
    (hgen : ∀ (e : singularCochain X (MonoidAlgebra ℂ H) 2) x,
      equivariantCoboundary a e = op q • x → ∃ (r : MonoidAlgebra ℂ H)
        (b : singularCochain X (MonoidAlgebra ℂ H) 1) (y : singularCochain X (MonoidAlgebra ℂ H) 2),
        e = op r • ε + equivariantCoboundary a b + op q • y)
    (hnd : ∀ (b : singularCochain X (MonoidAlgebra ℂ H) 1) x,
      equivariantCoboundary a b = op q • x → (∀ (e : singularCochain X (MonoidAlgebra ℂ H) 2) x',
        equivariantCoboundary a e = op q • x' → q ∣ cupValue a 1 2 3 zM b e) →
        ∃ (b₀ : singularCochain X (MonoidAlgebra ℂ H) 0)
          (y : singularCochain X (MonoidAlgebra ℂ H) 1),
          b = equivariantCoboundary a b₀ + op q • y)
    (hann : ∀ v : singularCochain X (MonoidAlgebra ℂ H) 1,
      equivariantCoboundary a v ≠ op (q' * (q * q')) • ε) : ¬ q ∣ c := by
  intro hqc
  have hw' : equivariantCoboundary a w = op q • op (q' * (q * q')) • ε := by
    rw [hw, smul_smul, ← op_mul]
    congr 2
    ring
  have hdvd : ∀ (e : singularCochain X (MonoidAlgebra ℂ H) 2) x',
      equivariantCoboundary a e = op q • x' →
      q ∣ cupValue a 1 2 3 zM w e := fun e x' he => by
    obtain ⟨r, b, y, rfl⟩ := hgen e x' he
    have h := cupValue_singularChainBoundary ha 1 1 zM w b
    rw [hzM, pow_one, neg_one_smul, ← sub_eq_add_neg, hw, cupValue_smul_left, unop_op,
      adjointElement_mul, hp, cupValue_apply (a := a) (p := 1) (q := 1), map_zero] at h
    rw [map_add, map_add, map_smul, map_smul, hc, ← sub_eq_zero.1 h.symm,
      MulOpposite.smul_eq_mul_unop, MulOpposite.smul_eq_mul_unop, unop_op, unop_op]
    refine dvd_add (dvd_add (hqc.mul_right r) ?_) (dvd_mul_left q _)
    exact ((dvd_mul_right q q').mul_right _).mul_right _
  obtain ⟨b₀, y, hy⟩ := hnd w _ hw' hdvd
  refine hann y (funext fun σ => ?_)
  have h := congrFun (congrArg (equivariantCoboundary a) hy) σ
  rw [hw', ← twistedCoboundary_apply, map_add, map_smul, twistedCoboundary_apply,
    twistedCoboundary_apply, twistedCoboundary_twistedCoboundary ha, zero_add] at h
  simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, unop_op] at h ⊢
  exact (mul_right_cancel₀ hq h).symm

end TopologicalFour.InfiniteRank

end
