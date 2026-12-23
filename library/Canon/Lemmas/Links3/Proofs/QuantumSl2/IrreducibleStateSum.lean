import Canon.Lemmas.Links3.Proofs.QuantumSl2.LinkStateSum
import Canon.Lemmas.Links3.Proofs.QuantumSl2.WeightModules
import Canon.Lemmas.QuantumSl2.Semisimple
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.CableBracket

/-!
# The state sum of a link coloured by irreducible modules

A proof writes the coloured Jones function of a planar oriented diagram as a state sum over the
labellings of the edges by weight vectors.  `Canon.QHolonomicity.irreducibleStateSum` is this sum
as a function of the dimensions of the colours, without the free circles, and
`Canon.QHolonomicity.coloredValue` is its product with the values of the free circles and a sign for
every component.  At positive dimensions both are the state sum of the code of the diagram, coloured
by the irreducible modules, and for a diagram drawn with all crossings running upwards the second is
the official state sum `Published3.QuantumSl2.linkStateSum` of the diagram with the strands
reversed, which run downwards.

## Main definitions

* `Published3.Links.IrreducibleStateSum.turns`: the turns of the edges.

## Main results

* `Published3.Links.IrreducibleStateSum.stateSum_irreducibleModule`: the state sums on irreducible
  modules.
* `Published3.Links.IrreducibleStateSum.coloredValue_eq_linkStateSum`: the coloured values.
-/

noncomputable section

namespace Published3.Links.IrreducibleStateSum

open Diagram.PD _root_.QuantumSl2 Canon.QHolonomicity CodeStateSum

universe u

variable {k : Type u} [Field k] {A : kˣ}

/-- A power of `-1` with a sum as its exponent. -/
theorem neg_one_zpow_sum {ι : Type*} (t : Finset ι) (f : ι → ℤ) :
    (-1 : kˣ) ^ ∑ i ∈ t, f i = ∏ i ∈ t, (-1) ^ f i :=
  map_sum (zmultiplesHom (Additive kˣ) (.ofMul (-1))) f t

/-- If the weights of the colour of every component have one parity, a change of the sign of `u`
multiplies the state sum by a sign. -/
theorem stateSum_neg {P : Diagram.PD} (o : P.Orientation) (t : P.Edge → ℤ) (u : kˣ)
    (X : P.Component → WeightModuleB (A ^ 2)) (m : P.Component → ℤ)
    (hm : ∀ a x, Even ((X a).wt x + m a)) :
    stateSum o t (-u) X =
      (((-1) ^ ∑ ε, t ε * m (P.edgeComponent ε) : kˣ) : k) *
        stateSum o t u X := by
  have key (ε : P.Edge) (x : (X (P.edgeComponent ε)).ι) :
      (-u) ^ (-t ε * (X (P.edgeComponent ε)).wt x) =
        (-1) ^ (t ε * m (P.edgeComponent ε)) * u ^ (-t ε * (X (P.edgeComponent ε)).wt x) := by
    have h1 : Even (-t ε * (X (P.edgeComponent ε)).wt x - t ε * m (P.edgeComponent ε)) := by
      rw [show -t ε * (X (P.edgeComponent ε)).wt x - t ε * m (P.edgeComponent ε) =
        -t ε * ((X (P.edgeComponent ε)).wt x + m (P.edgeComponent ε)) by ring]
      exact (hm _ x).mul_left _
    rw [← neg_one_mul u, mul_zpow]
    refine congrArg (· * _) ?_
    rw [← sub_add_cancel (-t ε * _) (t ε * m (P.edgeComponent ε)), zpow_add, h1.neg_one_zpow,
      one_mul]
  refine Eq.trans (Finset.sum_congr rfl fun ℓ _ => ?_) (Finset.mul_sum _ _ _).symm
  rw [neg_one_zpow_sum, Units.coe_prod]
  refine (congrArg (_ * ·) ((Finset.prod_congr rfl fun ε _ => ?_).trans
    Finset.prod_mul_distrib)).trans (mul_left_comm _ _ _)
  exact (congrArg Units.val (key ε (ℓ ε))).trans (Units.val_mul _ _)

variable (D : Canon.LinkDiagram) (h : D.IsPlanar)

/-- The turns of the edges of the official diagram for the exponents `s` of a state sum: `-s v` for
the edge that ends at the visit `v`, and `-1` for a free circle. -/
def turns (s : Fin D.numCrossings × Bool → ℤ) (ε : (ofUnoriented D.toUnorientedDiagram h).Edge) :
    ℤ :=
  Sum.elim (fun v => -s v) (fun _ => -1) ((visitEdgeEquiv D h).symm ε)

variable {e : (ofUnoriented D.toUnorientedDiagram h).Component ≃ D.Component}
  (he : ∀ x : Fin D.numCrossings × Fin 4,
    e ((ofUnoriented D.toUnorientedDiagram h).componentOf x) = D.componentOf x)
  (he' : ∀ k, e ((ofUnoriented D.toUnorientedDiagram h).loopComponent k) = Sum.inr k)
include he he'

/-- **The state sums on irreducible modules agree**: at positive dimensions `n i + 1` of the colours
the state sum `Canon.QHolonomicity.irreducibleStateSum` times the values of the free circles is the
state sum of the code, in the normalisation of the Kauffman bracket. -/
theorem stateSum_irreducibleModule (hA : ∀ n : ℤ, A ^ n = 1 → n = 0)
    (s : Fin D.numCrossings × Bool → ℤ) (n : D.Component → ℕ) :
    stateSum (ofLinkOrientation D h) (turns D h s) (-A ^ 2)
        (fun a => QuantumSl2.irreducibleModule (A ^ 2) (n (e a))) =
      irreducibleStateSum A D s (fun i => (n i : ℤ) + 1) *
        ∏ j, Canon.qInt (-A ^ 2) ((n (Sum.inr j) : ℤ) + 1) := by
  have h1 := network_irreducible_eq_irreducibleStateSum hA D s fun i => n i + 1
  push_cast at h1
  rw [← h1]
  refine (network_eq_stateSum he he' (forall_pow_ne_one hA) s
    fun i => QuantumSl2.irreducibleModule (A ^ 2) (n i)).symm.trans ?_
  exact network_eq_of_isomorphic fun i => WeightModules.isomorphic_irreducible A (n i) fun j hj _ =>
    qInt_ne_zero_of_not_isRoot (fun m hm h => hm (by
      have := hA (2 * m) (by rw [zpow_mul]; exact_mod_cast h)
      omega)) j (by omega)

/-- The coloured value at positive dimensions is the state sum of the code in the normalisation of
the Kauffman bracket, up to a sign for every component. -/
theorem coloredValue_eq (hA : ∀ n : ℤ, A ^ n = 1 → n = 0)
    (s : Fin D.numCrossings × Bool → ℤ) (n : D.Component → ℕ) :
    coloredValue A D s (fun i => (n i : ℤ) + 1) =
      (∏ i, ((((-1 : kˣ) ^ (D.selfWrithe i + 1)) ^ (n i : ℤ) : kˣ) : k)) *
        stateSum (ofLinkOrientation D h) (turns D h s) (-A ^ 2)
          (fun a => QuantumSl2.irreducibleModule (A ^ 2) (n (e a))) := by
  rw [stateSum_irreducibleModule D h he he' hA, coloredValue, mul_assoc]
  simp only [add_sub_cancel_right]

/-- At positive dimensions of the colours the coloured value is the state sum of the code with
`u = q = A²`.  The turns of the edges of a component have to add up to a number of the right parity,
as they do for a drawing in the plane: the turns of a closed curve and the number of its double
points have different parities. -/
theorem coloredValue_eq_stateSum (hA : ∀ n : ℤ, A ^ n = 1 → n = 0)
    (s : Fin D.numCrossings × Bool → ℤ)
    (hs : ∀ a, Even ((∑ ε with (ofUnoriented D.toUnorientedDiagram h).edgeComponent ε = a,
      turns D h s ε) + (D.selfWrithe (e a) + 1))) (n : D.Component → ℕ) :
    coloredValue A D s (fun i => (n i : ℤ) + 1) =
      stateSum (ofLinkOrientation D h) (turns D h s) (A ^ 2)
        (fun a => QuantumSl2.irreducibleModule (A ^ 2) (n (e a))) := by
  rw [coloredValue_eq D h he he' hA, stateSum_neg _ _ _ _ fun a => (n (e a) : ℤ), ← mul_assoc,
    ← Units.coe_prod, ← Units.val_mul]
  · have h1 : ∑ ε, turns D h s ε *
        (n (e ((ofUnoriented D.toUnorientedDiagram h).edgeComponent ε)) : ℤ) =
        ∑ a, (∑ ε with (ofUnoriented D.toUnorientedDiagram h).edgeComponent ε = a, turns D h s ε) *
          (n (e a) : ℤ) := by
      rw [← Finset.sum_fiberwise Finset.univ
        (ofUnoriented D.toUnorientedDiagram h).edgeComponent]
      refine Finset.sum_congr rfl fun a _ => (Finset.sum_congr rfl fun ε hε => ?_).trans
        (Finset.sum_mul _ _ _).symm
      rw [(Finset.mem_filter.1 hε).2]
    simp only [← zpow_mul]
    rw [← neg_one_zpow_sum, ← zpow_add, ← e.sum_comp, h1, ← Finset.sum_add_distrib,
      Even.neg_one_zpow, Units.val_one, one_mul]
    refine Finset.even_sum _ fun a _ => ?_
    rw [← add_mul, add_comm]
    exact (hs a).mul_right _
  · intro a (x : Fin (n (e a) + 1))
    change Even ((n (e a) : ℤ) - 2 * (x : ℕ) + n (e a))
    exact ⟨n (e a) - (x : ℕ), by ring⟩

/-- **The coloured values agree**: at positive dimensions of the colours the coloured value is the
official state sum, the coloured Jones polynomial, of a downward diagram `X` that becomes the given
diagram when all strands are reversed.  The exponents of the proofs are the turns of its edges. -/
theorem coloredValue_eq_linkStateSum (hA : ∀ n : ℤ, A ^ n = 1 → n = 0)
    {o : (ofUnoriented D.toUnorientedDiagram h).Orientation}
    (ho : ∀ d, o.out d = !(ofLinkOrientation D h).out d) (hl : ∀ i, o.loopDir i = true) {t h1 h2}
    (hs : ∀ a, Even ((∑ ε with (ofUnoriented D.toUnorientedDiagram h).edgeComponent ε = a,
      DownwardDiagram.edgeTurns ⟨_, o, t, h1, h2⟩ ε) + (D.selfWrithe (e a) + 1)))
    (n : D.Component → ℕ) :
    coloredValue A D
        (fun v => DownwardDiagram.edgeTurns ⟨_, o, t, h1, h2⟩ (visitEdgeEquiv D h (.inl v)))
        (fun i => (n i : ℤ) + 1) =
      QuantumSl2.linkStateSum ⟨_, o, t, h1, h2⟩
        fun a => QuantumSl2.irreducibleModule (A ^ 2) (n (e a)) := by
  let T := DownwardDiagram.edgeTurns ⟨_, o, t, h1, h2⟩
  have hT : turns D h (fun v => T (visitEdgeEquiv D h (.inl v))) = -T := by
    funext ε
    obtain ⟨v | i, rfl⟩ := (visitEdgeEquiv D h).surjective ε
    · rw [turns, Equiv.symm_apply_apply]
      rfl
    · rw [turns, Equiv.symm_apply_apply]
      exact congrArg Neg.neg (if_pos (hl i)).symm
  rw [coloredValue_eq_stateSum D h he he' hA _ (fun a => ?_) n,
    linkStateSum_eq (o := ofLinkOrientation D h) _ _ fun d => by simp [ho]]
  · exact congrArg (stateSum _ · _ _) hT
  · rw [hT]
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    rw [Int.even_add, even_neg, ← Int.even_add]
    exact hs a

end Published3.Links.IrreducibleStateSum
