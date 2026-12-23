import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Kernel
import Canon.Lemmas.QuantumGroup.Positivity.Members.Integral
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.MonicFamily
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The diagonal class of a configuration

For two fixed points `p`, `q` of a configuration the weights of the nodes from the kernels of
`p` to the picks of `q` contain those of the pins, with multiplicity.  The product of the
remaining weights, of the weights of the groups and of the differences of roots is the Euler
weight on the diagonal, vanishes off it, and is a polynomial in the generators at the two points.

* `HodgeRiemann.Configuration.diagonalWeight`: that product.
* `HodgeRiemann.Configuration.diagonalWeight_self_mul_pinned`: the value on the diagonal.
* `HodgeRiemann.Configuration.diagonalWeight_eq_zero`: vanishing off the diagonal.
* `HodgeRiemann.Configuration.exists_sum_mul_eq_diagonalWeight`: polynomiality.
-/

open MvPolynomial

namespace HodgeRiemann

namespace Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V)
  {k : ℕ} (arr : Fin k → c.Arrow)

/-- The pairs of coordinates of the node weights from a fixed point `p` to a fixed point `q`. -/
def nodePairs (p q : c.FlagPoint) : Multiset (X × X) :=
  (Finset.univ : Finset (Fin c.numNodes)).val.bind fun r =>
    (c.kernel p.1.2 r \ c.lowSet p.1.2 (c.low r)).val.map fun a => (a, q.1.2 r)

/-- The pairs of coordinates of the pin weights from a fixed point `p` to a fixed point `q`. -/
def pinPairs (p q : c.FlagPoint) : Finset (X × X) :=
  Finset.univ.biUnion fun g =>
    ((c.pin g).elim ∅ fun r =>
        {p.1.1 g} ×ˢ (c.blockSet (c.nodeBlock r) \ c.kernel q.1.2 r)) ∪
      (c.pinRest g).elim ∅ fun r =>
        (c.span g).erase (p.1.1 g) ×ˢ (c.blockSet (c.nodeBlock r) \ c.kernel q.1.2 r)

/-- The weight of a pair of coordinates. -/
noncomputable def pairWeight (k : ℕ) (ab : X × X) : MvPolynomial (c.Param k) ℝ :=
  MvPolynomial.X (Sum.inl ab.2) - MvPolynomial.X (Sum.inl ab.1)

/-- The product of the node weights that are left by the pins. -/
noncomputable def freeWeights (k : ℕ) (p q : c.FlagPoint) : MvPolynomial (c.Param k) ℝ :=
  ((c.nodePairs p q - (c.pinPairs p q).val).map (c.pairWeight k)).prod

/-- The product of the weights of the groups from a fixed point `p` to a fixed point `q`. -/
noncomputable def groupWeights (k : ℕ) (p q : c.FlagPoint) : MvPolynomial (c.Param k) ℝ :=
  ∏ g, if c.isDual g then
      ∏ s ∈ (c.span g).erase (p.1.1 g),
        (MvPolynomial.X (Sum.inl (q.1.1 g)) - MvPolynomial.X (Sum.inl s))
    else
      ∏ s ∈ (c.span g).erase (q.1.1 g),
        (MvPolynomial.X (Sum.inl s) - MvPolynomial.X (Sum.inl (p.1.1 g)))

/-- The diagonal class at a pair of fixed points. -/
noncomputable def diagonalWeight (p q : c.Point arr) : MvPolynomial (c.Param k) ℝ :=
  c.groupWeights k p.1 q.1 * c.freeWeights k p.1 q.1 *
    ∏ e ∈ Finset.univ.erase q.2, (c.root arr p.1 p.2 - c.root arr q.1 e)

theorem pick_mem_upSet (p : c.FlagPoint) (r : Fin c.numNodes) :
    p.1.2 r ∈ c.upSet p.1.2 (c.nodeBlock r) (c.up r) :=
  (Finset.mem_sdiff.1 (p.2.2.1 r)).1

theorem pick_not_mem_lowSet (p : c.FlagPoint) (r : Fin c.numNodes) :
    p.1.2 r ∉ c.lowSet p.1.2 (c.low r) :=
  (Finset.mem_sdiff.1 (p.2.2.1 r)).2

theorem pick_not_mem_kernel (p : c.FlagPoint) (r : Fin c.numNodes) :
    p.1.2 r ∉ c.kernel p.1.2 r := by
  rw [kernel_eq]
  exact Finset.notMem_erase _ _

/-- A coordinate of the kernel of `p` and one outside the kernel of `q` at a node label a weight
of some node. -/
theorem mem_nodePairs (hc : c.IsValid) (p q : c.FlagPoint) {a b : X} (r : Fin c.numNodes)
    (ha : a ∈ c.kernel p.1.2 r)
    (hb : b ∈ c.blockSet (c.nodeBlock r) \ c.kernel q.1.2 r) :
    (a, b) ∈ c.nodePairs p q := by
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    obtain ⟨hb, hbK⟩ := Finset.mem_sdiff.1 hb
    by_cases hbU : b ∈ c.upSet q.1.2 (c.nodeBlock r) (c.up r)
    · have hbq : b = q.1.2 r := by
        by_contra hne
        exact hbK (c.kernel_eq q.1.2 r ▸ Finset.mem_erase.2 ⟨hne, hbU⟩)
      by_cases haL : a ∈ c.lowSet p.1.2 (c.low r)
      · cases h : c.low r with
        | none => simp [h, lowSet] at haL
        | some s =>
          rw [h] at haL
          refine ih s (c.low_lt r s h) haL
            (Finset.mem_sdiff.2 ⟨(hc.low_block r s h).symm ▸ hb, fun hbs => hbK ?_⟩)
          exact lowSet_subset_kernel hc q.2.2.1 r (h.symm ▸ hbs)
      · refine Multiset.mem_bind.2 ⟨r, Finset.mem_univ r, Multiset.mem_map.2 ⟨a, ?_, by rw [hbq]⟩⟩
        exact Finset.mem_sdiff.2 ⟨ha, haL⟩
    · cases h : c.up r with
      | none => exact absurd (by simpa [h, upSet] using hb) hbU
      | some s =>
        rw [h] at hbU
        rw [kernel_eq, h] at ha
        exact ih s (c.up_lt r s h) (Finset.mem_of_mem_erase ha)
          (Finset.mem_sdiff.2 ⟨(hc.up_block r s h).symm ▸ hb, hbU⟩)

theorem mem_pinPairs {p q : c.FlagPoint} {x : X × X} : x ∈ c.pinPairs p q ↔
    ∃ g, (∃ r, c.pin g = some r ∧ x.1 = p.1.1 g ∧
        x.2 ∈ c.blockSet (c.nodeBlock r) \ c.kernel q.1.2 r) ∨
      ∃ r, c.pinRest g = some r ∧ x.1 ∈ (c.span g).erase (p.1.1 g) ∧
        x.2 ∈ c.blockSet (c.nodeBlock r) \ c.kernel q.1.2 r := by
  simp only [pinPairs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  refine exists_congr fun g => ?_
  cases c.pin g <;> cases c.pinRest g <;>
    simp [-Finset.singleton_product]

theorem pinPairs_le_nodePairs (hc : c.IsValid) (p q : c.FlagPoint) :
    (c.pinPairs p q).val ≤ c.nodePairs p q := by
  refine (Multiset.le_iff_subset (c.pinPairs p q).nodup).2 fun x hx => ?_
  obtain ⟨g, ⟨r, h, h1, h2⟩ | ⟨r, h, h1, h2⟩⟩ := c.mem_pinPairs.1 hx
  · exact c.mem_nodePairs hc p q r (h1 ▸ p.2.2.2.1 g r h) h2
  · exact c.mem_nodePairs hc p q r (p.2.2.2.2 g r h h1) h2

theorem prod_nodePairs {M : Type*} [CommMonoid M] (F : X × X → M) (p q : c.FlagPoint) :
    ((c.nodePairs p q).map F).prod =
      ∏ r, ∏ a ∈ c.kernel p.1.2 r \ c.lowSet p.1.2 (c.low r), F (a, q.1.2 r) := by
  simp [nodePairs, Multiset.map_bind, Multiset.prod_bind, Finset.prod_eq_multiset_prod,
    Multiset.map_map]

theorem prod_pinPairs {M : Type*} [CommMonoid M] (hc : c.IsValid) (F : X × X → M)
    (p q : c.FlagPoint) :
    ∏ x ∈ c.pinPairs p q, F x = ∏ g, ((c.pin g).elim 1 fun r =>
        ∏ b ∈ c.blockSet (c.nodeBlock r) \ c.kernel q.1.2 r, F (p.1.1 g, b)) *
      (c.pinRest g).elim 1 fun r => ∏ b ∈ c.blockSet (c.nodeBlock r) \ c.kernel q.1.2 r,
        ∏ s ∈ (c.span g).erase (p.1.1 g), F (s, b) := by
  rw [pinPairs, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun g _ => ?_
    rw [Finset.prod_union]
    · congr 1
      · cases c.pin g <;> simp
      · cases c.pinRest g <;> simp [Finset.prod_product_right]
    · refine Finset.disjoint_left.2 fun x hx hx' => ?_
      cases h : c.pin g <;> cases h' : c.pinRest g <;>
        simp [h, h', -Finset.singleton_product] at hx hx'
      exact hx'.1.1 hx.1
  · have hmem : ∀ g, ∀ x ∈ ((c.pin g).elim ∅ fun r =>
          {p.1.1 g} ×ˢ (c.blockSet (c.nodeBlock r) \ c.kernel q.1.2 r)) ∪
        (c.pinRest g).elim ∅ fun r =>
          (c.span g).erase (p.1.1 g) ×ˢ (c.blockSet (c.nodeBlock r) \ c.kernel q.1.2 r),
        x.1 ∈ c.span g := by
      intro g x hx
      cases h : c.pin g <;> cases h' : c.pinRest g <;>
        simp [h, h', -Finset.singleton_product] at hx
      · exact hx.1.2
      · exact hx.1 ▸ p.2.1 g
      · rcases hx with hx | hx
        · exact hx.1 ▸ p.2.1 g
        · exact hx.1.2
    exact fun g _ g' _ hne => Finset.disjoint_left.2 fun x hx hx' =>
      Finset.disjoint_left.1 (hc.span_disjoint g g' hne) (hmem g x hx) (hmem g' x hx')

theorem prod_pinPairs_mul_prod_sub {M : Type*} [CommMonoid M] (hc : c.IsValid)
    (F : X × X → M) (p q : c.FlagPoint) :
    (∏ x ∈ c.pinPairs p q, F x) * ((c.nodePairs p q - (c.pinPairs p q).val).map F).prod =
      ((c.nodePairs p q).map F).prod := by
  rw [Finset.prod_eq_multiset_prod, ← Multiset.prod_add, ← Multiset.map_add,
    add_tsub_cancel_of_le (c.pinPairs_le_nodePairs hc p q)]

/-- On the diagonal the class is the product of the tangent weights divided by that of the pin
weights. -/
theorem diagonalWeight_self_mul_pinned (hc : c.IsValid) (p : c.Point arr) :
    c.diagonalWeight arr p p * c.pinned arr p = c.tangent arr p := by
  have hpin : c.pinned arr p = ∏ x ∈ c.pinPairs p.1 p.1, c.pairWeight k x := by
    rw [c.prod_pinPairs hc, pinned]
    refine Finset.prod_congr rfl fun g _ => ?_
    cases c.pin g <;> cases c.pinRest g <;> rfl
  have hgrp : c.groupWeights k p.1 p.1 = ∏ g, ∏ s ∈ (c.span g).erase (p.1.1.1 g),
      if c.isDual g then
        MvPolynomial.X (Sum.inl (p.1.1.1 g)) - MvPolynomial.X (Sum.inl s)
      else MvPolynomial.X (Sum.inl s) - MvPolynomial.X (Sum.inl (p.1.1.1 g)) := by
    refine Finset.prod_congr rfl fun g _ => ?_
    cases c.isDual g <;> rfl
  have hnode := c.prod_pinPairs_mul_prod_sub hc (c.pairWeight k) p.1 p.1
  rw [prod_nodePairs] at hnode
  rw [diagonalWeight, tangent, hgrp, hpin]
  rw [show c.freeWeights k p.1 p.1 = _ from rfl, freeWeights]
  simp only [pairWeight] at hnode ⊢
  rw [← hnode]
  ring

/-- If two fixed points have the same groups and different picks, then a node weight is zero. -/
theorem exists_diag_mem_nodePairs {p q : c.FlagPoint} (h : p.1.2 ≠ q.1.2) :
    ∃ a : X, (a, a) ∈ c.nodePairs p q := by
  obtain ⟨r, hr, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin c.numNodes))
    {r | p.1.2 r ≠ q.1.2 r} (Function.ne_iff.1 h)
  have hlt : ∀ s < r, c.kernel p.1.2 s = c.kernel q.1.2 s := fun s hs =>
    c.kernel_congr s fun t ht => by_contra fun hne => hmin t hne (lt_of_le_of_lt ht hs)
  have hup : c.upSet p.1.2 (c.nodeBlock r) (c.up r) = c.upSet q.1.2 (c.nodeBlock r) (c.up r) := by
    cases hu : c.up r with
    | none => rfl
    | some t => exact hlt t (c.up_lt r t hu)
  have hlow : c.lowSet p.1.2 (c.low r) = c.lowSet q.1.2 (c.low r) := by
    cases hl : c.low r with
    | none => rfl
    | some t => exact hlt t (c.low_lt r t hl)
  refine ⟨q.1.2 r, Multiset.mem_bind.2 ⟨r, Finset.mem_univ r,
    Multiset.mem_map.2 ⟨q.1.2 r, ?_, rfl⟩⟩⟩
  refine Finset.mem_sdiff.2 ⟨?_, hlow.symm ▸ c.pick_not_mem_lowSet q r⟩
  rw [kernel_eq, hup]
  exact Finset.mem_erase.2 ⟨fun e => hr e.symm, c.pick_mem_upSet q r⟩

/-- If two fixed points have the same groups then no pin weight is zero. -/
theorem ne_of_mem_pinPairs {p q : c.FlagPoint} (h : p.1.1 = q.1.1) {x : X × X}
    (hx : x ∈ c.pinPairs p q) : x.1 ≠ x.2 := by
  obtain ⟨g, ⟨r, hr, h1, h2⟩ | ⟨r, hr, h1, h2⟩⟩ := c.mem_pinPairs.1 hx
  · intro e
    exact (Finset.mem_sdiff.1 h2).2 (e ▸ h1.symm ▸ h ▸ q.2.2.2.1 g r hr)
  · intro e
    exact (Finset.mem_sdiff.1 h2).2 (e ▸ q.2.2.2.2 g r hr (h ▸ h1))

theorem groupWeights_eq_zero {p q : c.FlagPoint} (h : p.1.1 ≠ q.1.1) :
    c.groupWeights k p q = 0 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h
  refine Finset.prod_eq_zero (Finset.mem_univ g) ?_
  split_ifs
  · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hg, q.2.1 g⟩) (sub_self _)
  · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hg, p.2.1 g⟩) (sub_self _)

theorem freeWeights_eq_zero {p q : c.FlagPoint} (h1 : p.1.1 = q.1.1) (h2 : p.1.2 ≠ q.1.2) :
    c.freeWeights k p q = 0 := by
  obtain ⟨a, ha⟩ := c.exists_diag_mem_nodePairs h2
  refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨(a, a), ?_, sub_self _⟩)
  rw [Multiset.mem_sub, Multiset.count_eq_zero.2 fun hp => c.ne_of_mem_pinPairs h1 hp rfl]
  exact Multiset.count_pos.2 ha

/-- Off the diagonal the class vanishes. -/
theorem diagonalWeight_eq_zero {p q : c.Point arr} (h : p ≠ q) :
    c.diagonalWeight arr p q = 0 := by
  obtain ⟨P, u⟩ := p
  obtain ⟨Q, v⟩ := q
  rw [diagonalWeight]
  by_cases hf : P = Q
  · subst hf
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun e : u = v => h (by rw [e]),
      Finset.mem_univ u⟩) (sub_self _), mul_zero]
  · by_cases hg : P.1.1 = Q.1.1
    · have hp : P.1.2 ≠ Q.1.2 := fun e => hf (Subtype.ext (Prod.ext hg e))
      rw [c.freeWeights_eq_zero hg hp, mul_zero, zero_mul]
    · rw [c.groupWeights_eq_zero hg, zero_mul, zero_mul]

theorem diagonalWeight_self_ne_zero (hc : c.IsValid) (harr : ∀ a, (arr a).IsValid)
    (p : c.Point arr) : c.diagonalWeight arr p p ≠ 0 := by
  have hX : ∀ {a b : X}, a ≠ b →
      (MvPolynomial.X (Sum.inl a) - MvPolynomial.X (Sum.inl b) :
        MvPolynomial (c.Param k) ℝ) ≠ 0 :=
    fun hne h => hne (Sum.inl_injective (MvPolynomial.X_injective (sub_eq_zero.1 h)))
  rw [diagonalWeight]
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun g _ => ?_) ?_)
    (Finset.prod_ne_zero_iff.2 fun e he =>
      sub_ne_zero.2 fun h => (Finset.mem_erase.1 he).1 (root_injective arr hc harr p.1 h).symm)
  · split_ifs
    · exact Finset.prod_ne_zero_iff.2 fun s hs => hX (Finset.ne_of_mem_erase hs).symm
    · exact Finset.prod_ne_zero_iff.2 fun s hs => hX (Finset.ne_of_mem_erase hs)
  · refine fun h => ?_
    obtain ⟨x, hx, h0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    obtain ⟨r, -, hx⟩ := Multiset.mem_bind.1 (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    refine hX ?_ h0
    rintro (e : p.1.1.2 r = a)
    exact c.pick_not_mem_kernel p.1 r (e ▸ (Finset.mem_sdiff.1 ha).1)

/-- The localisation sum in terms of the diagonal class. -/
theorem localSum_eq_sum_div_diagonalWeight (hc : c.IsValid)
    (f : MvPolynomial c.Gen ℝ) : c.localSum arr f = ∑ p : c.Point arr,
      algebraMap _ (FractionRing (MvPolynomial (c.Param k) ℝ)) (c.value arr p f) /
        algebraMap _ _ (c.diagonalWeight arr p p) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  have hpin : c.pinned arr p ≠ 0 := by
    intro h
    rw [pinned] at h
    obtain ⟨g, -, hg⟩ := Finset.prod_eq_zero_iff.1 h
    rcases mul_eq_zero.1 hg with h | h
    · cases hr : c.pin g with
      | none => simp [hr] at h
      | some r =>
        simp only [hr, Finset.prod_eq_zero_iff, sub_eq_zero] at h
        obtain ⟨b, hb, e⟩ := h
        exact (Finset.mem_sdiff.1 hb).2
          (Sum.inl_injective (MvPolynomial.X_injective e) ▸ p.1.2.2.2.1 g r hr)
    · cases hr : c.pinRest g with
      | none => simp [hr] at h
      | some r =>
        simp only [hr, Finset.prod_eq_zero_iff, sub_eq_zero] at h
        obtain ⟨b, hb, s, hs, e⟩ := h
        exact (Finset.mem_sdiff.1 hb).2
          (Sum.inl_injective (MvPolynomial.X_injective e) ▸ p.1.2.2.2.2 g r hr hs)
  rw [← c.diagonalWeight_self_mul_pinned arr hc p, map_mul, map_mul]
  exact mul_div_mul_right _ _ ((map_ne_zero_iff _
    (IsFractionRing.injective (MvPolynomial (c.Param k) ℝ) _)).2 hpin)

end Configuration

end HodgeRiemann
