import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ComponentVisits
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.EvenCableColouring
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.SixthRootBracket

/-!
# Cables with evenly many parallels at the sixth root

At `exp (-5πi/12)` the bracket of a cable with `2 h i` parallels on the component `i` is the sum,
over one residue modulo three for each of `h i` pairs of parallels, of the cube root of unity to
the power of the signed products at the crossings of the sums on the two components.
-/

noncomputable section

open Finset Module

namespace Canon

/-- A sum of a function after a surjective homomorphism is the sum of the function times the
number of elements that go to zero. -/
theorem sum_comp_eq_card_ker_mul {A B R : Type*} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]
    [CommSemiring R] (L : A →+ B) (hL : Function.Surjective L) (f : B → R) :
    ∑ x, f (L x) = (Nat.card L.ker : R) * ∑ y, f y := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := L) (t := univ) (fun _ _ => mem_univ _), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  obtain ⟨x₀, rfl⟩ := hL y
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
  congr 2
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun x => ⟨x.1 - x₀, by simp [AddMonoidHom.mem_ker, x.2]⟩,
    fun x => ⟨x.1 + x₀, by simp [AddMonoidHom.mem_ker.1 x.2]⟩,
    fun x => Subtype.ext (sub_add_cancel _ _), fun x => Subtype.ext (add_sub_cancel_right _ _)⟩

/-- A sum over the entries of a block tuple of a function of the block sums. -/
theorem sum_blocks_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    {G R : Type*} [AddCommGroup G] [Fintype G] [CommSemiring R] (f : (ι → G) → R) :
    ∑ y : (Σ i, Fin (n i)) → G, f (fun i => ∑ k, y ⟨i, k⟩) =
      (∏ i, (Fintype.card G : R) ^ (n i - 1)) * ∑ Y, f Y := by
  let L : ((Σ i, Fin (n i)) → G) →+ (ι → G) := AddMonoidHom.mk' (fun y i => ∑ k, y ⟨i, k⟩)
    fun y y' => funext fun i => by simp [sum_add_distrib]
  have hL : Function.Surjective L := fun Y =>
    ⟨fun q => if (q.2 : ℕ) = 0 then Y q.1 else 0, funext fun i => by
      show ∑ k : Fin (n i), (if (k : ℕ) = 0 then Y i else 0) = Y i
      rw [Fintype.sum_eq_single ⟨0, hn i⟩ fun k hk => if_neg fun h => hk (Fin.ext h), if_pos rfl]⟩
  refine (sum_comp_eq_card_ker_mul L hL f).trans (congrArg (· * _) ?_)
  have hc : Nat.card L.ker * Fintype.card G ^ Fintype.card ι =
      (∏ i, Fintype.card G ^ (n i - 1)) * Fintype.card G ^ Fintype.card ι := by
    calc Nat.card L.ker * Fintype.card G ^ Fintype.card ι
        = Nat.card L.ker * ∑ _Y : ι → G, 1 := by simp
      _ = ∑ _y : (Σ i, Fin (n i)) → G, 1 := by
          simpa using (sum_comp_eq_card_ker_mul L hL fun _ => (1 : ℕ)).symm
      _ = _ := by
          rw [show Fintype.card G ^ Fintype.card ι = ∏ _i : ι, Fintype.card G by simp,
            ← prod_mul_distrib]
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_sigma, Fintype.card_fin,
            smul_eq_mul, mul_one, ← prod_pow_eq_pow_sum]
          exact prod_congr rfl fun i _ => by rw [← pow_succ, Nat.sub_add_cancel (hn i)]
  rw [Nat.eq_of_mul_eq_mul_right (pow_pos Fintype.card_pos _) hc]
  push_cast
  rfl

namespace UnorientedDiagram.Shading

variable {D : UnorientedDiagram} (s : D.Shading) (p : ℕ) [Fact p.Prime]

open Classical in
/-- The normalised Gauss sum of a resolution as a sum over the potentials. -/
theorem sqrt_mul_gaussValue (π : Fin D.numCrossings → Fin 3) (o : Fin D.numCrossings → Bool) :
    (Real.sqrt p : ℂ) * s.gaussValue p π o =
      (Real.sqrt p : ℂ) ^ ((D.numFreeCircles : ℤ) - finrank (ZMod p) (s.potentials (ZMod p))) *
        ∑ u : s.potentials (ZMod p),
          ∏ c, crossingWeight p (π c) (s.shaded (c, 0)) (o c) (u.1 (c, 0) - u.1 (c, 2)) := by
  classical
  let L := (D.crossingDiff (ZMod p)).restrict
    (fun u (hu : u ∈ s.potentials (ZMod p)) => Submodule.mem_map_of_mem hu :
      ∀ u ∈ s.potentials (ZMod p), D.crossingDiff (ZMod p) u ∈ s.faceDiffs (ZMod p))
  have hL : Function.Surjective L := fun ⟨_, u, hu, rfl⟩ => ⟨⟨u, hu⟩, rfl⟩
  have hp : (Real.sqrt p : ℂ) ≠ 0 := by
    simp [(Fact.out : p.Prime).ne_zero]
  have hsum := sum_comp_eq_card_ker_mul L.toAddMonoidHom hL fun k : s.faceDiffs (ZMod p) =>
    ∏ c, crossingWeight p (π c) (s.shaded (c, 0)) (o c) (k.1 c)
  have hk : Nat.card L.toAddMonoidHom.ker = p ^ numClassesUnder D.edge D.turn := by
    rw [show Nat.card L.toAddMonoidHom.ker = Nat.card (LinearMap.ker L) from rfl,
      Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    congr 1
    have hr := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.2 hL, finrank_top,
      show finrank (ZMod p) (s.potentials (ZMod p)) = _ from finrank_invariantFunctions,
      ← show _ = Nat.card (Quotient (D.stateSetoid (s.joiningState ∅))) from
        s.finrank_faceDiffs_add (F := ZMod p)] at hr
    rw [numClassesUnder_eq_card_quotient D.edge.injective (turn_injective _)]
    change finrank (ZMod p) (s.faceDiffs (ZMod p)) + _ = _ at hr
    omega
  have hfd := s.finrank_faceDiffs_add (F := ZMod p)
  rw [← show finrank (ZMod p) (s.potentials (ZMod p)) = _ from finrank_invariantFunctions,
    ← numClassesUnder_eq_card_quotient D.edge.injective (turn_injective _)] at hfd
  rw [show (∑ u : s.potentials (ZMod p), ∏ c, crossingWeight p (π c) (s.shaded (c, 0)) (o c)
      (u.1 (c, 0) - u.1 (c, 2))) = _ from hsum, hk, gaussValue, stateSum, ← hfd]
  push_cast
  rw [show (p : ℂ) = (Real.sqrt p : ℂ) ^ (2 : ℤ) by
      rw [zpow_ofNat, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp,
    ← zpow_natCast ((Real.sqrt p : ℂ) ^ (2 : ℤ)), ← zpow_mul, ← mul_assoc, ← mul_assoc,
    ← zpow_add₀ hp, ← zpow_one_add₀ hp]
  congr 2
  unfold numPieces
  push_cast
  ring

end UnorientedDiagram.Shading

/-- The Fourier expansion of the character of a product modulo three. -/
theorem stdAddChar_neg_mul_mul [Fact (Nat.Prime 3)] {s : ZMod 3} (hs : s = 1 ∨ s = -1)
    (a b : ZMod 3) :
    ZMod.stdAddChar (-(s * a * b)) =
      (3 : ℂ)⁻¹ * ∑ w : ZMod 3 × ZMod 3,
        ZMod.stdAddChar (s * w.1 * w.2 + w.1 * a + w.2 * b) := by
  have key : ∀ q, ∑ x : ZMod 3, ZMod.stdAddChar (s * x * q + x * a + q * b) =
      if q = -(s * a) then 3 * ZMod.stdAddChar (q * b) else 0 := fun q => by
    have h := AddChar.sum_mulShift (s * q + a) (ZMod.isPrimitive_stdAddChar 3)
    simp only [ZMod.card] at h
    have hiff : s * q + a = 0 ↔ q = -(s * a) := by
      have hss : s * s = 1 := by rcases hs with rfl | rfl <;> simp
      exact ⟨fun e => by linear_combination s * e - q * hss,
        fun e => by linear_combination s * e - a * hss⟩
    rw [sum_congr rfl fun x _ => show ZMod.stdAddChar (s * x * q + x * a + q * b) =
        ZMod.stdAddChar (x * (s * q + a)) * ZMod.stdAddChar (q * b) by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring, ← sum_mul, h]
    by_cases hq : q = -(s * a)
    · rw [if_pos (hiff.2 hq), if_pos hq]; norm_num
    · rw [if_neg (mt hiff.1 hq), if_neg hq]; simp
  rw [Fintype.sum_prod_type, sum_comm, sum_congr rfl fun q _ => key q, sum_ite_eq' univ,
    if_pos (mem_univ _), inv_mul_cancel_left₀ (by norm_num), neg_mul]

namespace LinkDiagram

open UnorientedDiagram

variable {D : LinkDiagram} (h : D.Component → ℕ)

/-- A product over the crossings of an even cable, block by block. -/
theorem prod_cable_evenCopies {M : Type*} [CommMonoid M]
    (f : Fin D.numCrossings × ℕ × ℕ → M) :
    ∏ x, f (D.cornerPoint (evenCopies h) (x, 0)) = ∏ e : D.CableCrossing h,
      ∏ i ∈ range 2, ∏ l ∈ range 2,
        f (e.1, 2 * (e.2.1 : ℕ) + i, 2 * (D.crossingOrder e.1 false e.2.2 : ℕ) + l) := by
  refine ((D.cableNumbering (evenCopies h)).prod_comp _).symm.trans ?_
  rw [Fintype.prod_sigma, Fintype.prod_sigma]
  refine prod_congr rfl fun c _ => ?_
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  have hpair : ∀ (n : ℕ) (g : ℕ → M),
      ∏ i ∈ range (2 * n), g i = ∏ m ∈ range n, ∏ i ∈ range 2, g (2 * m + i) := fun n g => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih,
        prod_range_succ _ n, prod_range_succ (fun i => g (2 * n + i)) 1, prod_range_one, mul_assoc]
      simp
  have hY : ∀ g : ℕ → M, ∏ b : Fin (D.strandCopies (evenCopies h) (c, true)),
      g (D.crossingOrder c false b) = ∏ b : Fin (D.strandCopies h (c, true)),
        ∏ l ∈ range 2, g (2 * (D.crossingOrder c false b : ℕ) + l) := fun g => by
    rw [Equiv.prod_comp (D.crossingOrder c false) fun b => g (b : ℕ),
      Equiv.prod_comp (D.crossingOrder c false) fun b : Fin (D.strandCopies h (c, true)) =>
        ∏ l ∈ range 2, g (2 * (b : ℕ) + l), Fin.prod_univ_eq_prod_range (fun i => g i),
      Fin.prod_univ_eq_prod_range (fun i => ∏ l ∈ range 2, g (2 * i + l))]
    exact hpair _ g
  simp only [show ∀ (k : Fin (D.strandCopies (evenCopies h) (c, false)))
      (b : Fin (D.strandCopies (evenCopies h) (c, true))),
      D.cornerPoint (evenCopies h) (D.cableNumbering (evenCopies h) ⟨c, k, b⟩, 0) =
        (c, (k : ℕ), (D.crossingOrder c false b : ℕ)) from fun k b => by
    erw [cornerPoint_numbering]; simp]
  simp only [fun k : Fin (D.strandCopies (evenCopies h) (c, false)) =>
    hY fun Y => f (c, (k : ℕ), Y)]
  rw [Fin.prod_univ_eq_prod_range (fun X => ∏ b : Fin (D.strandCopies h (c, true)),
      ∏ l ∈ range 2, f (c, X, 2 * (D.crossingOrder c false b : ℕ) + l)),
    show D.strandCopies (evenCopies h) (c, false) = 2 * D.strandCopies h (c, false) from rfl,
    hpair, ← Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl fun m _ => prod_comm

/-- The change of a function of the visits along a visit. -/
def visitStep {R : Type*} [Sub R] (z : D.CableVisit h → R) (a : D.CableVisit h) : R :=
  z a - z ((D.cableSuccessor h).symm a)

/-- The difference across the crossing with the given first corner of the potential with given
values at the ends of the pairs of parallels. -/
def gridStep {R : Type*} [Ring R] (z : D.CableVisit h → R) (P : Fin D.numCrossings × ℕ × ℕ) : R :=
  bandValue h z P + bandValue h z (P.1, P.2.1 + 1, P.2.2) -
    (bandValue h z (P.1, P.2.1 + 1, P.2.2 + 1) + bandValue h z (P.1, P.2.1, P.2.2 + 1))

/-- The changes along the two ends of a crossing, by the values at the middles of the sides of its
block. -/
theorem visitStep_eq_bandValue {R : Type*} [Ring R] (z : D.CableVisit h → R)
    (e : D.CableCrossing h) :
    visitStep h z (D.cableVisitEquiv h (e, false)) =
        bandValue h z (e.1, 2 * (e.2.1 : ℕ) + 1, 2 * (D.crossingOrder e.1 false e.2.2 : ℕ) + 2) -
          bandValue h z (e.1, 2 * (e.2.1 : ℕ) + 1, 2 * (D.crossingOrder e.1 false e.2.2 : ℕ)) ∧
      visitStep h z (D.cableVisitEquiv h (e, true)) = (D.sign e.1 : R) *
        (bandValue h z
            (e.1, 2 * (e.2.1 : ℕ) + 2, 2 * (D.crossingOrder e.1 false e.2.2 : ℕ) + 1) -
          bandValue h z
            (e.1, 2 * (e.2.1 : ℕ), 2 * (D.crossingOrder e.1 false e.2.2 : ℕ) + 1)) := by
  obtain ⟨c, m, b⟩ := e
  simp only
  set n := D.crossingOrder c false b with hn
  have hm := m.isLt
  have hb := b.isLt
  have hnlt := n.isLt
  have hlow : ∀ d, bandValue h z (c, 2 * (m : ℕ) + 1, 2 * ((n : ℕ) + d)) =
      endValue h z (c, false) m (n + d) := fun d => by
    rw [bandValue, if_pos ⟨⟨_, rfl⟩, even_two_mul _⟩]
    simp only
    congr 1 <;> omega
  have hlo : visitStep h z (D.cableVisitEquiv h (⟨c, m, b⟩, false)) =
      bandValue h z (c, 2 * (m : ℕ) + 1, 2 * (n : ℕ) + 2) -
        bandValue h z (c, 2 * (m : ℕ) + 1, 2 * (n : ℕ)) := by
    rw [show 2 * (n : ℕ) + 2 = 2 * ((n : ℕ) + 1) by ring, hlow 1,
      show 2 * (n : ℕ) = 2 * ((n : ℕ) + 0) by ring, hlow 0, visitStep,
      ← endValue_succ h z, ← endValue_self h z]
    rfl
  have hup : ∀ i, i ≤ 1 → bandValue h z (c, 2 * ((m : ℕ) + i), 2 * (n : ℕ) + 1) =
      endValue h z (c, true) b
        (if D.isPositive c then (m : ℕ) + i else D.strandCopies h (c, false) - (m + i)) := by
    intro i _
    rw [bandValue, if_neg (fun hh => by simp at hh), if_pos ⟨even_two_mul _, ⟨_, rfl⟩⟩]
    cases hp : D.isPositive c <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      congr 1
    · simp [hn, crossingOrder, hp]; omega
    · omega
    · simp [hn, crossingOrder, hp, Fin.val_rev]; omega
    · omega
  have hhi : visitStep h z (D.cableVisitEquiv h (⟨c, m, b⟩, true)) = (D.sign c : R) *
      (bandValue h z (c, 2 * (m : ℕ) + 2, 2 * (n : ℕ) + 1) -
        bandValue h z (c, 2 * (m : ℕ), 2 * (n : ℕ) + 1)) := by
    rw [show 2 * (m : ℕ) + 2 = 2 * ((m : ℕ) + 1) by ring, hup 1 le_rfl,
      show 2 * (m : ℕ) = 2 * ((m : ℕ) + 0) by ring, hup 0 zero_le_one, visitStep,
      ← endValue_succ h z, ← endValue_self h z]
    change endValue h z (c, true) b ((D.crossingOrder c true m : ℕ) + 1) -
      endValue h z (c, true) b (D.crossingOrder c true m : ℕ) = _
    cases hp : D.isPositive c
    · rw [show (D.crossingOrder c true m : ℕ) = D.strandCopies h (c, false) - ((m : ℕ) + 1) by
          simp [crossingOrder, hp, Fin.val_rev],
        show D.strandCopies h (c, false) - ((m : ℕ) + 1) + 1 =
          D.strandCopies h (c, false) - m by omega]
      simp [sign, hp]
    · simp [sign, hp, crossingOrder]
  exact ⟨hlo, hhi⟩

/-- The exponent of the block of a crossing of the cable with half as many parallels. -/
theorem sum_block_gridStep (z : D.CableVisit h → ZMod 3) (e : D.CableCrossing h) :
    (∑ i ∈ range 2, ∑ l ∈ range 2,
      (if Odd (2 * (e.2.1 : ℕ) + i + (2 * (D.crossingOrder e.1 false e.2.2 : ℕ) + l)) then 1
        else -1) * gridStep h z
          (e.1, 2 * (e.2.1 : ℕ) + i, 2 * (D.crossingOrder e.1 false e.2.2 : ℕ) + l) ^ 2) =
      -((D.sign e.1 : ZMod 3) * visitStep h z (D.cableVisitEquiv h (e, false)) *
        visitStep h z (D.cableVisitEquiv h (e, true))) := by
  obtain ⟨c, m, b⟩ := e
  simp only
  set n := D.crossingOrder c false b with hn
  have h0 : ∀ X Y : ℕ, ¬ Odd (X + Y) → bandValue h z (c, X, Y) = 0 := fun X Y hXY =>
    bandValue_eq_zero h z hXY
  obtain ⟨hlo, hhi⟩ := visitStep_eq_bandValue h z ⟨c, m, b⟩
  simp only [← hn] at hlo hhi
  have hs : (D.sign c : ZMod 3) * D.sign c = 1 := by
    unfold sign; split_ifs <;> simp
  have he : ∀ X Y : ℕ, Odd (2 * (m : ℕ) + X + (2 * (n : ℕ) + Y)) ↔ Odd (X + Y) := fun X Y => by
    simp only [Nat.odd_iff]; omega
  rw [hlo, hhi]
  simp only [sum_range_succ, sum_range_zero, zero_add, gridStep, he]
  norm_num [add_assoc]
  rw [h0 (2 * m) (2 * n), h0 (2 * m + 2) (2 * n), h0 (2 * m + 1) (2 * n + 1),
    h0 (2 * m) (2 * n + 2), h0 (2 * m + 2) (2 * n + 2)] <;>
    try (simp only [Nat.odd_iff]; omega)
  set A := bandValue h z (c, 2 * (m : ℕ) + 1, 2 * (n : ℕ))
  set B := bandValue h z (c, 2 * (m : ℕ), 2 * (n : ℕ) + 1)
  set C := bandValue h z (c, 2 * (m : ℕ) + 2, 2 * (n : ℕ) + 1)
  set E := bandValue h z (c, 2 * (m : ℕ) + 1, 2 * (n : ℕ) + 2)
  have h3 : (3 : ZMod 3) = 0 := rfl
  linear_combination (A - E) * (B - C) * h3 + (E - A) * (C - B) * hs

theorem componentAt_cableSuccessor (hh : ∀ i, 0 < h i) (a : D.CableVisit h) :
    D.componentAt (D.cableSuccessor h a).1 = D.componentAt a.1 ∧
      ((D.cableSuccessor h a).2.1 : ℕ) = a.2.1 := by
  by_cases hp : (a.2.2 : ℕ) + 1 < D.crossedCopies h a.1
  · rw [show D.cableSuccessor h a = _ from dif_pos hp]
    exact ⟨rfl, rfl⟩
  · obtain ⟨h1, h2, -⟩ := cableSuccessor_last hh hp
    exact ⟨by rw [h1, componentAt_nextVisit], h2⟩

/-- A function that is constant along the cable depends on the component and the parallel only. -/
theorem eq_of_componentAt_eq_of_invariant (hh : ∀ i, 0 < h i) {R : Type*}
    {y : D.CableVisit h → R} (hy : ∀ a, y (D.cableSuccessor h a) = y a)
    {a b : D.CableVisit h} (hc : D.componentAt a.1 = D.componentAt b.1)
    (hk : (a.2.1 : ℕ) = b.2.1) : y a = y b := by
  have hfirst : ∀ a : D.CableVisit h, y a = y ⟨a.1, a.2.1, ⟨0, a.2.2.pos⟩⟩ := by
    rintro ⟨v, k, p, hp⟩
    induction p with
    | zero => rfl
    | succ p ih =>
      refine Eq.trans ?_ (ih (by omega))
      rw [← hy ⟨v, k, ⟨p, by omega⟩⟩,
        show D.cableSuccessor h ⟨v, k, ⟨p, by omega⟩⟩ = _ from dif_pos hp]
  obtain ⟨v, k, p⟩ := a
  obtain ⟨w, l, q⟩ := b
  obtain ⟨t, rfl⟩ := D.exists_iterate_nextVisit hc
  have key : ∀ t (hl : (k : ℕ) < D.strandCopies h (D.nextVisit^[t] v)),
      y ⟨v, k, ⟨0, p.pos⟩⟩ = y ⟨D.nextVisit^[t] v, ⟨k, hl⟩, ⟨0, crossedCopies_pos hh _⟩⟩ := by
    intro t
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      intro hl
      have hl' := hl.trans_eq (strandCopies_nextVisit (j := h) (D.nextVisit^[t] v))
      have hC := crossedCopies_pos hh (D.nextVisit^[t] v)
      let a : D.CableVisit h :=
        ⟨D.nextVisit^[t] v, ⟨k, hl'⟩, ⟨D.crossedCopies h (D.nextVisit^[t] v) - 1, by omega⟩⟩
      obtain ⟨h1, h2, h3⟩ := cableSuccessor_last hh (a := a) (by simp only [a]; omega)
      rw [ih hl', ← hfirst a, ← hy a]
      exact congrArg y (D.cableVisit_ext h h1 h2 h3)
  rw [hfirst ⟨v, k, p⟩, hfirst ⟨_, l, q⟩, key t ((show (k : ℕ) = l from hk).trans_lt l.isLt)]
  exact congrArg y (D.cableVisit_ext h rfl hk rfl)

/-- The tuples of residues on all pairs of parallels, as those constant along the cable and those
on the components without a crossing. -/
def blockTupleEquiv (hh : ∀ i, 0 < h i) {R : Type*} :
    ((Σ i, Fin (h i)) → R) ≃ {y : D.CableVisit h → R // ∀ a, y (D.cableSuccessor h a) = y a} ×
      ({q : Σ i, Fin (h i) // ∀ v, D.componentAt v ≠ q.1} → R) where
  toFun y := (⟨fun a => y ⟨D.componentAt a.1, a.2.1⟩, fun a => by
    obtain ⟨h1, h2⟩ := componentAt_cableSuccessor h hh a
    exact congrArg y (Sigma.ext h1 ((Fin.heq_ext_iff (congrArg h h1)).2 h2))⟩, fun q => y q.1)
  invFun yr q :=
    if hv : ∀ v, D.componentAt v ≠ q.1 then yr.2 ⟨q, hv⟩
    else yr.1.1 ⟨(not_forall_not.1 hv).choose,
      Fin.cast (congrArg h (not_forall_not.1 hv).choose_spec).symm q.2,
      ⟨0, crossedCopies_pos hh _⟩⟩
  left_inv y := funext fun q => by
    by_cases hv : ∀ v, D.componentAt v ≠ q.1
    · exact dif_pos hv
    · exact (dif_neg hv).trans (congrArg y (Sigma.ext (not_forall_not.1 hv).choose_spec
        ((Fin.heq_ext_iff (congrArg h (not_forall_not.1 hv).choose_spec)).2 rfl)))
  right_inv yr := by
    refine Prod.ext (Subtype.ext (funext fun a => ?_)) (funext fun q => dif_pos q.2)
    have hv : ¬ ∀ v, D.componentAt v ≠ D.componentAt a.1 := fun hv => hv a.1 rfl
    simp only [dif_neg hv]
    exact eq_of_componentAt_eq_of_invariant h hh yr.1.2 (not_forall_not.1 hv).choose_spec rfl

/-- The free circles of an even cable are two for each pair of parallels without a crossing. -/
theorem numFreeCircles_evenCopies (hh : ∀ i, 0 < h i) :
    (D.cable (evenCopies h)).numFreeCircles =
      2 * Fintype.card {q : Σ i, Fin (h i) // ∀ v, D.componentAt v ≠ q.1} := by
  classical
  change (∑ i ∈ univ.filter (fun i => ∀ v, D.componentAt v = i →
    D.crossedCopies (evenCopies h) v = 0), 2 * h i) = _
  rw [← mul_sum, sum_filter]
  congr 1
  rw [show Fintype.card {q : Σ i, Fin (h i) // ∀ v, D.componentAt v ≠ q.1} = ∑ i, ∑ _k : Fin (h i),
      if ∀ v, D.componentAt v ≠ i then 1 else 0 by
    simp only [Fintype.card_subtype, card_filter, ← univ_sigma_univ, sum_sigma]]
  refine sum_congr rfl fun i _ => ?_
  have hiff : (∀ v, D.componentAt v = i → D.crossedCopies (evenCopies h) v = 0) ↔
      ∀ v, D.componentAt v ≠ i :=
    forall_congr' fun v => ⟨fun hv he => (crossedCopies_pos (two_mul_apply_pos h hh) v).ne'
      (hv he), fun hv he => (hv he).elim⟩
  by_cases hi : ∀ v, D.componentAt v ≠ i
  · rw [if_pos (hiff.2 hi), sum_congr rfl fun _ _ => if_pos hi]; simp
  · rw [if_neg (mt hiff.1 hi), sum_congr rfl fun _ _ => if_neg hi]; simp

/-- Where a weight of each crossing is the Fourier transform of the character of its sign, the sum
over the values at the ends of the pairs of parallels leaves the quadratic form of the signs. -/
theorem sum_prod_visitStep {p : ℕ} [Fact p.Prime] (hh : ∀ i, 0 < h i)
    (F : Fin D.numCrossings → ZMod p → ZMod p → ℂ)
    (hF : ∀ c x y, F c x y = (p : ℂ)⁻¹ * ∑ w : ZMod p × ZMod p,
      ZMod.stdAddChar ((D.sign c : ZMod p) * w.1 * w.2 + w.1 * x + w.2 * y)) :
    (p : ℂ) ^ Fintype.card {q : Σ i, Fin (h i) // ∀ v, D.componentAt v ≠ q.1} *
        ∑ z : D.CableVisit h → ZMod p, ∏ e : D.CableCrossing h,
          F e.1 (visitStep h z (D.cableVisitEquiv h (e, false)))
            (visitStep h z (D.cableVisitEquiv h (e, true))) =
      (p : ℂ) ^ Fintype.card (D.CableCrossing h) *
        ∑ y : (Σ i, Fin (h i)) → ZMod p, ZMod.stdAddChar (∑ c, (D.sign c : ZMod p) *
          (∑ k, y ⟨D.componentAt (c, false), k⟩) * ∑ k, y ⟨D.componentAt (c, true), k⟩) := by
  classical
  set N := Fintype.card (D.CableCrossing h)
  set Z := Fintype.card {q : Σ i, Fin (h i) // ∀ v, D.componentAt v ≠ q.1}
  set σ := D.cableSuccessor h
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hV : Fintype.card (D.CableVisit h) = 2 * N := by
    rw [← Fintype.card_congr (D.cableVisitEquiv h), Fintype.card_prod, Fintype.card_bool, mul_comm]
  let Q : (D.CableVisit h → ZMod p) → ZMod p := fun y => ∑ e : D.CableCrossing h,
    (D.sign e.1 : ZMod p) * y (D.cableVisitEquiv h (e, false)) * y (D.cableVisitEquiv h (e, true))
  -- one variable on each end of each crossing
  have hexp : ∀ z, ∏ e : D.CableCrossing h, F e.1 (visitStep h z (D.cableVisitEquiv h (e, false)))
      (visitStep h z (D.cableVisitEquiv h (e, true))) =
      (p : ℂ)⁻¹ ^ N * ∑ y : D.CableVisit h → ZMod p,
        ZMod.stdAddChar (Q y) * ∏ a, ZMod.stdAddChar (z a * (y a - y (σ a))) := by
    intro z
    rw [prod_congr rfl fun e _ => hF e.1 _ _, prod_mul_distrib,
      prod_const, card_univ, Fintype.prod_sum]
    congr 1
    let T : (D.CableCrossing h → ZMod p × ZMod p) ≃ (D.CableVisit h → ZMod p) :=
      { toFun := fun w a => if ((D.cableVisitEquiv h).symm a).2
          then (w ((D.cableVisitEquiv h).symm a).1).2 else (w ((D.cableVisitEquiv h).symm a).1).1
        invFun := fun y e => (y (D.cableVisitEquiv h (e, false)), y (D.cableVisitEquiv h (e, true)))
        left_inv := fun w => funext fun e => by simp
        right_inv := fun y => funext fun a => by
          obtain ⟨⟨e, b⟩, rfl⟩ := (D.cableVisitEquiv h).surjective a
          cases b <;> simp }
    refine Fintype.sum_equiv T _ _ fun w => ?_
    rw [← stdAddChar_sum, ← stdAddChar_sum, ← AddChar.map_add_eq_mul]
    congr 1
    have hback : ∑ a, z a * (T w a - T w (σ a)) = ∑ a, T w a * visitStep h z a := by
      simp only [visitStep, mul_sub, sum_sub_distrib, mul_comm (z _)]
      rw [← Equiv.sum_comp σ fun a => T w a * z (σ.symm a)]
      simp [sub_mul, sum_sub_distrib]
    rw [hback, ← (D.cableVisitEquiv h).sum_comp fun a => T w a * visitStep h z a,
      Fintype.sum_prod_type, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp [T, add_assoc, add_comm]
  -- summing over the values leaves the constant tuples
  have hker : ∀ y : D.CableVisit h → ZMod p,
      ∑ z : D.CableVisit h → ZMod p, ∏ a, ZMod.stdAddChar (z a * (y a - y (σ a))) =
        if ∀ a, y (σ a) = y a then (p : ℂ) ^ (2 * N) else 0 := fun y => by
    rw [← Fintype.prod_sum fun a t => ZMod.stdAddChar (t * (y a - y (σ a))),
      prod_congr rfl fun a _ => AddChar.sum_mulShift (y a - y (σ a))
        (ZMod.isPrimitive_stdAddChar p)]
    simp only [sub_eq_zero, ZMod.card, eq_comm (a := y _) (b := y (σ _))]
    by_cases hy : ∀ a, y (σ a) = y a
    · rw [if_pos hy, prod_congr rfl fun a _ => congrArg Nat.cast (if_pos (hy a)), prod_const,
        card_univ, hV]
    · obtain ⟨a, ha⟩ := not_forall.1 hy
      rw [if_neg hy, prod_eq_zero (mem_univ a)]
      simp [ha]
  simp only [hexp, ← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, hker, mul_ite, mul_zero]
  rw [← sum_filter, ← sum_mul, sum_subtype (univ.filter fun y : D.CableVisit h → ZMod p =>
      ∀ a, y (σ a) = y a) (p := fun y => ∀ a, y (σ a) = y a) (fun y => by simp)]
  rw [show ∀ S : ℂ, (p : ℂ) ^ Z * ((p : ℂ)⁻¹ ^ N * (S * (p : ℂ) ^ (2 * N))) =
      (p : ℂ) ^ N * ((p : ℂ) ^ Z * S) from fun S => by
    rw [inv_pow, two_mul, pow_add]
    field_simp]
  refine congrArg _ ?_
  rw [← (blockTupleEquiv h hh).symm.sum_comp, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl fun r _ => show ZMod.stdAddChar _ = ZMod.stdAddChar (Q y.1) from
    congrArg _ ?_, sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
  · push_cast
    rfl
  have hy : ∀ a, ((blockTupleEquiv h hh).symm (y, r)) ⟨D.componentAt a.1, a.2.1⟩ = y.1 a :=
    congrFun (congrArg (fun yr => yr.1.1) ((blockTupleEquiv h hh).apply_symm_apply (y, r)))
  simp only [Q]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type, mul_assoc, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [← hy (D.cableVisitEquiv h (⟨c, k, l⟩, false)), ← hy (D.cableVisitEquiv h (⟨c, k, l⟩, true)),
    mul_assoc]
  rfl


variable [Fact (Nat.Prime 3)]

/-- The straight weights of a potential of the even cable. -/
theorem prod_crossingWeight_bandPotential (hD : D.IsPlanar) (hh : ∀ i, 0 < h i)
    (z : D.CableVisit h → ZMod 3) :
    ∏ x, crossingWeight 3 2 ((evenShading h).shaded (x, 0)) false
        ((bandPotentialEquiv h hD hh z).1 (x, 0) - (bandPotentialEquiv h hD hh z).1 (x, 2)) =
      ∏ e : D.CableCrossing h, ZMod.stdAddChar (-((D.sign e.1 : ZMod 3) *
        visitStep h z (D.cableVisitEquiv h (e, false)) *
          visitStep h z (D.cableVisitEquiv h (e, true)))) := by
  let f : Fin D.numCrossings × ℕ × ℕ → ℂ := fun P =>
    ZMod.stdAddChar ((if Odd (P.2.1 + P.2.2) then 1 else -1) * gridStep h z P ^ 2)
  rw [prod_congr rfl fun x _ => show _ = f (D.cornerPoint (evenCopies h) (x, 0)) from ?_,
    prod_cable_evenCopies h f]
  · refine prod_congr rfl fun e _ => ?_
    simp only [f, ← stdAddChar_sum, sum_block_gridStep h z e]
  · obtain ⟨⟨c, k, b⟩, rfl⟩ := (D.cableNumbering (evenCopies h)).surjective x
    simp only [crossingWeight, f, gridStep, shaded_parityShading, if_true]
    change ZMod.stdAddChar ((if decide _ ^^ false then _ else _) *
      (bandValue h z _ + bandValue h z _ - (bandValue h z _ + bandValue h z _)) ^ 2) = _
    rw [UnorientedDiagram.turn, UnorientedDiagram.turn]
    simp only [show ((0 : Fin 4) + 1) = 1 from rfl, show ((2 : Fin 4) + 1) = 3 from rfl]
    erw [cornerPoint_numbering, cornerPoint_numbering, cornerPoint_numbering, cornerPoint_numbering]
    simp

/-- The Gauss sum of the straight resolution of the even cable, by residues that are constant
along the cable with half as many parallels. -/
theorem sqrt_three_mul_gaussValue_evenShading (hD : D.IsPlanar) (hh : ∀ i, 0 < h i) :
    (Real.sqrt 3 : ℂ) * (evenShading h).gaussValue 3 (fun _ => 2) (fun _ => false) =
      ∑ y : (Σ i, Fin (h i)) → ZMod 3, ZMod.stdAddChar (∑ c, (D.sign c : ZMod 3) *
        (∑ k, y ⟨D.componentAt (c, false), k⟩) * ∑ k, y ⟨D.componentAt (c, true), k⟩) := by
  classical
  set N := Fintype.card (D.CableCrossing h)
  set Z := Fintype.card {q : Σ i, Fin (h i) // ∀ v, D.componentAt v ≠ q.1}
  have hV : Fintype.card (D.CableVisit h) = 2 * N := by
    rw [← Fintype.card_congr (D.cableVisitEquiv h), Fintype.card_prod, Fintype.card_bool, mul_comm]
  have hfree : (D.cable (evenCopies h)).numFreeCircles = 2 * Z := numFreeCircles_evenCopies h hh
  have hpot : finrank (ZMod 3) ((evenShading h).potentials (ZMod 3)) = 2 * N := by
    refine Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num : 2 ≤ 3)) ?_
    have := Nat.card_congr (bandPotentialEquiv (F := ZMod 3) h hD hh)
    rw [Nat.card_fun, Nat.card_zmod, Module.natCard_eq_pow_finrank (K := ZMod 3)
      (V := (evenShading h).potentials (ZMod 3)), Nat.card_zmod, Nat.card_eq_fintype_card,
      hV] at this
    exact this.symm
  have hsgn : ∀ c, (D.sign c : ZMod 3) = 1 ∨ (D.sign c : ZMod 3) = -1 := fun c => by
    unfold sign; split_ifs <;> simp
  have hsum := sum_prod_visitStep (p := 3) h hh
    (fun c x y => ZMod.stdAddChar (-((D.sign c : ZMod 3) * x * y)))
    fun c x y => by simpa using stdAddChar_neg_mul_mul (hsgn c) x y
  have h3 : (Real.sqrt 3 : ℂ) ^ (2 : ℤ) = 3 := by
    rw [zpow_ofNat, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hg := (evenShading h).sqrt_mul_gaussValue 3 (fun _ => 2) (fun _ => false)
  simp only [Nat.cast_ofNat] at hg hsum
  rw [hg, hfree, hpot, ← (bandPotentialEquiv h hD hh).sum_comp]
  simp only [prod_crossingWeight_bandPotential h hD hh]
  rw [show (((2 * Z : ℕ) : ℤ) - ((2 * N : ℕ) : ℤ)) = 2 * ((Z : ℤ) - N) by push_cast; ring,
    zpow_mul, h3, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, div_mul_eq_mul_div, hsum]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))

/-- The bracket at `exp (-5πi/12)` of a cable with evenly many parallels on every component. -/
theorem bracketEval_cable_two_mul {a : ℂˣ}
    (ha : (a : ℂ) = Complex.exp (-(5 * Real.pi * Complex.I) / 12)) (hD : D.IsPlanar)
    (hh : ∀ i, 0 < h i) :
    bracketEval a (D.cable fun i => 2 * h i).kauffmanBracket =
      ∑ y : (Σ i, Fin (h i)) → ZMod 3, ZMod.stdAddChar (∑ c, (D.sign c : ZMod 3) *
        (∑ k, y ⟨D.componentAt (c, false), k⟩) * ∑ k, y ⟨D.componentAt (c, true), k⟩) := by
  classical
  have hP : (D.cable (evenCopies h)).IsPlanar := isPlanar_cable hD (two_mul_apply_pos h hh)
  rw [← sqrt_three_mul_gaussValue_evenShading h hD hh,
    show bracketEval a (D.cable fun i => 2 * h i).kauffmanBracket =
      bracketEval a (D.cable (evenCopies h)).kauffmanBracket from rfl,
    (evenShading h).bracketEval_kauffmanBracket_eq_sum_markedState ha hP univ,
    compl_univ, powerset_empty, sum_singleton, card_empty, pow_zero, pow_zero, one_mul, one_mul]
  rw [show ∏ x, straightFactor a ((evenShading h).shaded (x, 0)) = 1 by
      simp only [shaded_parityShading]
      rw [prod_cable_evenCopies h fun P => straightFactor a (decide (Odd (P.2.1 + P.2.2)))]
      refine prod_eq_one fun e _ => ?_
      have hodd : ∀ X Y i l : ℕ, Odd (2 * X + i + (2 * Y + l)) ↔ Odd (i + l) := fun X Y i l => by
        simp only [Nat.odd_iff]; omega
      have hf := straightFactor_mul_not ha false
      simp only [prod_range_succ, prod_range_zero, one_mul, hodd]
      norm_num at hf ⊢
      linear_combination (straightFactor a false * straightFactor a true + 1) * hf,
    one_mul]
  congr 2
  exact funext fun x => by simp [markedState]

end LinkDiagram

end Canon

end
