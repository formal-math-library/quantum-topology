import Canon.Lemmas.YangLeeNet.Hexagon

/-!
# Loops in two hexagons commute

Two hexagons that share exactly one side, and otherwise touch only at its two ends, have
commuting loops; so do two hexagons where no side of one is a side or a leg of the other.
-/

namespace YangLeeNet

variable {K : Type*} [CommRing K] (p : Param K)

/-- The coefficient that exchanges the order of two loops at the side they share, whose label
goes from `e` through `a`, or through `b`, to `z`. -/
def exchange (e z a b : Bool) : K :=
  if admissible true e a && admissible a true z && admissible e true b && admissible true b z then
    (if e && z then block p a b else 1) *
      (rootDim p a * rootDim p b * rootDimInv p e * rootDimInv p z)
  else 0

/-- At one end of the shared side the two orders differ by the exchange coefficients. -/
theorem corner_exchange_left (e z x y x' y' a : Bool) :
    corner p y x e x' a * corner p x' a y z y' =
      ∑ b, exchange p e z a b * (corner p x e y b y' * corner p y' x b x' z) := by
  have h1 := p.s_pow_four
  cases e <;> cases z <;> cases x <;> cases y <;> cases x' <;> cases y' <;> cases a <;>
    simp [corner, exchange, admissible, block, rootDim, rootDimInv, Param.d, Param.sInv] <;> grind

/-- The exchange coefficients are symmetric. -/
theorem exchange_comm (e z a b : Bool) : exchange p e z a b = exchange p e z b a := by
  cases e <;> cases z <;> cases a <;> cases b <;>
    simp [exchange, admissible, block, rootDim, rootDimInv]

/-- The two orders of two loops agree after summing over the label of the shared side. -/
theorem sum_corner_exchange (e z x1 y1 x1' y1' x2 y2 x2' y2' : Bool) :
    ∑ a, corner p y1 x1 e x1' a * corner p x1' a y1 z y1' *
        (corner p y2 e x2 a x2' * corner p x2' y2 a y2' z) =
      ∑ b, corner p x1 e y1 b y1' * corner p y1' x1 b x1' z *
        (corner p x2 y2 e y2' b * corner p y2' b x2 z x2') := by
  have hL := fun a => corner_exchange_left p e z x1 y1 x1' y1' a
  have hR := fun b => corner_exchange_left p e z y2 x2 y2' x2' b
  simp only [Fintype.sum_bool, hL, hR, exchange_comm p e z true false]
  ring

namespace Hexagon

variable {E : Type*} {h g : Hexagon E}

/-- A hexagon of a graph does not see the relabelling of another one with other sides and
legs. -/
theorem weightAt_relabel_of_disjoint (hs : ∀ i j, h.side i ≠ g.side j)
    (hl : ∀ i j, h.leg i ≠ g.side j) (c : E → Bool) (x y : Fin 6 → Bool) :
    h.weightAt p (g.relabel c x) y = h.weightAt p c y := by
  unfold weightAt
  congr 1 <;> funext i
  · exact g.relabel_of_forall_ne c x fun j => (hl i j).symm
  · exact g.relabel_of_forall_ne c x fun j => (hs i j).symm

/-- Loops in hexagons that do not touch commute. -/
theorem loop_comm_of_disjoint (hs : ∀ i j, h.side i ≠ g.side j)
    (hl : ∀ i j, h.leg i ≠ g.side j) (gl : ∀ i j, g.leg i ≠ h.side j)
    (f : (E → Bool) → K) : h.loop p (g.loop p f) = g.loop p (h.loop p f) := by
  funext c
  simp only [loop_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have hc : g.relabel (h.relabel c x) y = h.relabel (g.relabel c y) x := by
    funext e
    by_cases he : ∃ i, h.side i = e
    · obtain ⟨i, rfl⟩ := he
      simp [g.relabel_of_forall_ne _ _ fun j => (hs i j).symm]
    · push Not at he
      rw [h.relabel_of_forall_ne _ _ he]
      by_cases hg : ∃ j, g.side j = e
      · obtain ⟨j, rfl⟩ := hg
        simp
      · push Not at hg
        simp [g.relabel_of_forall_ne _ _ hg, h.relabel_of_forall_ne _ _ he]
  rw [hc, weightAt_relabel_of_disjoint p (fun i j => (hs j i).symm) gl c x y,
    weightAt_relabel_of_disjoint p hs hl c y x, ← mul_assoc, ← mul_assoc,
    mul_comm (h.weightAt p c x)]

/-- The six labels of a hexagon as the first one and the other five. -/
theorem sum_cons {M : Type*} [AddCommMonoid M] (F : (Fin 6 → Bool) → M) :
    ∑ x, F x = ∑ a, ∑ X, F (Fin.cons a X) := by
  rw [← (Fin.consEquiv fun _ : Fin 6 => Bool).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Loops in two hexagons that share their first sides, in opposite directions, and touch only
at its two ends, commute. -/
theorem loop_comm_of_adjacent (h0 : h.side 0 = g.side 0)
    (hs : ∀ i j, h.side i = g.side j → i = 0 ∧ j = 0)
    (h50 : h.leg 5 = g.side 1) (h00 : h.leg 0 = g.side 5)
    (g50 : g.leg 5 = h.side 1) (g00 : g.leg 0 = h.side 5)
    (hl : ∀ i j, i ≠ 0 → i ≠ 5 → h.leg i ≠ g.side j)
    (gl : ∀ i j, i ≠ 0 → i ≠ 5 → g.leg i ≠ h.side j)
    (f : (E → Bool) → K) : h.loop p (g.loop p f) = g.loop p (h.loop p f) := by
  funext c
  simp only [loop_apply, sum_cons (F := fun x => h.weightAt p c x * _),
    sum_cons (F := fun y => g.weightAt p c y * _)]
  simp only [sum_cons, Finset.mul_sum]
  have lhs : ∀ (A : Bool → (Fin 5 → Bool) → Bool → (Fin 5 → Bool) → K),
      ∑ a, ∑ X, ∑ z, ∑ Y, A a X z Y = ∑ z, ∑ X, ∑ Y, ∑ a, A a X z Y := by
    intro A
    simp only [Fintype.sum_bool, Finset.sum_add_distrib]
    abel
  have rhs : ∀ (A : Bool → (Fin 5 → Bool) → Bool → (Fin 5 → Bool) → K),
      ∑ b, ∑ Y, ∑ z, ∑ X, A b Y z X = ∑ z, ∑ X, ∑ Y, ∑ b, A b Y z X := by
    intro A
    rw [lhs]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_comm
  rw [lhs, rhs]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun X _ =>
    Finset.sum_congr rfl fun Y _ => ?_
  have hne : ∀ i : Fin 5, ∀ j, h.side i.succ ≠ g.side j := fun i j hij =>
    Fin.succ_ne_zero i (hs _ _ hij).1
  have gne : ∀ i : Fin 5, ∀ j, g.side i.succ ≠ h.side j := fun i j hij =>
    Fin.succ_ne_zero i (hs _ _ hij.symm).2
  have hc : ∀ a b, g.relabel (h.relabel c (Fin.cons a X)) (Fin.cons z Y) =
      h.relabel (g.relabel c (Fin.cons b Y)) (Fin.cons z X) := by
    intro a b
    funext e
    by_cases he : ∃ i, h.side i = e
    · obtain ⟨i, rfl⟩ := he
      induction i using Fin.cases with
      | zero =>
        rw [h.relabel_side, h0, g.relabel_side]
        simp
      | succ i =>
        rw [h.relabel_side, g.relabel_of_forall_ne _ _ fun j => (hne i j).symm, h.relabel_side]
        simp
    · push Not at he
      rw [h.relabel_of_forall_ne _ _ he]
      by_cases hg : ∃ j, g.side j = e
      · obtain ⟨j, rfl⟩ := hg
        induction j using Fin.cases with
        | zero => exact absurd h0 (he 0)
        | succ j => simp
      · push Not at hg
        simp [g.relabel_of_forall_ne _ _ hg, h.relabel_of_forall_ne _ _ he]
  -- the sides and legs after the first loop
  have g0' : ∀ x, h.relabel c x (g.side 0) = x 0 := fun x => by rw [← h0, h.relabel_side]
  have h0' : ∀ y, g.relabel c y (h.side 0) = y 0 := fun y => by rw [h0, g.relabel_side]
  have hs' : ∀ x i, i ≠ 0 → g.relabel c x (h.side i) = c (h.side i) := fun x i hi =>
    g.relabel_of_forall_ne c x fun j hij => hi (hs _ _ hij.symm).1
  have gs' : ∀ x j, j ≠ 0 → h.relabel c x (g.side j) = c (g.side j) := fun x j hj =>
    h.relabel_of_forall_ne c x fun i hij => hj (hs _ _ hij).2
  have hl' : ∀ x i, i ≠ 0 → i ≠ 5 → g.relabel c x (h.leg i) = c (h.leg i) := fun x i hi hi' =>
    g.relabel_of_forall_ne c x fun j => (hl i j hi hi').symm
  have gl' : ∀ x i, i ≠ 0 → i ≠ 5 → h.relabel c x (g.leg i) = c (g.leg i) := fun x i hi hi' =>
    h.relabel_of_forall_ne c x fun j => (gl i j hi hi').symm
  obtain ⟨D, hA, hB⟩ : ∃ D, (∀ a, g.relabel (h.relabel c (Fin.cons a X)) (Fin.cons z Y) = D) ∧
      ∀ b, h.relabel (g.relabel c (Fin.cons b Y)) (Fin.cons z X) = D :=
    ⟨_, fun a => rfl.trans ((hc a false).trans (hc false false).symm), fun b => (hc false b).symm⟩
  simp only [hA, hB, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  have key := sum_corner_exchange p (c (h.side 0)) z (c (h.side 5)) (c (g.side 1)) (X 4) (Y 0)
    (c (h.side 1)) (c (g.side 5)) (X 0) (Y 4)
  have cons1 : ∀ a (Z : Fin 5 → Bool), (Fin.cons a Z : Fin 6 → Bool) 1 = Z 0 := fun _ _ => rfl
  have cons2 : ∀ a (Z : Fin 5 → Bool), (Fin.cons a Z : Fin 6 → Bool) 2 = Z 1 := fun _ _ => rfl
  have cons3 : ∀ a (Z : Fin 5 → Bool), (Fin.cons a Z : Fin 6 → Bool) 3 = Z 2 := fun _ _ => rfl
  have cons4 : ∀ a (Z : Fin 5 → Bool), (Fin.cons a Z : Fin 6 → Bool) 4 = Z 3 := fun _ _ => rfl
  have cons5 : ∀ a (Z : Fin 5 → Bool), (Fin.cons a Z : Fin 6 → Bool) 5 = Z 4 := fun _ _ => rfl
  simp only [weightAt, weight, Fin.prod_univ_six, Function.comp_apply]
  rw [g50, g00, h50, h00]
  simp (disch := decide) only [gs', hs', g0', h0', hl', gl', relabel_side, Fin.cons_zero, cons1,
    cons2, cons3, cons4, cons5, Fintype.sum_bool, Fin.isValue,
    show (0 : Fin 6) + 1 = 1 from rfl, show (1 : Fin 6) + 1 = 2 from rfl,
    show (2 : Fin 6) + 1 = 3 from rfl, show (3 : Fin 6) + 1 = 4 from rfl,
    show (4 : Fin 6) + 1 = 5 from rfl, show (5 : Fin 6) + 1 = 0 from rfl] at key ⊢
  rw [← h0]
  linear_combination
    (corner p (c (h.leg 1)) (c (h.side 1)) (c (h.side 2)) (X 0) (X 1) *
      corner p (c (h.leg 2)) (c (h.side 2)) (c (h.side 3)) (X 1) (X 2) *
      corner p (c (h.leg 3)) (c (h.side 3)) (c (h.side 4)) (X 2) (X 3) *
      corner p (c (h.leg 4)) (c (h.side 4)) (c (h.side 5)) (X 3) (X 4) *
      (corner p (c (g.leg 1)) (c (g.side 1)) (c (g.side 2)) (Y 0) (Y 1) *
      corner p (c (g.leg 2)) (c (g.side 2)) (c (g.side 3)) (Y 1) (Y 2) *
      corner p (c (g.leg 3)) (c (g.side 3)) (c (g.side 4)) (Y 2) (Y 3) *
      corner p (c (g.leg 4)) (c (g.side 4)) (c (g.side 5)) (Y 3) (Y 4))) * key

end Hexagon

end YangLeeNet
