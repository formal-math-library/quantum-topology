import Canon.Lemmas.TopologicalTheories.Subfactor.HalfTurn.PhaseDegree
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.ThirdQuotientDual

/-!
# The phase of the third quotient is a sign

With the graph of twelve even vertices in the row `0` and the values in normal form every cell is
a positive number times a sign and a power of the phase `q`. The half turn of the projection of
the vertex of depth six told apart by its weight has a real coefficient of degree `-3`, that of
the sole vertex of depth eight one of degree `-4`. So `q ^ 6 = 1` and `q ^ 8 = 1`.

## Main results

* `FarTopology.Subfactor.thirdQuotient_sq_eq_one`: the phase of normal values squares to one.
* `FarTopology.Subfactor.thirdQuotientPhase_sq_eq_one`: the phase of a standard lattice is a sign.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

/-- The cells of the normal form that do not vanish. -/
def thirdQuotientSupport (x : Fin 6) (u : Fin 12) (z y : Fin 6) : Bool :=
  thirdQuotientTop x y && thirdQuotientTop x z && thirdQuotientBottom u z &&
    thirdQuotientRight u y &&
    !([(2, 1, 0, 0), (2, 1, 2, 2), (3, 3, 2, 2), (3, 3, 4, 4)] :
      List (Fin 6 × Fin 12 × Fin 6 × Fin 6)).contains (x, u, z, y)

/-- The power of the phase and the sign of a value of the normal form. -/
def thirdQuotientDegree (x : Fin 6) (u : Fin 12) (z y : Fin 6) : ℤ × ZMod 2 :=
  if (x, u, z, y) = (3, 3, 4, 2) then (1, 0)
  else if ([(1, 1, 0, 0), (2, 2, 0, 0), (4, 7, 4, 4), (5, 6, 4, 4), (5, 7, 5, 5), (5, 8, 4, 5),
      (5, 9, 5, 4)] : List (Fin 6 × Fin 12 × Fin 6 × Fin 6)).contains (x, u, z, y) then (0, 1)
  else 0

/-- The cells of the frames that do not vanish. -/
def thirdQuotientTable :
    thirdQuotientDualGraded.topShape.V → thirdQuotientDualGraded.topShape.V →
      thirdQuotientDualGraded.bottomShape.V → thirdQuotientDualGraded.bottomShape.V → Bool
  | .inr z, .inl u, .inl x, .inr y => thirdQuotientSupport x u z y
  | .inl u, .inr z, .inr y, .inl x => thirdQuotientSupport x u z y
  | _, _, _, _ => false

/-- The degrees of the cells of the frames. -/
def thirdQuotientCellDegree :
    thirdQuotientDualGraded.topShape.V → thirdQuotientDualGraded.topShape.V →
      thirdQuotientDualGraded.bottomShape.V → thirdQuotientDualGraded.bottomShape.V → ℤ × ZMod 2
  | .inr z, .inl u, .inl x, .inr y => thirdQuotientDegree x u z y
  | .inl u, .inr z, .inr y, .inl x => -thirdQuotientDegree x u z y
  | _, _, _, _ => 0

/-- The character that reads a degree as a power of `q` and a sign. -/
def thirdQuotientChar (q : Circle) : AddChar (ℤ × ZMod 2) Circle where
  toFun g := q ^ g.1 * (if g.2 = 0 then 1 else Circle.exp Real.pi)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    rintro ⟨a, s⟩ ⟨b, t⟩
    have h : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
      rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
    have h2 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
    rcases h2 s with rfl | rfl <;> rcases h2 t with rfl | rfl <;>
      simp [zpow_add, h, mul_comm, mul_assoc, mul_left_comm, show (1 : ZMod 2) + 1 = 0 from rfl]

/-- What the normal form says of a value. -/
private def Fits (q : Circle) (p : (Fin 6 × Fin 12 × Fin 6 × Fin 6) × ℂ) : Prop :=
  (thirdQuotientSupport p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = false → p.2 = 0) ∧
    (thirdQuotientSupport p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = true →
      ∃ t : ℝ, 0 < t ∧ p.2 =
        t * thirdQuotientChar q (thirdQuotientDegree p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2))

/-- The normal form fits the table. -/
private theorem fits_values (q : Circle) : ∀ p ∈ thirdQuotientValues q, Fits q p := by
  obtain ⟨hi, -, -, -, -, hr, -⟩ := twoDTwo_relations
  have zero : ∀ c v, thirdQuotientSupport c.1 c.2.1 c.2.2.1 c.2.2.2 = false → v = 0 →
      Fits q (c, v) := fun c v h hv => ⟨fun _ => hv, fun h' => absurd (h.symm.trans h') (by simp)⟩
  have pos : ∀ c v (t : ℝ) g, 0 < t → thirdQuotientSupport c.1 c.2.1 c.2.2.1 c.2.2.2 = true →
      thirdQuotientDegree c.1 c.2.1 c.2.2.1 c.2.2.2 = g → v = (t : ℂ) * thirdQuotientChar q g →
      Fits q (c, v) := fun c v t g ht h hg hv =>
    ⟨fun h' => absurd (h.symm.trans h') (by simp), fun _ => ⟨t, ht, by rw [hg, hv]⟩⟩
  have hm : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by simp [Circle.coe_exp]
  simp only [thirdQuotientValues, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  all_goals first
    | (refine zero _ _ ?_ rfl; decide)
    | (refine pos _ _ 1 0 one_pos ?_ ?_ ?_ <;> first | decide | (simp; done))
    | (refine pos _ _ 1 (0, 1) one_pos ?_ ?_ ?_ <;>
        first | decide | (simp [thirdQuotientChar, hm]; done))
    | (refine pos _ _ twoDTwoInv 0 hi ?_ ?_ ?_ <;> first | decide | (simp; done))
    | (refine pos _ _ twoDTwoInv (0, 1) hi ?_ ?_ ?_ <;>
        first | decide | (simp [thirdQuotientChar, hm]; done))
    | (refine pos _ _ twoDTwoRoot 0 hr ?_ ?_ ?_ <;> first | decide | (simp; done))
    | (refine pos _ _ 1 (1, 0) one_pos ?_ ?_ ?_ <;> first | decide | simp [thirdQuotientChar])

/-- The base of the upper row has one neighbour. -/
private theorem base_adj (b : thirdQuotientDualGraded.topShape.V) :
    thirdQuotientDualGraded.topShape.adj thirdQuotientDualGraded.topShape.base b ↔
      b = .inr 0 := by
  revert b
  decide +kernel

/-- The base of the lower row lies below that neighbour. -/
private theorem base_vadj : thirdQuotientDualGraded.sideShape.vadj (.inr 0)
    thirdQuotientDualGraded.bottomShape.base := by
  decide +kernel

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {F : RowFrame L 0 thirdQuotientDualGraded.topShape}
  {E : RowFrame L 1 thirdQuotientDualGraded.bottomShape}
  (V : VertFrame F E thirdQuotientDualGraded.sideShape) {q : Circle}
  (hq : ∀ p ∈ thirdQuotientValues q,
    thirdQuotientDualGraded.values V p.1.2.1 p.1.1 p.1.2.2.2 p.1.2.2.1 = p.2)

/-- A cell with the rows exchanged is a positive multiple of the conjugate value. -/
private theorem cell_flip_eq {u : Fin 12} {x y z : Fin 6}
    (h : thirdQuotientDualGraded.IsCell u x y z) :
    V.cell (.inl u) (.inr z) (.inr y) (.inl x) =
      thirdQuotientDualGraded.topShape.foldRatio L.modulus (.inl u) (.inr z) /
          thirdQuotientDualGraded.bottomShape.foldRatio L.modulus (.inr y) (.inl x) *
        conj (thirdQuotientDualGraded.values V u x y z) := by
  have n1 := GradedShape.foldRatio_ne_zero (G := thirdQuotientDualGraded.topShape)
    L.modulus_pos (.inl u) (.inr z)
  have n2 := GradedShape.foldRatio_ne_zero (G := thirdQuotientDualGraded.bottomShape)
    L.modulus_pos (.inr y) (.inl x)
  have c : ∀ (G : GradedShape) (a b : G.V),
      conj (G.foldRatio L.modulus a b) = G.foldRatio L.modulus a b := fun G a b =>
    GradedShape.star_foldRatio L.modulus a b
  rw [thirdQuotientDualGraded.values_eq V h, map_mul, map_div₀, Complex.conj_conj, c, c,
    ← mul_assoc, div_mul_div_cancel₀ n2, div_self n1, one_mul]

include hq

/-- A value on a cell fits. -/
private theorem fits_value {x : Fin 6} {u : Fin 12} {z y : Fin 6}
    (h : thirdQuotientGraded.IsCell x u z y) :
    Fits q ((x, u, z, y), thirdQuotientDualGraded.values V u x y z) := by
  have hm : (x, u, z, y) ∈ (thirdQuotientValues q).map Prod.fst := mem_thirdQuotientCells h
  obtain ⟨p, hp, he⟩ := List.mem_map.1 hm
  obtain ⟨c, v⟩ := p
  subst he
  rw [hq _ hp]
  exact fits_values q _ hp

/-- The cells of the frames fit the table. -/
private theorem cell_table (a b : Fin 12 ⊕ Fin 6) (c d : Fin 6 ⊕ Fin 6) :
    (thirdQuotientTable a b c d = false → V.cell a b c d = 0) ∧
      (thirdQuotientTable a b c d = true → ∃ t : ℝ, 0 < t ∧
        V.cell a b c d = t * thirdQuotientChar q (thirdQuotientCellDegree a b c d)) := by
  have hflip : ∀ x u z y, thirdQuotientSupport x u z y = true →
      thirdQuotientGraded.IsCell x u z y := fun x u z y => by
    simp only [thirdQuotientSupport, Square.IsCell, Bool.and_eq_true]
    tauto
  have hswap : ∀ x u z y, thirdQuotientDualGraded.IsCell u x y z →
      thirdQuotientGraded.IsCell x u z y := fun x u z y => by
    simp only [Square.IsCell, Bool.and_eq_true]
    tauto
  have hsq : ∀ a b c d, thirdQuotientDualGraded.sideShape.IsSquare a b c d →
      (∃ x u z y, thirdQuotientGraded.IsCell x u z y ∧
        ((a, b, c, d) = (Sum.inr z, Sum.inl u, Sum.inl x, Sum.inr y) ∨
          (a, b, c, d) = (Sum.inl u, Sum.inr z, Sum.inr y, Sum.inl x))) := by
    rintro (u | z) (u' | z') (x | y) (x' | y') h <;>
      first
        | exact (Bool.false_ne_true h.1).elim
        | exact (Bool.false_ne_true h.2.1).elim
        | exact (Bool.false_ne_true h.2.2.1).elim
        | exact ⟨_, _, _, _, hswap _ _ _ _ (thirdQuotientDualGraded.isSquare_iff.1 h), .inl rfl⟩
        | exact ⟨_, _, _, _, hswap _ _ _ _ (thirdQuotientDualGraded.isSquare_iff.1 h.flip),
            .inr rfl⟩
  by_cases hs : thirdQuotientDualGraded.sideShape.IsSquare a b c d
  · obtain ⟨x, u, z, y, hc, he | he⟩ := hsq a b c d hs <;>
      simp only [Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    · obtain ⟨h0, h1⟩ := fits_value V hq hc
      exact ⟨h0, h1⟩
    · obtain ⟨h0, h1⟩ := fits_value V hq hc
      dsimp only at h0 h1
      have hcell := cell_flip_eq V (thirdQuotientDualGraded.isSquare_iff.1 hs.flip)
      refine ⟨fun h => by rw [hcell, h0 h, map_zero, mul_zero], fun h => ?_⟩
      obtain ⟨t, ht, htv⟩ := h1 h
      have hw := L.modulus_pos
      have w1 := thirdQuotientDualGraded.wX_pos u
      have w2 := thirdQuotientDualGraded.wY_pos z
      have w3 := thirdQuotientDualGraded.wZ_pos y
      have w4 := thirdQuotientDualGraded.wU_pos x
      refine ⟨√(L.modulus * thirdQuotientDualGraded.wX u / thirdQuotientDualGraded.wY z) /
        √(L.modulus * thirdQuotientDualGraded.wZ y / thirdQuotientDualGraded.wU x) * t,
        by positivity, ?_⟩
      rw [hcell, htv, map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj,
        ← AddChar.map_neg_eq_inv]
      push_cast
      simp only [GradedShape.foldRatio, Sum.elim_inl, Sum.elim_inr, thirdQuotientCellDegree]
      ring
  · have ht : thirdQuotientTable a b c d = false := by
      by_contra h
      rw [Bool.not_eq_false] at h
      refine hs ?_
      rcases a with u | z <;> rcases b with u' | z' <;> rcases c with x | y <;>
        rcases d with x' | y' <;> simp only [thirdQuotientTable, Bool.false_eq_true] at h <;>
        · have := hflip _ _ _ _ h
          simp only [Square.IsCell, Bool.and_eq_true] at this
          simp [VertShape.IsSquare, GradedSquare.crossRel, this]
    exact ⟨fun _ => if_neg hs, fun h => absurd (ht.symm.trans h) (by simp)⟩

/-- **The cancelling ends.** At the vertex of weight `3 + 2 i` of depth six the two ends of the
lower row carry opposite values, so these walks overlap the walk to depth eight in nothing. -/
private theorem overlap_fork_eq_zero {b : Fin 12} {zA : Fin 6}
    (h : (b, zA) ∈ ({(6, 4), (7, 4), (7, 5)} : Finset (Fin 12 × Fin 6)))
    (d : thirdQuotientDualGraded.bottomShape.V) :
    overlap V.cell thirdQuotientDualGraded.bottomShape.base
      [.inl b, .inr zA, .inl 7, .inr 4, .inl 3, .inr 2, .inl 1, .inr 0, .inl 0]
      [.inl 7, .inr 4, .inl 3, .inr 2, .inl 1, .inr 0, .inl 0, .inr 0, .inl 0] d = 0 := by
  have hcl : ∀ a b c d, V.cell a b c d ≠ 0 → thirdQuotientTable a b c d = true :=
    fun a b c d h => by
      by_contra h'
      exact h ((cell_table V hq a b c d).1 (Bool.eq_false_iff.2 h'))
  have hA : zA = 4 ∨ zA = 5 := by revert h; revert b zA; decide
  rw [overlap_cons_eq hcl {.inl 4, .inl 5} (by rcases hA with rfl | rfl <;> decide +kernel),
    Finset.sum_pair (by simp)]
  rw [overlap_cons_eq hcl (d := .inl 4) {.inr 4} (by decide +kernel), Finset.sum_singleton,
    overlap_cons_eq hcl (d := .inl 5) {.inr 4} (by decide +kernel), Finset.sum_singleton]
  rcases d with x | y
  · simp [(cell_table V hq (.inr zA) (.inl b) (.inl 4) (.inl x)).1 rfl,
      (cell_table V hq (.inr zA) (.inl b) (.inl 5) (.inl x)).1 rfl]
  · rw [cell_flip_eq V (u := 7) (x := 4) (y := 4) (z := zA)
        (by rcases hA with rfl | rfl <;> decide),
      cell_flip_eq V (u := 7) (x := 5) (y := 4) (z := zA)
        (by rcases hA with rfl | rfl <;> decide),
      cell_flip_eq V (u := 3) (x := 4) (y := 4) (z := 4) (by decide),
      cell_flip_eq V (u := 3) (x := 5) (y := 4) (z := 4) (by decide)]
    have hk : thirdQuotientDualGraded.bottomShape.foldRatio L.modulus (.inr 4) (.inl 5) =
        thirdQuotientDualGraded.bottomShape.foldRatio L.modulus (.inr 4) (.inl 4) := rfl
    rw [hk]
    have hv : ∀ c v, (c, v) ∈ thirdQuotientValues q →
        V.cell (.inr c.2.2.1) (.inl c.2.1) (.inl c.1) (.inr c.2.2.2) = v := fun c v hm => hq _ hm
    have v4344 := hv (4, 3, 4, 4) (1) (by simp [thirdQuotientValues])
    have v5344 := hv (5, 3, 4, 4) (1) (by simp [thirdQuotientValues])
    have v4644 := hv (4, 6, 4, 4) (1) (by simp [thirdQuotientValues])
    have v5644 := hv (5, 6, 4, 4) (-1) (by simp [thirdQuotientValues])
    have v4744 := hv (4, 7, 4, 4) (-(twoDTwoInv : ℂ)) (by simp [thirdQuotientValues])
    have v5744 := hv (5, 7, 4, 4) ((twoDTwoInv : ℂ)) (by simp [thirdQuotientValues])
    have v4745 := hv (4, 7, 4, 5) ((twoDTwoRoot : ℂ)) (by simp [thirdQuotientValues])
    have v5745 := hv (5, 7, 4, 5) ((twoDTwoRoot : ℂ)) (by simp [thirdQuotientValues])
    have v4754 := hv (4, 7, 5, 4) ((twoDTwoRoot : ℂ)) (by simp [thirdQuotientValues])
    have v5754 := hv (5, 7, 5, 4) ((twoDTwoRoot : ℂ)) (by simp [thirdQuotientValues])
    have v4755 := hv (4, 7, 5, 5) ((twoDTwoInv : ℂ)) (by simp [thirdQuotientValues])
    have v5755 := hv (5, 7, 5, 5) (-(twoDTwoInv : ℂ)) (by simp [thirdQuotientValues])
    have v645 (x : Fin 6) (hx : x = 4 ∨ x = 5) :
        V.cell (.inr 4) (.inl 6) (.inl x) (.inr 5) = 0 := by
      rcases hx with rfl | rfl <;> exact (cell_table V hq _ _ _ _).1 (by decide +kernel)
    simp only [GradedSquare.values] at *
    generalize overlap V.cell _ _ _ _ = C
    by_cases hy : y = 4 ∨ y = 5
    · rcases hy with rfl | rfl <;> fin_cases h <;>
        simp [v645, v4344, v5344, v4644, v5644, v4744, v5744, v4745, v5745, v4754, v5754, v4755,
          v5755]
    · push Not at hy
      have h4 : thirdQuotientTable (.inr zA) (.inl b) (.inl 4) (.inr y) = false := by
        fin_cases h <;> revert hy <;> revert y <;> decide +kernel
      have h5 : thirdQuotientTable (.inr zA) (.inl b) (.inl 5) (.inr y) = false := by
        fin_cases h <;> clear h4 <;> revert hy <;> revert y <;> decide +kernel
      simp [(cell_table V hq _ _ _ _).1 h4, (cell_table V hq _ _ _ _).1 h5]

/-- The walk to the sole vertex of depth eight. -/
private def deepWalk : List thirdQuotientDualGraded.topShape.V :=
  [.inl 11, .inr 5, .inl 7, .inr 4, .inl 3, .inr 2, .inl 1, .inr 0, .inl 0]

/-- The second walks of the pairs that drop out of the trace against the walk to depth eight. -/
private def forkWalks : Finset (List (Fin 12 ⊕ Fin 6)) :=
  ({(6, 4), (7, 4), (7, 5)} : Finset (Fin 12 × Fin 6)).image fun e =>
    [.inl e.1, .inr e.2, .inl 7, .inr 4, .inl 3, .inr 2, .inl 1, .inr 0, .inl 0]

/-- The coefficient of a pair that drops out. -/
private theorem doubleCoef_forkWalks {p r : List thirdQuotientDualGraded.topShape.V}
    (hr : r ∈ forkWalks) :
    doubleCoef thirdQuotientDualGraded.sideShape L.modulus (.inr 0) V.cell 8 deepWalk p r = 0 := by
  obtain ⟨⟨b, z⟩, he, rfl⟩ := Finset.mem_image.1 hr
  refine Finset.sum_eq_zero fun d _ => ?_
  have h0 : overlap V.cell thirdQuotientDualGraded.bottomShape.base
      (pen p :: [.inl b, .inr z, .inl 7, .inr 4, .inl 3, .inr 2, .inl 1, .inr 0, .inl 0])
      (lift (.inr 0) deepWalk) d = 0 := by
    simp only [deepWalk, lift, List.tail_cons, List.cons_append, List.nil_append]
    rw [overlap]
    exact Finset.sum_eq_zero fun k _ => by
      rw [overlap_fork_eq_zero V hq he k, mul_zero]
  rw [h0, mul_zero, mul_zero, ite_self]

/-- **Depth six:** the vertex told apart by its weight makes `-q⁻³` a sign. -/
private theorem char_six_sq (hst : L.IsStandard) : thirdQuotientChar q (-3, 1) ^ 2 = 1 := by
  have hnz := fun a b c d => (cell_table V hq a b c d).1
  have hdeg := fun a b c d => (cell_table V hq a b c d).2
  have hcl : ∀ (a b : thirdQuotientDualGraded.topShape.V)
      (c d : thirdQuotientDualGraded.bottomShape.V), V.cell a b c d ≠ 0 →
      thirdQuotientTable a b c d = true := fun a b c d h => by
    by_contra h'
    exact h (hnz a b c d (Bool.eq_false_iff.2 h'))
  obtain ⟨hi, -⟩ := twoDTwo_relations
  have hrot : rotation L 6 (endProj F 6 (.inl 7)) = endProj F 6 (.inl 7) := by
    refine rotation_endProj_of_weight F hst (by decide) rfl (by decide +kernel) ?_
    rintro (w | w) h hw <;> fin_cases w <;> simp at h hw ⊢ <;> linarith
  let s : List thirdQuotientDualGraded.bottomShape.V :=
    [.inl 4, .inr 4, .inl 3, .inr 2, .inl 2, .inr 0, .inl 0]
  refine sq_eq_one_of_hasDegrees ?_ (conj_sum_single V base_adj base_vadj hst hrot (c := .inl 4)
    (s := s) (by rw [mem_walks_iff]; exact ⟨rfl, rfl, by decide +kernel⟩) hcl)
  refine Eq.mp (congrArg _ ?_) (HasDegrees.sum fun x _ => HasDegrees.ofReal_mul
    (endFactor_pos L.modulus L.modulus_pos 6 x.1)
    ((hasDegrees_singleCoef thirdQuotientDualGraded.sideShape (.inr 0) hnz hdeg L.modulus_pos 6 _
      x.1 x.2).mul (hasDegrees_vertexCoef thirdQuotientDualGraded.sideShape (.inr 0) hnz hdeg
        L.modulus_pos 6 (.inl 7) x.2 x.1)))
  decide +kernel

/-- **Depth eight:** the sole vertex makes `q⁻⁴` a sign. -/
private theorem char_eight_sq (hst : L.IsStandard) : thirdQuotientChar q (-4, 0) ^ 2 = 1 := by
  have hnz := fun a b c d => (cell_table V hq a b c d).1
  have hdeg := fun a b c d => (cell_table V hq a b c d).2
  have hcl : ∀ (a b : thirdQuotientDualGraded.topShape.V)
      (c d : thirdQuotientDualGraded.bottomShape.V), V.cell a b c d ≠ 0 →
      thirdQuotientTable a b c d = true := fun a b c d h => by
    by_contra h'
    exact h (hnz a b c d (Bool.eq_false_iff.2 h'))
  have hrot : rotation L 8 (endProj F 8 (.inl 11)) = endProj F 8 (.inl 11) :=
    rotation_endProj_of_unique F hst (by decide) (by decide +kernel)
  have key := conj_sum_double V base_adj base_vadj hst hrot (w := .inl 11) (s := deepWalk)
    (by rw [mem_walks_iff]; exact ⟨rfl, rfl, by decide +kernel⟩) hcl
  rw [← Finset.sum_filter_of_ne (p := fun x : List (Fin 12 ⊕ Fin 6) × List (Fin 12 ⊕ Fin 6) =>
    x.2 ∉ forkWalks) fun x _ hx hm =>
    hx (by rw [doubleCoef_forkWalks V hq hm, zero_mul, mul_zero])] at key
  refine sq_eq_one_of_hasDegrees ?_ key
  refine Eq.mp (congrArg _ ?_) (HasDegrees.sum fun x _ => HasDegrees.ofReal_mul
    (endFactor_pos (G := thirdQuotientDualGraded.topShape) L.modulus L.modulus_pos 8 _)
    ((hasDegrees_doubleCoef thirdQuotientDualGraded.sideShape (.inr 0) hnz hdeg L.modulus_pos 8 _
      x.1 x.2).mul (hasDegrees_vertexCoef thirdQuotientDualGraded.sideShape (.inr 0) hnz hdeg
        L.modulus_pos 8 (.inl 11) x.2 x.1)))
  decide +kernel

/-- **Standardness makes the phase a sign.** -/
theorem thirdQuotient_sq_eq_one (hst : L.IsStandard) : (q : ℂ) ^ 2 = 1 := by
  have h6 := char_six_sq V hq hst
  have h8 := char_eight_sq V hq hst
  have hm : Circle.exp Real.pi ^ 2 = 1 := by
    rw [sq, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  simp only [thirdQuotientChar, AddChar.coe_mk, if_pos, one_ne_zero, if_false, mul_one, mul_pow,
    hm, zpow_neg, inv_pow, inv_eq_one] at h6 h8
  norm_cast at h6 h8
  rw [← pow_mul] at h6 h8
  have e : q ^ 6 * q ^ 2 = 1 := by rw [← pow_add]; exact h8
  rw [h6, one_mul] at e
  exact_mod_cast congrArg Subtype.val e

omit hq in
/-- **The phase of a standard lattice on the exchanged square is a sign.** -/
theorem thirdQuotientPhase_sq_eq_one (hst : L.IsStandard) :
    thirdQuotientPhase (thirdQuotientFlip (thirdQuotientDualGraded.values V)) ^ 2 = 1 := by
  obtain ⟨F₁, E₁, V₁, h⟩ := exists_normalFrames V
  have hn : ‖thirdQuotientPhase (thirdQuotientFlip (thirdQuotientDualGraded.values V))‖ = 1 := by
    generalize thirdQuotientPhase (thirdQuotientFlip (thirdQuotientDualGraded.values V)) = c at h
    have hW := isBiunitary_thirdQuotientFlip V₁
    have h2 := h ((3, 3, 4, 2), c) (by simp [thirdQuotientValues])
    have h4 := h ((3, 3, 4, 4), 0) (by simp [thirdQuotientValues])
    have hs := hW.sum_norm_sq_Y 3 3 4 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero] at hs
    simp only [thirdQuotientFlip] at hs
    rw [h2, h4] at hs
    simpa [sq_eq_one_iff, norm_nonneg, (by linarith [norm_nonneg c] : ‖c‖ ≠ -1)] using hs
  exact thirdQuotient_sq_eq_one V₁
    (q := ⟨_, mem_sphere_zero_iff_norm.2 hn⟩) h hst

end FarTopology.Subfactor

end
