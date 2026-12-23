import Canon.RingTheory.BottSamelsonExpression
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The grading of the Bott–Samelson bimodule of an expression

Let `R` be a commutative ring graded by the integers and `x` a word of letters acting on `R` by
degree preserving endomorphisms. The pieces of `BS(x)` multiply with the degrees added, up to
the shift by the number of letters, and `BS(x)` is their direct sum.

* `BottSamelsonBimodule.Expression.mul_mem_piece`, `one_mem_piece`, `slot_mem_piece`: products,
  the unit and elements put in a slot.
* `BottSamelsonBimodule.Expression.closure_prod_slot`: the products of elements put in the slots
  generate `BS(x)`.
* `BottSamelsonBimodule.Expression.isInternal_piece`: `BS(x)` is the direct sum of its pieces.
-/

namespace BottSamelsonBimodule.Expression

variable {R : Type*} [CommRing R] {ι : Type*} (s : ι → R →+* R) {m : ℕ} (x : Fin m → ι)

/-- Two ring maps out of `BS(x)` agree when they agree on every slot. -/
theorem ringHom_ext {S : Type*} [CommRing S] {f g : Expression s x →+* S}
    (h : ∀ k r, f (slot s x k r) = g (slot s x k r)) : f = g :=
  SlotTensor.quotient_ringHom_ext s x (f := f) (g := g) h

/-- Every element of `BS(x)` is a sum of products of elements put in the slots. -/
theorem closure_prod_slot (y : Expression s x) :
    y ∈ AddSubgroup.closure
      {z : Expression s x | ∃ r : Fin (m + 1) → R, z = ∏ k, slot s x k (r k)} := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective (I := SlotTensor.relIdeal s x) y
  refine AddSubgroup.closure_induction
    (p := fun t _ => (Ideal.Quotient.mk (SlotTensor.relIdeal s x) t : Expression s x) ∈
      AddSubgroup.closure
        {z : Expression s x | ∃ r : Fin (m + 1) → R, z = ∏ k, slot s x k (r k)})
    ?_ ?_ ?_ ?_ (SlotTensor.mem_closure_prod_single t)
  · rintro _ ⟨r, rfl⟩
    rw [map_prod]
    exact AddSubgroup.subset_closure ⟨r, rfl⟩
  · rw [map_zero]
    exact AddSubgroup.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact AddSubgroup.add_mem _ ha hb
  · intro a _ ha
    rw [map_neg]
    exact AddSubgroup.neg_mem _ ha

variable {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] (𝒜 : ℤ → σ) [GradedRing 𝒜]

/-- The pieces multiply, the degrees adding up to one shift more. -/
theorem mul_mem_piece {i j l : ℤ} (hl : l = i + j + m) {a b : Expression s x}
    (ha : a ∈ piece s x 𝒜 i) (hb : b ∈ piece s x 𝒜 j) : a * b ∈ piece s x 𝒜 l := by
  rw [piece] at ha hb
  induction ha using AddSubgroup.closure_induction with
  | mem a ha =>
    induction hb using AddSubgroup.closure_induction with
    | mem b hb =>
      obtain ⟨r, e, hr, he, rfl⟩ := ha
      obtain ⟨r', e', hr', he', rfl⟩ := hb
      refine AddSubgroup.subset_closure ⟨fun k => r k * r' k, fun k => e k + e' k,
        fun k => SetLike.mul_mem_graded (hr k) (hr' k), ?_, ?_⟩
      · rw [Finset.sum_add_distrib, he, he']
        omega
      · simp only [map_mul, Finset.prod_mul_distrib]
    | zero => rw [mul_zero]; exact AddSubgroup.zero_mem _
    | add b c _ _ h h' => rw [mul_add]; exact AddSubgroup.add_mem _ h h'
    | neg b _ h => rw [mul_neg]; exact AddSubgroup.neg_mem _ h
  | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
  | add a c _ _ h h' => rw [add_mul]; exact AddSubgroup.add_mem _ h h'
  | neg a _ h => rw [neg_mul]; exact AddSubgroup.neg_mem _ h

/-- The unit of `BS(x)` lies in the lowest degree, minus the number of letters. -/
theorem one_mem_piece : (1 : Expression s x) ∈ piece s x 𝒜 (-(m : ℤ)) :=
  AddSubgroup.subset_closure ⟨fun _ => 1, fun _ => 0, fun _ => SetLike.one_mem_graded 𝒜,
    by simp, by simp⟩

/-- An element of degree `e` put in a slot. -/
theorem slot_mem_piece (k : Fin (m + 1)) {e : ℤ} {a : R} (ha : a ∈ 𝒜 e) :
    slot s x k a ∈ piece s x 𝒜 (e - m) := by
  refine AddSubgroup.subset_closure
    ⟨Pi.mulSingle k a, Pi.single k e, fun j => ?_, ?_, ?_⟩
  · rcases eq_or_ne j k with rfl | hj
    · simpa using ha
    · simpa [hj] using SetLike.one_mem_graded 𝒜
  · simp
  · rw [Finset.prod_eq_single k]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

variable (hs : ∀ i e, ∀ r ∈ 𝒜 e, s i r ∈ 𝒜 e)

/-- The ring map `r ↦ ∑ r_e T^e` from a graded ring to the group ring of `ℤ` over `BS(x)`, each
component put in slot `k`. -/
noncomputable def expandSlot (k : Fin (m + 1)) : R →+* AddMonoidAlgebra (Expression s x) ℤ :=
  (DirectSum.toSemiring
      (fun e => ((AddMonoidAlgebra.singleAddHom e).comp (slot s x k).toAddMonoidHom).comp
        (AddSubmonoidClass.subtype (𝒜 e)))
      (show AddMonoidAlgebra.single (0 : ℤ) (slot s x k (1 : R)) = 1 by rw [map_one]; rfl)
      (fun {i j} a b => show AddMonoidAlgebra.single (i + j) (slot s x k ((a : R) * b)) =
        AddMonoidAlgebra.single i (slot s x k a) * AddMonoidAlgebra.single j (slot s x k b) by
        rw [AddMonoidAlgebra.single_mul_single, map_mul])).comp
    (DirectSum.decomposeRingEquiv 𝒜).toRingHom

theorem expandSlot_of_mem (k : Fin (m + 1)) {e : ℤ} {a : R} (ha : a ∈ 𝒜 e) :
    expandSlot s x 𝒜 k a = AddMonoidAlgebra.single e (slot s x k a) := by
  have h : DirectSum.decomposeRingEquiv 𝒜 a = DirectSum.of (fun i => 𝒜 i) e ⟨a, ha⟩ :=
    DirectSum.decompose_of_mem 𝒜 ha
  simp [expandSlot, h]

include hs in
/-- An endomorphism that preserves the degrees fixes the components of what it fixes. -/
theorem decompose_fixed (i : ι) {r : R} (hr : s i r = r) (e : ℤ) :
    s i (DirectSum.decompose 𝒜 r e : R) = (DirectSum.decompose 𝒜 r e : R) := by
  classical
  have key : ∀ t : R, (DirectSum.decompose 𝒜 (s i t) e : R) = s i (DirectSum.decompose 𝒜 t e) := by
    intro t
    induction t using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous d a =>
      rw [DirectSum.decompose_coe 𝒜 a, DirectSum.decompose_of_mem 𝒜 (hs i d a a.2)]
      rcases eq_or_ne d e with rfl | hd
      · simp
      · simp [DirectSum.of_eq_of_ne _ _ _ hd.symm]
    | add a b ha hb => simp [DirectSum.decompose_add, ha, hb]
  rw [← key, hr]

include hs in
theorem expandSlot_eq (j : Fin m) {r : R} (hr : s (x j) r = r) :
    expandSlot s x 𝒜 j.castSucc r = expandSlot s x 𝒜 j.succ r := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 r]
  conv_rhs => rw [← DirectSum.sum_support_decompose 𝒜 r]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [expandSlot_of_mem s x 𝒜 _ (SetLike.coe_mem _), expandSlot_of_mem s x 𝒜 _ (SetLike.coe_mem _)]
  exact congrArg _ (SlotTensor.slotHom_castSucc_eq_succ j (decompose_fixed s 𝒜 hs (x j) hr e))

/-- The ring map that records the total degree. -/
noncomputable def expand : Expression s x →+* AddMonoidAlgebra (Expression s x) ℤ :=
  SlotTensor.quotientLift s x (expandSlot s x 𝒜) fun j _ hr => expandSlot_eq s x 𝒜 hs j hr

include hs in
theorem expand_of_mem {d : ℤ} {y : Expression s x} (hy : y ∈ piece s x 𝒜 d) :
    expand s x 𝒜 hs y = AddMonoidAlgebra.single (d + m) y := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨r, e, hr, he, rfl⟩ := hy
    have h1 : ∀ k, expand s x 𝒜 hs (slot s x k (r k)) =
        AddMonoidAlgebra.single (e k) (slot s x k (r k)) := fun k =>
      (SlotTensor.quotientLift_slotHom s x _ _ k (r k)).trans (expandSlot_of_mem s x 𝒜 k (hr k))
    rw [map_prod, Finset.prod_congr rfl fun k _ => h1 k, AddMonoidAlgebra.prod_single, he]
  | zero => simp
  | add a b ha hb h h' => rw [map_add, h, h', AddMonoidAlgebra.single_add]
  | neg a ha h => rw [map_neg, h, AddMonoidAlgebra.single_neg]

include hs in
/-- `BS(x)` is the direct sum of its pieces, for letters that preserve the degrees. -/
theorem isInternal_piece : DirectSum.IsInternal (piece s x 𝒜) := by
  classical
  refine ⟨fun u v huv => ?_, fun y => ?_⟩
  · have key : ∀ (z : DirectSum ℤ fun d => piece s x 𝒜 d) (d : ℤ),
        (expand s x 𝒜 hs (DirectSum.coeAddMonoidHom (piece s x 𝒜) z)).coeff (d + m) =
          (z d : Expression s x) := by
      intro z d
      induction z using DirectSum.induction_on with
      | zero => simp
      | of e a =>
        rw [DirectSum.coeAddMonoidHom_of, expand_of_mem s x 𝒜 hs a.2]
        rcases eq_or_ne e d with rfl | he
        · simp
        · simp [DirectSum.of_eq_of_ne _ _ _ he.symm, he]
      | add a b ha hb => simp [map_add, ha, hb]
    refine DirectSum.ext (β := fun d => piece s x 𝒜 d) fun d => Subtype.ext ?_
    rw [← key u d, ← key v d, huv]
  · have hof : ∀ {d : ℤ} {z : Expression s x}, z ∈ piece s x 𝒜 d →
        z ∈ (DirectSum.coeAddMonoidHom (piece s x 𝒜)).range := fun {d z} hz =>
      ⟨DirectSum.of (fun d => piece s x 𝒜 d) d ⟨z, hz⟩, DirectSum.coeAddMonoidHom_of _ _ _⟩
    have hmul : ∀ a ∈ (DirectSum.coeAddMonoidHom (piece s x 𝒜)).range,
        ∀ b ∈ (DirectSum.coeAddMonoidHom (piece s x 𝒜)).range,
        a * b ∈ (DirectSum.coeAddMonoidHom (piece s x 𝒜)).range := by
      rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      induction u using DirectSum.induction_on with
      | zero => simp
      | of i a =>
        induction v using DirectSum.induction_on with
        | zero => simp
        | of j b =>
          rw [DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
          exact hof (mul_mem_piece s x 𝒜 rfl a.2 b.2)
        | add p q hp hq => rw [map_add, mul_add]; exact add_mem hp hq
      | add p q hp hq => rw [map_add, add_mul]; exact add_mem hp hq
    have h1 : ∀ k r, slot s x k r ∈ (DirectSum.coeAddMonoidHom (piece s x 𝒜)).range := by
      intro k r
      rw [← DirectSum.sum_support_decompose 𝒜 r, map_sum]
      exact sum_mem fun e _ => hof (slot_mem_piece s x 𝒜 k (SetLike.coe_mem _))
    have hle : AddSubgroup.closure
        {z : Expression s x | ∃ r : Fin (m + 1) → R, z = ∏ k, slot s x k (r k)} ≤
        (DirectSum.coeAddMonoidHom (piece s x 𝒜)).range := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨r, rfl⟩
      exact Finset.prod_induction _ (· ∈ (DirectSum.coeAddMonoidHom (piece s x 𝒜)).range)
        (fun a b ha hb => hmul a ha b hb) (hof (one_mem_piece s x 𝒜)) fun k _ => h1 k (r k)
    exact hle (closure_prod_slot s x y)

end BottSamelsonBimodule.Expression
