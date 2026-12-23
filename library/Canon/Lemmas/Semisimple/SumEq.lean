import Canon.Lemmas.Semisimple.FrobeniusClass
import Canon.Lemmas.Semisimple.HaagerupFusionIso

/-!
# Formal sums of objects, as seen by the dimensions of spaces of morphisms

In a Schur class `K` of a linear category the dimensions of the spaces of morphisms behave as for
semisimple objects, so an object is known, for the purposes of counting, by the numbers
`dim Hom (Z, W)` for `W` in `K`. This file sets up a calculus of finite formal sums of members of
`K`, written as lists: `K.SumEq k L L'` says that the two lists have the same sum of these
numbers for every `W`. Direct sums, isomorphisms and cancellation are rules of the calculus, and
in a Frobenius class so is the tensor product with every object that is built from the generator,
from an invertible object of order two and from the unit by tensor products, direct sums and
complements (`ObjectProperty.IsLeftCongr`, `ObjectProperty.IsRightCongr`).

## Main definitions

* `CategoryTheory.homSum k L W`: the sum of `dim Hom (A, W)` over the objects `A` of the list `L`.
* `CategoryTheory.pairSum k L L'`: the sum of `dim Hom (A, B)` over the pairs.
* `CategoryTheory.ObjectProperty.SumEq`: equality of two formal sums of members of `K`.
* `CategoryTheory.ObjectProperty.IsLeftCongr`, `CategoryTheory.ObjectProperty.IsRightCongr`:
  tensoring with the object on the left, on the right, respects `SumEq`.

## Main statements

* `ObjectProperty.SumEq.finrank_eq`, `ObjectProperty.SumEq.finrank_eq_pairSum`: the dimensions of
  spaces of morphisms between two objects with known decompositions.
* `ObjectProperty.SumEq.cancel_left`: cancellation.
* `ObjectProperty.isLeftCongr_gen`, `ObjectProperty.isLeftCongr_of_invol`,
  `ObjectProperty.IsLeftCongr.of_biprod` and their right-handed versions;
  `ObjectProperty.IsRightCongr.tensor`, `ObjectProperty.IsRightCongr.biprod`.
-/

open CategoryTheory Limits Module MonoidalCategory

universe v u

namespace CategoryTheory

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The sum of the dimensions of the spaces of morphisms from the objects of the list `L` to the
object `W`. -/
noncomputable def homSum (L : List C) (W : C) : ℕ :=
  (L.map fun A => finrank k (A ⟶ W)).sum

/-- The sum of the dimensions of the spaces of morphisms from the objects of the list `L` to the
objects of the list `L'`. -/
noncomputable def pairSum (L L' : List C) : ℕ :=
  (L.map fun A => (L'.map fun B => finrank k (A ⟶ B)).sum).sum

/-- `homSum` of the empty list into any object is zero. -/
@[simp]
theorem homSum_nil (W : C) : homSum k ([] : List C) W = 0 :=
  rfl

/-- `homSum` of `A :: L` into `W` is the dimension of the morphisms from `A` to `W` plus `homSum` of
`L` into `W`. -/
@[simp]
theorem homSum_cons (A : C) (L : List C) (W : C) :
    homSum k (A :: L) W = finrank k (A ⟶ W) + homSum k L W := by
  simp only [homSum, List.map_cons, List.sum_cons]

/-- `homSum` is additive over concatenation of lists. -/
theorem homSum_append (L L' : List C) (W : C) :
    homSum k (L ++ L') W = homSum k L W + homSum k L' W := by
  simp only [homSum, List.map_append, List.sum_append]

/-- `pairSum` with the empty list on the left is zero. -/
@[simp]
theorem pairSum_nil_left (L' : List C) : pairSum k ([] : List C) L' = 0 :=
  rfl

/-- `pairSum` of `A :: L` with `L'` is the sum of the dimensions of the morphisms from `A` to the
members of `L'` plus `pairSum` of `L` with `L'`. -/
@[simp]
theorem pairSum_cons_left (A : C) (L L' : List C) :
    pairSum k (A :: L) L' = (L'.map fun B => finrank k (A ⟶ B)).sum + pairSum k L L' := by
  simp only [pairSum, List.map_cons, List.sum_cons]

variable [HasBinaryBiproducts C]

/-- The formal sums of the objects of the lists `L` and `L'` of members of the class `K` agree,
as seen by the dimensions of the spaces of morphisms: for every member `W` of `K`, the sum of
`dim Hom (A, W)` over the objects `A` of `L` is the sum over the objects of `L'`. -/
structure ObjectProperty.SumEq (K : ObjectProperty C) (L L' : List C) : Prop where
  /-- The objects of the first list belong to the class. -/
  left : ∀ A ∈ L, K A
  /-- The objects of the second list belong to the class. -/
  right : ∀ A ∈ L', K A
  /-- The sums of the dimensions agree. -/
  homSum_eq : ∀ W : C, K W → homSum k L W = homSum k L' W

namespace ObjectProperty.SumEq

variable {k} {K : ObjectProperty C} {L L' L'' L₀ L₁ L₁' L₂ L₂' : List C}

omit [HasBinaryBiproducts C] in
/-- A list of members of the class has the same formal sum as itself. -/
theorem refl (hL : ∀ A ∈ L, K A) : K.SumEq k L L :=
  ⟨hL, hL, fun _ _ => rfl⟩

omit [HasBinaryBiproducts C] in
/-- A member of the class has the same formal sum as itself. -/
theorem singleton {A : C} (hA : K A) : K.SumEq k [A] [A] :=
  refl fun X hX => by rw [List.mem_singleton.1 hX]; exact hA

omit [HasBinaryBiproducts C] in
/-- Equality of formal sums is symmetric. -/
theorem symm (h : K.SumEq k L L') : K.SumEq k L' L :=
  ⟨h.right, h.left, fun W hW => (h.homSum_eq W hW).symm⟩

omit [HasBinaryBiproducts C] in
/-- Equality of formal sums is transitive. -/
theorem trans (h : K.SumEq k L L') (h' : K.SumEq k L' L'') : K.SumEq k L L'' :=
  ⟨h.left, h'.right, fun W hW => (h.homSum_eq W hW).trans (h'.homSum_eq W hW)⟩

omit [HasBinaryBiproducts C] in
/-- Formal sums may be added. -/
theorem append (h₁ : K.SumEq k L₁ L₁') (h₂ : K.SumEq k L₂ L₂') :
    K.SumEq k (L₁ ++ L₂) (L₁' ++ L₂') :=
  ⟨fun A hA => (List.mem_append.1 hA).elim (h₁.left A) (h₂.left A),
    fun A hA => (List.mem_append.1 hA).elim (h₁.right A) (h₂.right A), fun W hW => by
      rw [homSum_append, homSum_append, h₁.homSum_eq W hW, h₂.homSum_eq W hW]⟩

omit [HasBinaryBiproducts C] in
/-- A formal sum does not depend on the order of its terms. -/
theorem of_perm (hL : ∀ A ∈ L, K A) (p : L.Perm L') : K.SumEq k L L' :=
  ⟨hL, fun A hA => hL A (p.mem_iff.2 hA), fun _ _ => (p.map _).sum_eq⟩

omit [HasBinaryBiproducts C] in
/-- Cancellation of equal summands on the left. -/
theorem cancel_left (h₀ : K.SumEq k L₁ L₁') (h : K.SumEq k (L₁ ++ L₂) (L₁' ++ L₂')) :
    K.SumEq k L₂ L₂' :=
  ⟨fun A hA => h.left A (List.mem_append_right _ hA),
    fun A hA => h.right A (List.mem_append_right _ hA), fun W hW => by
      have h1 := h.homSum_eq W hW
      rw [homSum_append, homSum_append, h₀.homSum_eq W hW] at h1
      exact Nat.add_left_cancel h1⟩

omit [HasBinaryBiproducts C] in
/-- The dimension of the space of morphisms out of an object with a known decomposition. -/
theorem finrank_eq {Z W : C} (h : K.SumEq k [Z] L) (hW : K W) :
    finrank k (Z ⟶ W) = homSum k L W := by
  have h1 := h.homSum_eq W hW
  rwa [homSum_cons, homSum_nil, add_zero] at h1

section Schur

variable (hK : K.IsSchurClass k)

include hK

/-- Isomorphic objects have the same formal sum. -/
theorem of_iso {A B : C} (hA : K A) (e : A ≅ B) : K.SumEq k [A] [B] :=
  ⟨fun X hX => by rw [List.mem_singleton.1 hX]; exact hA,
    fun X hX => by rw [List.mem_singleton.1 hX]; exact hK.prop_of_iso e hA, fun W _ => by
      rw [homSum_cons, homSum_cons, IsSchurClass.finrank_hom_congr e (Iso.refl W)]⟩

/-- A direct sum is the formal sum of its two summands. -/
theorem biprod {A B : C} (hA : K A) (hB : K B) : K.SumEq k [A ⊞ B] [A, B] :=
  ⟨fun X hX => by rw [List.mem_singleton.1 hX]; exact hK.prop_biprod hA hB,
    fun X hX => by
      rcases List.mem_cons.1 hX with rfl | hX
      · exact hA
      · rw [List.mem_singleton.1 hX]; exact hB,
    fun W hW => by
      rw [homSum_cons, homSum_cons, homSum_cons, homSum_nil, add_zero, add_zero,
        hK.finrank_biprod_hom hA hB hW]⟩

/-- Two families of isomorphic objects over the same list have the same formal sum. -/
theorem map_iso {f g : C → C} (e : ∀ A, f A ≅ g A) (hL : ∀ A ∈ L, K (f A)) :
    K.SumEq k (L.map f) (L.map g) :=
  ⟨fun X hX => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hX
      exact hL A hA,
    fun X hX => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hX
      exact hK.prop_of_iso (e A) (hL A hA),
    fun W _ => by
      simp only [homSum, List.map_map]
      congr 1
      exact List.map_congr_left fun A _ =>
        IsSchurClass.finrank_hom_congr (k := k) (e A) (Iso.refl W)⟩

/-- The dimension of the space of morphisms between two objects with known decompositions is
the sum over the pairs of their summands. -/
theorem finrank_eq_pairSum {Z Z' : C} (h : K.SumEq k [Z] L) (h' : K.SumEq k [Z'] L') :
    finrank k (Z ⟶ Z') = pairSum k L L' := by
  have hZ : K Z := h.left Z (List.mem_singleton.2 rfl)
  have hZ' : K Z' := h'.left Z' (List.mem_singleton.2 rfl)
  rw [h.finrank_eq hZ']
  unfold homSum pairSum
  congr 1
  refine List.map_congr_left fun A hA => ?_
  rw [hK.finrank_comm (h.right A hA) hZ', h'.finrank_eq (h.right A hA)]
  unfold homSum
  congr 1
  exact List.map_congr_left fun B hB => hK.finrank_comm (h'.right B hB) (h.right A hA)

end Schur

end ObjectProperty.SumEq

/-! ### Tensor products -/

section Monoidal

variable [MonoidalCategory C]

/-- Tensoring with the member `X` of `K` on the left respects the equality of formal sums of
members of `K`. -/
def ObjectProperty.IsLeftCongr (K : ObjectProperty C) (X : C) : Prop :=
  K X ∧ ∀ L L' : List C, K.SumEq k L L' →
    K.SumEq k (L.map fun A => X ⊗ A) (L'.map fun A => X ⊗ A)

/-- Tensoring with the member `X` of `K` on the right respects the equality of formal sums of
members of `K`. -/
def ObjectProperty.IsRightCongr (K : ObjectProperty C) (X : C) : Prop :=
  K X ∧ ∀ L L' : List C, K.SumEq k L L' →
    K.SumEq k (L.map fun A => A ⊗ X) (L'.map fun A => A ⊗ X)

namespace ObjectProperty

variable {k} {K : ObjectProperty C} {G : C} (hK : K.IsFrobeniusClass k G)

include hK

/-- The products of the members of a list with a member of the class, on the left, belong to
the class. -/
theorem IsFrobeniusClass.forall_mem_map_tensorLeft {X : C} (hX : K X) {L : List C}
    (hL : ∀ A ∈ L, K A) : ∀ B ∈ L.map fun A => X ⊗ A, K B := fun B hB => by
  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hB
  exact hK.prop_tensor hX (hL A hA)

/-- The products of the members of a list with a member of the class, on the right, belong to
the class. -/
theorem IsFrobeniusClass.forall_mem_map_tensorRight {X : C} (hX : K X) {L : List C}
    (hL : ∀ A ∈ L, K A) : ∀ B ∈ L.map fun A => A ⊗ X, K B := fun B hB => by
  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hB
  exact hK.prop_tensor (hL A hA) hX

/-- An object `X` with a partner `X'` such that `dim Hom (X ⊗ A, B) = dim Hom (A, X' ⊗ B)` on
the class respects the equality of formal sums under tensoring on the left. -/
theorem isLeftCongr_of_adjoint {X X' : C} (hX : K X) (hX' : K X')
    (h : ∀ A B : C, K A → K B → finrank k (X ⊗ A ⟶ B) = finrank k (A ⟶ X' ⊗ B)) :
    K.IsLeftCongr k X := by
  have key : ∀ (L : List C) (W : C), (∀ A ∈ L, K A) → K W →
      homSum k (L.map fun A => X ⊗ A) W = homSum k L (X' ⊗ W) := fun L W hL hW => by
    simp only [homSum, List.map_map]
    congr 1
    exact List.map_congr_left fun A hA => h A W (hL A hA) hW
  exact ⟨hX, fun L L' hLL' => ⟨hK.forall_mem_map_tensorLeft hX hLL'.left,
    hK.forall_mem_map_tensorLeft hX hLL'.right, fun W hW => by
      rw [key L W hLL'.left hW, key L' W hLL'.right hW,
        hLL'.homSum_eq _ (hK.prop_tensor hX' hW)]⟩⟩

/-- An object `X` with a partner `X'` such that `dim Hom (A ⊗ X, B) = dim Hom (A, B ⊗ X')` on
the class respects the equality of formal sums under tensoring on the right. -/
theorem isRightCongr_of_adjoint {X X' : C} (hX : K X) (hX' : K X')
    (h : ∀ A B : C, K A → K B → finrank k (A ⊗ X ⟶ B) = finrank k (A ⟶ B ⊗ X')) :
    K.IsRightCongr k X := by
  have key : ∀ (L : List C) (W : C), (∀ A ∈ L, K A) → K W →
      homSum k (L.map fun A => A ⊗ X) W = homSum k L (W ⊗ X') := fun L W hL hW => by
    simp only [homSum, List.map_map]
    congr 1
    exact List.map_congr_left fun A hA => h A W (hL A hA) hW
  exact ⟨hX, fun L L' hLL' => ⟨hK.forall_mem_map_tensorRight hX hLL'.left,
    hK.forall_mem_map_tensorRight hX hLL'.right, fun W hW => by
      rw [key L W hLL'.left hW, key L' W hLL'.right hW,
        hLL'.homSum_eq _ (hK.prop_tensor hW hX')]⟩⟩

/-- Tensoring with the generator on the left respects the equality of formal sums. -/
theorem isLeftCongr_gen : K.IsLeftCongr k G :=
  isLeftCongr_of_adjoint hK hK.prop_gen hK.prop_gen fun _ _ hA hB => hK.finrank_tensorLeft hA hB

/-- Tensoring with the generator on the right respects the equality of formal sums. -/
theorem isRightCongr_gen : K.IsRightCongr k G :=
  isRightCongr_of_adjoint hK hK.prop_gen hK.prop_gen fun _ _ hA hB =>
    hK.finrank_tensorRight hA hB

/-- Tensoring with the unit object on the left respects the equality of formal sums. -/
theorem isLeftCongr_unit : K.IsLeftCongr k (𝟙_ C) :=
  isLeftCongr_of_adjoint hK hK.prop_unit hK.prop_unit fun A B _ _ =>
    IsSchurClass.finrank_hom_congr (k := k) (λ_ A) (λ_ B).symm

/-- Tensoring with the unit object on the right respects the equality of formal sums. -/
theorem isRightCongr_unit : K.IsRightCongr k (𝟙_ C) :=
  isRightCongr_of_adjoint hK hK.prop_unit hK.prop_unit fun A B _ _ =>
    IsSchurClass.finrank_hom_congr (k := k) (ρ_ A) (ρ_ B).symm

/-- Left congruence passes to isomorphic objects. -/
theorem IsLeftCongr.of_iso {X X' : C} (h : K.IsLeftCongr k X) (e : X ≅ X') :
    K.IsLeftCongr k X' := by
  have hX' : K X' := hK.prop_of_iso e h.1
  have key : ∀ L : List C, (∀ A ∈ L, K A) →
      K.SumEq k (L.map fun A => X' ⊗ A) (L.map fun A => X ⊗ A) := fun L hL =>
    SumEq.map_iso hK.toIsSchurClass (fun A => whiskerRightIso e.symm A)
      fun A hA => hK.prop_tensor hX' (hL A hA)
  exact ⟨hX', fun L L' hLL' =>
    ((key L hLL'.left).trans (h.2 L L' hLL')).trans (key L' hLL'.right).symm⟩

/-- Right congruence passes to isomorphic objects. -/
theorem IsRightCongr.of_iso {X X' : C} (h : K.IsRightCongr k X) (e : X ≅ X') :
    K.IsRightCongr k X' := by
  have hX' : K X' := hK.prop_of_iso e h.1
  have key : ∀ L : List C, (∀ A ∈ L, K A) →
      K.SumEq k (L.map fun A => A ⊗ X') (L.map fun A => A ⊗ X) := fun L hL =>
    SumEq.map_iso hK.toIsSchurClass (fun A => whiskerLeftIso A e.symm)
      fun A hA => hK.prop_tensor (hL A hA) hX'
  exact ⟨hX', fun L L' hLL' =>
    ((key L hLL'.left).trans (h.2 L L' hLL')).trans (key L' hLL'.right).symm⟩

/-- Right congruence passes to tensor products. -/
theorem IsRightCongr.tensor {X X' : C} (h : K.IsRightCongr k X) (h' : K.IsRightCongr k X') :
    K.IsRightCongr k (X ⊗ X') := by
  have hXX' : K (X ⊗ X') := hK.prop_tensor h.1 h'.1
  have key : ∀ L : List C, (∀ A ∈ L, K A) →
      K.SumEq k (L.map fun A => A ⊗ (X ⊗ X'))
        ((L.map fun A => A ⊗ X).map fun A => A ⊗ X') := fun L hL => by
    rw [List.map_map]
    exact SumEq.map_iso hK.toIsSchurClass (fun A => (α_ A X X').symm)
      fun A hA => hK.prop_tensor (hL A hA) hXX'
  exact ⟨hXX', fun L L' hLL' =>
    ((key L hLL'.left).trans (h'.2 _ _ (h.2 L L' hLL'))).trans (key L' hLL'.right).symm⟩

section Distrib

variable [MonoidalPreadditive C]

/-- The products of the members of a list with a direct sum, on the left, are the products with
the two summands. -/
theorem IsFrobeniusClass.sumEq_map_biprod_tensor {X X' : C} (hX : K X) (hX' : K X')
    (L : List C) (hL : ∀ A ∈ L, K A) : K.SumEq k (L.map fun A => (X ⊞ X') ⊗ A)
      ((L.map fun A => X ⊗ A) ++ (L.map fun A => X' ⊗ A)) := by
  induction L with
  | nil => exact SumEq.refl fun _ hA => absurd hA List.not_mem_nil
  | cons A L ih =>
    have hA : K A := hL A List.mem_cons_self
    have hL' : ∀ B ∈ L, K B := fun B hB => hL B (List.mem_cons_of_mem _ hB)
    have h1 : K.SumEq k [(X ⊞ X') ⊗ A] [X ⊗ A, X' ⊗ A] :=
      (SumEq.of_iso hK.toIsSchurClass (hK.prop_tensor (hK.prop_biprod hX hX') hA)
        (HaagerupCount.biprodWhiskerRightIso X X' A)).trans
        (SumEq.biprod hK.toIsSchurClass (hK.prop_tensor hX hA) (hK.prop_tensor hX' hA))
    have h2 := h1.append (ih hL')
    refine h2.trans (SumEq.of_perm h2.right ?_)
    simp only [List.map_cons, List.cons_append, List.nil_append]
    exact List.Perm.cons _ List.perm_middle.symm

/-- The products of the members of a list with a direct sum, on the right, are the products
with the two summands. -/
theorem IsFrobeniusClass.sumEq_map_tensor_biprod {X X' : C} (hX : K X) (hX' : K X')
    (L : List C) (hL : ∀ A ∈ L, K A) : K.SumEq k (L.map fun A => A ⊗ (X ⊞ X'))
      ((L.map fun A => A ⊗ X) ++ (L.map fun A => A ⊗ X')) := by
  induction L with
  | nil => exact SumEq.refl fun _ hA => absurd hA List.not_mem_nil
  | cons A L ih =>
    have hA : K A := hL A List.mem_cons_self
    have hL' : ∀ B ∈ L, K B := fun B hB => hL B (List.mem_cons_of_mem _ hB)
    have h1 : K.SumEq k [A ⊗ (X ⊞ X')] [A ⊗ X, A ⊗ X'] :=
      (SumEq.of_iso hK.toIsSchurClass (hK.prop_tensor hA (hK.prop_biprod hX hX'))
        (HaagerupCount.whiskerLeftBiprodIso A X X')).trans
        (SumEq.biprod hK.toIsSchurClass (hK.prop_tensor hA hX) (hK.prop_tensor hA hX'))
    have h2 := h1.append (ih hL')
    refine h2.trans (SumEq.of_perm h2.right ?_)
    simp only [List.map_cons, List.cons_append, List.nil_append]
    exact List.Perm.cons _ List.perm_middle.symm

/-- Right congruence passes to direct sums. -/
theorem IsRightCongr.biprod {X X' : C} (h : K.IsRightCongr k X) (h' : K.IsRightCongr k X') :
    K.IsRightCongr k (X ⊞ X') :=
  ⟨hK.prop_biprod h.1 h'.1, fun L L' hLL' =>
    ((hK.sumEq_map_tensor_biprod h.1 h'.1 L hLL'.left).trans
      ((h.2 L L' hLL').append (h'.2 L L' hLL'))).trans
      (hK.sumEq_map_tensor_biprod h.1 h'.1 L' hLL'.right).symm⟩

/-- Left congruence passes to the complement of a summand. -/
theorem IsLeftCongr.of_biprod {X X' : C} (h : K.IsLeftCongr k (X ⊞ X'))
    (hX : K.IsLeftCongr k X) (hX' : K X') : K.IsLeftCongr k X' :=
  ⟨hX', fun L L' hLL' => SumEq.cancel_left (hX.2 L L' hLL')
    (((hK.sumEq_map_biprod_tensor hX.1 hX' L hLL'.left).symm.trans (h.2 L L' hLL')).trans
      (hK.sumEq_map_biprod_tensor hX.1 hX' L' hLL'.right))⟩

/-- Right congruence passes to the complement of a summand. -/
theorem IsRightCongr.of_biprod {X X' : C} (h : K.IsRightCongr k (X ⊞ X'))
    (hX : K.IsRightCongr k X) (hX' : K X') : K.IsRightCongr k X' :=
  ⟨hX', fun L L' hLL' => SumEq.cancel_left (hX.2 L L' hLL')
    (((hK.sumEq_map_tensor_biprod hX.1 hX' L hLL'.left).symm.trans (h.2 L L' hLL')).trans
      (hK.sumEq_map_tensor_biprod hX.1 hX' L' hLL'.right))⟩

end Distrib

section Invertible

variable [MonoidalPreadditive C] [MonoidalLinear k C]

omit hK [HasBinaryBiproducts C] in
/-- For an object `S` with `S ⊗ S ≅ 𝟙`, morphisms from `S ⊗ A` to `B` and from `A` to `S ⊗ B`
have the same dimension. -/
theorem finrank_invol_tensor_hom {S : C} (e : S ⊗ S ≅ 𝟙_ C) (A B : C) :
    finrank k (S ⊗ A ⟶ B) = finrank k (A ⟶ S ⊗ B) := by
  rw [← finrank_tensorLeft_hom (k := k) e e (S ⊗ A) B]
  exact IsSchurClass.finrank_hom_congr (k := k)
    ((α_ S S A).symm ≪≫ whiskerRightIso e A ≪≫ λ_ A) (Iso.refl (S ⊗ B))

omit hK [HasBinaryBiproducts C] in
/-- For an object `S` with `S ⊗ S ≅ 𝟙`, morphisms from `A ⊗ S` to `B` and from `A` to `B ⊗ S`
have the same dimension. -/
theorem finrank_tensor_invol_hom {S : C} (e : S ⊗ S ≅ 𝟙_ C) (A B : C) :
    finrank k (A ⊗ S ⟶ B) = finrank k (A ⟶ B ⊗ S) := by
  rw [← finrank_tensorRight_hom (k := k) e e (A ⊗ S) B]
  exact IsSchurClass.finrank_hom_congr (k := k)
    (α_ A S S ≪≫ whiskerLeftIso A e ≪≫ ρ_ A) (Iso.refl (B ⊗ S))

/-- Tensoring on the left with a member `S` of the class with `S ⊗ S ≅ 𝟙` respects the equality
of formal sums. -/
theorem isLeftCongr_of_invol {S : C} (hS : K S) (e : S ⊗ S ≅ 𝟙_ C) : K.IsLeftCongr k S :=
  isLeftCongr_of_adjoint hK hS hS fun A B _ _ => finrank_invol_tensor_hom e A B

/-- Tensoring on the right with a member `S` of the class with `S ⊗ S ≅ 𝟙` respects the
equality of formal sums. -/
theorem isRightCongr_of_invol {S : C} (hS : K S) (e : S ⊗ S ≅ 𝟙_ C) : K.IsRightCongr k S :=
  isRightCongr_of_adjoint hK hS hS fun A B _ _ => finrank_tensor_invol_hom e A B

end Invertible

end ObjectProperty

end Monoidal

end CategoryTheory
