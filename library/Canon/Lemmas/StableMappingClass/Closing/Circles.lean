/-
The free group of a holed surface and the homomorphisms between them induced by monotone maps.
-/
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Order.Hom.Basic

/-!
# Free groups of holed surfaces

`holedGroup g p` is the free group on `a k, b k` (`k < g`) and `c j` (`j < p`), the fundamental
group of a surface of genus `g` with `p + 1` holes.  The loop of the last hole `c p` is the
element for which `∏ [a, b] · c 0 ⋯ c p = 1`.  A monotone map `θ` from `Fin (q + 1)` to
`Fin (p + 1)` gives the homomorphism `holedMap θ` from `holedGroup g p` to `holedGroup g q` that
sends `c i` to the product, in increasing order, of the `c j` with `θ j = i`: omitting a hole and
doubling a hole are special cases, and the construction is functorial.

## Main definitions

* `StableMappingClass.Closing.holedGroup g p`, `circle g p`: the group and the loops of the holes.
* `StableMappingClass.Closing.liftHom`: the homomorphism with given values on all the loops.
* `StableMappingClass.Closing.holedMap θ`: the homomorphism of a monotone map of holes.

## Main results

* `StableMappingClass.Closing.holedMap_comp`, `holedMap_id`: functoriality.
-/

noncomputable section

namespace StableMappingClass.Closing

variable {g p q r : ℕ} {M N : Type*}

/-- The generators of the fundamental group of a surface of genus `g` with `p + 1` holes. -/
abbrev HoledGen (g p : ℕ) : Type := (Fin g ⊕ Fin g) ⊕ Fin p

/-- The fundamental group of a surface of genus `g` with `p + 1` holes. -/
abbrev holedGroup (g p : ℕ) : Type := FreeGroup (HoledGen g p)

/-- The inclusion of the free group of the handles. -/
def handleHom (g p : ℕ) : FreeGroup (Fin g ⊕ Fin g) →* holedGroup g p :=
  FreeGroup.map Sum.inl

/-- The product of the commutators of the handles. -/
def handleProd (g p : ℕ) : holedGroup g p :=
  handleHom g p (Surface.surfaceRelator g)

/-- The loop of the `j`-th hole; the last one makes the product of all loops trivial. -/
def circle (g p : ℕ) : Fin (p + 1) → holedGroup g p :=
  Fin.lastCases
    ((handleProd g p * (List.ofFn fun j : Fin p => FreeGroup.of (Sum.inr j)).prod)⁻¹)
    fun j => FreeGroup.of (Sum.inr j)

/-- A free hole has a generator as its loop. -/
@[simp]
theorem circle_castSucc (j : Fin p) : circle g p j.castSucc = FreeGroup.of (Sum.inr j) := by
  simp [circle]

/-- The loops of all holes and the handles multiply to one. -/
theorem handleProd_mul_prod_circle :
    handleProd g p * (List.ofFn (circle g p)).prod = 1 := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  simp only [circle, Fin.lastCases_castSucc, Fin.lastCases_last, ← mul_assoc]
  exact mul_inv_cancel _

/-- The homomorphism with the values `x` on the handles and, on the free holes, those of `y`. -/
def liftHom [Group M] (x : Fin g ⊕ Fin g → M) (y : Fin (p + 1) → M) : holedGroup g p →* M :=
  FreeGroup.lift (Sum.elim x fun j => y j.castSucc)

/-- The value of `liftHom` on a handle generator. -/
@[simp]
theorem liftHom_handle [Group M] (x : Fin g ⊕ Fin g → M) (y : Fin (p + 1) → M)
    (s : Fin g ⊕ Fin g) : liftHom x y (FreeGroup.of (Sum.inl s)) = x s := by
  simp [liftHom]

/-- On the handle part `liftHom` is the homomorphism of the handle values. -/
theorem liftHom_handleHom [Group M] (x : Fin g ⊕ Fin g → M) (y : Fin (p + 1) → M)
    (w : FreeGroup (Fin g ⊕ Fin g)) : liftHom x y (handleHom g p w) = FreeGroup.lift x w := by
  refine congrArg (fun f : FreeGroup (Fin g ⊕ Fin g) →* M => f w)
    (?_ : (liftHom x y).comp (handleHom g p) = FreeGroup.lift x)
  ext s
  simp [handleHom]

/-- When the values satisfy the relation, `liftHom` takes the value `y j` on every loop. -/
theorem liftHom_circle [Group M] (x : Fin g ⊕ Fin g → M) (y : Fin (p + 1) → M)
    (h : FreeGroup.lift x (Surface.surfaceRelator g) * (List.ofFn y).prod = 1) (j : Fin (p + 1)) :
    liftHom x y (circle g p j) = y j := by
  induction j using Fin.lastCases with
  | cast j => simp [liftHom]
  | last =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      ← mul_assoc] at h
    rw [circle, Fin.lastCases_last, map_inv, map_mul, handleProd, liftHom_handleHom, map_list_prod,
      List.map_ofFn]
    rw [eq_inv_of_mul_eq_one_right h]
    refine congrArg (fun l => ((FreeGroup.lift x) (Surface.surfaceRelator g) * List.prod l)⁻¹)
      (congrArg List.ofFn (funext fun i => ?_))
    simp [liftHom]

/-- Two homomorphisms agreeing on the handles and on all loops are equal. -/
theorem holedGroup_hom_ext [Monoid M] {f f' : holedGroup g p →* M}
    (h : ∀ s, f (FreeGroup.of (Sum.inl s)) = f' (FreeGroup.of (Sum.inl s)))
    (h' : ∀ j, f (circle g p j) = f' (circle g p j)) : f = f' := by
  refine FreeGroup.ext_hom _ _ ?_
  rintro (s | j)
  · exact h s
  · simpa using h' j.castSucc

/-- The image of the relation under any homomorphism. -/
theorem map_relation [Group M] (f : holedGroup g p →* M) :
    FreeGroup.lift (fun s => f (FreeGroup.of (Sum.inl s))) (Surface.surfaceRelator g) *
      (List.ofFn fun j => f (circle g p j)).prod = 1 := by
  have := congrArg f (handleProd_mul_prod_circle (g := g) (p := p))
  rw [map_mul, map_list_prod, List.map_ofFn, map_one] at this
  simp only [Function.comp_def] at this
  convert this using 2
  refine congrArg (fun k : FreeGroup (Fin g ⊕ Fin g) →* M => k (Surface.surfaceRelator g))
    (?_ : _ = f.comp (handleHom g p))
  ext s
  simp [handleHom]

/-! ### Products over the fibres of monotone maps -/

/-- The fibre of a monotone map over `i`, listed in increasing order. -/
def fibre (θ : Fin q →o Fin p) (i : Fin p) : List (Fin q) :=
  (List.finRange q).filter fun j => θ j = i

/-- Membership in a fibre. -/
@[simp]
theorem mem_fibre {θ : Fin q →o Fin p} {i : Fin p} {j : Fin q} : j ∈ fibre θ i ↔ θ j = i := by
  simp [fibre]

/-- A fibre is listed increasingly. -/
theorem pairwise_fibre (θ : Fin q →o Fin p) (i : Fin p) : (fibre θ i).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange q).filter _

/-- The fibres over an increasing list, one after the other, are increasing. -/
theorem pairwise_flatMap_fibre (θ : Fin q →o Fin p) {l : List (Fin p)}
    (hl : l.Pairwise (· < ·)) : (l.flatMap (fibre θ)).Pairwise (· < ·) := by
  refine List.pairwise_flatMap.2 ⟨fun i _ => pairwise_fibre θ i, hl.imp ?_⟩
  intro i i' hii x hx y hy
  rw [mem_fibre] at hx hy
  exact θ.monotone.reflect_lt (by rw [hx, hy]; exact hii)

/-- Composing monotone maps concatenates the fibres. -/
theorem flatMap_fibre (θ : Fin q →o Fin p) (η : Fin r →o Fin q) (i : Fin p) :
    (fibre θ i).flatMap (fibre η) = fibre (θ.comp η) i :=
  (pairwise_flatMap_fibre η (pairwise_fibre θ i)).eq_of_mem_iff (pairwise_fibre _ i) fun x => by
    simp [List.mem_flatMap]

/-- All fibres, one after the other, list everything. -/
theorem flatMap_fibre_finRange (θ : Fin q →o Fin p) :
    (List.finRange p).flatMap (fibre θ) = List.finRange q :=
  (pairwise_flatMap_fibre θ (List.pairwise_lt_finRange p)).eq_of_mem_iff
    (List.pairwise_lt_finRange q) fun x => by simp [List.mem_flatMap]

/-- The product of `c` over the fibre of `θ` at `i`. -/
def fibreProd [Monoid M] (θ : Fin q →o Fin p) (c : Fin q → M) (i : Fin p) : M :=
  ((fibre θ i).map c).prod

/-- A product of a mapped flattened list. -/
theorem prod_map_flatMap [Monoid M] {α β : Type*} (l : List α) (f : α → List β) (c : β → M) :
    ((l.flatMap f).map c).prod = (l.map fun a => ((f a).map c).prod).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

/-- The fibre products multiply to the product of everything. -/
theorem prod_fibreProd [Monoid M] (θ : Fin q →o Fin p) (c : Fin q → M) :
    (List.ofFn (fibreProd θ c)).prod = (List.ofFn c).prod := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map, ← flatMap_fibre_finRange θ, prod_map_flatMap]
  rfl

/-- Fibre products compose. -/
theorem fibreProd_comp [Monoid M] (θ : Fin q →o Fin p) (η : Fin r →o Fin q) (c : Fin r → M)
    (i : Fin p) : fibreProd θ (fibreProd η c) i = fibreProd (θ.comp η) c i := by
  rw [fibreProd, fibreProd, ← flatMap_fibre, prod_map_flatMap]
  rfl

/-- A homomorphism commutes with fibre products. -/
theorem map_fibreProd [Monoid M] [Monoid N] {F : Type*} [FunLike F M N] [MonoidHomClass F M N]
    (f : F) (θ : Fin q →o Fin p) (c : Fin q → M) (i : Fin p) :
    f (fibreProd θ c i) = fibreProd θ (fun j => f (c j)) i := by
  rw [fibreProd, fibreProd, map_list_prod, List.map_map]
  rfl

/-- A fibre product depends only on the values on the fibre. -/
theorem fibreProd_congr [Monoid M] {θ : Fin q →o Fin p} {c c' : Fin q → M} {i : Fin p}
    (h : ∀ j, θ j = i → c j = c' j) : fibreProd θ c i = fibreProd θ c' i :=
  congrArg List.prod (List.map_congr_left fun j hj => h j (mem_fibre.1 hj))

/-- The fibre products of the identity. -/
theorem fibreProd_id [Monoid M] (c : Fin p → M) (i : Fin p) :
    fibreProd (OrderHom.id : Fin p →o Fin p) c i = c i := by
  have h : fibre (OrderHom.id : Fin p →o Fin p) i = [i] :=
    (pairwise_fibre _ i).eq_of_mem_iff (List.pairwise_singleton _ _) fun x => by simp
  simp [fibreProd, h]

/-! ### The homomorphism of a monotone map of holes -/

/-- The homomorphism that sends the loop of each hole to the product of the loops over it. -/
def holedMap (g : ℕ) (θ : Fin (q + 1) →o Fin (p + 1)) : holedGroup g p →* holedGroup g q :=
  liftHom (fun s => FreeGroup.of (Sum.inl s)) (fibreProd θ (circle g q))

/-- `holedMap` fixes the handles. -/
@[simp]
theorem holedMap_handle (θ : Fin (q + 1) →o Fin (p + 1)) (s : Fin g ⊕ Fin g) :
    holedMap g θ (FreeGroup.of (Sum.inl s)) = FreeGroup.of (Sum.inl s) :=
  liftHom_handle _ _ s

/-- The loop of a hole goes to the product of the loops over it. -/
theorem holedMap_circle (θ : Fin (q + 1) →o Fin (p + 1)) (i : Fin (p + 1)) :
    holedMap g θ (circle g p i) = fibreProd θ (circle g q) i := by
  refine liftHom_circle _ _ ?_ i
  rw [prod_fibreProd]
  exact map_relation (MonoidHom.id (holedGroup g q))

/-- The identity map gives the identity. -/
theorem holedMap_id : holedMap g (OrderHom.id : Fin (p + 1) →o Fin (p + 1)) = MonoidHom.id _ :=
  holedGroup_hom_ext (fun s => holedMap_handle _ s) fun j => by
    rw [holedMap_circle, fibreProd_id]; rfl

/-- `holedMap` is functorial. -/
theorem holedMap_comp (θ : Fin (q + 1) →o Fin (p + 1)) (η : Fin (r + 1) →o Fin (q + 1)) :
    (holedMap g η).comp (holedMap g θ) = holedMap g (θ.comp η) := by
  refine holedGroup_hom_ext (fun s => by simp) fun i => ?_
  rw [MonoidHom.comp_apply, holedMap_circle, holedMap_circle, map_fibreProd,
    ← fibreProd_comp]
  exact fibreProd_congr fun j _ => holedMap_circle η j

/-- Pointwise functoriality. -/
theorem holedMap_holedMap (θ : Fin (q + 1) →o Fin (p + 1)) (η : Fin (r + 1) →o Fin (q + 1))
    (x : holedGroup g p) : holedMap g η (holedMap g θ x) = holedMap g (θ.comp η) x := by
  rw [← holedMap_comp]; rfl

end StableMappingClass.Closing
