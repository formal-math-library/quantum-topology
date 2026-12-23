/-
The Barratt–Eccles dg operad.
-/
import Canon.CategoryTheory.Monoidal.Symmetric.Commutative
import Canon.Lemmas.Operad.Shuffle
import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# The Barratt–Eccles dg operad

The arity `n` component is the complex of integral simplicial chains on the contractible
simplicial set whose `p`-simplices are the `(p + 1)`-tuples of orderings of `Fin n`, put in degree
`-p`. The permutations act freely on the orderings, an insertion substitutes orderings into
orderings, extended to chains by the shuffle product, and the augmentation counts vertices.

## Main definitions

* `BarrattEccles.operad`: the dg operad.
* `BarrattEccles.augmentation`: its augmentation, a quasi-isomorphism in each arity.

## Main results

* `BarrattEccles.isEInfinity`: it is an E∞ operad.
-/

namespace Fin

theorem insertPos_inl_val {m : ℕ} (k : ℕ) (i : Fin m) (j : {j : Fin m // j ≠ i}) :
    ((insertPos k i (.inl j) : Fin (m + k - 1)) : ℕ) =
      if (j : ℕ) < i then (j : ℕ) else (j : ℕ) + k - 1 := by
  unfold insertPos
  dsimp only
  split_ifs <;> rfl

theorem insertPos_inr_val {m : ℕ} (k : ℕ) (i : Fin m) (r : Fin k) :
    ((insertPos k i (.inr r) : Fin (m + k - 1)) : ℕ) = i + r := rfl

theorem insertPos_bijective {m : ℕ} (k : ℕ) (i : Fin m) :
    Function.Bijective (insertPos k i) := by
  have hi := i.2
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro (⟨j, hj⟩ | r) (⟨j', hj'⟩ | r') h <;>
      simp only [Fin.ext_iff, insertPos_inl_val, insertPos_inr_val] at h <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, reduceCtorEq, Fin.ext_iff] <;>
      (try have := Fin.val_ne_of_ne hj) <;> (try have := Fin.val_ne_of_ne hj') <;>
      (try split_ifs at h) <;> omega
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
    omega

end Fin

namespace BarrattEccles

open CategoryTheory CochainComplex Finsupp ShuffleChains

/-! ### Orderings of the inputs -/

/-- An ordering of the inputs: a list in which every element of `Fin n` occurs exactly once. -/
abbrev Word (n : ℕ) : Type := {w : List (Fin n) // w.Nodup ∧ ∀ j, j ∈ w}

/-- The ordering by size. -/
def Word.standard (n : ℕ) : Word n :=
  ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

/-- Relabelling of an ordering along a bijection. -/
def Word.relabel {m n : ℕ} (e : Fin m ≃ Fin n) (w : Word m) : Word n :=
  ⟨w.1.map e, w.2.1.map e.injective,
    fun j => List.mem_map.2 ⟨e.symm j, w.2.2 _, e.apply_symm_apply j⟩⟩

/-- The block replacing the letter `j` when `v` is inserted at `i`. -/
def block {m k : ℕ} (i : Fin m) (v : List (Fin k)) (j : Fin m) : List (Fin (m + k - 1)) :=
  if h : j = i then v.map fun r => Fin.insertPos k i (.inr r)
  else [Fin.insertPos k i (.inl ⟨j, h⟩)]

theorem block_self {m k : ℕ} (i : Fin m) (v : List (Fin k)) :
    block i v i = v.map fun r => Fin.insertPos k i (.inr r) := dif_pos rfl

theorem block_of_ne {m k : ℕ} {i j : Fin m} (v : List (Fin k)) (h : j ≠ i) :
    block i v j = [Fin.insertPos k i (.inl ⟨j, h⟩)] := dif_neg h

theorem mem_block {m k : ℕ} {i j : Fin m} {v : List (Fin k)} {p : Fin (m + k - 1)}
    (hp : p ∈ block i v j) :
    (j = i ∧ ∃ r, Fin.insertPos k i (.inr r) = p) ∨
      ∃ h : j ≠ i, Fin.insertPos k i (.inl ⟨j, h⟩) = p := by
  by_cases h : j = i
  · subst h
    rw [block_self] at hp
    obtain ⟨r, -, hr⟩ := List.mem_map.1 hp
    exact .inl ⟨rfl, r, hr⟩
  · rw [block_of_ne v h, List.mem_singleton] at hp
    exact .inr ⟨h, hp.symm⟩

/-- The insertion of the ordering `v` at the letter `i` of the ordering `w`. -/
def Word.insert {m k : ℕ} (i : Fin m) (p : Word m × Word k) : Word (m + k - 1) := by
  refine ⟨p.1.1.flatMap (block i p.2.1), List.nodup_flatMap.2 ⟨fun j _ => ?_, ?_⟩, fun q => ?_⟩
  · by_cases h : j = i
    · subst h
      rw [block_self]
      exact p.2.2.1.map fun r r' hr => Sum.inr_injective ((Fin.insertPos_bijective k _).1 hr)
    · rw [block_of_ne _ h]
      exact List.nodup_singleton _
  · refine p.1.2.1.imp fun {j j'} hne q hq hq' => ?_
    rcases mem_block hq with ⟨rfl, r, rfl⟩ | ⟨h, rfl⟩ <;>
      rcases mem_block hq' with ⟨rfl, r', hr⟩ | ⟨h', hr⟩
    · exact hne rfl
    · exact Sum.inr_ne_inl ((Fin.insertPos_bijective k _).1 hr).symm
    · exact Sum.inl_ne_inr ((Fin.insertPos_bijective k _).1 hr).symm
    · exact hne (congrArg Subtype.val (Sum.inl_injective ((Fin.insertPos_bijective k _).1 hr))).symm
  · obtain ⟨⟨j, h⟩ | r, rfl⟩ := (Fin.insertPos_bijective k i).2 q
    · exact List.mem_flatMap.2 ⟨j, p.1.2.2 j, by simp [block_of_ne _ h]⟩
    · exact List.mem_flatMap.2 ⟨i, p.1.2.2 i, by
        rw [block_self]; exact List.mem_map.2 ⟨r, p.2.2.2 r, rfl⟩⟩

theorem Word.insert_standard_left {k : ℕ} (v : Word k) :
    Word.insert (0 : Fin 1) (Word.standard 1, v) = v.relabel (finCongr (by omega)) := by
  refine Subtype.ext ?_
  simp only [Word.insert, Word.standard, Word.relabel]
  rw [show List.finRange 1 = [(0 : Fin 1)] from rfl, List.flatMap_singleton, block_self]
  exact List.map_congr_left fun r _ => Fin.ext (by simp [Fin.insertPos_inr_val])

theorem Word.insert_standard_right {m : ℕ} (i : Fin m) (w : Word m) :
    Word.insert (k := 1) i (w, Word.standard 1) = w.relabel (finCongr (by omega)) := by
  refine Subtype.ext ?_
  simp only [Word.insert, Word.standard, Word.relabel]
  rw [List.map_eq_flatMap]
  congr 1
  funext j
  rw [show List.finRange 1 = [(0 : Fin 1)] from rfl]
  by_cases h : j = i
  · subst h
    simp [block_self, Fin.ext_iff, Fin.insertPos_inr_val]
  · simp only [block_of_ne _ h, List.cons.injEq, and_true, Fin.ext_iff, Fin.insertPos_inl_val]
    simp only [finCongr_apply, Fin.val_cast]
    split_ifs <;> omega

theorem Word.insert_assoc {m k l : ℕ} (i : Fin m) (j : Fin k) (w : Word m) (v : Word k)
    (u : Word l) :
    Word.insert ⟨i + j, by have := i.2; have := j.2; omega⟩ (Word.insert i (w, v), u) =
      (Word.insert i (w, Word.insert j (v, u))).relabel
        (finCongr (by have := i.2; have := j.2; omega)) := by
  refine Subtype.ext ?_
  simp only [Word.insert, Word.relabel, List.flatMap_assoc, List.map_flatMap]
  congr 1
  funext x
  by_cases hx : x = i
  · subst hx
    simp only [block_self, List.flatMap_map, List.map_flatMap]
    congr 1
    funext r
    by_cases hr : r = j
    · subst hr
      rw [show Fin.insertPos k x (.inr r) = (⟨x + r, by have := x.2; have := r.2; omega⟩ :
        Fin (m + k - 1)) from rfl, block_self, block_self]
      simp only [List.map_map]
      exact List.map_congr_left fun s _ => Fin.ext (by simp [Fin.insertPos_inr_val, add_assoc])
    · have hr' : Fin.insertPos k x (.inr r) ≠ (⟨x + j, by have := x.2; have := j.2; omega⟩ :
          Fin (m + k - 1)) := fun e => hr (Fin.ext (by
        simpa [Fin.ext_iff, Fin.insertPos_inr_val] using e))
      simp only [block_of_ne _ hr', block_of_ne _ hr, List.map_cons, List.map_nil,
        List.cons.injEq, and_true, Fin.ext_iff, finCongr_apply, Fin.val_cast,
        Fin.insertPos_inl_val, Fin.insertPos_inr_val]
      have := Fin.val_ne_of_ne hr
      grind
  · have := j.2
    have := Fin.val_ne_of_ne hx
    have hx' : Fin.insertPos k i (.inl ⟨x, hx⟩) ≠
        (⟨i + j, by have := i.2; omega⟩ : Fin (m + k - 1)) := fun e => by
      simp only [Fin.ext_iff, Fin.insertPos_inl_val] at e
      split_ifs at e <;> omega
    simp only [block_of_ne _ hx, List.flatMap_singleton, block_of_ne _ hx', List.map_cons,
      List.map_nil, List.cons.injEq, and_true, Fin.ext_iff, finCongr_apply, Fin.val_cast,
      Fin.insertPos_inl_val]
    split_ifs <;> omega

theorem Word.insert_comm {m k l : ℕ} (i i' : Fin m) (hii' : (i : ℕ) < i') (w : Word m)
    (v : Word k) (u : Word l) :
    Word.insert ⟨i' + k - 1, by have := i'.2; omega⟩ (Word.insert i (w, v), u) =
      (Word.insert ⟨i, by have := i'.2; omega⟩ (Word.insert i' (w, u), v)).relabel
        (finCongr (by have := i'.2; omega)) := by
  refine Subtype.ext ?_
  simp only [Word.insert, Word.relabel, List.flatMap_assoc, List.map_flatMap]
  congr 1
  funext x
  by_cases hx : x = i
  · subst hx
    have hne : x ≠ i' := fun h => hii'.ne (congrArg Fin.val h)
    have hx' : Fin.insertPos l i' (.inl ⟨x, hne⟩) =
        (⟨x, by have := i'.2; omega⟩ : Fin (m + l - 1)) :=
      Fin.ext (by simp [Fin.insertPos_inl_val, hii'])
    rw [block_self, block_of_ne _ hne, List.flatMap_singleton, hx', block_self, List.flatMap_map,
      List.map_map, List.map_eq_flatMap]
    congr 1
    funext r
    have hr : Fin.insertPos k x (.inr r) ≠ (⟨i' + k - 1, by have := i'.2; omega⟩ :
        Fin (m + k - 1)) := fun e => by
      simp only [Fin.ext_iff, Fin.insertPos_inr_val] at e
      omega
    simp only [block_of_ne _ hr, List.cons.injEq, and_true, Fin.ext_iff, Function.comp_apply,
      finCongr_apply, Fin.val_cast, Fin.insertPos_inl_val, Fin.insertPos_inr_val]
    grind
  · have := Fin.val_ne_of_ne hx
    by_cases hx₂ : x = i'
    · subst hx₂
      have hx' : Fin.insertPos k i (.inl ⟨x, hx⟩) =
          (⟨x + k - 1, by have := x.2; omega⟩ : Fin (m + k - 1)) :=
        Fin.ext (by simp only [Fin.insertPos_inl_val]; split_ifs <;> omega)
      rw [block_self, block_of_ne _ hx, List.flatMap_singleton, hx', block_self,
        List.flatMap_map, List.map_eq_flatMap]
      congr 1
      funext r
      have hr : Fin.insertPos l x (.inr r) ≠ (⟨i, by have := x.2; omega⟩ :
          Fin (m + l - 1)) := fun e => by
        simp only [Fin.ext_iff, Fin.insertPos_inr_val] at e
        omega
      simp only [block_of_ne _ hr, List.map_cons, List.map_nil, List.cons.injEq, and_true,
        Fin.ext_iff, finCongr_apply, Fin.val_cast, Fin.insertPos_inl_val, Fin.insertPos_inr_val]
      grind
    · have := Fin.val_ne_of_ne hx₂
      have h₁ : Fin.insertPos k i (.inl ⟨x, hx⟩) ≠ (⟨i' + k - 1, by have := i'.2; omega⟩ :
          Fin (m + k - 1)) := fun e => by
        simp only [Fin.ext_iff, Fin.insertPos_inl_val] at e
        split_ifs at e <;> omega
      have h₂ : Fin.insertPos l i' (.inl ⟨x, hx₂⟩) ≠ (⟨i, by have := i'.2; omega⟩ :
          Fin (m + l - 1)) := fun e => by
        simp only [Fin.ext_iff, Fin.insertPos_inl_val] at e
        split_ifs at e <;> omega
      simp only [block_of_ne _ hx, block_of_ne _ hx₂, List.flatMap_singleton, block_of_ne _ h₁,
        block_of_ne _ h₂, List.map_cons, List.map_nil, List.cons.injEq, and_true, Fin.ext_iff,
        finCongr_apply, Fin.val_cast, Fin.insertPos_inl_val]
      split_ifs <;> omega

theorem Word.insert_relabel {m k : ℕ} (i : Fin m) (σ : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin k)) (e : Equiv.Perm (Fin (m + k - 1)))
    (he : ∀ s, e (Fin.insertPos k i s) = Fin.insertPos k (σ i)
      (Sum.map (fun j : {j : Fin m // j ≠ i} =>
        (⟨σ j, fun h => j.2 (σ.injective h)⟩ : {j : Fin m // j ≠ σ i})) τ s))
    (w : Word m) (v : Word k) :
    Word.insert (σ i) (w.relabel σ, v.relabel τ) = (Word.insert i (w, v)).relabel e := by
  refine Subtype.ext ?_
  simp only [Word.insert, Word.relabel, List.flatMap_map, List.map_flatMap]
  congr 1
  funext x
  by_cases hx : x = i
  · subst hx
    rw [block_self, block_self, List.map_map, List.map_map]
    exact List.map_congr_left fun r _ => (he (.inr r)).symm
  · rw [block_of_ne _ hx, block_of_ne _ (fun h => hx (σ.injective h))]
    exact congrArg (fun q => [q]) (he (.inl ⟨x, hx⟩)).symm

/-! ### The complexes -/

/-- The simplices spanning degree `a`: the lists of `1 - a` orderings. -/
def simplices (n : ℕ) (a : ℤ) : Set (List (Word n)) :=
  {L | L ≠ [] ∧ (L.length : ℤ) + a = 1}

theorem reducedBoundary_mem {n : ℕ} {a b : ℤ} (h : a + 1 = b) {u : Chain (Word n)}
    (hu : u ∈ supported ℤ ℤ (simplices n a)) :
    reducedBoundary u ∈ supported ℤ ℤ (simplices n b) := by
  refine apply_mem_of_supported reducedBoundary (fun L hL => ?_) hu
  obtain ⟨-, hlen⟩ := hL
  rw [mem_supported']
  intro K hK
  have hmem := (mem_supported' ℤ _).1 (boundaryList_mem L) K
  by_cases hK₀ : K = []
  · subst hK₀
    simp [reducedBoundary, eps]
  · simp only [reducedBoundary, LinearMap.sub_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply, boundary_single, one_smul, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.coe_smul, Pi.smul_apply, single_eq_of_ne hK₀, smul_zero, sub_zero]
    refine hmem fun hKL => hK ⟨hK₀, ?_⟩
    rw [Set.mem_ofPred_eq] at hKL
    omega

theorem reducedBoundary_reducedBoundary {α : Type*} (u : Chain α) :
    reducedBoundary (reducedBoundary u) = 0 := by
  simp [reducedBoundary, map_sub, boundary_boundary, boundaryList]

/-- The arity `n` complex. -/
noncomputable def complex (n : ℕ) : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X a := ModuleCat.of ℤ (supported ℤ ℤ (simplices n a))
  d a b := if h : a + 1 = b then
    ModuleCat.ofHom (reducedBoundary.restrict fun _ hu => reducedBoundary_mem h hu) else 0
  shape a b h := dif_neg fun h' => h h'
  d_comp_d' a b c h h' := by
    rw [dif_pos (show a + 1 = b from h), dif_pos (show b + 1 = c from h')]
    refine ModuleCat.hom_ext (LinearMap.ext fun u => Subtype.ext ?_)
    exact reducedBoundary_reducedBoundary _

theorem complex_d_val {n : ℕ} {a b : ℤ} (h : a + 1 = b) (u : (complex n).X a) :
    (((complex n).d a b).hom u : supported ℤ ℤ (simplices n b)).1 =
      reducedBoundary (u : supported ℤ ℤ (simplices n a)).1 := by
  simp only [complex, dif_pos h]
  rfl

/-- The chain of an element of the total group. -/
noncomputable def toChain (n : ℕ) : Total (complex n) →+ Chain (Word n) :=
  DirectSum.toAddMonoid fun a => (supported ℤ ℤ (simplices n a)).subtype.toAddMonoidHom

theorem toChain_of {n : ℕ} (a : ℤ) (u : (complex n).X a) :
    toChain n (DirectSum.of (fun k => (complex n).X k) a u) =
      (u : supported ℤ ℤ (simplices n a)).1 :=
  DirectSum.toAddMonoid_of _ _ _

open scoped Classical in
/-- The element of the total group with a given chain, the empty simplex forgotten. -/
noncomputable def ofChain (n : ℕ) : Chain (Word n) →ₗ[ℤ] Total (complex n) :=
  linearCombination ℤ fun L => if h : L ≠ [] then
    DirectSum.of (fun k => (complex n).X k) (1 - L.length)
      ⟨single L 1, single_mem_supported ℤ _ ⟨h, by omega⟩⟩ else 0

theorem toChain_ofChain {n : ℕ} (u : Chain (Word n)) :
    toChain n (ofChain n u) = u - eps u • single [] 1 := by
  refine lext (f := (toChain n).toIntLinearMap ∘ₗ ofChain n)
    (g := LinearMap.id - eps.smulRight (single [] 1)) (fun L => ?_) u
  cases L with
  | nil => simp [ofChain]
  | cons w L =>
    simp only [LinearMap.comp_apply, ofChain, linearCombination_single, one_smul, ne_eq,
      reduceCtorEq, not_false_eq_true, dite_true, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, eps_single_cons, zero_smul, sub_zero]
    exact toChain_of _ _

theorem toChain_ofChain_of_eps {n : ℕ} {u : Chain (Word n)} (h : eps u = 0) :
    toChain n (ofChain n u) = u := by
  rw [toChain_ofChain, h, zero_smul, sub_zero]

/-- The basis of the simplices of a given degree. -/
noncomputable def simplexBasis (n : ℕ) (a : ℤ) :
    Module.Basis (simplices n a) ℤ ((complex n).X a) :=
  Module.Basis.ofRepr (supportedEquivFinsupp _)

theorem simplexBasis_val {n : ℕ} {a : ℤ} (L : simplices n a) :
    (simplexBasis n a L : supported ℤ ℤ (simplices n a)).1 = single L.1 1 := by
  exact supportedEquivFinsupp_symm_single _ L 1

theorem ofChain_toChain {n : ℕ} (x : Total (complex n)) : ofChain n (toChain n x) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of a u =>
    let g : (complex n).X a →ₗ[ℤ] Total (complex n) :=
      ((ofChain n).toAddMonoidHom.comp ((toChain n).comp
        (DirectSum.of (fun k => (complex n).X k) a))).toIntLinearMap
    refine LinearMap.congr_fun ((simplexBasis n a).ext (f₁ := g)
      (f₂ := (DirectSum.of (fun k => (complex n).X k) a).toIntLinearMap) fun L => ?_) u
    show ofChain n (toChain n (DirectSum.of _ a (simplexBasis n a L))) = DirectSum.of _ a _
    rw [toChain_of, simplexBasis_val]
    obtain ⟨K, hK, hlen⟩ := L
    obtain rfl : a = 1 - K.length := by omega
    simp only [ofChain, linearCombination_single, one_smul, dif_pos hK]
    congr 1
    exact Subtype.ext (simplexBasis_val (a := 1 - (K.length : ℤ)) ⟨K, hK, hlen⟩).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem toChain_injective (n : ℕ) : Function.Injective (toChain n) :=
  Function.LeftInverse.injective ofChain_toChain

theorem eps_toChain {n : ℕ} (x : Total (complex n)) : eps (toChain n x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of a u =>
    rw [toChain_of]
    exact (mem_supported' ℤ _).1 (u : supported ℤ ℤ (simplices n a)).2 [] fun h => h.1 rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

theorem total_d_of (C : CochainComplex (ModuleCat.{0} ℤ) ℤ) (a : ℤ) (u : C.X a) :
    Total.d C (DirectSum.of (fun k => C.X k) a u) =
      DirectSum.of (fun k => C.X k) (a + 1) ((C.d a (a + 1)).hom u) :=
  DirectSum.toAddMonoid_of _ _ _

theorem toChain_d {n : ℕ} (x : Total (complex n)) :
    toChain n (Total.d _ x) = reducedBoundary (toChain n x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of a u => rw [total_d_of, toChain_of, toChain_of, complex_d_val rfl]
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### Relabelling and insertion -/

theorem mapL_mem {m n : ℕ} (f : Word m → Word n) {a : ℤ} {u : Chain (Word m)}
    (hu : u ∈ supported ℤ ℤ (simplices m a)) : mapL f u ∈ supported ℤ ℤ (simplices n a) :=
  apply_mem_of_supported (mapL f) (fun L hL => by
    rw [mapL_single]
    exact single_mem_supported ℤ _ ⟨by simpa using hL.1, by simpa using hL.2⟩) hu

theorem reducedBoundary_mapL {α β : Type*} (f : α → β) (u : Chain α) :
    reducedBoundary (mapL f u) = mapL f (reducedBoundary u) := by
  simp [reducedBoundary, boundary_mapL, map_sub]

/-- The relabelling of the inputs, a chain map. -/
noncomputable def relabelHom {m n : ℕ} (e : Fin m ≃ Fin n) : complex m ⟶ complex n where
  f a := ModuleCat.ofHom ((mapL (Word.relabel e)).restrict fun _ hu => mapL_mem _ hu)
  comm' a b h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun u => Subtype.ext ?_)
    show (((complex n).d a b).hom _ : supported ℤ ℤ (simplices n b)).1 =
      mapL (Word.relabel e) (((complex m).d a b).hom u : supported ℤ ℤ (simplices m b)).1
    rw [complex_d_val h, complex_d_val h]
    exact reducedBoundary_mapL _ _

theorem toChain_map {m n : ℕ} (e : Fin m ≃ Fin n) (x : Total (complex m)) :
    toChain n (Total.map (relabelHom e) x) = mapL (Word.relabel e) (toChain m x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of a u =>
    rw [Total.map, DirectSum.map_of, toChain_of, toChain_of]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The insertion at `i` of chains of orderings. -/
noncomputable def insertHom {m k : ℕ} (i : Fin m) :
    Total (complex m) →+ Total (complex k) →+ Total (complex (m + k - 1)) :=
  AddMonoidHom.mk'
    (fun x => (ofChain (m + k - 1)).toAddMonoidHom.comp ((mapL (Word.insert i)).toAddMonoidHom.comp
      ((shuffle (toChain m x)).toAddMonoidHom.comp (toChain k))))
    fun x x' => AddMonoidHom.ext fun y => by simp

theorem toChain_insertHom {m k : ℕ} (i : Fin m) (x : Total (complex m)) (y : Total (complex k)) :
    toChain _ (insertHom i x y) = mapL (Word.insert i) (shuffle (toChain m x) (toChain k y)) :=
  toChain_ofChain_of_eps ((eps_mapL _ _).trans (eps_shuffle _ _))

theorem shuffle_swap_of_mem {m n : ℕ} {a b : ℤ} {u : Chain (Word m)} {v : Chain (Word n)}
    (hu : u ∈ supported ℤ ℤ (simplices m a)) (hv : v ∈ supported ℤ ℤ (simplices n b)) :
    shuffle u v = ((a * b).negOnePow : ℤ) • mapL Prod.swap (shuffle v u) := by
  have h : ∀ K ∈ simplices m a, ∀ L ∈ simplices n b,
      ((shuffle (α := Word m) (β := Word n)) - ((a * b).negOnePow : ℤ) •
        (shuffle (α := Word n) (β := Word m)).flip.compr₂ (mapL Prod.swap)) (single K 1)
        (single L 1) ∈ (⊥ : Submodule ℤ (Chain (Word m × Word n))) := by
    intro K hK L hL
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.compr₂_apply,
      LinearMap.flip_apply, shuffle_single, one_mul, one_smul, Submodule.mem_bot, sub_eq_zero]
    rw [shuffleList_swap L K]
    congr 1
    rw [← Int.coe_negOnePow_natCast]
    congr 1
    obtain rfl : a = 1 - K.length := by have := hK.2; omega
    obtain rfl : b = 1 - L.length := by have := hL.2; omega
    exact (Int.negOnePow_eq_iff _ _).2 ⟨K.length + L.length, by push_cast; ring⟩
  have := apply₂_mem_of_supported _ h hu hv
  simpa [sub_eq_zero] using this

theorem reducedBoundary_shuffle {α β : Type*} (u : Chain α) (v : Chain β) :
    reducedBoundary (shuffle u v) =
      shuffle (reducedBoundary u) v - shuffle (sgn u) (reducedBoundary v) := by
  simp only [reducedBoundary, LinearMap.sub_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, boundary_shuffle, map_add, map_sub, map_zsmul, LinearMap.smul_apply,
    eps_shuffle, eps_single_nil, shuffle_nil_left, shuffle_nil_right, smul_zero, sub_zero]
  simp

theorem sgn_of_mem {n : ℕ} {a : ℤ} {u : Chain (Word n)}
    (hu : u ∈ supported ℤ ℤ (simplices n a)) : sgn u = -((a.negOnePow : ℤ) • u) := by
  have h : ∀ L ∈ simplices n a,
      (sgn + (a.negOnePow : ℤ) • LinearMap.id : Chain (Word n) →ₗ[ℤ] Chain (Word n)) (single L 1) ∈
        (⊥ : Submodule ℤ (Chain (Word n))) := by
    intro L hL
    obtain rfl : a = 1 - L.length := by have := hL.2; omega
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    simp [sub_eq_neg_add, Int.negOnePow_add, Int.negOnePow_neg, Int.coe_negOnePow_natCast]
  have := apply_mem_of_supported _ h hu
  exact eq_neg_of_add_eq_zero_left (by
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, Submodule.mem_bot]
      using this)

theorem shuffle_mem {m n : ℕ} {a b : ℤ} {u : Chain (Word m)} {v : Chain (Word n)}
    (hu : u ∈ supported ℤ ℤ (simplices m a)) (hv : v ∈ supported ℤ ℤ (simplices n b)) :
    shuffle u v ∈ supported ℤ ℤ
      {L : List (Word m × Word n) | L ≠ [] ∧ (L.length : ℤ) + (a + b) = 1} :=
  apply₂_mem_of_supported shuffle (fun K hK L hL => by
    rw [shuffle_single, one_mul, one_smul]
    refine supported_mono (fun J hJ => ?_) (shuffleList_mem K L)
    obtain ⟨hJ₀, hJ⟩ := hJ
    have := hK.2
    have := hL.2
    exact ⟨hJ₀, by omega⟩) hu hv

/-- The unit: the only vertex in arity one. -/
noncomputable def unitElement : (complex 1).X 0 :=
  (⟨single [Word.standard 1] 1, single_mem_supported ℤ _ ⟨by simp, by simp⟩⟩ :
    supported ℤ ℤ (simplices 1 0))

theorem toChain_unit :
    toChain 1 (DirectSum.of (fun k => (complex 1).X k) 0 unitElement) =
      single [Word.standard 1] 1 :=
  toChain_of 0 _

/-- The Barratt–Eccles dg operad. -/
@[reducible] noncomputable def operad : DGOperad.{0} where
  ops := complex
  relabel e := relabelHom e
  relabel_refl n := by
    refine HomologicalComplex.hom_ext _ _ fun a => ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun u => Subtype.ext ?_)
    have h : Word.relabel (Equiv.refl (Fin n)) = fun w => w :=
      funext fun w => Subtype.ext (List.map_id _)
    exact (congrArg (fun f => mapL f _) h).trans (mapL_id _)
  relabel_trans e e' := by
    refine HomologicalComplex.hom_ext _ _ fun a => ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun u => Subtype.ext ?_)
    have h : Word.relabel (e.trans e') = Word.relabel e' ∘ Word.relabel e :=
      funext fun w => Subtype.ext (List.map_map (f := e) (g := e') (l := w.1)).symm
    exact (congrArg (fun f => mapL f _) h).trans (mapL_mapL _ _ _).symm
  comp i := insertHom i
  comp_of {m k} i a b x y := by
    have hmem : mapL (Word.insert i) (shuffle (toChain m (DirectSum.of _ a x))
        (toChain k (DirectSum.of _ b y))) ∈ supported ℤ ℤ (simplices (m + k - 1) (a + b)) := by
      refine apply_mem_of_supported (mapL (Word.insert i)) (fun L hL => ?_)
        (shuffle_mem (a := a) (b := b) (by rw [toChain_of]; exact Subtype.prop _)
          (by rw [toChain_of]; exact Subtype.prop _))
      rw [mapL_single]
      exact single_mem_supported ℤ _ ⟨by simpa using hL.1, by simpa using hL.2⟩
    let z : (complex (m + k - 1)).X (a + b) :=
      (⟨_, hmem⟩ : supported ℤ ℤ (simplices (m + k - 1) (a + b)))
    exact ⟨z, toChain_injective _ ((toChain_insertHom i _ _).trans (toChain_of (a + b) z).symm)⟩
  d_comp {m k} i a x y := by
    refine toChain_injective _ ?_
    simp only [toChain_d, map_add, map_zsmul, toChain_insertHom, reducedBoundary_mapL,
      reducedBoundary_shuffle]
    rw [sgn_of_mem (a := a) (by rw [toChain_of]; exact Subtype.prop _)]
    simp
  unit := unitElement
  d_unit := Subtype.ext <| (complex_d_val (by omega) _).trans <| by
    show reducedBoundary (single [Word.standard 1] (1 : ℤ)) = 0
    simp [reducedBoundary, boundaryList]
  unit_comp {k} x := by
    refine toChain_injective _ ?_
    rw [toChain_insertHom, toChain_map, toChain_unit, shuffle_single_left, eps_toChain,
      zero_smul, sub_zero, mapL_mapL]
    exact congrArg (fun f => mapL f _) (funext Word.insert_standard_left)
  comp_unit {m} i x := by
    refine toChain_injective _ ?_
    rw [toChain_insertHom, toChain_map, toChain_unit, shuffle_single_right, eps_toChain,
      zero_smul, sub_zero, mapL_mapL]
    exact congrArg (fun f => mapL f _) (funext (Word.insert_standard_right i))
  comp_assoc {m k l} i j x y z := by
    refine toChain_injective _ ?_
    simp only [toChain_map, toChain_insertHom]
    conv_lhs => rw [← mapL_id (toChain l z), shuffle_mapL]
    conv_rhs => rw [← mapL_id (toChain m x), shuffle_mapL, ← shuffle_assoc]
    simp only [mapL_mapL]
    exact congrArg (fun f => mapL f _) (funext fun ⟨⟨w, v⟩, u⟩ => Word.insert_assoc i j w v u)
  comp_comm {m k l} i i' hii' x b c y z := by
    refine toChain_injective _ ?_
    simp only [map_zsmul, toChain_map, toChain_insertHom, toChain_of]
    have hswap := shuffle_swap_of_mem (y : supported ℤ ℤ (simplices k b)).2
      (z : supported ℤ ℤ (simplices l c)).2
    conv_lhs => rw [← mapL_id ((z : supported ℤ ℤ (simplices l c)).1), shuffle_mapL]
    conv_rhs => rw [← mapL_id ((y : supported ℤ ℤ (simplices k b)).1), shuffle_mapL]
    have h : ∀ U : Chain (Word m), shuffle (shuffle U (y : supported ℤ ℤ (simplices k b)).1)
        (z : supported ℤ ℤ (simplices l c)).1 = ((b * c).negOnePow : ℤ) •
          mapL (fun q : (Word m × Word l) × Word k => ((q.1.1, q.2), q.1.2))
            (shuffle (shuffle U (z : supported ℤ ℤ (simplices l c)).1)
              (y : supported ℤ ℤ (simplices k b)).1) := by
      intro U
      have e (α β γ : Type) (w : Chain α) (v : Chain β) (u : Chain γ) :
          shuffle (shuffle w v) u =
            mapL (Equiv.prodAssoc α β γ).symm (shuffle w (shuffle v u)) := by
        rw [← shuffle_assoc, mapL_mapL]
        exact (mapL_id _).symm.trans (congrArg (fun f => mapL f _) (funext fun _ => rfl))
      have e' := shuffle_mapL (fun w : Word m => w) (Prod.swap : Word l × Word k → _) U
      rw [mapL_id] at e'
      rw [e, hswap, map_zsmul, e', map_zsmul, mapL_mapL, e, mapL_mapL]
      rfl
    rw [h]
    simp only [map_zsmul, mapL_mapL]
    exact congrArg (fun f => ((b * c).negOnePow : ℤ) • mapL f _)
      (funext fun ⟨⟨w, u⟩, v⟩ => Word.insert_comm i i' hii' w v u)
  relabel_comp {m k} i σ τ e he x y := by
    refine toChain_injective _ ?_
    simp only [toChain_map, toChain_insertHom, shuffle_mapL, mapL_mapL]
    exact congrArg (fun f => mapL f _)
      (funext fun ⟨w, v⟩ => Word.insert_relabel i σ τ e he w v)

/-! ### It is an E∞ operad -/

theorem toChain_mem {n : ℕ} {a : ℤ} (u : (complex n).X a) :
    toChain n (DirectSum.of (fun k => (complex n).X k) a u) ∈
      supported ℤ ℤ (simplices n a) := by
  rw [toChain_of]
  exact Subtype.prop _

/-- The augmentation: the number of vertices, counted with coefficients. -/
noncomputable def augmentation : operad.Augmentation where
  aug n := (eps ∘ₗ boundary).toAddMonoidHom.comp (toChain n)
  aug_of_ne {n} a ha x := by
    show eps (boundary (toChain n _)) = 0
    refine (Submodule.mem_bot ℤ).1 (apply_mem_of_supported (eps ∘ₗ boundary) (fun L hL => ?_)
      (toChain_mem x))
    rw [Submodule.mem_bot, LinearMap.comp_apply, boundary_single, one_smul]
    refine (mem_supported' ℤ _).1 (boundaryList_mem L) [] fun h => ha ?_
    have := hL.2
    simp only [Set.mem_ofPred_eq, List.length_nil] at h
    omega
  aug_d {n} x := by
    show eps (boundary (toChain n (Total.d (complex n) x))) = 0
    rw [toChain_d]
    simp [reducedBoundary, boundary_boundary, boundaryList]
  aug_relabel {n} σ x := by
    show eps (boundary (toChain n (Total.map (relabelHom σ) x))) = eps (boundary (toChain n x))
    rw [toChain_map, boundary_mapL, eps_mapL]
  aug_unit := by
    show eps (boundary (toChain 1 _)) = 1
    rw [show operad.unit = unitElement from rfl, toChain_unit]
    simp [boundaryList]
  aug_comp {m k} i x y := by
    show eps (boundary (toChain _ (insertHom i x y))) =
      eps (boundary (toChain m x)) * eps (boundary (toChain k y))
    rw [toChain_insertHom, boundary_mapL, eps_mapL, boundary_shuffle]
    simp [eps_shuffle]
  aug_surj n := by
    refine ⟨(⟨single [Word.standard n] 1, single_mem_supported ℤ _ ⟨by simp, by simp⟩⟩ :
      supported ℤ ℤ (simplices n 0)), ?_, ?_⟩
    · refine Subtype.ext ((complex_d_val (by omega) _).trans ?_)
      show reducedBoundary (single [Word.standard n] (1 : ℤ)) = 0
      simp [reducedBoundary, boundaryList]
    · refine (congrArg (fun u => eps (boundary u)) (toChain_of (n := n) 0 _)).trans ?_
      simp [boundaryList]
  exact {n} a x hx hε := by
    let x' : supported ℤ ℤ (simplices n a) := x
    have hu := x'.2
    generalize hu' : x'.1 = u at hu
    have hred : reducedBoundary u = 0 := by
      rw [← hu']
      exact (complex_d_val rfl x).symm.trans (congrArg Subtype.val hx)
    have hε' : eps (boundary u) = 0 := by
      rw [← hu']
      exact (congrArg (fun v => eps (boundary v)) (toChain_of a x).symm).trans hε
    have hbd : boundary u = 0 := by simpa [reducedBoundary, hε'] using hred
    refine ⟨(⟨consL (Word.standard n) u, apply_mem_of_supported (consL (Word.standard n))
      (fun L hL => ?_) hu⟩ : supported ℤ ℤ (simplices n (a - 1))), Subtype.ext ?_⟩
    · rw [consL_single]
      refine single_mem_supported ℤ _ ⟨by simp, ?_⟩
      have := hL.2
      simp only [List.length_cons]
      omega
    · refine (complex_d_val (by omega) _).trans ?_
      show reducedBoundary (consL (Word.standard n) u) = x'.1
      rw [hu']
      have h0 : eps u = 0 := (mem_supported' ℤ _).1 hu [] fun h => h.1 rfl
      simp [reducedBoundary, hbd, h0]

/-- Relabellings permute the simplices freely. -/
theorem isSigmaFree : operad.IsSigmaFree := by
  intro n a
  refine ⟨simplices n a, fun σ L => ⟨L.1.map (Word.relabel σ),
    by simpa using L.2.1, by simpa using L.2.2⟩, simplexBasis n a, fun σ L h => ?_, fun σ L => ?_⟩
  · obtain ⟨w, K, hK⟩ := List.exists_cons_of_ne_nil L.2.1
    have h' : L.1.map (Word.relabel σ) = L.1 := congrArg Subtype.val h
    rw [hK, List.map_cons] at h'
    have hw : w.1.map σ = w.1.map id := by
      rw [List.map_id]
      exact congrArg Subtype.val (List.cons.inj h').1
    exact Equiv.ext fun j => List.map_inj_left.1 hw j (w.2.2 j)
  · refine Subtype.ext ?_
    show mapL (Word.relabel σ) (simplexBasis n a L : supported ℤ ℤ (simplices n a)).1 = _
    rw [simplexBasis_val, simplexBasis_val, mapL_single]

/-- The Barratt–Eccles dg operad is an E∞ operad. -/
theorem isEInfinity : operad.IsEInfinity := by
  refine ⟨isSigmaFree, fun n a ha => ?_, ⟨augmentation⟩⟩
  have h : simplices n a = ∅ := Set.eq_empty_iff_forall_notMem.2 fun L hL => by
    have := List.length_pos_iff.2 hL.1
    have := hL.2
    omega
  show Subsingleton (supported ℤ ℤ (simplices n a))
  rw [h, supported_empty]
  infer_instance

end BarrattEccles
