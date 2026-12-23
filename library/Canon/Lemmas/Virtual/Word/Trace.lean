/-
Functions of closed virtual braids on the classes of words.
-/
import Canon.Lemmas.Virtual.Word.Monoid

/-!
# Traces on the classes of virtual braid words

A function of words of virtual braids that does not change under the moves of virtual letters,
rotation and virtual stabilisation gives a function on the classes `BraidWord.Class n` with the
properties of a Markov trace.

## Main definitions and results

* `Virtual.BraidWord.IsClosureInvariant`: the functions of closed virtual braids.
* `Virtual.BraidWord.liftHom`: one more strand, for classes.
* `Virtual.BraidWord.IsTrace`: the functions on the classes with the properties of a Markov trace.
* `Virtual.BraidWord.IsClosureInvariant.exists_isTrace`: the first kind gives the second.
-/

open Braid BraidGroup MarkedWord

namespace Virtual.BraidWord

variable {n : ℕ}

/-! ### One more strand -/

/-- The extension of a permutation by a fixed last slot on the old slots. -/
theorem upPerm_castSucc (p : Equiv.Perm (Fin n)) (x : Fin n) :
    upPerm p x.castSucc = (p x).castSucc :=
  Equiv.Perm.viaFintypeEmbedding_apply_image p Fin.castSuccEmb x

/-- The extension of a permutation fixes the new slot. -/
theorem upPerm_last (p : Equiv.Perm (Fin n)) : upPerm p (Fin.last n) = Fin.last n := by
  apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
  rintro ⟨x, hx⟩
  exact Fin.castSucc_ne_last x hx

/-- A permutation that fixes the last slot is an extension. -/
theorem exists_upPerm_eq (g : Equiv.Perm (Fin (n + 1))) (h : g (Fin.last n) = Fin.last n) :
    ∃ p : Equiv.Perm (Fin n), upPerm p = g := by
  have h1 : ∀ x : Fin n, g x.castSucc ≠ Fin.last n := fun x hx =>
    Fin.castSucc_ne_last x (g.injective (hx.trans h.symm))
  have h2 : ∀ x : Fin n, g.symm x.castSucc ≠ Fin.last n := fun x hx =>
    Fin.castSucc_ne_last x (by rw [← h, ← hx, Equiv.apply_symm_apply])
  refine ⟨⟨fun x => (g x.castSucc).castPred (h1 x), fun x => (g.symm x.castSucc).castPred (h2 x),
    fun x => ?_, fun x => ?_⟩, Equiv.ext fun x => ?_⟩
  · simp
  · simp
  · induction x using Fin.lastCases with
    | last => rw [upPerm_last, h]
    | cast x => rw [upPerm_castSucc]; simp

/-- Adding a strand keeps the relations. -/
theorem Rel.lift {a b : BraidWord n} (h : Rel n a b) : Rel (n + 1) a.lift b.lift := by
  cases h with
  | cancel i => exact Rel.cancel _
  | far i j x y h => exact Rel.far _ _ x y h
  | slide i j x h => exact Rel.slide _ _ x h

/-- Adding a strand is compatible with the relations. -/
theorem exists_liftHom (n : ℕ) :
    ∃ ι : Class n →* Class (n + 1), ∀ w : BraidWord n, ι (mk w) = mk w.lift := by
  let f : FreeMonoid (Fin (n - 1) × Option Bool) →* Class (n + 1) :=
    (relCon (n + 1)).mk'.comp
      (FreeMonoid.map fun a => (⟨a.1.val, by have := a.1.isLt; omega⟩, a.2))
  have hf : ∀ a, f a = mk (BraidWord.lift (FreeMonoid.toList a)) := fun a => rfl
  have H : relCon n ≤ Con.ker f := by
    refine Con.conGen_le.2 fun a b hab => ?_
    rw [Con.ker_rel, hf, hf]
    exact mk_eq_of_rel hab.lift
  exact ⟨(relCon n).lift f H, fun w => (Con.lift_mk' H _).trans (hf _)⟩

/-- The homomorphism of the classes induced by adding a strand. -/
noncomputable def liftHom (n : ℕ) : Class n →* Class (n + 1) :=
  Classical.choose (exists_liftHom n)

/-- Adding a strand sends the class of a word to the class of the lifted word. -/
theorem liftHom_mk (w : BraidWord n) : liftHom n (mk w) = mk w.lift :=
  Classical.choose_spec (exists_liftHom n) w

/-- Adding a strand sends the class of a permutation to the class of its extension. -/
theorem liftHom_permHom (g : Equiv.Perm (Fin n)) :
    liftHom n (permHom n g : Class n) = permHom (n + 1) (upPerm g) := by
  let upHom : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) :=
    { toFun := upPerm
      map_one' := upPerm_one
      map_mul' := upPerm_mul }
  have key : (liftHom n).comp ((Units.coeHom (Class n)).comp (permHom n)) =
      (Units.coeHom (Class (n + 1))).comp ((permHom (n + 1)).comp upHom) := by
    refine permHom_ext fun i => ?_
    change liftHom n (permHom n (adjSwap n i) : Class n) =
      permHom (n + 1) (upPerm (adjSwap n i))
    rw [permHom_adjSwap, liftHom_mk, upPerm_adjSwap, permHom_adjSwap]
    rfl
  exact DFunLike.congr_fun key g

/-- Adding a strand sends the contact of two slots to the contact of the same two slots. -/
theorem liftHom_contact (b : Bool) (x y : Fin n) :
    liftHom n (contact b x y) = contact b x.castSucc y.castSucc := by
  have key : ∀ {m : ℕ} (g : Equiv.Perm (Fin m)) (i : Fin (m - 1)),
      contact b (g (left i)) (g (right i)) =
        permHom m g * mk [(i, some b)] * permHom m (adjSwap m i) * ↑(permHom m g)⁻¹ := by
    intro m g i
    rw [mk_some, mul_assoc _ _ (permHom m (adjSwap m i) : Class m), mul_assoc (contact b _ _),
      permHom_adjSwap_mul_self, mul_one, permHom_mul_contact, mul_assoc, Units.mul_inv, mul_one]
  rcases eq_or_ne x y with rfl | hxy
  · rw [contact_self, contact_self, map_one]
  have hn : 2 ≤ n := by
    by_contra hn
    exact hxy (Fin.ext (by have := x.isLt; have := y.isLt; omega))
  obtain ⟨g, rfl, rfl, -⟩ := exists_perm_apply_eq_and_fixes
    (x := left (⟨0, by omega⟩ : Fin (n - 1))) (y := right ⟨0, by omega⟩)
    (by rw [Ne, Fin.ext_iff]; simp [left, right]) hxy
  have h := key (upPerm g) (⟨0, by omega⟩ : Fin (n + 1 - 1))
  rw [key g, map_mul, map_mul, map_mul, liftHom_permHom, liftHom_permHom, liftHom_mk, ← map_inv,
    liftHom_permHom, upPerm_adjSwap]
  have e : upPerm g⁻¹ = (upPerm g)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← upPerm_mul, inv_mul_cancel, upPerm_one]
  rw [e, map_inv, ← upPerm_castSucc, ← upPerm_castSucc]
  exact h.symm

/-! ### Functions of closed virtual braids -/

/-- The function `F` of words of virtual braids does not change under rotation of a word, the
relations of virtual letters at the end of a word, and the stabilisation by a virtual letter. -/
structure IsClosureInvariant {α : Type*} (F : ∀ n, BraidWord n → α) : Prop where
  rotate : ∀ {n : ℕ} (a : Fin (n - 1) × Option Bool) (w : BraidWord n),
    F n (a :: w) = F n (w ++ [a])
  rel : ∀ {n : ℕ} (w : BraidWord n) {x y : BraidWord n}, Rel n x y → F n (w ++ x) = F n (w ++ y)
  stabilise : ∀ {n : ℕ} (w : BraidWord n) (i : Fin (n + 1 - 1)), i.val + 1 = n →
    F (n + 1) (w.lift ++ [(i, none)]) = F n w

/-- The function `f` on the classes of words of virtual braids has the properties of a Markov
trace, with the virtual letters as stabilising letters. -/
structure IsTrace {α : Type*} (f : ∀ n, Class n → α) : Prop where
  comm : ∀ {n : ℕ} (x y : Class n), f n (x * y) = f n (y * x)
  stabilise : ∀ {n : ℕ} (x : Class n) (i : Fin (n + 1 - 1)), i.val + 1 = n →
    f (n + 1) (liftHom n x * mk [(i, none)]) = f n x

variable {α : Type*}

/-- A function of closed virtual braids is a trace on the classes of words. -/
theorem IsClosureInvariant.exists_isTrace {F : ∀ n, BraidWord n → α} (hF : IsClosureInvariant F) :
    ∃ f : ∀ n, Class n → α, IsTrace f ∧ ∀ n w, f n (BraidWord.mk w) = F n w := by
  have hcomm : ∀ {n : ℕ} (u v : BraidWord n), F n (u ++ v) = F n (v ++ u) := by
    intro n u
    induction u with
    | nil => intro v; simp
    | cons a u ih =>
      intro v
      rw [List.cons_append, hF.rotate, List.append_assoc, ih, List.append_assoc]
      rfl
  have hmk : ∀ {n : ℕ} {x y : FreeMonoid (Fin (n - 1) × Option Bool)}, relCon n x y →
      ∀ u : BraidWord n, F n (u ++ FreeMonoid.toList x) = F n (u ++ FreeMonoid.toList y) := by
    intro n x y h
    induction h with
    | of x y h => exact fun u => hF.rel u h
    | refl x => exact fun _ => rfl
    | symm _ ih => exact fun u => (ih u).symm
    | trans _ _ ih₁ ih₂ => exact fun u => (ih₁ u).trans (ih₂ u)
    | @mul x y z t _ _ ih₁ ih₂ =>
      intro u
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul]
      generalize FreeMonoid.toList x = x at *
      generalize FreeMonoid.toList y = y at *
      generalize FreeMonoid.toList z = z at *
      generalize FreeMonoid.toList t = t at *
      calc F n (u ++ (x ++ z)) = F n (u ++ x ++ t) := by rw [← ih₂, List.append_assoc]
        _ = F n (t ++ u ++ y) := by rw [hcomm, ← List.append_assoc, ih₁]
        _ = F n (u ++ (y ++ t)) := by rw [List.append_assoc, hcomm, List.append_assoc]
  refine ⟨fun n => Quotient.lift (fun x => F n (FreeMonoid.toList x)) fun x y h => hmk h [],
    ⟨?_, ?_⟩, fun n w => rfl⟩
  · intro n x y
    obtain ⟨u, rfl⟩ := mk_surjective x
    obtain ⟨v, rfl⟩ := mk_surjective y
    exact hcomm u v
  · intro n x i hi
    obtain ⟨w, rfl⟩ := mk_surjective x
    rw [liftHom_mk]
    exact hF.stabilise w i hi

end Virtual.BraidWord
