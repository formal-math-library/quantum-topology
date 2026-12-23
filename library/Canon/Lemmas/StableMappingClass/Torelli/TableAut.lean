/-
Automorphisms given by a pair of inverse word tables.
-/
import Canon.Lemmas.StableMappingClass.Torelli.WordTable

/-!
# Automorphisms given by tables

Two tables of words that undo each other define an automorphism of the free group; it fixes the
surface word when substitution into the word gives the word back.

## Main definitions

* `StableMappingClass.WordTable.TablePair k`: two tables that undo each other.
* `StableMappingClass.WordTable.TablePair.aut`: their automorphism.
-/

open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.WordTable

/-- Two tables that undo each other in rank `2 k`. -/
structure TablePair (k : ℕ) where
  /-- The images of the generators. -/
  images : List (List ℕ)
  /-- The images of the generators under the inverse. -/
  preimages : List (List ℕ)
  length_images : images.length ≤ 2 * k
  length_preimages : preimages.length ≤ 2 * k
  images_preimages : comp images preimages = idTable (2 * k)
  preimages_images : comp preimages images = idTable (2 * k)

variable {k : ℕ}

/-- The endomorphism of a table. -/
def tableHom (k : ℕ) (t : List (List ℕ)) :
    FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin k ⊕ Fin k) :=
  FreeGroup.lift fun y => eval (gen k) (t.getD (index k y) [])

/-- A table represents its endomorphism. -/
theorem represents_tableHom {t : List (List ℕ)} (h : t.length ≤ 2 * k) :
    Represents (gen k) t (tableHom k t) :=
  represents_of_forall h fun y => by simp [tableHom]

/-- Tables that undo each other give inverse endomorphisms. -/
theorem tableHom_comp {t s : List (List ℕ)} (ht : t.length ≤ 2 * k) (hs : s.length ≤ 2 * k)
    (h : comp t s = idTable (2 * k)) : (tableHom k t).comp (tableHom k s) = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ fun y => ?_
  have e := ((represents_tableHom ht).comp (represents_tableHom hs)) (index k y)
  rw [h, gen_index] at e
  rw [e]
  exact (represents_idTable (x := gen k) (fun _ hi => gen_eq_one hi) (index k y)).symm.trans
    (gen_index y)

/-- The automorphism of a pair of tables. -/
def TablePair.aut (P : TablePair k) : MulAut (FreeGroup (Fin k ⊕ Fin k)) :=
  (tableHom k P.images).toMulEquiv (tableHom k P.preimages)
    (tableHom_comp P.length_preimages P.length_images P.preimages_images)
    (tableHom_comp P.length_images P.length_preimages P.images_preimages)

/-- The table represents the automorphism. -/
theorem TablePair.represents (P : TablePair k) :
    Represents (gen k) P.images P.aut.toMonoidHom :=
  represents_tableHom P.length_images

/-- The second table represents the inverse. -/
theorem TablePair.represents_inv (P : TablePair k) :
    Represents (gen k) P.preimages P.aut⁻¹.toMonoidHom :=
  represents_tableHom P.length_preimages

/-- The surface word as a list of letters. -/
def surfaceWord (k : ℕ) : List ℕ := ((List.finRange k).map (commWord k)).flatten

/-- The list of letters is the surface word. -/
theorem eval_surfaceWord : eval (gen k) (surfaceWord k) = surfaceRelator k := by
  have h : ∀ l : List (Fin k), eval (gen k) (l.map (commWord k)).flatten =
      (l.map Handles.comm).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons, List.flatten_cons, List.prod_cons, ← ih]
      rw [← eval_commWord]
      simp [eval, List.map_append, List.prod_append]
  rw [surfaceWord, h, surfaceRelator, List.ofFn_eq_map]
  rfl

/-- A table that fixes the list of the surface word gives an automorphism fixing the word. -/
theorem mem_wordStabilizer_of_subst {t : List (List ℕ)}
    {φ : MulAut (FreeGroup (Fin k ⊕ Fin k))} (h : Represents (gen k) t φ.toMonoidHom)
    (he : subst t (surfaceWord k) = surfaceWord k) : φ ∈ wordStabilizer k := by
  rw [MulAction.mem_stabilizer_iff, MulAut.smul_def]
  have e := h.eval_subst (surfaceWord k)
  rw [he, eval_surfaceWord] at e
  exact e.symm

/-- The automorphism of a pair fixes the word if its table does. -/
theorem TablePair.aut_mem (P : TablePair k)
    (h : subst P.images (surfaceWord k) = surfaceWord k) : P.aut ∈ wordStabilizer k :=
  mem_wordStabilizer_of_subst P.represents h

end StableMappingClass.WordTable
