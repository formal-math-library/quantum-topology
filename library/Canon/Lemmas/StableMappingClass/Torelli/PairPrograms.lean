/-
Programs over a list of tabled automorphisms and their inverses.
-/
import Canon.Lemmas.StableMappingClass.Torelli.Certificate

/-!
# Programs with inverses

From a list of automorphisms `as` with tables for them and their inverses we form the list in
which `2 i` is the place of the `i`-th and `2 i + 1` that of its inverse.  So the inverse of a
program is the program of `invWord`.  The tables of a list of programs are computed once and
represent their products.

## Main results

* `StableMappingClass.WordTable.program_invWord`: the inverse of a program.
* `StableMappingClass.WordTable.represents_getD_map`: the computed tables represent the products.
-/

open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.WordTable

variable {G : Type*} [Group G]

/-- Each automorphism followed by its inverse. -/
def withInverses (as : List (MulAut G)) : List (MulAut G) := as.flatMap fun φ => [φ, φ⁻¹]

/-- Each table followed by that of the inverse. -/
def withInverseTables (ps : List (List (List ℕ) × List (List ℕ))) : List (List (List ℕ)) :=
  ps.flatMap fun p => [p.1, p.2]

/-- The opposite place holds the inverse. -/
theorem withInverses_getD_flip :
    ∀ (as : List (MulAut G)) (i : ℕ),
      (withInverses as).getD (flip i) 1 = ((withInverses as).getD i 1)⁻¹
  | [], i => by simp [withInverses]
  | φ :: as, 0 => by simp [withInverses, flip]
  | φ :: as, 1 => by simp [withInverses, flip]
  | φ :: as, i + 2 => by
    have h : flip (i + 2) = flip i + 2 := by
      unfold flip
      rw [Nat.add_mod_right]
      split_ifs <;> omega
    rw [h]
    simpa [withInverses] using withInverses_getD_flip as i

/-- The inverse of a program. -/
theorem program_invWord (as : List (MulAut G)) (l : List ℕ) :
    program (withInverses as) (invWord l) = (program (withInverses as) l)⁻¹ := by
  induction l with
  | nil => exact inv_one.symm
  | cons i l ih =>
    rw [show invWord (i :: l) = invWord l ++ [flip i] by simp [invWord], program_append, ih]
    simp only [program, withInverses_getD_flip, mul_one, mul_inv_rev]

variable {k g : ℕ}

/-- The tables in `ps` are those of the automorphisms in `as` and of their inverses. -/
abbrev Tabled (k : ℕ) (ps : List (List (List ℕ) × List (List ℕ)))
    (as : List (MulAut (FreeGroup (Fin k ⊕ Fin k)))) : Prop :=
  List.Forall₂ (fun p φ => Represents (gen k) p.1 φ.toMonoidHom ∧
    Represents (gen k) p.2 φ⁻¹.toMonoidHom) ps as

/-- Joined lists stay tabled. -/
theorem Tabled.append {ps qs : List (List (List ℕ) × List (List ℕ))}
    {as bs : List (MulAut (FreeGroup (Fin k ⊕ Fin k)))} (h : Tabled k ps as)
    (h' : Tabled k qs bs) : Tabled k (ps ++ qs) (as ++ bs) :=
  List.rel_append h h'

/-- The doubled tables represent the doubled automorphisms. -/
theorem Tabled.forall₂_withInverses {ps : List (List (List ℕ) × List (List ℕ))}
    {as : List (MulAut (FreeGroup (Fin k ⊕ Fin k)))} (h : Tabled k ps as) :
    List.Forall₂ (fun t φ => Represents (gen k) t φ.toMonoidHom) (withInverseTables ps)
      (withInverses as) := by
  induction h with
  | nil => exact .nil
  | cons hp _ ih => exact .cons hp.1 (.cons hp.2 ih)

/-- The tables of the extensions along `T`. -/
def extPairs (T : Fin k ↪o Fin g) (ps : List (List (List ℕ) × List (List ℕ))) :
    List (List (List ℕ) × List (List ℕ)) :=
  ps.map fun p => (extTable T p.1, extTable T p.2)

/-- Extension keeps lists tabled. -/
theorem Tabled.ext (T : Fin k ↪o Fin g) {ps : List (List (List ℕ) × List (List ℕ))}
    {as : List (MulAut (FreeGroup (Fin k ⊕ Fin k)))} (h : Tabled k ps as) :
    Tabled g (extPairs T ps) (as.map (Handles.ext T)) := by
  induction h with
  | nil => exact .nil
  | cons hp _ ih =>
    refine .cons ⟨represents_extTable T hp.1, ?_⟩ ih
    rw [← map_inv]
    exact represents_extTable T hp.2

/-- Pairs of tables are tabled. -/
theorem tabled_tablePairs (l : List (TablePair k)) :
    Tabled k (l.map fun P => (P.images, P.preimages)) (l.map TablePair.aut) := by
  induction l with
  | nil => exact .nil
  | cons P l ih => exact .cons ⟨P.represents, P.represents_inv⟩ ih

/-- An entry of the table list of a list of programs. -/
theorem represents_getD_map {as : List (MulAut (FreeGroup (Fin k ⊕ Fin k)))}
    {ps : List (List (List ℕ) × List (List ℕ))} (h : Tabled k ps as) {es : List (List ℕ)}
    {et : List (List (List ℕ))}
    (he : es.map (programTable (2 * k) (withInverseTables ps)) = et) (i : ℕ) :
    Represents (gen k) (et.getD i (idTable (2 * k)))
      (program (withInverses as) (es.getD i [])).toMonoidHom := by
  have hr := represents_programTable (x := gen k) (fun _ hi => gen_eq_one hi)
    (represents_getD h.forall₂_withInverses) (es.getD i [])
  rw [← he, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getD_eq_getElem?_getD] at hr ⊢
  cases hi : es[i]? with
  | none =>
    rw [hi] at hr
    exact hr
  | some e =>
    rw [hi] at hr
    exact hr

end StableMappingClass.WordTable
