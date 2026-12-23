/-
Restriction of a Cartan datum to a set of letters: the radical of the form and the Serre
submodule.
-/
import Canon.Lemmas.QuantumGroup.Reducibility.Words
import Canon.Lemmas.QuantumGroup.Triangular.Quotient
import Canon.Lemmas.QuantumGroup.TriangularDecomposition
import Canon.QuantumGroup.RootLattice
import Canon.Lemmas.QuantumGroup.GabberKac.Defs
import Canon.Lemmas.QuantumGroup.GabberKac

/-!
# Restriction of a Cartan datum to a set of letters

A combination of words involves finitely many letters.  This file reduces the inclusion of the
radical of Lusztig's form in the Serre submodule, for an arbitrary index set and an arbitrary
lattice datum, to the case of a finite index set and the root lattice.

The restricted Cartan datum `CartanDatum.comap` and its lattice datum `LatticeDatum.comap` are
defined in `Canon.Lemmas.QuantumGroup.GabberKac.Defs`.

* `QuantumGroup.Words.serreSub_serreDatum_eq`: the Serre submodule of the span of all words does
  not depend on the lattice datum.
* `QuantumGroup.Words.form_mapLetters`: the form of the restricted datum is the restriction of
  the form.
* `QuantumGroup.Words.radical_le_serreSub_of_forall_fintype`: if the radical lies in the Serre
  submodule for every Cartan datum on a finite index set (with its root lattice), then it does
  so for every Cartan datum and every lattice datum.
* `QuantumGroup.Words.radical_le_serreSub`: for `q` not a root of unity, the radical of the form
  lies in the Serre submodule, for every index set and every lattice datum (from the theorem
  for finite index sets, `Words.radical_eq_serreSub_of_fintype`).
-/

open Finsupp

namespace QuantumGroup

open Triangular

namespace Words

section SerreSub

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)

/-- The Serre submodule does not depend on the lattice datum: its generators only involve the
scalars `q ^ (i · j)` and the exponents `1 - a i j`. -/
theorem serreSub_serreDatum_eq {Λ' : Type*} [AddCommGroup Λ'] (R' : LatticeDatum C Λ') :
    serreSub (Uq.serreDatum k q R) k = serreSub (Uq.serreDatum k q R') k := by
  unfold serreSub
  congr 1
  ext x
  constructor
  · rintro ⟨i, j, hij, w, y, rfl⟩
    exact ⟨i, j, hij, w, y, by rw [Uq.serreDatum_serre hij, Uq.serreDatum_serre hij]⟩
  · rintro ⟨i, j, hij, w, y, rfl⟩
    exact ⟨i, j, hij, w, y, by rw [Uq.serreDatum_serre hij, Uq.serreDatum_serre hij]⟩

end SerreSub

section MapLetters

variable {I J : Type*} (k : Type*) [Field k] (ι : J → I)

/-- The linear map on spans of words that renames every letter along `ι`. -/
noncomputable def mapLetters : (List J →₀ k) →ₗ[k] (List I →₀ k) :=
  lmapDomain k k (List.map ι)

variable {k}

/-- The renaming of the letters on a word. -/
@[simp]
theorem mapLetters_single (w : List J) (c : k) :
    mapLetters k ι (single w c) = single (w.map ι) c := by
  simp [mapLetters]

/-- The renaming of the letters commutes with left multiplication by a letter. -/
theorem mapLetters_consL (j : J) (x : List J →₀ k) :
    mapLetters k ι (consL j x) = consL (ι j) (mapLetters k ι x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single w c => simp

/-- The renaming of the letters does not change the coefficient of the empty word. -/
theorem mapLetters_apply_nil (x : List J →₀ k) : mapLetters k ι x [] = x [] := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply]
  | single w c =>
    rw [mapLetters_single]
    cases w with
    | nil => simp
    | cons j w => simp

/-- A combination of words whose letters lie in a set `s` comes from a combination of words in
the letters of `s`. -/
theorem exists_mapLetters_eq (x : List I →₀ k) (s : Set I)
    (hs : ∀ w ∈ x.support, ∀ i ∈ w, i ∈ s) :
    ∃ x' : List s →₀ k, mapLetters k (Subtype.val : s → I) x' = x := by
  have h : x ∈ LinearMap.range (mapLetters k (Subtype.val : s → I)) := by
    rw [← Finsupp.sum_single x]
    refine Submodule.sum_mem _ fun w hw => ?_
    refine ⟨single (w.attachWith (· ∈ s) (hs w hw)) (x w), ?_⟩
    rw [mapLetters_single, List.attachWith_map_subtype_val]
  exact h

end MapLetters

section Form

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {k : Type*} [Field k] (q : kˣ)
  (C : CartanDatum I) {ι : J → I} (hι : Function.Injective ι)

/-- The values of the skew derivation `_i r` on a renamed word. -/
theorem derLWord_map (i : J) (w : List J) :
    derLWord q C (ι i) (w.map ι) = mapLetters k ι (derLWord q (C.comap ι hι) i w) := by
  induction w with
  | nil => simp [derLWord]
  | cons j w ih =>
    rw [List.map_cons, derLWord, derLWord, ih, map_add, map_smul, mapLetters_consL]
    congr 1
    by_cases hji : j = i
    · subst hji
      simp
    · rw [if_neg hji, if_neg fun h => hji (hι h), map_zero]

/-- The skew derivation `_i r` commutes with the renaming of the letters. -/
theorem derL_mapLetters (i : J) (x : List J →₀ k) :
    derL q C (ι i) (mapLetters k ι x) = mapLetters k ι (derL q (C.comap ι hι) i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single w c =>
    rw [mapLetters_single, derL_single, derL_single, derLWord_map q C hι, map_smul]

/-- The functional `(w, ·)` of a renamed word on a renamed element. -/
theorem formWord_map (w : List J) (y : List J →₀ k) :
    formWord q C (w.map ι) (mapLetters k ι y) = formWord q (C.comap ι hι) w y := by
  induction w generalizing y with
  | nil => simp [formWord, mapLetters_apply_nil]
  | cons i w ih =>
    rw [List.map_cons, formWord, formWord, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, derL_mapLetters q C hι, ih]
    rfl

/-- The form of the restricted Cartan datum is the restriction of the form. -/
theorem form_mapLetters (x y : List J →₀ k) :
    form q C (mapLetters k ι x) (mapLetters k ι y) = form q (C.comap ι hι) x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    rw [map_add, map_add, LinearMap.add_apply, hx, hx', map_add, LinearMap.add_apply]
  | single w c => rw [mapLetters_single, form_single, form_single, formWord_map q C hι]

/-- An element whose renaming lies in the radical of the form lies in the radical of the form
of the restricted Cartan datum. -/
theorem mem_radical_comap_of_mapLetters_mem {x : List J →₀ k}
    (hx : mapLetters k ι x ∈ radical q C) : x ∈ radical q (C.comap ι hι) := by
  rw [mem_radical] at hx ⊢
  intro y
  rw [← form_mapLetters q C hι, hx]

end Form

section Serre

variable {I J : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  (q : kˣ) (R : LatticeDatum C Λ) {ι : J → I} (hι : Function.Injective ι)

/-- The renaming of the letters commutes with the lowering operators. -/
theorem mapLetters_fOp (ι : J → I) (j : J) (x : List J →₀ k) :
    mapLetters k ι (fOp k k j x) = fOp k k (ι j) (mapLetters k ι x) :=
  mapLetters_consL ι j x

/-- The renaming of the letters commutes with the words in the lowering operators. -/
theorem mapLetters_prod_fOp (ι : J → I) (w : List J) (x : List J →₀ k) :
    mapLetters k ι ((w.map (fOp k k)).prod x) =
      ((w.map ι).map (fOp k k)).prod (mapLetters k ι x) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [mapLetters_fOp, ih]

/-- The renaming of the letters carries the Serre elements of the restricted datum to those of
the datum. -/
theorem mapLetters_serre (i j : J) (y : List J →₀ k) :
    mapLetters k ι ((Uq.serreDatum k q (R.comap ι hι)).serre i j (fOp k k i) (fOp k k j) y) =
      (Uq.serreDatum k q R).serre (ι i) (ι j) (fOp k k (ι i)) (fOp k k (ι j))
        (mapLetters k ι y) :=
  twAd_intertwine (mapLetters k ι) (mapLetters_fOp ι i) (mapLetters_fOp ι j) _ y

/-- The renaming of the letters carries the Serre submodule of the restricted datum into the
Serre submodule of the datum. -/
theorem mapLetters_mem_serreSub {x : List J →₀ k}
    (hx : x ∈ serreSub (Uq.serreDatum k q (R.comap ι hι)) k) :
    mapLetters k ι x ∈ serreSub (Uq.serreDatum k q R) k := by
  have h : serreSub (Uq.serreDatum k q (R.comap ι hι)) k ≤
      (serreSub (Uq.serreDatum k q R) k).comap (mapLetters k ι) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, j, hij, w, y, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, mapLetters_prod_fOp, mapLetters_serre]
    exact serreSub_gen_mem _ (fun h => hij (hι h)) _ _
  exact h hx

end Serre

section Main

universe u

variable {I : Type u} [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)

/-- If the radical of the form lies in the Serre submodule for every Cartan datum on a finite
index set, with its root lattice, then it does so for every Cartan datum and every lattice
datum: a combination of words involves finitely many letters, and the form and the Serre
elements of the Cartan datum restricted to these letters are those of the datum. -/
theorem radical_le_serreSub_of_forall_fintype
    (H : ∀ (J : Type u) [DecidableEq J] [Fintype J] (C' : CartanDatum J),
      radical q C' ≤ serreSub (Uq.serreDatum k q (RootDatum.rootLattice C')) k) :
    radical q C ≤ serreSub (Uq.serreDatum k q R) k := by
  intro x hx
  obtain ⟨x', hx'⟩ := exists_mapLetters_eq x (x.support.biUnion List.toFinset : Finset I)
    fun w hw i hi => Finset.mem_coe.mpr
      (Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr hi⟩)
  rw [← hx'] at hx ⊢
  have h := H _ (C.comap _ Subtype.val_injective)
    (mem_radical_comap_of_mapLetters_mem q C Subtype.val_injective hx)
  rw [serreSub_serreDatum_eq q _ (R.comap _ Subtype.val_injective)] at h
  exact mapLetters_mem_serreSub q R Subtype.val_injective h

/-- The radical of the form lies in the Serre submodule, for every index set and every lattice
datum, when `q` is not a root of unity: a combination of words involves finitely many letters,
and the form and the Serre elements of the Cartan datum restricted to these letters
(`CartanDatum.comap`) are those of the datum. -/
theorem radical_le_serreSub (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    radical q C ≤ serreSub (Uq.serreDatum k q R) k :=
  radical_le_serreSub_of_forall_fintype q R fun _ _ _ C' =>
    (radical_eq_serreSub_of_fintype (RootDatum.rootLattice C') hq
      (LatticeDatum.exists_weight_root_ne_zero C')).le

end Main

end Words

end QuantumGroup
