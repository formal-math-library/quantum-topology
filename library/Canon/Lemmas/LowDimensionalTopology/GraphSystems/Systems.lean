/-
Families for the vertices of two codes.
-/
import Canon.Lemmas.LowDimensionalTopology.Computability.GluingSystems

/-!
# Families for the vertices of two codes

For a vertex of one code and a vertex of the other a list of families describes what the
isomorphisms of the two vertex groups do to the ends.  The bijections of the vertices are listed.

## Main definitions

* `LowDimensionalTopology.GraphSystems.Agrees`, `LowDimensionalTopology.GraphSystems.Describes`.
* `LowDimensionalTopology.GraphSystems.vertexMaps`.

## Main results

* `LowDimensionalTopology.GraphSystems.mem_vertexMaps`, `LowDimensionalTopology.GraphSystems.primrec_vertexMaps`.
* `LowDimensionalTopology.GraphSystems.actionAt_eq_some`.

This file contains lemmas and auxiliary definitions only.
-/

open Computability Computability.IntegerSystem LowDimensionalTopology.AffineGluing

namespace LowDimensionalTopology.GraphSystems

/-- The local data that a family gives at parameters: images and matrices of its ends. -/
def Agrees (F : Family) (x : List ℤ) (σ : ℕ → ℕ) (M : ℕ → Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (∀ e ∈ F.1.2, eval e.1 x = e.2) ∧ ∀ a ∈ F.2, σ a.1.1 = a.1.2 ∧ M a.1.1 = value a.2 x

/-- The families describe the local data: they are exactly what satisfies the relation. -/
structure Describes (R : (ℕ → ℕ) → (ℕ → Matrix (Fin 2) (Fin 2) ℤ) → Prop) (ends : List ℕ)
    (L : List Family) : Prop where
  /-- The forms fit. -/
  bounded : ∀ F ∈ L, IsBounded F
  /-- A family lists every end once. -/
  nodup : ∀ F ∈ L, (F.2.map fun a => a.1.1).Nodup
  /-- A family lists the ends of the vertex. -/
  mem_ends : ∀ F ∈ L, ∀ e, (∃ a ∈ F.2, a.1.1 = e) ↔ e ∈ ends
  /-- The values of a family are realised. -/
  realised : ∀ F ∈ L, ∀ x σ M, Agrees F x σ M → R σ M
  /-- Realised data are values of a family. -/
  exists_family : ∀ σ M, R σ M → ∃ F ∈ L, ∃ x, Agrees F x σ M

/-- All bijections of the numbers below `n`, as lists of values. -/
def vertexMaps (n : ℕ) : List (List ℕ) :=
  (selections (List.replicate n (List.range n))).filter fun l =>
    (List.range n).all fun w => decide (∃ a ∈ l, a = w)

/-- The listed maps are the permutations. -/
theorem mem_vertexMaps {n : ℕ} {l : List ℕ} :
    l ∈ vertexMaps n ↔ ∃ π : Equiv.Perm (Fin n), l = List.ofFn fun v => (π v : ℕ) := by
  simp only [vertexMaps, List.mem_filter, mem_selections, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, exists_eq_right]
  constructor
  · rintro ⟨hl, hall⟩
    have hlen : l.length = n := by simpa using hl.length_eq
    subst hlen
    have hlt : ∀ v : Fin l.length, l[v.1] < l.length := fun v => by
      simpa using hl.get v.2 (by simp)
    let f : Fin l.length → Fin l.length := fun v => ⟨l[v.1], hlt v⟩
    have hf : Function.Surjective f := fun w => by
      obtain ⟨v, hv, hvw⟩ := List.getElem_of_mem (hall w w.2)
      exact ⟨⟨v, hv⟩, Fin.ext hvw⟩
    exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.2 hf, hf⟩,
      List.ext_getElem (by simp) fun i _ _ => by rw [List.getElem_ofFn]; rfl⟩
  · rintro ⟨π, rfl⟩
    refine ⟨List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => by simp⟩, fun w hw => ?_⟩
    rw [List.mem_ofFn]
    exact ⟨π.symm ⟨w, hw⟩, by simp⟩

/-- The chosen action at an end is the one of the family of the vertex of the end. -/
theorem actionAt_eq_some {fam : List Family} {ends : ℕ → List ℕ}
    (hnodup : ∀ v < fam.length, ((fam.getD v ((0, []), [])).2.map fun a => a.1.1).Nodup)
    (hmem : ∀ v < fam.length, ∀ a ∈ (fam.getD v ((0, []), [])).2, a.1.1 ∈ ends v)
    (hdisj : ∀ v w e, v < fam.length → w < fam.length → e ∈ ends v → e ∈ ends w → v = w)
    {v : ℕ} (hv : v < fam.length) {a : EndAction} (ha : a ∈ (fam.getD v ((0, []), [])).2) :
    actionAt fam a.1.1 = some (v, a) := by
  rcases hh : actionAt fam a.1.1 with _ | p
  · have h0 : (v, a) ∈ (endTable fam).filter fun p => p.2.1.1 == a.1.1 := by
      refine List.mem_filter.2 ⟨?_, by simp⟩
      simp only [endTable, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨v, hv, a, ha, rfl⟩
    rw [actionAt, List.head?_eq_none_iff] at hh
    simp [hh] at h0
  · obtain ⟨hlt, hpa, hpe⟩ := mem_of_actionAt hh
    obtain rfl := hdisj v p.1 a.1.1 hv hlt (hmem v hv a ha) (hpe ▸ hmem p.1 hlt p.2 hpa)
    exact congrArg some (Prod.ext rfl (List.inj_on_of_nodup_map (hnodup _ hlt) hpa ha hpe))

section Computability

open Primrec

/-- The selections are primitive recursive. -/
theorem primrec_selections {α : Type} [Primcodable α] : Primrec (selections (α := α)) :=
  list_foldr Primrec.id (Primrec.const [[]])
    (list_flatMap (fst.comp snd) (list_map (snd.comp (snd.comp fst))
      (list_cons.comp (snd.comp fst) Primrec.snd).to₂).to₂).to₂

/-- The bijections are primitive recursive. -/
theorem primrec_vertexMaps : Primrec vertexMaps := by
  have hrep : Primrec fun n => List.replicate n (List.range n) :=
    (list_map list_range (list_range.comp Primrec.fst).to₂).of_eq fun n => by
      simp
  have hmem : PrimrecRel fun (l : List ℕ) (w : ℕ) => ∃ a ∈ l, a = w :=
    PrimrecRel.exists_mem_list (R := fun a w : ℕ => a = w) Primrec.eq
  exact NormalSurfaces.primrec_list_filter (primrec_selections.comp hrep)
    (NormalSurfaces.primrec_list_all (list_range.comp fst)
      ((hmem.decide.comp (snd.comp fst) Primrec.snd).to₂)).to₂

end Computability

end LowDimensionalTopology.GraphSystems
