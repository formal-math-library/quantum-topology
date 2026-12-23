import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplex
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.SmallSimplices

/-!
# Mapping simplices of families covering small simplices

Let the simplices of a simplicial set be pulled back along continuous maps of topological
simplices. If a family of subcomplexes and a subcomplex containing it are closed under these
pullbacks, the family holds every sufficiently small piece of every simplex of the subcomplex, and
its index parts at the simplices of its members are weakly contractible, then its mapping simplex
models the subcomplex.

## Main results

* `SSet.mappingSimplex.isWeakEquivalence_toUnion_of_openCover`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set
open CartesianMonoidalCategory (fst snd)

universe u

namespace SSet.mappingSimplex

open Canon

variable {T Z : SSet.{u}}

/-- **Mapping simplices of open covers.** The mapping simplex of a family models a subcomplex
containing it when both are closed under pullbacks along continuous maps, the family contains
small pieces of every simplex of the subcomplex and its index parts at the simplices of its
members are weakly contractible. -/
theorem isWeakEquivalence_toUnion_of_openCover
    (pull : ∀ {m n : ℕ}, C(TopologicalSimplex m, TopologicalSimplex n) → Z _⦋n⦌ → Z _⦋m⦌)
    (hmap : ∀ {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (σ : Z _⦋n⦌),
      pull (TopologicalSimplex.map α) σ = Z.map α.op σ)
    (hcomp : ∀ {a m n : ℕ} (v : C(TopologicalSimplex a, TopologicalSimplex m))
      (u : C(TopologicalSimplex m, TopologicalSimplex n)) (σ : Z _⦋n⦌),
      pull v (pull u σ) = pull (u.comp v) σ)
    (F : T _⦋0⦌ → Z.Subcomplex) (L : Z.Subcomplex) (hle : ∀ t, F t ≤ L)
    (hL : ∀ {m n : ℕ} (u : C(TopologicalSimplex m, TopologicalSimplex n)) (σ : Z _⦋n⦌),
      σ ∈ L.obj (op ⦋n⦌) → pull u σ ∈ L.obj (op ⦋m⦌))
    (hF : ∀ t {m n : ℕ} (u : C(TopologicalSimplex m, TopologicalSimplex n)) (σ : Z _⦋n⦌),
      σ ∈ (F t).obj (op ⦋n⦌) → pull u σ ∈ (F t).obj (op ⦋m⦌))
    (hcover : ∀ {n : ℕ} (σ : Z _⦋n⦌), σ ∈ L.obj (op ⦋n⦌) → ∀ x : TopologicalSimplex n,
      ∃ (t : T _⦋0⦌) (O : Set (TopologicalSimplex n)), IsOpen O ∧ x ∈ O ∧
        ∀ {m : ℕ} (u : C(TopologicalSimplex m, TopologicalSimplex n)),
          range u ⊆ O → pull u σ ∈ (F t).obj (op ⦋m⦌))
    (hcontr : ∀ {n : ℕ} (σ : Z _⦋n⦌) t, σ ∈ (F t).obj (op ⦋n⦌) →
      IsWeakEquivalence (terminal.from (indexPart F σ : SSet.{u}))) :
    IsWeakEquivalence (toUnion F L hle) := by
  have hmem : ∀ {n : ℕ} {σ : Z _⦋n⦌}, σ ∈ (⨆ t, F t).obj (op ⦋n⦌) ↔
      ∃ t, σ ∈ (F t).obj (op ⦋n⦌) := fun {n σ} ↦ by
    simp [Subfunctor.iSup_obj]
  let A := (⨆ t, F t).preimage L.ι
  let g : ((⨆ t, F t : Z.Subcomplex) : SSet.{u}) ⟶ (A : SSet.{u}) :=
    { app := fun _ ↦ ↾fun z ↦ ⟨⟨z.1, iSup_le hle _ z.2⟩, z.2⟩
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso g := ⟨⟨
    { app := fun _ ↦ ↾fun z ↦ ⟨z.1.1, z.2⟩
      naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
  have hA : IsWeakEquivalence A.ι := by
    refine AffinePullback.isWeakEquivalence_of_openCover (Z := (L : SSet.{u}))
      (fun u σ ↦ ⟨pull u σ.1, hL u σ.1 σ.2⟩) (fun α σ ↦ Subtype.ext (hmap α σ.1))
      (fun v u σ ↦ Subtype.ext (hcomp v u σ.1)) (fun u σ hσ ↦ ?_) fun n σ ↦ ?_
    · obtain ⟨t, ht⟩ := hmem.1 hσ
      exact hmem.2 ⟨t, hF t u σ.1 ht⟩
    · choose t O hO hx hu using hcover σ.1 σ.2
      exact ⟨TopologicalSimplex n, O, hO, fun x ↦ ⟨x, hx x⟩,
        fun m u x h ↦ hmem.2 ⟨t x, hu x u h⟩⟩
  have h := (isWeakEquivalence_toUnion F (⨆ t, F t) (le_iSup F) fun x hx ↦
    (hmem.1 hx).elim fun t ht ↦ hcontr x t ht).comp ((IsWeakEquivalence.of_isIso g).comp hA)
  have e : toUnion F (⨆ t, F t) (le_iSup F) ≫ g ≫ A.ι = toUnion F L hle := rfl
  rwa [e] at h

end SSet.mappingSimplex
