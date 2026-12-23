/-
Forgetting the names of the objects of a 2-group is a trivial Kan fibration of nerves.
-/
import Canon.Lemmas.TensorCat.Picard.Nerve.FromSubcomplex
import Canon.Lemmas.TensorCat.Picard.Nerve.Rename
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# The nerve of a 2-group with renamed objects

Let the objects of a 2-group `S` be named by a family `f` in which every object occurs.

* `TensorCat.BimodClass.forgetNames f hf`: the map from the nerve of `S.rename f hf` to that of `S`.
* `TensorCat.BimodClass.rlp_forgetNames`: it lifts against all boundary inclusions, so it is a
  trivial Kan fibration.
-/

noncomputable section

namespace TensorCat.BimodClass

open CategoryTheory Simplicial Opposite

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {S : BimodClass.{w, w, w + 1, t} k C} {O : Type t} {f : O → S.Obj} {hf : f.Surjective}
  {ι : Type} [Preorder ι]

/-- A simplex with the names of its objects forgotten. -/
def Simplex.forgetNames (x : (S.rename f hf).Simplex ι) : S.Simplex ι where
  edge i j p := f (x.edge i j p)
  triangle := x.triangle
  triangle_isComposite := x.triangle_isComposite
  tetrahedron := x.tetrahedron
  exists_unit := x.exists_unit
  pentagon := x.pentagon

variable (f hf) in
/-- The map of nerves that forgets the names of the objects. -/
def forgetNames : (S.rename f hf).sSet ⟶ S.sSet where
  app _ := ↾fun x => Simplex.forgetNames x
  naturality _ _ _ := rfl

/-- A simplex can be named by any names of its objects. -/
theorem Simplex.exists_forgetNames_eq (y : S.Simplex ι) (l : ∀ i j : ι, i ≤ j → O)
    (hl : ∀ i j h, f (l i j h) = y.edge i j h) :
    ∃ x : (S.rename f hf).Simplex ι, x.edge = l ∧ x.forgetNames = y := by
  obtain ⟨edge, triangle, h₁, tetrahedron, h₂, h₃⟩ := y
  obtain rfl : (fun i j h => f (l i j h)) = edge :=
    funext fun i => funext fun j => funext fun h => hl i j h
  exact ⟨⟨l, triangle, h₁, tetrahedron, h₂, h₃⟩, rfl, rfl⟩

/-- A named simplex is determined by the names and the simplex. -/
theorem Simplex.eq_of_forgetNames_eq {x x' : (S.rename f hf).Simplex ι} (h : x.edge = x'.edge)
    (h' : x.forgetNames = x'.forgetNames) : x = x' := by
  obtain ⟨e, t, h₁, a, h₂, h₃⟩ := x
  obtain ⟨e', t', h₁', a', h₂', h₃'⟩ := x'
  obtain rfl : e = e' := h
  obtain ⟨-, ht, ha⟩ := Simplex.mk.inj h'
  obtain rfl : @t = @t' := eq_of_heq ht
  obtain rfl : @a = @a' := eq_of_heq ha
  rfl

/-- **Names extend over boundaries.** -/
theorem exists_forgetNames_boundary {n : ℕ} (g : (∂Δ[n] : SSet) ⟶ (S.rename f hf).sSet)
    (y : S.Simplex (Fin (n + 1)))
    (h : g ≫ forgetNames f hf =
      ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm (y : S.sSet.obj (op ⦋n⦌))) :
    ∃ x : (S.rename f hf).Simplex (Fin (n + 1)), x.forgetNames = y ∧
      ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm (x : (S.rename f hf).sSet.obj (op ⦋n⦌)) = g := by
  classical
  let Q := PartialSimplex.ofHom g
  have hQ {m : ℕ} (q : Fin (m + 1) →o Fin (n + 1)) (hq : Q.Mem q) :
      (Q.simplex q hq).forgetNames = y.pullback _ q :=
    congrArg (fun φ => φ.app (op ⦋m⦌) ⟨SSet.stdSimplex.objMk q, hq⟩) h
  have hl : ∀ i j : Fin (n + 1), ∀ p : i ≤ j, ∃ s : O, f s = y.edge i j p ∧
      ∀ hm : Q.Mem (pairMap p), s = (Q.simplex _ hm).edge 0 1 (by decide) := fun i j p => by
    by_cases hm : Q.Mem (pairMap p)
    · exact ⟨_, congrArg (fun x => x.edge 0 1 (by decide)) (hQ _ hm), fun _ => rfl⟩
    · obtain ⟨s, hs⟩ := hf (y.edge i j p)
      exact ⟨s, hs, fun h => absurd h hm⟩
  choose l hl hlm using hl
  obtain ⟨x, hx, hxy⟩ := y.exists_forgetNames_eq (hf := hf) l hl
  refine ⟨x, hxy, PartialSimplex.ι_comp_symm_eq_of_extends g fun {m} q hq => ?_⟩
  refine Simplex.eq_of_forgetNames_eq (funext fun i => funext fun j => funext fun p => ?_) ?_
  · have hp : pairMap (q.monotone p) = q.comp (pairMap p) := by
      ext a
      fin_cases a <;> rfl
    have hm : Q.Mem (q.comp (pairMap p)) := Q.mem_comp _ hq
    have key : ∀ (r : Fin 2 →o Fin (n + 1)) (hr : Q.Mem r), r = q.comp (pairMap p) →
        (Q.simplex r hr).edge 0 1 (by decide) = (Q.simplex q hq).edge i j p := by
      rintro _ _ rfl
      rw [Q.simplex_comp q hq]
      rfl
    refine (congrFun (congrFun (congrFun hx _) _) _).trans ?_
    exact (hlm _ _ _ (hp ▸ hm)).trans (key _ _ hp)
  · rw [hQ]
    exact congrArg (fun z => z.pullback _ q) hxy

variable (f hf) in
/-- **Forgetting the names is a trivial Kan fibration.** -/
theorem rlp_forgetNames : SSet.modelCategoryQuillen.I.rlp (forgetNames f hf) := by
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {g y} sq => ?_⟩
  obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.symm.surjective y
  obtain ⟨x, hx, hx'⟩ := exists_forgetNames_boundary g y sq.w
  exact ⟨⟨⟨SSet.yonedaEquiv.symm x, hx',
    (SSet.yonedaEquiv_symm_comp (X := (S.rename f hf).sSet) x (forgetNames f hf)).trans
      (congrArg _ hx)⟩⟩⟩

end TensorCat.BimodClass

end
