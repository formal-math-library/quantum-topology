import Canon.Lemmas.Jacobi.ComposeLaws
import Canon.Lemmas.Jacobi.Wheeling.LegsOnly
import Canon.Lemmas.Jacobi.Wheeling.StackAlgebra

/-!
# Joining pieces in two steps, and joining a product

Joining pieces of pieces is joining with the flattened lists.  Joining does not commute with
stacking in general, but it does when no component gets legs of both factors on different pieces:
this holds for a factor that has no legs on the pieces that are joined with others.

## Main statements

* `SkeinStructure.LoopExpansion.join_join`: joining in two steps.
* `SkeinStructure.LoopExpansion.join_mul_of_mem_legsOnly`,
  `SkeinStructure.LoopExpansion.join_mul_of_mem_legsOnly_right`: products.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable {k : Type*} [CommRing k] {S T U : Type} {κT : T → SiteKind} {κ : S → SiteKind}
  {κU : U → SiteKind}

/-- **Joining in two steps** is joining with the flattened lists. -/
theorem join_join {d : U → List T} {c : S → List U} {e : S → List T}
    (he : ∀ s, e s = (c s).flatMap d)
    (hd : IsJoining κT κU d) (hc : IsJoining κU κ c) (hj : IsJoining κT κ e)
    (f : TangleSpace k κT) :
    TangleSpace.join k κU κ c hc (TangleSpace.join k κT κU d hd f) =
      TangleSpace.join k κT κ e hj f := by
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    rw [TangleSpace.join_of, TangleSpace.join_of, TangleSpace.join_of]
    refine of_iso (Iso.of_same (V := D.V) (L := D.L) rfl (fun s => ?_) ..)
    change (c s).flatMap (fun u => (d u).flatMap D.legs) = (e s).flatMap D.legs
    rw [he, List.flatMap_assoc]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

variable {c : S → List T} [Fact (∀ t, κT t = SiteKind.interval ∨ κT t = SiteKind.asterisk)]
  [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- Joining a stack of diagrams, one of which has no legs on the pieces of a component, for every
component of several pieces. -/
theorem join_mul_of (hc : IsJoining κT κ c) (D E : TangleDiagram T)
    (h : ∀ s, (c s).length ≤ 1 ∨ (∀ t ∈ c s, D.legs t = []) ∨ ∀ t ∈ c s, E.legs t = []) :
    TangleSpace.join k κT κ c hc (of k κT D * of k κT E) =
      TangleSpace.join k κT κ c hc (of k κT D) * TangleSpace.join k κT κ c hc (of k κT E) := by
  rw [of_mul_of, TangleSpace.join_of, TangleSpace.join_of, TangleSpace.join_of, of_mul_of]
  refine of_iso (Iso.of_same (V := D.V ⊕ E.V) (L := D.L ⊕ E.L) rfl (fun s => ?_) ..)
  change (c s).flatMap (fun t => (D.legs t).map (Sum.inl (β := E.L)) ++
      (E.legs t).map (Sum.inr (α := D.L))) =
    ((c s).flatMap D.legs).map (Sum.inl (β := E.L)) ++
      ((c s).flatMap E.legs).map (Sum.inr (α := D.L))
  rcases h s with h1 | h1 | h1
  · rcases hl : c s with _ | ⟨t, _ | ⟨t', r⟩⟩
    · rfl
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    · simp [hl] at h1
  · rw [List.flatMap_congr (g := fun t => (E.legs t).map (Sum.inr (α := D.L))) (l := c s)
      fun t ht => by rw [h1 t ht, List.map_nil, List.nil_append],
      List.flatMap_eq_nil_iff.2 h1, List.map_nil, List.nil_append, List.map_flatMap]
  · rw [List.flatMap_congr (g := fun t => (D.legs t).map (Sum.inl (β := E.L))) (l := c s)
      fun t ht => by rw [h1 t ht, List.map_nil, List.append_nil],
      List.flatMap_eq_nil_iff.2 h1, List.map_nil, List.append_nil, List.map_flatMap]

/-- The left factor has no legs on the pieces that are joined with others. -/
theorem join_mul_of_mem_legsOnly (hc : IsJoining κT κ c) {A : Set T}
    (hA : ∀ s, (c s).length ≤ 1 ∨ ∀ t ∈ c s, t ∉ A) {f : TangleSpace k κT}
    (hf : f ∈ legsOnly k κT A) (g : TangleSpace k κT) :
    TangleSpace.join k κT κ c hc (f * g) =
      TangleSpace.join k κT κ c hc f * TangleSpace.join k κT κ c hc g := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    induction g using induction_on with
    | h0 => simp
    | hof E => exact join_mul_of hc D E fun s => (hA s).imp id fun h => Or.inl fun t ht =>
        List.length_eq_zero_iff.mp (hD t (h t ht))
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hsmul r a ha => simp only [mul_smul_comm, map_smul, ha]
  | zero => simp
  | add a b _ _ ha hb => simp only [add_mul, map_add, ha, hb]
  | smul r a _ ha => simp only [smul_mul_assoc, map_smul, ha]

/-- The right factor has no legs on the pieces that are joined with others. -/
theorem join_mul_of_mem_legsOnly_right (hc : IsJoining κT κ c) {A : Set T}
    (hA : ∀ s, (c s).length ≤ 1 ∨ ∀ t ∈ c s, t ∉ A) (f : TangleSpace k κT)
    {g : TangleSpace k κT} (hg : g ∈ legsOnly k κT A) :
    TangleSpace.join k κT κ c hc (f * g) =
      TangleSpace.join k κT κ c hc f * TangleSpace.join k κT κ c hc g := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨E, hE, rfl⟩ := hx
    induction f using induction_on with
    | h0 => simp
    | hof D => exact join_mul_of hc D E fun s => (hA s).imp id fun h => Or.inr fun t ht =>
        List.length_eq_zero_iff.mp (hE t (h t ht))
    | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
    | hsmul r a ha => simp only [smul_mul_assoc, map_smul, ha]
  | zero => simp
  | add a b _ _ ha hb => simp only [mul_add, map_add, ha, hb]
  | smul r a _ ha => simp only [mul_smul_comm, map_smul, ha]

end SkeinStructure.LoopExpansion

end
