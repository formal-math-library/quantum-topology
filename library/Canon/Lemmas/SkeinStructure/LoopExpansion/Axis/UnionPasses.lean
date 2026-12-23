import Canon.Lemmas.Jacobi.Wheeling.ModuleAssembly
import Canon.Lemmas.SkeinStructure.LoopExpansion.RingCircle

/-!
# Open diagrams at a colour pass the operations at the other sites

The disjoint union with an open diagram at a plain colour `x` commutes with stacking, with
turning other sites and with joining pieces beside `x`.

## Main statements

* `SkeinStructure.LoopExpansion.mul_union`: stacking.
* `SkeinStructure.LoopExpansion.reverseSites_union`, `joinColours_union`: the operations at the
  other sites.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

section stack

variable {k : Type*} [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S]
  {κ : S → SiteKind} [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] {x : S}

/-- Open diagrams at a plain colour are central. -/
theorem commute_colourHom (hx : κ x = SiteKind.asterisk) (c : OpenSpace k)
    (f : TangleSpace k κ) : Commute (colourHom k κ x hx c) f :=
  mul_comm_of_mem_freeLegged (colourHom_mem_freeLegged k κ hx c) f

/-- The union at a plain colour passes a left factor. -/
theorem mul_union (hx : κ x = SiteKind.asterisk) (c : OpenSpace k) (f g : TangleSpace k κ) :
    f * union k κ x (Or.inl hx) c g = union k κ x (Or.inl hx) c (f * g) := by
  rw [union_eq_colourHom_mul k κ x hx, union_eq_colourHom_mul k κ x hx, ← mul_assoc, ← mul_assoc,
    (commute_colourHom hx c f).eq]

/-- Turning other sites passes the union at a plain colour. -/
theorem reverseSites_union [Fintype S] {r : S → Bool}
    (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)
    (hrx : r x = false) (hx : κ x = SiteKind.asterisk) (c : OpenSpace k) (g : TangleSpace k κ) :
    reverseSites k κ r hκ (union k κ x (Or.inl hx) c g) =
      union k κ x (Or.inl hx) c (reverseSites k κ r hκ g) := by
  have h : colourHom k κ x hx c ∈ legsOnly k κ {x} := by
    induction c using induction_on with
    | h0 => simp
    | hof C =>
      rw [colourHom_apply, stack_one_def, union_of_of]
      refine of_mem_legsOnly fun u hu => List.length_eq_zero_iff.mpr ?_
      change (if u = x then (C.legs ()).map (Sum.inl : C.L → C.L ⊕ Empty) else []) ++
        (([] : List Empty).map (Sum.inr (α := C.L))) = []
      rw [if_neg (fun e : u = x => hu e)]
      rfl
    | hadd a b ha hb => simpa only [map_add] using add_mem ha hb
    | hsmul a b hb => simpa only [map_smul] using Submodule.smul_mem _ a hb
  rw [union_eq_colourHom_mul k κ x hx, union_eq_colourHom_mul k κ x hx,
    (reverseSites_mul_of_mem_legsOnly hκ (A := {x})
      (fun s hs hsx => by rw [Set.mem_singleton_iff] at hsx; simp [hsx, hrx] at hs) h g).1]

end stack

section join

variable {k : Type*} [CommRing k] [Invertible (2 : k)] {S T : Type} [DecidableEq S]
  [DecidableEq T] {κT : T → SiteKind} {κ : S → SiteKind} {c : S → List T} {s₀ : S} {t₀ : T}

/-- Joining passes the union at a colour that is one piece. -/
theorem joinColours_union (hc : IsColouredJoining κT κ c) (hs : c s₀ = [t₀])
    (ht : κT t₀ = SiteKind.asterisk) (hs' : κ s₀ = SiteKind.asterisk) (a : OpenSpace k)
    (g : TangleSpace k κT) :
    joinColours k hc (union k κT t₀ (Or.inl ht) a g) =
      union k κ s₀ (Or.inl hs') a (joinColours k hc g) := by
  induction a using induction_on with
  | h0 => simp
  | hof C =>
    induction g using induction_on with
    | h0 => simp
    | hof D =>
      rw [union_of_of, joinColours_of, joinColours_of, union_of_of]
      refine congrArg (of k κ) (mk_legs_congr _ (funext fun s => ?_) ..)
      change (c s).flatMap (fun t =>
          (if t = t₀ then (C.legs ()).map (Sum.inl (β := D.L)) else []) ++
          (D.legs t).map (Sum.inr (α := C.L))) =
        (if s = s₀ then (C.legs ()).map (Sum.inl (β := D.L)) else []) ++
          ((c s).flatMap D.legs).map (Sum.inr (α := C.L))
      rw [List.map_flatMap]
      by_cases h : s = s₀
      · rw [h, hs, List.flatMap_singleton, List.flatMap_singleton, if_pos rfl, if_pos rfl]
      · rw [if_neg h, List.nil_append]
        refine List.flatMap_congr fun t ht => ?_
        rw [if_neg fun e : t = t₀ =>
          hc.toIsCutting.disjoint s s₀ h ht (hs ▸ List.mem_singleton.mpr e), List.nil_append]
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul r a ha => simp only [map_smul, ha]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

end join

end SkeinStructure.LoopExpansion

end
