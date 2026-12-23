/-
Groups that may be collapsed as parts with their chain unglued.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LeafGroup
import Canon.Lemmas.NormalSurfaces.Knottedness.LeafNodes

/-!
# Groups with closed cells

When the chain of a record names the regions that are unglued and the darts of the record are
closed under the maps then, these cells alone are the complex of the test. So the record may be
collapsed when every complex that shows these cells as they lie there is a cap over the chain.

## Main results

* `PatternedComplex.IsUngluable.exists_capRecord_of_isCap`: such a record.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

variable {C : PatternedComplex}

/-- **Closed cells that are a cap over their chain make a record that may be collapsed.** -/
theorem IsUngluable.exists_capRecord_of_isCap {W : Finset (Fin C.size)} (hW : C.IsUngluable W)
    {N : Finset (Fin C.size)} {out : List (Fin C.size)} (hchain : C.chainDarts out = W)
    (hmem : ∀ o ∈ out, o ∈ N) (hrot : ∀ d ∈ N, C.rot d ∈ N) (hflip : ∀ d ∈ N, C.flip d ∈ N)
    (hglue : ∀ d ∈ N, (C.unglue hW).glue d ∈ N) {lakes : Fin 3}
    (hcap : ∀ (X : PatternedComplex) (f : Fin X.size → Fin (C.unglue hW).size), IsPartMap f →
      (∀ d, d ∈ N ↔ ∃ x, f x = d) → ∀ out', out'.map f = out → X.IsCap out' lakes)
    (V : Finset (Fin C.size)) :
    ∃ r : C.CapRecord, r.node = N ∧ r.out = out ∧ r.lakes = lakes ∧ C.IsCollapsible V r := by
  subst hchain
  refine ⟨⟨N, out, lakes⟩, rfl, rfl, rfl, ?_⟩
  obtain ⟨D, hD⟩ := exists_plateData_nil (C := C.unglue hW) (S := N) hrot hflip hglue
  obtain ⟨f, hf, hfN, -, hold⟩ := D.exists_isPartMap_nil hD
  have hkept : ∀ o ∈ out, o ∈ D.kept := fun o ho => hD.kept_eq ▸ hmem o ho
  refine ⟨hW, D, out.attach.map fun o => D.dartNumber (.old ⟨o.1, hkept o.1 o.2⟩), hD, ?_,
    .inl (hcap _ f hf (fun d => ⟨fun hd => ⟨_, hold ⟨d, hD.kept_eq ▸ hd⟩⟩, ?_⟩) _ ?_)⟩
  · refine List.forall₂_iff_get.2 ⟨(List.length_map _).trans List.length_attach |>.symm,
      fun i h₁ h₂ => ⟨hkept _ (List.get_mem _ ⟨i, h₁⟩), ?_⟩⟩
    simp
    rfl
  · rintro ⟨x, rfl⟩
    exact hfN x
  · exact List.map_map.trans ((List.map_congr_left (g := Subtype.val)
      fun o _ => hold ⟨o.1, hkept o.1 o.2⟩).trans (List.attach_map_subtype_val out))

end NormalSurfaces.Knottedness.PatternedComplex
