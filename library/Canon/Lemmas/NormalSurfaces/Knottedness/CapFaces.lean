/-
Caps whose faces are covered by those of a plate.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CapDiscs

/-!
# Caps from covered faces

When the lakes are a sphere and the marks branch as on a plate, each face is at most a disc and
a closed chain is less. So if the faces of a plate are all faces, no two of them are one, and to
test a cap it is enough to know which faces are beside the far end.

## Main results

* `PatternedComplex.IsOuterChain.pairwise_capFaces`: the faces of a plate are apart.
* `PatternedComplex.isCap_of_covered`: a cap from its chain and covered faces.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {out : List (Fin C.size)} {lakes : Fin 3}

open scoped Classical in
/-- **Covered faces are apart** when their Euler characteristics add up to that of a plate. -/
theorem IsOuterChain.pairwise_capFaces (h : C.IsOuterChain out (decide (lakes = 0)))
    (hsep : C.HasSeparateCaps) {a z : Fin C.size} (ha : a ∈ out.head?) (hz : z ∈ out.getLast?)
    (hall : ∀ d, C.kind d = .lake → ∃ x ∈ C.capFaces a z lakes, C.faceSetoid x d)
    (he : C.slitEuler = (![2, 4, 5] : Fin 3 → ℤ) lakes) :
    (C.capFaces a z lakes).Pairwise fun x y => ¬ C.faceSetoid x y := by
  let K : Set C.LakeFlag := {φ | φ.1.1 ∉ C.quadDarts out}
  obtain ⟨hb, hlt⟩ := h.exists_boundary_and_card_lt hsep ha hz hall
  have hoff := ((isFlagSurface_lake hsep).2.subtypePerm (K := K) h.apply_mem_iff.1
    h.apply_mem_iff.2.1 h.apply_mem_iff.2.2).eulerChar_le_card hb
  have hchain := h.eulerChar_le hsep
  have hadd : C.slitEuler = eulerChar
      (C.lakeEndPerm.subtypePerm (p := (· ∈ K)) h.apply_mem_iff.1)
      (C.lakeCornerPerm.subtypePerm (p := (· ∈ K)) h.apply_mem_iff.2.1)
      (C.slitMatePerm.subtypePerm (p := (· ∈ K)) h.apply_mem_iff.2.2) + eulerChar
      (C.lakeEndPerm.subtypePerm (FlagMove.apply_mem_compl_iff (K := K) h.apply_mem_iff.1))
      (C.lakeCornerPerm.subtypePerm (FlagMove.apply_mem_compl_iff h.apply_mem_iff.2.1))
      (C.slitMatePerm.subtypePerm (FlagMove.apply_mem_compl_iff h.apply_mem_iff.2.2)) :=
    FlagMove.eulerChar_eq_add h.apply_mem_iff.1 h.apply_mem_iff.2.1 h.apply_mem_iff.2.2
  rw [he] at hadd
  set T := (C.capFaces a z lakes).map (Quotient.mk C.faceSetoid) with hT
  have hlen : T.length ≤ T.toFinset.card := by
    have hlen : T.length = (C.capFaces a z lakes).length := List.length_map _
    rw [hlen]
    generalize T.toFinset.card = n at hlt ⊢
    fin_cases lakes <;> simp [capFaces, K] at hoff hchain hadd hlt ⊢ <;> omega
  have hnodup : T.Nodup := by
    rw [← (List.dedup_sublist T).eq_of_length_le (hlen.trans_eq (List.card_toFinset T))]
    exact List.nodup_dedup T
  exact (List.pairwise_map.1 hnodup).imp fun hxy e => hxy (Quotient.sound e)

/-- **A cap from covered faces**: on a sphere with the branches of a plate it is enough that the
faces of the plate are all and that a mark between the two ends is beside the chain or a side. -/
theorem isCap_of_covered (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    (hch : C.IsOuterChain out (decide (lakes = 0)))
    (hends : ∀ a ∈ out.head?, ∀ o ∈ out, C.faceSetoid (C.boundaryMate a) (C.boundaryMate o) ∧
      C.faceSetoid (C.boundaryMate (C.next (C.next a))) (C.boundaryMate (C.next (C.next o))))
    (hcover : ∀ a ∈ out.head?, ∀ z ∈ out.getLast?, ∀ d, C.kind d = .lake →
      ∃ x ∈ C.capFaces a z lakes, C.faceSetoid x d)
    (hone : lakes = 1 → ∀ a ∈ out.head?, ∀ z ∈ out.getLast?,
      C.faceSetoid (C.boundaryMate (C.next a)) (C.boundaryMate (C.next (C.next (C.next z)))))
    (hbeside : ∀ a ∈ out.head?, ∀ z ∈ out.getLast?, ∀ d, C.mark d = true →
      C.faceSetoid (C.boundaryMate a) d →
      C.faceSetoid (C.boundaryMate (C.next (C.next a))) (C.boundaryMate d) →
        ∃ x, (x = d ∨ x = C.boundaryMate d) ∧ (C.faceSetoid a x ∨
          (lakes ≠ 0 ∧ (C.faceSetoid (C.boundaryMate (C.next a)) x ∨
            C.faceSetoid (C.boundaryMate (C.next (C.next (C.next z)))) x))))
    (hsphere : C.lakeEuler = 2)
    (hdeg : ∀ d, C.kind d = .lake → C.markDegree d ∈ ({0, 2, 3} : Finset ℕ))
    (hbranch : {d | C.kind d = .lake ∧ C.mark d = true ∧ C.markDegree d = 3}.ncard =
      (![0, 12, 18] : Fin 3 → ℕ) lakes) : C.IsCap out lakes := by
  have heuler := slitEuler_of_branches hsep hreg hdeg hsphere hbranch
  have hpw := fun a (ha : a ∈ out.head?) z (hz : z ∈ out.getLast?) =>
    hch.pairwise_capFaces hsep ha hz (hcover a ha z hz) heuler
  refine ⟨hch, hsep, hends, fun a ha z hz =>
    ⟨hpw a ha z hz, hcover a ha z hz, fun e => hone e a ha z hz⟩, fun a ha d hm hnear hfar => ?_,
    heuler, hdeg, hbranch⟩
  obtain ⟨z, hz⟩ : ∃ z, z ∈ out.getLast? := ⟨_, List.getLast?_eq_some_getLast hch.ne_nil⟩
  obtain ⟨hhead, htail⟩ := List.pairwise_cons.1 (hpw a ha z hz)
  -- the face of `x` is one of the two ends, and one of the chain and the sides
  obtain ⟨x, hx, he⟩ := hbeside a ha z hz d hm hnear hfar
  replace hnear : C.faceSetoid (C.boundaryMate a) x ∨
      C.faceSetoid (C.boundaryMate (C.next (C.next a))) x :=
    hx.elim (fun e => Or.inl (e ▸ hnear)) fun e => Or.inr (e ▸ hfar)
  obtain ⟨hA, hB⟩ := List.pairwise_cons.1 htail
  simp only [List.append_eq] at hA hB
  replace hB := (List.pairwise_cons.1 hB).1
  rcases he with e | ⟨hl, e⟩
  · rcases hnear with hn | hn
    · exact hhead _ (by simp [-next_apply]) (Setoid.trans' _ e (Setoid.symm' _ hn))
    · exact hhead _ (by simp [-next_apply]) (Setoid.trans' _ e (Setoid.symm' _ hn))
  · obtain ⟨w, hw, hwx⟩ : ∃ w ∈ (![[], [C.boundaryMate (C.next a)],
        [C.boundaryMate (C.next a), C.boundaryMate (C.next (C.next (C.next z)))]] :
          Fin 3 → List (Fin C.size)) lakes, C.faceSetoid w x := by
      have hmem : C.boundaryMate (C.next a) ∈ (![[], [C.boundaryMate (C.next a)],
          [C.boundaryMate (C.next a), C.boundaryMate (C.next (C.next (C.next z)))]] :
            Fin 3 → List (Fin C.size)) lakes := by
        fin_cases lakes <;> simp [-next_apply] at hl ⊢
      rcases e with e | e
      · exact ⟨_, hmem, e⟩
      · by_cases h1 : lakes = 1
        · exact ⟨_, hmem, Setoid.trans' _ (hone h1 a ha z hz) e⟩
        · refine ⟨_, ?_, e⟩
          fin_cases lakes <;> simp [-next_apply] at hl h1 ⊢
    rcases hnear with hn | hn
    · exact hA _ (List.mem_cons_of_mem _ hw) (Setoid.trans' _ hn (Setoid.symm' _ hwx))
    · exact hB _ hw (Setoid.trans' _ hn (Setoid.symm' _ hwx))

end NormalSurfaces.Knottedness.PatternedComplex
