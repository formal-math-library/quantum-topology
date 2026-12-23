import Canon.Lemmas.WFoam.RelSpan.Contract
import Canon.Lemmas.WFoam.ArrowFlowDisc

/-!
# The unzip of a capped edge and changes of a diagram made strand by strand

The unzip of a capped edge of a valid diagram, the marks of the edge being distributed between
its two copies (`WFoamB.Diagram.discUnzipWith`), commutes with a change of the diagram that is
made strand by strand and keeps the ends of the strands (`WFoamB.Diagram.edit`), as soon as the
change of the unzipped diagram agrees with it on the strands away from the vertex and on the two
copies of the edge (`WFoamB.ArrowFlow.discUnzipWith_edit`). This reduces the image of a relation
of arrow diagrams under the unzip of a capped edge to statements about words.
-/

namespace WFoamB

open Diagram

namespace ArrowFlow

variable {d : Diagram Unit} {v c : ℕ} {w u₁ u₂ : List Mark} {a₁ a₂ : End}

/-- The unzip of a capped edge of a valid diagram whose strands have been changed one by one,
keeping their ends, in terms of the strands of the diagram. -/
theorem discUnzipWith_edit_eq (hd : d.Valid) {E : Strand → Strand}
    (hE : ∀ s, (E s).1 = s.1 ∧ (E s).2.2 = s.2.2) {φ : List Mark → List Mark}
    (hd' : (d.edit E φ).Valid) (hS : (End.leg v 0, w, End.cap c) ∈ d.strands)
    (h1 : (a₁, u₁, End.leg v 1) ∈ d.strands) (h2 : (a₂, u₂, End.leg v 2) ∈ d.strands)
    (wi wo : List Mark) :
    discUnzipWith v c wi wo (d.edit E φ) =
      Diagram.mk d.ends (d.vertices.eraseIdx v) (d.caps + 1)
        (((a₂, (E (a₂, u₂, End.leg v 2)).2.1 ++ wo, End.cap d.caps) ::
          (a₁, (E (a₁, u₁, End.leg v 1)).2.1 ++ wi, End.cap c) ::
          (((d.strands.erase (End.leg v 0, w, End.cap c)).erase (a₁, u₁, End.leg v 1)).erase
            (a₂, u₂, End.leg v 2)).map E).map (smap (dRho v)))
        (d.loops.map φ) d.chords := by
  have hsep := sep2_of_valid hd
  have eS : E (End.leg v 0, w, End.cap c) =
      (End.leg v 0, (E (End.leg v 0, w, End.cap c)).2.1, End.cap c) :=
    Prod.ext (hE _).1 (Prod.ext rfl (hE _).2)
  have e1 : E (a₁, u₁, End.leg v 1) = (a₁, (E (a₁, u₁, End.leg v 1)).2.1, End.leg v 1) :=
    Prod.ext (hE _).1 (Prod.ext rfl (hE _).2)
  have e2 : E (a₂, u₂, End.leg v 2) = (a₂, (E (a₂, u₂, End.leg v 2)).2.1, End.leg v 2) :=
    Prod.ext (hE _).1 (Prod.ext rfl (hE _).2)
  have hinj : ∀ {x : Strand}, x ∈ d.strands → ∀ b ∈ d.strands, E b = E x → b = x :=
    fun {x} hx b hb h => hsep.eq_of_start hb hx (by rw [← (hE b).1, h, (hE x).1])
  have hS' : (End.leg v 0, (E (End.leg v 0, w, End.cap c)).2.1, End.cap c) ∈
      (d.edit E φ).strands := by
    rw [← eS]
    exact List.mem_map.2 ⟨_, hS, rfl⟩
  have h1' : (a₁, (E (a₁, u₁, End.leg v 1)).2.1, End.leg v 1) ∈ (d.edit E φ).strands := by
    rw [← e1]
    exact List.mem_map.2 ⟨_, h1, rfl⟩
  have h2' : (a₂, (E (a₂, u₂, End.leg v 2)).2.1, End.leg v 2) ∈ (d.edit E φ).strands := by
    rw [← e2]
    exact List.mem_map.2 ⟨_, h2, rfl⟩
  rw [discUnzipWith_eq hd' hS' h1' h2' wi wo, ← eS, ← e1, ← e2]
  change Diagram.mk d.ends (d.vertices.eraseIdx v) (d.caps + 1)
    (((a₂, (E (a₂, u₂, End.leg v 2)).2.1 ++ wo, End.cap d.caps) ::
      (a₁, (E (a₁, u₁, End.leg v 1)).2.1 ++ wi, End.cap c) ::
      ((((d.strands.map E).erase (E (End.leg v 0, w, End.cap c))).erase
        (E (a₁, u₁, End.leg v 1))).erase (E (a₂, u₂, End.leg v 2)))).map (smap (dRho v)))
    (d.loops.map φ) d.chords = _
  rw [← map_erase_of_forall (hinj hS),
    ← map_erase_of_forall fun b hb => hinj h1 b (List.mem_of_mem_erase hb),
    ← map_erase_of_forall fun b hb =>
      hinj h2 b (List.mem_of_mem_erase (List.mem_of_mem_erase hb))]

/-- The unzip of a capped edge of a valid diagram commutes with a change of the diagram made
strand by strand that keeps the ends of the strands: the change `E'` of the unzipped diagram
has to agree with the change `E` on the strands away from the vertex, with their vertices
renumbered, and on the two copies of the edge, continued by the words `wi'` and `wo'`. -/
theorem discUnzipWith_edit (hd : d.Valid) {E E' : Strand → Strand}
    (hE : ∀ s, (E s).1 = s.1 ∧ (E s).2.2 = s.2.2) {φ : List Mark → List Mark}
    (hd' : (d.edit E φ).Valid) (hS : (End.leg v 0, w, End.cap c) ∈ d.strands)
    (h1 : (a₁, u₁, End.leg v 1) ∈ d.strands) (h2 : (a₂, u₂, End.leg v 2) ∈ d.strands)
    {wi wo wi' wo' : List Mark}
    (hrest : ∀ s ∈ d.strands, s.1 ≠ End.leg v 0 → s.2.2 ≠ End.leg v 1 → s.2.2 ≠ End.leg v 2 →
      E' (smap (dRho v) s) = smap (dRho v) (E s))
    (hi : E' (dRho v a₁, u₁ ++ wi, End.cap c) =
      (dRho v a₁, (E (a₁, u₁, End.leg v 1)).2.1 ++ wi', End.cap c))
    (ho : E' (dRho v a₂, u₂ ++ wo, End.cap d.caps) =
      (dRho v a₂, (E (a₂, u₂, End.leg v 2)).2.1 ++ wo', End.cap d.caps)) :
    discUnzipWith v c wi' wo' (d.edit E φ) = (discUnzipWith v c wi wo d).edit E' φ := by
  have hsep := sep2_of_valid hd
  have hnd := nodup_strands_of_valid hd
  rw [discUnzipWith_edit_eq hd hE hd' hS h1 h2, discUnzipWith_eq hd hS h1 h2]
  change _ = Diagram.mk d.ends (d.vertices.eraseIdx v) (d.caps + 1)
    ((((a₂, u₂ ++ wo, End.cap d.caps) :: (a₁, u₁ ++ wi, End.cap c) ::
      ((d.strands.erase (End.leg v 0, w, End.cap c)).erase (a₁, u₁, End.leg v 1)).erase
        (a₂, u₂, End.leg v 2)).map (smap (dRho v))).map E') (d.loops.map φ) d.chords
  have hrest' : ∀ s ∈ ((d.strands.erase (End.leg v 0, w, End.cap c)).erase
      (a₁, u₁, End.leg v 1)).erase (a₂, u₂, End.leg v 2),
      smap (dRho v) (E s) = E' (smap (dRho v) s) := by
    intro s hs
    have hs2 := (List.Nodup.mem_erase_iff ((hnd.erase _).erase _)).1 hs
    have hs1 := (List.Nodup.mem_erase_iff (hnd.erase _)).1 hs2.2
    have hs0 := (List.Nodup.mem_erase_iff hnd).1 hs1.2
    exact (hrest s hs0.2 (fun h => hs0.1 (hsep.eq_of_start hs0.2 hS h))
      (fun h => hs1.1 (hsep.eq_of_stop hs0.2 h1 h))
      (fun h => hs2.1 (hsep.eq_of_stop hs0.2 h2 h))).symm
  have hi' : smap (dRho v) (a₁, (E (a₁, u₁, End.leg v 1)).2.1 ++ wi', End.cap c) =
      E' (smap (dRho v) (a₁, u₁ ++ wi, End.cap c)) := hi.symm
  have ho' : smap (dRho v) (a₂, (E (a₂, u₂, End.leg v 2)).2.1 ++ wo', End.cap d.caps) =
      E' (smap (dRho v) (a₂, u₂ ++ wo, End.cap d.caps)) := ho.symm
  have e : List.map (smap (dRho v) ∘ E)
      (((d.strands.erase (End.leg v 0, w, End.cap c)).erase (a₁, u₁, End.leg v 1)).erase
        (a₂, u₂, End.leg v 2)) = List.map (E' ∘ smap (dRho v))
      (((d.strands.erase (End.leg v 0, w, End.cap c)).erase (a₁, u₁, End.leg v 1)).erase
        (a₂, u₂, End.leg v 2)) := List.map_congr_left hrest'
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
    List.map_map, List.map_map, ho', hi', e]

end ArrowFlow

end WFoamB
