/-
What is read off a trivalent tangle with new names.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Renaming

/-!
# The Gauss diagram of a picture with new names

The vertices and the closed components of a sliced picture get new names. Then those that are read
off the picture get them too.

## Main definition and result

* `RefinedNotions.TrivalentIsotopy.Renaming.reading`: what has been read off, with new names.
* `RefinedNotions.TrivalentIsotopy.Renaming.read_map_layer`: the reading of a picture with new names.
-/

open Published3 Diagram.Layered WFoamB WFoamB.Diagram WFoamB.SKTG
open Function (Injective)

namespace RefinedNotions.TrivalentIsotopy

theorem mapEnds_comm {f g : End → End} (h : ∀ ε, f (g ε) = g (f ε)) (d : Diagram Bool) :
    (d.mapEnds f).mapEnds g = (d.mapEnds g).mapEnds f := by
  rw [mapEnds_mapEnds, mapEnds_mapEnds, show g ∘ f = f ∘ g from funext fun ε => (h ε).symm]

theorem injective_map {f : ℕ → ℕ} (hf : Injective f) : Injective (End.map id f id)
  | .inl _, .inl _, h => h
  | .inl _, .inr (.inl _), h => nomatch h
  | .inl _, .inr (.inr _), h => nomatch h
  | .inr (.inl _), .inl _, h => nomatch h
  | .inr (.inl (_, _)), .inr (.inl (_, _)), h => congrArg (fun a => Sum.inr (Sum.inl a))
    ((hf.prodMap Function.injective_id) (Sum.inl.inj (Sum.inr.inj h)))
  | .inr (.inl _), .inr (.inr _), h => nomatch h
  | .inr (.inr _), .inl _, h => nomatch h
  | .inr (.inr _), .inr (.inl _), h => nomatch h
  | .inr (.inr _), .inr (.inr _), h => h

namespace Renaming

variable {ρ : Renaming}

/-- What has been read off a tangle, with new names. -/
def reading (ρ : Renaming) (R : Reading) : Reading :=
  (R.1.mapEnds (End.map id ρ.number id), R.2.map (Prod.map ρ.label id))

theorem readLayer_layer (hρ : Injective ρ.number) (m : ℕ) (R : Reading)
    (l : SimpleTangle Label Vertex) :
    readLayer m (ρ.reading R) (ρ.layer l) = ρ.reading (readLayer m R l) := by
  have hφ := injective_map hρ
  have hc : ∀ (t : ℕ → ℕ) ε, End.map id ρ.number id (End.map t id id ε) =
      End.map t id id (End.map id ρ.number id ε) := by
    rintro t (i | ⟨v, l⟩ | c) <;> rfl
  obtain ⟨d, L⟩ := R
  obtain ⟨A, v | a | ⟨a, u⟩ | ⟨a, b, o⟩, B⟩ := l <;>
    simp only [readLayer, layer, piece, reading, Sum.map_inl, Sum.map_inr, List.length_map]
  · refine Prod.ext ?_ rfl
    have h : ∀ p, ((d.mapEnds (End.map id ρ.number id)).mapEnds fun ε => if ε = End.tangle p then
          End.leg (ρ.number v.number) 0 else ε.map (fun i => if i < p then i else i + 1) id id) =
        (d.mapEnds fun ε => if ε = End.tangle p then End.leg v.number 0 else
          ε.map (fun i => if i < p then i else i + 1) id id).mapEnds
            (End.map id ρ.number id) := fun p => by
      rw [mapEnds_mapEnds, mapEnds_mapEnds]
      refine congrArg d.mapEnds (funext ?_)
      rintro (i | ⟨w, l⟩ | c)
      · change (if End.tangle i = End.tangle p then _ else _) =
          End.map id ρ.number id (if End.tangle i = End.tangle p then _ else _)
        split_ifs <;> rfl
      all_goals rfl
    simp only [TrivalentIsotopy.vertex, vertex, h]
    cases v.away 1 <;> cases v.away 2 <;> rfl
  · rw [contract_mapEnds hφ]
    refine Prod.ext rfl ?_
    simp only [List.map_append, List.map_map]
    rfl
  · refine Prod.ext ?_ rfl
    simp only [cup]
    rw [mapEnds_comm (hc _)]
    cases u <;> rfl
  · refine Prod.ext ?_ rfl
    have h : ∀ p c, cross p o c (d.mapEnds (End.map id ρ.number id)) =
        (cross p o c d).mapEnds (End.map id ρ.number id) := fun p c => by
      refine Eq.trans (congrArg (mapEnds _) ?_) (mapEnds_comm (hc _) _)
      exact (congrArg (insertAt _ _) (insertAt_mapEnds hφ (End.tangle (p + 1)) _ d)).trans
        (insertAt_mapEnds hφ (End.tangle p) _ _)
    exact congrArg (setChords · _) (h _ _)

/-- **The reading of a picture with new names.** -/
theorem read_map_layer (hρ : Injective ρ.number) (w : List (SimpleTangle Label Vertex)) :
    read [] (w.map ρ.layer) = ρ.reading (read [] w) := by
  rw [read, List.foldl_map]
  change w.foldl (fun R l => readLayer 0 R (ρ.layer l)) (ρ.reading (readRow [])) = _
  exact List.foldl_hom ρ.reading fun R l => readLayer_layer hρ 0 R l

end Renaming

end RefinedNotions.TrivalentIsotopy
