import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.PairMap

/-!
# Maps at one crossing of the cube

A map at a crossing is the map at a pair of rows of the factorization of a resolution, so what is
known of those applies: it acts on the two rows of that crossing and commutes with the maps at
other crossings.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {D : LinkDiagram}

lemma crossingRow_inj {c c' : Fin D.numCrossings} {t t' : Fin 2} :
    crossingRow D c t = crossingRow D c' t' ↔ c = c' ∧ t = t' :=
  PairMap.row_inj

lemma mem_replacePart {c : Fin D.numCrossings} {S : Finset (Fin (numRows D))}
    {T : Finset (Fin 2)} {r : Fin (numRows D)} :
    r ∈ replacePart D c S T ↔
      (r ∈ S ∧ ∀ t, crossingRow D c t ≠ r) ∨ ∃ t ∈ T, crossingRow D c t = r :=
  PairMap.mem_replaceSet

lemma mem_localPart {c : Fin D.numCrossings} {S : Finset (Fin (numRows D))} {t : Fin 2} :
    t ∈ localPart D c S ↔ crossingRow D c t ∈ S :=
  PairMap.mem_localSet

@[simp] lemma localPart_replacePart (c : Fin D.numCrossings) (S : Finset (Fin (numRows D)))
    (T : Finset (Fin 2)) : localPart D c (replacePart D c S T) = T :=
  PairMap.localSet_replaceSet c S T

@[simp] lemma replacePart_replacePart (c : Fin D.numCrossings) (S : Finset (Fin (numRows D)))
    (T T' : Finset (Fin 2)) :
    replacePart D c (replacePart D c S T) T' = replacePart D c S T' :=
  PairMap.replaceSet_replaceSet c S T T'

lemma replacePart_localPart (c : Fin D.numCrossings) (S : Finset (Fin (numRows D))) :
    replacePart D c S (localPart D c S) = S :=
  PairMap.replaceSet_localSet c S

lemma crossingMap_apply (c : Fin D.numCrossings)
    (U : Fin 2 → Matrix (Fin 2) (Fin 2) (MarkRing D)) (f : ResolutionChain D)
    (S : Finset (Fin (numRows D))) :
    crossingMap D c U f S = ∑ T, localEntry U (localPart D c S) T * f (replacePart D c S T) :=
  rfl

lemma crossingMap_comm {b c : Fin D.numCrossings} (h : b ≠ c)
    (U V : Fin 2 → Matrix (Fin 2) (Fin 2) (MarkRing D)) (f : ResolutionChain D) :
    crossingMap D b U (crossingMap D c V f) = crossingMap D c V (crossingMap D b U f) :=
  PairMap.map_comm h U V f

end Canon.LinkHomology.KhovanovRozansky
