/-
The vertices of a path of a rim through a seam.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PartTurns
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.GluedPaths

/-!
# The vertices of a seamed path

An arc of the rim on a seamed surface is made of an arc of the band of one part, the upright edge
and an arc of the band of the other part.  If the two arcs pass the vertices of two paths, the
seamed arc passes those of the glued path.

## Main results

* `ofFn_gluedPath`: the vertices of a glued path.
* `vert_seamArc`, `vert_seamArc_append`: **the vertices of the seamed arc**, in one piece and in
  two.
-/

noncomputable section

namespace ShortProofs.TuraevViroExtended

open PreAbstractSimplicialComplex Function

variable {n n₀ n₁ mA mR : ℕ} {ι ι₀ ι₁ Rm Rm₀ Rm₁ : Type}

/-- The vertices of a glued path are those of the second path, then those of the first. -/
theorem ofFn_gluedPath (gA : Fin n₁ → Fin n) (gR : Fin n₀ → Fin n) (vA : Fin (mA + 1) → Fin n₁)
    (vR : Fin (mR + 1) → Fin n₀) :
    List.ofFn (gluedPath gA gR vA vR) = (List.ofFn vR).map gR ++ (List.ofFn vA).map gA := by
  refine List.ext_getElem (by simp; omega) fun c hc _ => ?_
  rw [List.getElem_ofFn]
  rcases Nat.lt_or_ge c (mR + 1) with h | h
  · rw [List.getElem_append_left (by simpa using h), List.getElem_map, List.getElem_ofFn,
      gluedPath_of_le (d := ⟨c, h⟩) rfl]
  · have hc' : c - (mR + 1) < mA + 1 := by
      simp only [List.length_ofFn] at hc
      omega
    rw [List.getElem_append_right (by simpa using h), List.getElem_map, List.getElem_ofFn,
      gluedPath_of_lt (d := ⟨c - (mR + 1), hc'⟩) (show c = mR + 1 + (c - (mR + 1)) by omega)]
    simp

variable {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₀ : PreAbstractSimplicialComplex (Fin n₀)} {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {S : _root_.TuraevViro.DiscClosure K P v} {S₀ : _root_.TuraevViro.DiscClosure K₀ P₀ v₀}
  {S₁ : _root_.TuraevViro.DiscClosure K₁ P₁ v₁} {i₀ : Fin n₀ → Fin n} {i₁ : Fin n₁ → Fin n}
  (f₀ : IsTurnPart S S₀ i₀) (f₁ : IsTurnPart S S₁ i₁) {j : Rm → K.Dart} {j₀ : Rm₀ → K₀.Dart}
  {j₁ : Rm₁ → K₁.Dart} {vR : Fin (mR + 1) → Fin n₀} {vA : Fin (mA + 1) → Fin n₁}
  {F : List Rm₀} {A : List Rm₁} {u : K.Dart}

/-- The vertices of an arc through the seam, given as one list of sides. -/
theorem vert_seamArc {L : List Rm} (hL : L ≠ []) (hA : A ≠ []) (hF : F ≠ [])
    (hmap : L.map j = F.map (f₀.dart ∘ j₀) ++ u :: A.map (f₁.dart ∘ j₁))
    (hu : u.1.1 = i₀ (j₀ (F.getLast hF)).1.2)
    (hvR : (F.map j₀).map S₀.toMap.vert ++ [S₀.toMap.vert (S₀.toMap.flip (j₀ (F.getLast hF)))] =
      List.ofFn vR)
    (hvA : (A.map j₁).map S₁.toMap.vert ++ [S₁.toMap.vert (S₁.toMap.flip (j₁ (A.getLast hA)))] =
      List.ofFn vA) :
    (L.map j).map S.toMap.vert ++ [S.toMap.vert (S.toMap.flip (j (L.getLast hL)))] =
      List.ofFn (gluedPath i₁ i₀ vA vR) := by
  have hlast : j (L.getLast hL) = f₁.dart (j₁ (A.getLast hA)) := by
    rw [← List.getLast_map (f := j) (h := by simpa using hL)]
    simp [hmap, hA]
  rw [hlast, f₁.flip_dart, hmap, ofFn_gluedPath, ← hvR, ← hvA]
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append, List.nil_append]
  congr 1
  congr 1

/-- The vertices of an arc through the seam, given in two pieces. -/
theorem vert_seamArc_append {AP AQ : List Rm} (hQ : AQ ≠ []) (hA : A ≠ []) (hF : F ≠ [])
    (hAP : AP.map j = F.map (f₀.dart ∘ j₀) ++ [u]) (hAQ : AQ.map j = A.map (f₁.dart ∘ j₁))
    (hu : u.1.1 = i₀ (j₀ (F.getLast hF)).1.2)
    (hvR : (F.map j₀).map S₀.toMap.vert ++ [S₀.toMap.vert (S₀.toMap.flip (j₀ (F.getLast hF)))] =
      List.ofFn vR)
    (hvA : (A.map j₁).map S₁.toMap.vert ++ [S₁.toMap.vert (S₁.toMap.flip (j₁ (A.getLast hA)))] =
      List.ofFn vA) :
    ((AP ++ AQ).map j).map S.toMap.vert ++ [S.toMap.vert (S.toMap.flip (j (AQ.getLast hQ)))] =
      List.ofFn (gluedPath i₁ i₀ vA vR) := by
  have e := vert_seamArc f₀ f₁ (L := AP ++ AQ) (by simp [hQ]) hA hF
    (by rw [List.map_append, hAP, hAQ, List.append_assoc, List.singleton_append]) hu hvR hvA
  rwa [List.getLast_append_of_right_ne_nil _ _ hQ] at e

end ShortProofs.TuraevViroExtended
