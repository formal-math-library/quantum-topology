/-
The two conditions on the numbers of normal discs agree.
-/
import Canon.Lemmas.NormalSurfaces.Counting.Bridge
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.FlatBands

/-!
# Numbers of normal discs

Vectors with one type of square at most in each tetrahedron have seven entries for a tetrahedron
in `NormalSurfaces.HasOneSquareType`, and ten in `NormalSurfaces.Retriangulate.IsDiscNumbers`,
where the last three are the numbers of octagons.

## Main results

* `Links5.isDiscNumbers_extendCoordinates_iff`: the two conditions agree.
* `Links5.isDiscNumbers_iff`: the condition on ten entries is the one on the first seven, together
  with the absence of octagons.
-/

open NormalSurfaces NormalSurfaces.Retriangulate

namespace Links5

variable {n : ℕ}

/-- Ten numbers in each tetrahedron are numbers of triangles and squares exactly when the first
seven have one type of square at most and there is no octagon. The map `f` numbers the
tetrahedra. -/
theorem isDiscNumbers_iff {τ : Type} {f : Fin n → τ} (hf : f.Surjective) {x : τ × Fin 10 → ℕ} :
    IsDiscNumbers x ↔ HasOneSquareType (fun p => x (f p.1, p.2.castLE (by norm_num))) ∧
      ∀ t (k : Fin 10), 7 ≤ k.val → x (t, k) = 0 := by
  refine ⟨fun h => ⟨fun t k l hk hl hxk hxl => ?_, h.octagon⟩, fun ⟨h, h'⟩ => ⟨fun t => ?_, h'⟩⟩
  · by_contra hne
    exact (h.compatible (f t) (k.castLE (by norm_num)) (l.castLE (by norm_num)) hk hl
      fun e => hne (Fin.castLE_injective _ e)).elim hxk hxl
  · obtain ⟨t, rfl⟩ := hf t
    intro k l hk hl hne
    by_contra! hc
    have hk7 : k.val < 7 := not_le.1 fun h => hc.1 (h' _ k h)
    have hl7 : l.val < 7 := not_le.1 fun h => hc.2 (h' _ l h)
    exact hne (Fin.ext (congrArg Fin.val (h t ⟨k, hk7⟩ ⟨l, hl7⟩ hk hl hc.1 hc.2) :))

/-- **The two conditions agree.** Seven numbers in each tetrahedron, read as ten without octagons,
are numbers of triangles and squares exactly when they have one type of square at most. -/
theorem isDiscNumbers_extendCoordinates_iff {x : Fin n × Fin 7 → ℕ} :
    IsDiscNumbers (extendCoordinates x) ↔ HasOneSquareType x := by
  rw [isDiscNumbers_iff Function.surjective_id]
  simp only [id, extendCoordinates_castLE]
  exact and_iff_left fun t k hk => dif_neg hk.not_gt

end Links5
