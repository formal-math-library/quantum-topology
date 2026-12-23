/-
Two neighbouring letters of a braid word that cancel.
-/
import Canon.Lemmas.LinkPoly.MortonCromwell.Contraction

/-!
# Letters that cancel

* `Published3.letterMatrix_mul_letterMatrix_eq_one`: two letters at the same place act by inverse
  operators when the operators on the two tensor factors are inverse to each other.
-/

namespace Published3

/-- Two letters at the same place cancel when their operators on two factors do. -/
theorem letterMatrix_mul_letterMatrix_eq_one {K : Type*} [CommRing K] {N m : ℕ} [NeZero N]
    (X X' Y Y' : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (i : Fin (m - 1)) (b b' : Bool)
    (h : (bif b then X else X') * (bif b' then Y else Y') = 1) :
    YangBaxter.letterMatrix X X' m (i, b) * YangBaxter.letterMatrix Y Y' m (i, b') = 1 := by
  have : NeZero (N * N) := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne N)⟩
  rw [LinkPoly.MortonCromwell.letterMatrix_mul_letterMatrix X X' Y Y' 1 1 i b b' true h]
  ext s t
  rw [YangBaxter.letterMatrix, Bool.cond_self, Matrix.one_apply, Matrix.one_apply, ← ite_and]
  refine if_congr ⟨fun ⟨h, h'⟩ => funext fun j => ?_, fun h => h ▸ ⟨fun _ _ _ => rfl, rfl⟩⟩ rfl rfl
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  by_cases hj : (j : ℕ) = i
  · rwa [show j = ⟨i, by omega⟩ from Fin.ext hj]
  · by_cases hj' : (j : ℕ) = i + 1
    · rwa [show j = ⟨i + 1, by omega⟩ from Fin.ext hj']
    · exact h j hj hj'

end Published3
