import Canon.Lemmas.Tangle.Higher.Configuration
import Canon.Lemmas.Tangle.Higher.Squash

/-!
# Two points in neighbouring gaps

The configuration of the points `0` and `4` of the line, as a tangle of dimension zero at the
level `(2)` of the standard intervals: one point in each of the two gaps.

## Main definitions and results

* `HigherTangle.twoGaps`, `HigherTangle.twoGaps_piece`.
-/

open CategoryTheory Simplicial Opposite

namespace HigherTangle

open HigherBord

/-- The multi-index of length one with the entry `a`. -/
abbrev oneIndex (a : ℕ) : Fin (1 + 0) → SimplexCategory := fun _ => ⦋a⦌

/-- The configuration of the two points `0` and `4` of the line, in the two gaps between the
standard intervals `[-3, -1]`, `[1, 3]`, `[5, 7]`. -/
noncomputable def twoGaps : TangSimplex 0 1 0 (fun i => (oneIndex 2 i).len) 0 where
  I _ := standardIntervals _ 0
  M := sheetSet {((0 : Fin 0 → ℝ), fun _ : Fin 1 => (0 : ℝ)), (0, fun _ => 4)}
    fun _ => standardIntervals _ 0
  subset_box _ hx := hx.2
  isBounded := sheetSet_isBounded (Set.toFinite _) _
  isClosed := sheetSet_isClosed (Set.toFinite _) _
  proper := sheetSet_proper (Set.toFinite _) _
  submersion := sheetSet_submersion (Set.toFinite _) _
  cut_submersive := sheetSet_cut_submersive (Set.toFinite _) _ fun p hp b j s => by
    rcases hp with rfl | hp
    · exact not_zero_mem_standardIntervals j s
    · rw [Set.mem_singleton_iff.1 hp]
      rintro ⟨h1, h2⟩
      simp only [standardIntervals] at h1 h2
      have h3 : ((j : ℕ) : ℝ) ≤ 1 ∨ (2 : ℝ) ≤ ((j : ℕ) : ℝ) := by
        rcases le_or_gt (j : ℕ) 1 with h | h
        · exact Or.inl (by exact_mod_cast h)
        · exact Or.inr (by exact_mod_cast (show 2 ≤ (j : ℕ) from h))
      rcases h3 with h | h <;> linarith
  framing s := Framing.ofEuclidean
    (isSubmanifold := exists_isLocalEquation_fibre_sheetSet (Set.toFinite _) _ s)
    (toFun := fun _ _ => basePoint 0 1 0)
    (continuous_toFun := continuous_const)
    (map_zero := fun x => (Submodule.range_starProjection _).trans
      ((congrArg Submodule.orthogonal
        (tangentSpace_fibre_sheetSet (Set.toFinite _) _ s x.1 x.2)).trans
          orthogonal_ker_fibrePointMap).symm)
    (map_one := fun _ => Submodule.range_starProjection _)
  continuous_framing := continuous_const

/-- Each of the two gaps holds one point of the configuration. -/
theorem twoGaps_piece (c : ∀ i, Fin (oneIndex 2 (Fin.castAdd 0 i)).len) :
    {x | x ∈ twoGaps.piece c ∧ x.2.2 = ExtSimplex.vertex 0} =
      {((0 : Fin 0 → ℝ), (fun _ : Fin (1 + 0) => 4 * ((c 0 : ℕ) : ℝ)), ExtSimplex.vertex 0)} := by
  ext ⟨x, t, s⟩
  have hc : (c 0 : ℕ) = 0 ∨ (c 0 : ℕ) = 1 := by
    have : (c 0 : ℕ) < 2 := (c 0).2
    omega
  have ht : t = fun _ => t 0 := funext fun i => congrArg t (Fin.ext (by omega))
  constructor
  · rintro ⟨⟨⟨hA, hbox⟩, hgap⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hgap 0
    change 4 * ((((c 0).castSucc : Fin _) : ℕ) : ℝ) - 1 < t 0 at h1
    change t 0 < 4 * ((((c 0).succ : Fin _) : ℕ) : ℝ) - 3 at h2
    rw [Fin.val_castSucc] at h1
    rw [Fin.val_succ] at h2
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (ht.trans (funext fun _ => ?_)) rfl)
    rcases hA with e | e
    · have e0 : t 0 = 0 := congrFun (congrArg Prod.snd e) 0
      rcases hc with h | h <;> rw [h] at h1 h2 ⊢ <;> norm_num at h1 h2 ⊢ <;> linarith
    · have e0 : t 0 = 4 := congrFun (congrArg Prod.snd (Set.mem_singleton_iff.1 e)) 0
      rcases hc with h | h <;> rw [h] at h1 h2 ⊢ <;> norm_num at h1 h2 ⊢ <;> linarith
  · intro e
    obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    refine ⟨⟨⟨?_, fun i => ?_⟩, fun i => ?_⟩, rfl⟩
    · rcases hc with h | h
      · exact Or.inl (Prod.ext rfl (funext fun _ => by simp [h]))
      · exact Or.inr (Prod.ext rfl (funext fun _ => by simp [h]))
    · rcases hc with h | h <;>
        (constructor <;> norm_num [standardIntervals, h])
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      constructor
      · change 4 * ((c 0 : ℕ) : ℝ) - 1 < 4 * ((c 0 : ℕ) : ℝ)
        linarith
      · change 4 * ((c 0 : ℕ) : ℝ) < 4 * (((c 0 : ℕ) + 1 : ℕ) : ℝ) - 3
        push_cast
        linarith

end HigherTangle
