import Canon.Lemmas.NormalSurface.Gluing.CompatibleCoordinates
import Canon.Lemmas.NormalSurface.Gluing.CoordinateEquations
import Canon.Lemmas.NormalSurfaces.Counting.Bridge
import Canon.Lemmas.NormalSurfaces.Crushing.FlatLevels
import Canon.Lemmas.Topology.TetrahedralGluing.MoveSequences
import Canon.Published3.NormalSurface.Admissible

/-!
# Flat coordinates are admissible vectors

A proof about crushing triangulations describes normal surfaces in a gluing of all faces of finitely
many tetrahedra by ten coordinates in each tetrahedron, of which the last three, the numbers of
octagons, vanish.  The first seven form an admissible vector in the official sense.

## Main results

* `Published3.Links.FlatCoordinates.isFlatCoordinates_iff`
-/

open NormalSurface NormalSurfaces TetrahedralGluing

namespace Published3.Links.FlatCoordinates

variable {n : ℕ}

/-- In a gluing of all faces, the vectors of normal surfaces satisfy the matching equations and have
one type of square at most in each tetrahedron. -/
theorem isFlatCoordinates_of_hasNormalCoordinates {g : TetrahedralGluing (Fin n)}
    {S : Set g.toPartialGluing.space} {y : Fin n × Fin 7 → ℕ}
    (h : HasNormalCoordinates g.toPartialGluing S y) :
    IsFlatCoordinates g (extendCoordinates y) := by
  let f : g.space → g.toPartialGluing.space := Quot.map id fun _ _ ⟨a, h₀, h₁, h₂⟩ =>
    ⟨a, _, _, rfl, h₀, h₁, h₂⟩
  have hp : g.HasPieceCoordinates (f ⁻¹' S) (extendCoordinates y) :=
    hasNormalCoordinates_iff_pieces.1 h
  exact ⟨g.arcSum_eq_of_hasPieceCoordinates hp,
    HasPieceCoordinates.isCompatible g hp (octagons_extendCoordinates y),
    fun t k hk => dif_neg (Nat.not_lt.2 hk)⟩

/-- **Flat coordinates are admissible vectors**: the coordinates of the octagons vanish, and the
others, after a numbering of the tetrahedra, form an official admissible vector. -/
theorem isFlatCoordinates_iff {τ : Type} (g : TetrahedralGluing τ) (e : τ ≃ Fin n)
    (x : τ × Fin 10 → ℕ) : IsFlatCoordinates g x ↔
      ∃ y, Published3.NormalSurface.IsAdmissible (g.reindex e).toPartialGluing y ∧
        ∀ t k, x (t, k) = extendCoordinates y (e t, k) := by
  have harc : ∀ {y : Fin n × Fin 7 → ℕ}, (∀ t k, x (t, k) = extendCoordinates y (e t, k)) →
      ∀ t a b, arcSum x (t, a) b = arcSum (extendCoordinates y) (e t, a) b := fun h t a b => by
    simp only [arcSum, h]
  constructor
  · intro h
    let y : Fin n × Fin 7 → ℕ := fun p => x (e.symm p.1, p.2.castLE (by norm_num))
    have hy : ∀ t k, x (t, k) = extendCoordinates y (e t, k) := fun t k => by
      by_cases hk : k.val < 7
      · simp [extendCoordinates, y, hk]
      · simp [extendCoordinates, hk, h.octagon t k (not_lt.1 hk)]
    refine ⟨y, exists_hasNormalCoordinates (fun t a u σ hp b hb => ?_)
      fun t k l hk hl hxk hxl => ?_, hy⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
      have hb' : (g.reindex e).vertexMap (t, a) b ≠ ((g.reindex e).partner (t, a)).2 := fun e' =>
        hb (((g.reindex e).vertexMap (t, a)).injective
          (e'.trans ((g.reindex e).vertexMap_self (t, a)).symm))
      have hm := h.matching (e.symm t, a) b
      rw [harc hy, e.apply_symm_apply, arcSum_extendCoordinates y t hb] at hm
      rw [hm, ← arcSum_extendCoordinates y _ hb']
      exact harc hy _ _ _
    · by_contra hkl
      exact (h.compatible (e.symm t) (k.castLE (by norm_num)) (l.castLE (by norm_num)) hk hl
        fun e' => hkl (Fin.castLE_injective _ e')).elim hxk hxl
  · rintro ⟨y, ⟨S, hS⟩, hy⟩
    have h := isFlatCoordinates_of_hasNormalCoordinates hS
    refine ⟨fun f b => ?_, fun t k l hk hl hkl => ?_, fun t k hk => ?_⟩
    · have hm := h.matching (e f.1, f.2) b
      simp only [reindex, e.symm_apply_apply] at hm
      exact (harc hy f.1 f.2 b).trans (hm.trans (harc hy _ _ _).symm)
    · simp only [hy]
      exact h.compatible (e t) k l hk hl hkl
    · rw [hy, h.octagon _ k hk]

end Published3.Links.FlatCoordinates
