/-
Moving the fold of an associator across the gluing of the last strand.
-/
import Canon.Lemmas.StrandChord.GlueSlide
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.GlueCabling
import Canon.Lemmas.StrandChord.GlueSupport
import Canon.Lemmas.StrandChord.GluePush
import Canon.Lemmas.StrandChord.Zigzag

/-!
# The fold under the gluing of the last strand

Take three strands and glue the last one below the middle one, as the closure of a braid does
after a stabilisation.  The element `ω = capFold R Φ`, cabled along its first strand, can be
placed at the bottom, with its fold on the middle strand, or on top, with its fold on the last
strand.  After the gluing the fold is at the same place in both cases, and only the cabled end
points differ: they lie at the bottom of the two glued strands, or on top of them.  Pushing a
cabled strand from the bottom to the top (`CompletedChordAlgebra.glue_pull_eq_of_first_of_last`)
shows that the two gluings agree, whatever stands between.

* `StrandChord.glue_mul_pull_capFold`: the statement, for every element in the middle.
-/

namespace StrandChord

open CompletedChordAlgebra

variable {R : Type*} [CommRing R]

/-- On three strands glue the last strand below the middle one.  Then `ω`, cabled along its
first strand onto the first and the last strand and placed at the bottom, may be replaced by
`ω`, cabled onto the first and the middle strand and placed on top: in the glued strand the
fold stays where it is, and the cabled end points go from the bottom of both strands to the
top. -/
theorem glue_mul_pull_capFold (Φ Y : CompletedChordAlgebra R (Fin 3)) :
    glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
        (Y * pull R ![some 0, some 1, some 0] (capFold R Φ)) =
      glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
        (pull R ![some 0, some 0, some 1] (capFold R Φ) * Y) := by
  obtain ⟨Y', hY'⟩ : ∃ Y' : CompletedChordAlgebra R (Fin 7), Y' =
      pull R ![some 0, some 1, some 2, none, none, none, none] Y := ⟨_, rfl⟩
  obtain ⟨Φ', hΦ'⟩ : ∃ Φ' : CompletedChordAlgebra R (Fin 7), Φ' =
      pull R ![none, none, none, some 1, some 2, some 0, some 0] Φ := ⟨_, rfl⟩
  have hsY : SupportedOn R ({0, 1, 2} : Set (Fin 7)) Y' := by
    rw [hY']
    refine (supportedOn_pull _ Y).mono ?_
    intro a ha
    fin_cases a <;> simp_all
  have hsΦ : SupportedOn R ({3, 4, 5, 6} : Set (Fin 7)) Φ' := by
    rw [hΦ']
    refine (supportedOn_pull _ Φ).mono ?_
    intro a ha
    fin_cases a <;> simp_all
  have hcomm : Y' * Φ' = Φ' * Y' :=
    (commute_of_supportedOn_of_disjoint (by
      rw [Set.disjoint_left]
      intro a ha hb
      fin_cases a <;> simp_all) hsY hsΦ).eq
  -- the left side
  have hL : glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
      (Y * pull R ![some 0, some 1, some 0] (capFold R Φ)) =
      glue R ![((0 : Fin 2), 1), (1, 4), (1, 1), (1, 2), (1, 3), (0, 0), (1, 0)]
        ![false, false, false, false, true, false, false] (Y' * Φ') := by
    have e1 : glue R ![((0 : Fin 3), 1), (1, 2), (2, 1), (1, 0), (1, 1), (0, 0), (2, 0)]
        ![false, false, false, false, true, false, false] Y' = Y := by
      rw [hY', glue_pull_of_injective (e := (![0, 1, 2] : Fin 3 → Fin 7)) (by decide) (by decide)]
      have h1 : (fun s : Fin 3 => (![((0 : Fin 3), 1), (1, 2), (2, 1), (1, 0), (1, 1), (0, 0),
          (2, 0)] : Fin 7 → Fin 3 × ℕ) ((![0, 1, 2] : Fin 3 → Fin 7) s)) =
          fun s : Fin 3 => (s, (![1, 2, 1] : Fin 3 → ℕ) s) := by
        funext s
        fin_cases s <;> rfl
      have h2 : (fun s : Fin 3 => (![false, false, false, false, true, false, false] :
          Fin 7 → Bool) ((![0, 1, 2] : Fin 3 → Fin 7) s)) = fun _ => false := by
        funext s
        fin_cases s <;> rfl
      rw [h1, h2, glue_self]
    have e2 : glue R ![((0 : Fin 3), 1), (1, 2), (2, 1), (1, 0), (1, 1), (0, 0), (2, 0)]
        ![false, false, false, false, true, false, false] Φ' =
        pull R ![some 0, some 1, some 0] (capFold R Φ) := by
      rw [hΦ']
      unfold capFold
      exact (pull_glue R (by decide) (by decide) (by decide) (by decide) Φ).symm
    rw [← e1, ← e2, ← glue_mul_of_last (by decide) (S := ({0, 1, 2} : Set (Fin 7))) (by decide)
      hsY Φ']
    exact glue_glue R (by decide) (by decide) _ _ (by decide) (by decide) (by decide) (by decide)
      _
  -- the right side
  have hR : glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
      (pull R ![some 0, some 0, some 1] (capFold R Φ) * Y) =
      glue R ![((0 : Fin 2), 0), (1, 3), (1, 0), (1, 1), (1, 2), (0, 1), (1, 4)]
        ![false, false, false, false, true, false, false] (Φ' * Y') := by
    have e1 : glue R ![((0 : Fin 3), 0), (1, 0), (2, 0), (2, 1), (2, 2), (0, 1), (1, 1)]
        ![false, false, false, false, true, false, false] Y' = Y := by
      rw [hY', glue_pull_of_injective (e := (![0, 1, 2] : Fin 3 → Fin 7)) (by decide) (by decide)]
      have h1 : (fun s : Fin 3 => (![((0 : Fin 3), 0), (1, 0), (2, 0), (2, 1), (2, 2), (0, 1),
          (1, 1)] : Fin 7 → Fin 3 × ℕ) ((![0, 1, 2] : Fin 3 → Fin 7) s)) =
          fun s : Fin 3 => (s, (![0, 0, 0] : Fin 3 → ℕ) s) := by
        funext s
        fin_cases s <;> rfl
      have h2 : (fun s : Fin 3 => (![false, false, false, false, true, false, false] :
          Fin 7 → Bool) ((![0, 1, 2] : Fin 3 → Fin 7) s)) = fun _ => false := by
        funext s
        fin_cases s <;> rfl
      rw [h1, h2, glue_self]
    have e2 : glue R ![((0 : Fin 3), 0), (1, 0), (2, 0), (2, 1), (2, 2), (0, 1), (1, 1)]
        ![false, false, false, false, true, false, false] Φ' =
        pull R ![some 0, some 0, some 1] (capFold R Φ) := by
      have e3 : glue R ![((0 : Fin 3), 0), (1, 0), (2, 0), (2, 1), (2, 2), (0, 1), (1, 1)]
          ![false, false, false, false, true, false, false] Φ' =
          glue R ![((0 : Fin 3), 1), (1, 1), (2, 2), (2, 0), (2, 1), (0, 0), (1, 0)]
            ![false, false, false, false, true, false, false] Φ' :=
        glue_congr_of_supportedOn (by decide) (by decide) (S := ({3, 4, 5, 6} : Set (Fin 7)))
          (by decide) (by decide) (by decide) hsΦ
      rw [e3, hΦ']
      unfold capFold
      exact (pull_glue R (by decide) (by decide) (by decide) (by decide) Φ).symm
    rw [← e1, ← e2, ← glue_mul_of_first (by decide) (S := ({0, 1, 2} : Set (Fin 7))) (by decide)
      Φ' hsY]
    exact glue_glue R (by decide) (by decide) _ _ (by decide) (by decide) (by decide) (by decide)
      _
  -- pushing the cabled strand
  have hpush : glue R ![((0 : Fin 2), 1), (1, 4), (1, 1), (1, 2), (1, 3), (0, 0), (1, 0)]
      ![false, false, false, false, true, false, false] (Y' * Φ') =
      glue R ![((0 : Fin 2), 0), (1, 3), (1, 0), (1, 1), (1, 2), (0, 1), (1, 4)]
        ![false, false, false, false, true, false, false] (Y' * Φ') := by
    have e : Y' * Φ' = pull R (![some 0, some 1, some 2, some 4, some 5, some 3, some 3] :
        Fin 7 → Option (Fin 6))
        (pull R ![some 0, some 1, some 2, none, none, none] Y *
          pull R ![none, none, none, some 0, some 1, some 2] Φ) := by
      have hf1 : (fun c => ((![some 0, some 1, some 2, some 4, some 5, some 3, some 3] :
          Fin 7 → Option (Fin 6)) c).bind ![some 0, some 1, some 2, none, none, none]) =
          (![some 0, some 1, some 2, none, none, none, none] : Fin 7 → Option (Fin 3)) := by
        decide
      have hf2 : (fun c => ((![some 0, some 1, some 2, some 4, some 5, some 3, some 3] :
          Fin 7 → Option (Fin 6)) c).bind ![none, none, none, some 0, some 1, some 2]) =
          (![none, none, none, some 1, some 2, some 0, some 0] : Fin 7 → Option (Fin 3)) := by
        decide
      rw [map_mul, pull_pull, pull_pull, hf1, hf2, hY', hΦ']
    have h1 : Function.Injective (![((0 : Fin 2), 1), (1, 4), (1, 1), (1, 2), (1, 3), (0, 0),
        (1, 0)] : Fin 7 → Fin 2 × ℕ) := by decide
    have h2 : Function.Injective (![((0 : Fin 2), 0), (1, 3), (1, 0), (1, 1), (1, 2), (0, 1),
        (1, 4)] : Fin 7 → Fin 2 × ℕ) := by decide
    rw [e]
    refine glue_pull_eq_of_first_of_last R (j := 3) h1 h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ _
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  rw [hL, hpush, hcomm, hR]

end StrandChord
