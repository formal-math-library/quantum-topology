import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.GluedRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WordWeb

/-!
# Parts of open webs

Consecutive vertices of an open web and their edges form a web. If two such parts have one common
vertex, the web is glued from them.

## Main definitions

* `WebsterWilliamson.openWeb.part`: the map to the web of consecutive vertices.

## Main results

* `WebsterWilliamson.openWeb.isGlued_part`: the web is glued from two parts.
-/

noncomputable section

namespace WebsterWilliamson.openWeb

variable {N m : ℕ} (K : Fin m → Set ℕ)

theorem edge_eq_iff {x : Fin (m + 1)} {p q : Fin N} :
    (openWeb K).edge x p = (openWeb K).edge x q ↔
      ∀ a : Fin m, a.castSucc = x ∨ a.succ = x → intervals (K a) p = intervals (K a) q := by
  refine intervals_eq_iff.trans ⟨fun h a ha ↦ intervals_eq_iff.2 fun c hc ↦ h c ⟨a, ha, hc⟩, ?_⟩
  rintro h c ⟨a, ha, hc⟩
  exact intervals_eq_iff.1 (h a ha) c hc

/-- The first edge has the partition of the first vertex. -/
theorem edge_zero_eq_iff {K : Fin (m + 1) → Set ℕ} {p q : Fin N} :
    (openWeb K).edge (0 : Fin (m + 2)) p = (openWeb K).edge (0 : Fin (m + 2)) q ↔
      intervals (K 0) p = intervals (K 0) q := by
  rw [edge_eq_iff]
  refine ⟨fun h ↦ h 0 (.inl rfl), fun h a ha ↦ ?_⟩
  obtain ha | ha := ha
  · rwa [Fin.castSucc_eq_zero_iff.1 ha]
  · exact (Fin.succ_ne_zero _ ha).elim

/-- The last edge has the partition of the last vertex. -/
theorem edge_last_eq_iff {K : Fin (m + 1) → Set ℕ} {p q : Fin N} :
    (openWeb K).edge (Fin.last (m + 1)) p = (openWeb K).edge (Fin.last (m + 1)) q ↔
      intervals (K (Fin.last m)) p = intervals (K (Fin.last m)) q := by
  rw [edge_eq_iff]
  refine ⟨fun h ↦ h _ (.inr rfl), fun h a ha ↦ ?_⟩
  obtain ha | ha := ha
  · exact (Fin.castSucc_ne_last _ ha).elim
  · rwa [Fin.succ_eq_last_succ.1 ha]

variable {K} {m' m'' : ℕ} {K' : Fin m' → Set ℕ} {K'' : Fin m'' → Set ℕ} {s : ℕ}

/-- The map to the web of the `m'` vertices from `s` on. -/
def part (s : ℕ) (h : s + m' ≤ m) (hK : ∀ a : Fin m', K ⟨s + a, by omega⟩ = K' a) :
    (openWeb (N := N) K).Hom (openWeb K') where
  vertex (a : Fin m') := (⟨s + a, by omega⟩ : Fin m)
  edge (x : Fin (m' + 1)) := (⟨s + x, by omega⟩ : Fin (m + 1))
  left_vertex _ := rfl
  right_vertex _ := rfl
  vertex_eq a _ _ h := (congrArg (intervals · _) (hK a)).symm.trans
    (h.trans (congrArg (intervals · _) (hK a)))
  edge_eq x _ _ hx := (edge_eq_iff _).2 fun a ha ↦ hK a ▸ (edge_eq_iff K).1 hx ⟨s + a, by omega⟩
    (ha.imp (by rintro rfl; rfl) (by rintro rfl; rfl))

/-- An open web is glued from two parts that have one common vertex. -/
theorem isGlued_part (h : 0 + (s + 1) ≤ m) (hm : s + m'' = m) {K' : Fin (s + 1) → Set ℕ}
    (hK' : ∀ a : Fin (s + 1), K ⟨0 + a, by omega⟩ = K' a)
    (hK'' : ∀ a : Fin m'', K ⟨s + a, by omega⟩ = K'' a) :
    Web.IsGlued (part (N := N) 0 h hK') (part s hm.le hK'') where
  injective₁ (x : Fin _) (y : Fin _) hxy := Fin.ext (Nat.add_left_cancel congr(($hxy).1))
  injective₂ (x : Fin _) (y : Fin _) hxy := Fin.ext (Nat.add_left_cancel congr(($hxy).1))
  vertex (a : Fin m) := by
    by_cases ha : (a : ℕ) ≤ s
    · let b : Fin (s + 1) := ⟨a, by omega⟩
      have hb : (part (N := N) 0 h hK').vertex b = a := Fin.ext (Nat.zero_add _)
      have hb' : K' b = K a := (hK' b).symm.trans (congrArg K hb)
      exact .inl ⟨b, hb, fun i j hij ↦ (congrArg (intervals · i) hb').symm.trans
        (hij.trans (congrArg (intervals · j) hb'))⟩
    · let b : Fin m'' := ⟨a - s, by omega⟩
      have hb : (part (N := N) s hm.le hK'').vertex b = a :=
        Fin.ext (Nat.add_sub_cancel' (by omega))
      have hb' : K'' b = K a := (hK'' b).symm.trans (congrArg K hb)
      exact .inr ⟨b, hb, fun i j hij ↦ (congrArg (intervals · i) hb').symm.trans
        (hij.trans (congrArg (intervals · j) hb'))⟩
  edge (x : Fin (m + 1)) := by
    by_cases hx : (x : ℕ) ≤ s
    · refine .inl ⟨(⟨x, by omega⟩ : Fin (s + 1 + 1)), Fin.ext (Nat.zero_add _),
        fun p q hpq ↦ (edge_eq_iff K).2 fun a ha ↦ ?_⟩
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at ha
      have hb : K' ⟨a, by omega⟩ = K a :=
        (hK' ⟨a, by omega⟩).symm.trans (congrArg K (Fin.ext (Nat.zero_add _)))
      exact hb ▸ (edge_eq_iff _).1 hpq (⟨a, by omega⟩ : Fin (s + 1)) (by simpa [Fin.ext_iff])
    · refine .inr ⟨(⟨x - s, by omega⟩ : Fin (m'' + 1)), Fin.ext (Nat.add_sub_cancel' (by omega)),
        fun p q hpq ↦ (edge_eq_iff K).2 fun a ha ↦ ?_⟩
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at ha
      have hb : K'' ⟨a - s, by omega⟩ = K a := (hK'' ⟨a - s, by omega⟩).symm.trans
        (congrArg K (Fin.ext (Nat.add_sub_cancel' (by omega))))
      exact hb ▸ (edge_eq_iff _).1 hpq (⟨a - s, by omega⟩ : Fin m'')
        (by simp [Fin.ext_iff]; omega)

end WebsterWilliamson.openWeb
