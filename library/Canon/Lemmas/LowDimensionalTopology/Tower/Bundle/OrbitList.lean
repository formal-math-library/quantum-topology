/-
The orbit of two involutions as a list.
-/
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation

/-!
# The orbit of two involutions

An orbit of two involutions `a` and `b` of a finite type, `a` without fixed points, is a row of
pairs `f, a f`, each joined by `b` to the next, which either closes up or ends at fixed points of
`b`.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.IsOrbitList`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.exists_isOrbitList`, `IsOrbitList.mem_iff`.
-/

open Function

namespace LowDimensionalTopology.Tower.Bundle

variable {Φ : Type*}

/-- The pairs of a list of flags. -/
def pairFlags (a : Φ → Φ) (fs : List Φ) : List Φ :=
  fs.flatMap fun f => [f, a f]

/-- The list `f₀, …, fₘ` stands for the row `f₀, a f₀, …, fₘ, a fₘ`, closed or open. -/
structure IsOrbitList (a b : Φ → Φ) (fs : List Φ) : Prop where
  ne_nil : fs ≠ []
  nodup : (pairFlags a fs).Nodup
  next : ∀ (i : ℕ) (h : i + 1 < fs.length), b (a fs[i]) = fs[i + 1]
  ends : b (a (fs.getLast ne_nil)) = fs.head ne_nil ∨
    b (fs.head ne_nil) = fs.head ne_nil ∧ b (a (fs.getLast ne_nil)) = a (fs.getLast ne_nil)

variable {a b : Φ → Φ}

theorem mem_pairFlags {fs : List Φ} {f : Φ} :
    f ∈ pairFlags a fs ↔ ∃ g ∈ fs, f = g ∨ f = a g := by
  simp [pairFlags]

/-- The steps of the walk read backwards. -/
theorem iterate_eq_of_iterate_eq (ha : Involutive a) (hb : Involutive b) {f : Φ} :
    ∀ {x y : ℕ}, (b ∘ a)^[x] f = a ((b ∘ a)^[y] f) →
      ∀ z w, z + w = x + y → (b ∘ a)^[z] f = a ((b ∘ a)^[w] f) := by
  have inj : Injective (b ∘ a) := hb.injective.comp ha.injective
  -- one step to the left
  have left : ∀ {x y : ℕ}, (b ∘ a)^[x + 1] f = a ((b ∘ a)^[y] f) →
      (b ∘ a)^[x] f = a ((b ∘ a)^[y + 1] f) := fun {x y} h => by
    rw [iterate_succ_apply'] at h
    rw [iterate_succ_apply']
    simp only [comp_apply] at h ⊢
    rw [← h, hb, ha]
  have right : ∀ {x y : ℕ}, (b ∘ a)^[x] f = a ((b ∘ a)^[y + 1] f) →
      (b ∘ a)^[x + 1] f = a ((b ∘ a)^[y] f) := fun {x y} h => by
    rw [iterate_succ_apply'] at h
    rw [iterate_succ_apply']
    simp only [comp_apply] at h ⊢
    rw [h, ha, hb]
  intro x y h
  have h0 : (b ∘ a)^[0] f = a ((b ∘ a)^[x + y] f) := by
    induction x generalizing y with
    | zero => simpa using h
    | succ x ih => simpa [add_comm, add_left_comm] using ih (left h)
  intro z
  induction z with
  | zero => intro w hw; rw [zero_add] at hw; rw [hw]; exact h0
  | succ z ih => intro w hw; exact right (ih (w + 1) (by omega))

/-- The members of a row are the orbit. -/
theorem IsOrbitList.mem_iff {fs : List Φ} (h : IsOrbitList a b fs) (ha : Involutive a)
    (hb : Involutive b) {f g : Φ} (hf : f ∈ pairFlags a fs) :
    g ∈ pairFlags a fs ↔ Relation.EqvGen (fun u v => v = a u ∨ v = b u) f g := by
  have hca : ∀ u ∈ pairFlags a fs, a u ∈ pairFlags a fs := fun u hu => by
    obtain ⟨w, hw, rfl | rfl⟩ := mem_pairFlags.1 hu
    · exact mem_pairFlags.2 ⟨_, hw, .inr rfl⟩
    · exact mem_pairFlags.2 ⟨_, hw, .inl (ha _)⟩
  have hh := h.ends
  have hcb : ∀ u ∈ pairFlags a fs, b u ∈ pairFlags a fs := fun u hu => by
    obtain ⟨w, hw, he⟩ := mem_pairFlags.1 hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    rcases he with rfl | rfl
    · rcases i with _ | i
      · rw [← List.head_eq_getElem h.ne_nil]
        rcases hh with e | ⟨e, -⟩
        · exact mem_pairFlags.2 ⟨_, List.getLast_mem h.ne_nil, .inr (by rw [← e, hb])⟩
        · exact mem_pairFlags.2 ⟨_, List.head_mem h.ne_nil, .inl e⟩
      · exact mem_pairFlags.2 ⟨_, List.getElem_mem (show i < fs.length by omega),
          .inr (by rw [← h.next i hi, hb])⟩
    · rcases (Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi)) with hi' | hi'
      · exact mem_pairFlags.2 ⟨_, List.getElem_mem hi', .inl (h.next i hi')⟩
      · rw [show fs[i] = fs.getLast h.ne_nil by
          rw [List.getLast_eq_getElem]; simp [← hi']]
        rcases hh with e | ⟨-, e⟩
        · exact mem_pairFlags.2 ⟨_, List.head_mem h.ne_nil, .inl e⟩
        · exact mem_pairFlags.2 ⟨_, List.getLast_mem h.ne_nil, .inr e⟩
  have hlink : ∀ (i : ℕ) (hi : i < fs.length),
      Relation.EqvGen (fun u v => v = a u ∨ v = b u) (fs.head h.ne_nil) fs[i] := by
    intro i
    induction i with
    | zero => intro hi; rw [List.head_eq_getElem]; exact .refl _
    | succ i ih =>
      intro hi
      exact ((ih (by omega)).trans _ _ _ (.rel _ _ (.inl rfl))).trans _ _ _
        (.rel (a fs[i]) _ (.inr (h.next i hi).symm))
  have hall : ∀ u ∈ pairFlags a fs,
      Relation.EqvGen (fun u v => v = a u ∨ v = b u) (fs.head h.ne_nil) u := fun u hu => by
    obtain ⟨w, hw, he⟩ := mem_pairFlags.1 hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    rcases he with rfl | rfl
    · exact hlink i hi
    · exact (hlink i hi).trans _ _ _ (.rel _ _ (.inl rfl))
  refine ⟨fun hg => (hall f hf).symm.trans _ _ _ (hall g hg), fun hfg => ?_⟩
  have key : ∀ u v, Relation.EqvGen (fun u v => v = a u ∨ v = b u) u v →
      (u ∈ pairFlags a fs ↔ v ∈ pairFlags a fs) := fun u v e => by
    induction e with
    | rel u v e =>
      rcases e with rfl | rfl
      · exact ⟨hca u, fun e => by simpa [ha u] using hca _ e⟩
      · exact ⟨hcb u, fun e => by simpa [hb u] using hcb _ e⟩
    | refl u => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂
  exact (key f g hfg).1 hf

/-- **Every orbit is listed.** -/
theorem exists_isOrbitList [Finite Φ] (ha : Involutive a) (hb : Involutive b)
    (hne : ∀ f, a f ≠ f) (f : Φ) :
    ∃ fs, IsOrbitList a b fs ∧ f ∈ pairFlags a fs := by
  classical
  have inj : Injective (b ∘ a) := hb.injective.comp ha.injective
  -- start at a fixed point of the orbit, if there is one
  obtain ⟨f₀, hfix, hreach⟩ : ∃ f₀, (b f₀ = f₀ ∨
      ∀ g, Relation.EqvGen (fun u v => v = a u ∨ v = b u) f₀ g → b g ≠ g) ∧
        Relation.EqvGen (fun u v => v = a u ∨ v = b u) f₀ f := by
    by_cases h : ∃ g, Relation.EqvGen (fun u v => v = a u ∨ v = b u) g f ∧ b g = g
    · obtain ⟨g, hg, hbg⟩ := h
      exact ⟨g, .inl hbg, hg⟩
    · exact ⟨f, .inr fun g hg hbg => h ⟨g, hg.symm, hbg⟩, .refl f⟩
  set g : ℕ → Φ := fun n => (b ∘ a)^[n] f₀ with hg
  have hstep : ∀ n, b (a (g n)) = g (n + 1) := fun n =>
    (iterate_succ_apply' (b ∘ a) n f₀).symm
  have hstop : ∃ n, b (a (g n)) = a (g n) ∨ g (n + 1) = f₀ := by
    obtain ⟨x, y, hxy, he⟩ := Finite.exists_ne_map_eq_of_infinite g
    rcases lt_or_gt_of_ne hxy with h | h
    · obtain ⟨d, rfl⟩ : ∃ d, y = x + (d + 1) := ⟨y - x - 1, by omega⟩
      simp only [hg, iterate_add_apply] at he
      exact ⟨d, .inr (inj.iterate x he).symm⟩
    · obtain ⟨d, rfl⟩ : ∃ d, x = y + (d + 1) := ⟨x - y - 1, by omega⟩
      simp only [hg, iterate_add_apply] at he
      exact ⟨d, .inr (inj.iterate y he)⟩
  set m := Nat.find hstop with hm
  have hlow : ∀ n < m, b (a (g n)) ≠ a (g n) ∧ g (n + 1) ≠ f₀ := fun n hn => by
    simpa only [not_or] using Nat.find_min hstop hn
  set fs := (List.range (m + 1)).map g with hfs
  have hlen : fs.length = m + 1 := by simp [hfs]
  have hne' : fs ≠ [] := by simp [hfs]
  have hget : ∀ (i : ℕ) (h : i < fs.length), fs[i] = g i := fun i h => by simp [hfs]
  have hhead : fs.head hne' = f₀ := by rw [List.head_eq_getElem, hget]; rfl
  have hlast : fs.getLast hne' = g m := by
    rw [List.getLast_eq_getElem, hget]; simp [hlen]
  have hclean : ∀ i j, i ≤ m → j ≤ m → g i ≠ a (g j) := by
    intro i j hi hj e
    obtain ⟨r, hr | hr⟩ : ∃ r, i + j = 2 * r ∨ i + j = 2 * r + 1 := ⟨(i + j) / 2, by omega⟩
    · exact hne _ (iterate_eq_of_iterate_eq ha hb e r r (by omega)).symm
    · have e' := iterate_eq_of_iterate_eq ha hb e (r + 1) r (by omega)
      exact (hlow r (by omega)).1 ((hstep r).trans e')
  have hdist : ∀ i j, i ≤ m → j ≤ m → g i = g j → i = j := by
    have key : ∀ i d, i + (d + 1) ≤ m → g i ≠ g (i + (d + 1)) := fun i d hd e => by
      simp only [hg, iterate_add_apply] at e
      exact (hlow d (by omega)).2 (inj.iterate i e).symm
    intro i j hi hj e
    rcases lt_trichotomy i j with h | h | h
    · obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
      exact absurd e (key i d hj)
    · exact h
    · obtain ⟨d, rfl⟩ : ∃ d, i = j + (d + 1) := ⟨i - j - 1, by omega⟩
      exact absurd e.symm (key j d hi)
  have hnodup : (pairFlags a fs).Nodup := by
    rw [pairFlags, List.nodup_flatMap, hfs]
    refine ⟨fun u _ => by simpa using (hne u).symm, ?_⟩
    rw [List.pairwise_map]
    refine List.nodup_range.pairwise_of_forall_ne fun i hi j hj hij => ?_
    rw [List.mem_range, Nat.lt_succ_iff] at hi hj
    simp only [onFun, List.disjoint_left, List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl) (h | h)
    · exact hij (hdist i j hi hj h)
    · exact hclean i j hi hj h
    · exact hclean j i hj hi h.symm
    · exact hij (hdist i j hi hj (ha.injective h))
  have hends : b (a (g m)) = f₀ ∨ b f₀ = f₀ ∧ b (a (g m)) = a (g m) := by
    rcases Nat.find_spec hstop with h | h
    · rcases hfix with h' | h'
      · exact .inr ⟨h', h⟩
      · refine absurd h (h' _ ?_)
        have : ∀ n, Relation.EqvGen (fun u v => v = a u ∨ v = b u) f₀ (g n) := fun n => by
          induction n with
          | zero => exact .refl _
          | succ n ih =>
            exact ih.trans _ _ _ ((Relation.EqvGen.rel _ _ (.inl rfl)).trans _ _ _
              (.rel (a (g n)) _ (.inr (hstep n).symm)))
        exact (this m).trans _ _ _ (.rel _ _ (.inl rfl))
    · exact .inl ((hstep m).trans h)
  have hO : IsOrbitList a b fs := ⟨hne', hnodup, fun i h => by
    rw [hget i (by omega), hget (i + 1) h]; exact hstep i, by rwa [hhead, hlast]⟩
  refine ⟨fs, hO, ?_⟩
  refine (hO.mem_iff ha hb ?_).2 hreach
  exact mem_pairFlags.2 ⟨_, List.head_mem hne', .inl hhead.symm⟩

end LowDimensionalTopology.Tower.Bundle
