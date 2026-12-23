/-
Separate triangles inside given lone faces of a list, after stars.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.StarList

/-!
# Separate triangles in lone faces

Five stars put a triangle on three new labels inside a lone face and leave a lone face in it
beside the triangle.  Doing this again and again puts a triangle into each of finitely many lone
faces, so that no two triangles share a label and no tetrahedron meets two of them.

## Main results

* `LowDimensionalTopology.exists_cutTriangle`: one triangle.
* `LowDimensionalTopology.exists_separateTriangles`: all of them.
-/

open Set Topology
open Manifold3 (tetrahedraSpace IsTetrahedronList)

namespace LowDimensionalTopology

variable {P : ℕ × List (List ℕ)} {f : Finset ℕ} {w : ℕ}

/-- **Five stars cut a triangle on new labels out of a lone face, and leave a face beside it.** -/
theorem exists_cutTriangle (hP : IsTetrahedronList P) (hf : IsLoneFace P f w) :
    ∃ (P' : ℕ × List (List ℕ)) (t f' : Finset ℕ) (h : tetrahedraSpace P' ≃ₜ tetrahedraSpace P),
      IsTetrahedronList P' ∧ P.1 ≤ P'.1 ∧ IsLoneFace P' t w ∧ IsLoneFace P' f' w ∧
      (∀ v ∈ t, P.1 < v) ∧ (∀ v ∈ insert w f', v ∉ t ∧ (v ≤ P.1 → v ∈ insert w f)) ∧
      (∀ g w', IsLoneFace P g w' → g ≠ f →
        ∃ w'', IsLoneFace P' g w'' ∧ (w'' = w' ∨ P.1 < w'' ∧ w'' ∉ t)) ∧
      (∀ M' ∈ P'.2, M' ∈ P.2 ∨ ∀ v ∈ M', v ≤ P.1 → v ∈ insert w f) ∧
      (∀ p, ∀ s : Finset ℕ, (∀ v ∈ s, v ≤ P.1) → p.1 ∈ labelFace P'.1 s →
        (h p).1 ∈ labelFace P.1 s) ∧
      ∀ p, p.1 ∈ labelFace P'.1 t ∨ p.1 ∈ labelFace P'.1 f' → (h p).1 ∈ labelFace P.1 f := by
  classical
  obtain ⟨a, b, e, hab, hae, hbe, rfl⟩ := Finset.card_eq_three.1 hf.card_eq
  obtain ⟨hw, hle⟩ : w ≤ P.1 ∧ ∀ v ∈ ({a, b, e} : Finset ℕ), v ≤ P.1 :=
    ⟨(hf.label_le hP (Finset.mem_insert_self _ _)).2, fun _ hv => hf.le_of_mem hP hv⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hle
  have hwne : w ≠ a ∧ w ≠ b ∧ w ≠ e := by simpa using hf.notMem
  set n := P.1 with hn
  -- the five lists
  set P₁ := starList P {a, b, e} w
  have l₁ : IsLoneFace P₁ {a, b, n + 1} w := by
    convert isLoneFace_star hP hf (show e ∈ ({a, b, e} : Finset ℕ) by simp) using 1
    ext v; simp; omega
  have k₁ : IsLoneFace P₁ {b, e, n + 1} w := by
    convert isLoneFace_star hP hf (show a ∈ ({a, b, e} : Finset ℕ) by simp) using 1
    ext v; simp; omega
  have h₁ := isTetrahedronList_starList hP hf
  set P₂ := starList P₁ {a, b, n + 1} w
  have l₂ : IsLoneFace P₂ {b, n + 1, n + 2} w := by
    convert isLoneFace_star h₁ l₁ (show a ∈ ({a, b, n + 1} : Finset ℕ) by simp) using 1
    ext v; simp [starList, n]; omega
  have k₂ : IsLoneFace P₂ {b, e, n + 1} w := isLoneFace_star_same h₁ l₁ k₁ fun h => by
    have := h (show a ∈ ({a, b, n + 1} : Finset ℕ) by simp)
    simp at this; omega
  have h₂ := isTetrahedronList_starList h₁ l₁
  set P₃ := starList P₂ {b, n + 1, n + 2} w
  have l₃ : IsLoneFace P₃ {n + 1, n + 2, n + 3} w := by
    convert isLoneFace_star h₂ l₂ (show b ∈ ({b, n + 1, n + 2} : Finset ℕ) by simp) using 1
    ext v; simp [starList, n]; omega
  have k₃ : IsLoneFace P₃ {b, e, n + 1} w := isLoneFace_star_same h₂ l₂ k₂ fun h => by
    have := h (show n + 2 ∈ ({b, n + 1, n + 2} : Finset ℕ) by simp)
    simp at this; omega
  have h₃ := isTetrahedronList_starList h₂ l₂
  set P₄ := starList P₃ {n + 1, n + 2, n + 3} w
  have l₄ : IsLoneFace P₄ {n + 2, n + 3, n + 4} w := by
    convert isLoneFace_star h₃ l₃ (show n + 1 ∈ ({n + 1, n + 2, n + 3} : Finset ℕ) by simp)
      using 1
    ext v; simp [starList, n]; omega
  have k₄ : IsLoneFace P₄ {b, e, n + 1} w := isLoneFace_star_same h₃ l₃ k₃ fun h => by
    have := h (show n + 2 ∈ ({n + 1, n + 2, n + 3} : Finset ℕ) by simp)
    simp at this; omega
  have h₄ := isTetrahedronList_starList h₃ l₃
  set P₅ := starList P₄ {n + 2, n + 3, n + 4} w
  have l₅ : IsLoneFace P₅ {n + 3, n + 4, n + 5} w := by
    convert isLoneFace_star h₄ l₄ (show n + 2 ∈ ({n + 2, n + 3, n + 4} : Finset ℕ) by simp)
      using 1
    ext v; simp [starList, n]; omega
  have k₅ : IsLoneFace P₅ {b, e, n + 1} w := isLoneFace_star_same h₄ l₄ k₄ fun h => by
    have := h (show n + 2 ∈ ({n + 2, n + 3, n + 4} : Finset ℕ) by simp)
    simp at this; omega
  obtain ⟨e₁, s₁, t₁⟩ := exists_star hP hf
  obtain ⟨e₂, s₂, t₂⟩ := exists_star h₁ l₁
  obtain ⟨e₃, s₃, t₃⟩ := exists_star h₂ l₂
  obtain ⟨e₄, s₄, t₄⟩ := exists_star h₃ l₃
  obtain ⟨e₅, s₅, t₅⟩ := exists_star h₄ l₄
  refine ⟨P₅, {n + 3, n + 4, n + 5}, {b, e, n + 1}, e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁))),
    isTetrahedronList_starList h₄ l₄, ?_, l₅, k₅, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change n ≤ n + 1 + 1 + 1 + 1 + 1
    omega
  · intro v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    omega
  · intro g w' hg hgf
    have hgle : ∀ v ∈ g, v ≤ n := fun v hv => hg.le_of_mem hP hv
    obtain ⟨u₁, g₁, hu₁⟩ := exists_isLoneFace_star hP hf hg hgf
    obtain ⟨u₂, g₂, hu₂⟩ := exists_isLoneFace_star h₁ l₁ g₁ fun he => by
      have := hgle (n + 1) (he ▸ by simp); omega
    have hu₁' : u₁ = w' ∨ u₁ = n + 1 := hu₁
    have hu₂' : u₂ = u₁ ∨ u₂ = n + 2 := hu₂
    have hw' : w' ≤ n := (hg.label_le hP (Finset.mem_insert_self _ _)).2
    have hne : ∀ u v, n < u → n < v → u ≠ v → ∀ F : Finset ℕ, u ∈ F → v ∈ F →
        ¬ F ⊆ insert u₂ g := fun u v hu hv huv F hFu hFv h => by
      have hu' := (Finset.mem_insert.1 (h hFu)).resolve_right fun hm => by
        have := hgle u hm; omega
      have hv' := (Finset.mem_insert.1 (h hFv)).resolve_right fun hm => by
        have := hgle v hm; omega
      omega
    have g₃ := isLoneFace_star_same h₂ l₂ g₂
      (hne (n + 1) (n + 2) (by omega) (by omega) (by omega) _ (by simp) (by simp))
    have g₄ := isLoneFace_star_same h₃ l₃ g₃
      (hne (n + 1) (n + 2) (by omega) (by omega) (by omega) _ (by simp) (by simp))
    have g₅ := isLoneFace_star_same h₄ l₄ g₄
      (hne (n + 2) (n + 3) (by omega) (by omega) (by omega) _ (by simp) (by simp))
    refine ⟨u₂, g₅, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro M₅ hM₅
    have key : ∀ (Q : ℕ × List (List ℕ)) (F : Finset ℕ) (M : List ℕ), n ≤ Q.1 →
        (∀ v ∈ F, v ≤ n → v ∈ ({a, b, e} : Finset ℕ)) → M ∈ (starList Q F w).2 →
        M ∈ Q.2 ∨ ∀ v ∈ M, v ≤ n → v ∈ insert w ({a, b, e} : Finset ℕ) := by
      intro Q F M hQ hF hM
      refine (member_starList hM).imp id fun hs v hv hvn => ?_
      rcases Finset.mem_insert.1 (hs (List.mem_toFinset.2 hv)) with h | h
      · omega
      rcases Finset.mem_insert.1 h with h | h
      · exact Finset.mem_insert.2 (Or.inl h)
      · exact Finset.mem_insert_of_mem (hF v h hvn)
    rcases key P₄ {n + 2, n + 3, n + 4} M₅ (show n ≤ n + 1 + 1 + 1 + 1 by omega)
      (by simp) hM₅ with h | h
    swap
    · exact Or.inr h
    rcases key P₃ {n + 1, n + 2, n + 3} M₅ (show n ≤ n + 1 + 1 + 1 by omega)
      (by simp) h with h | h
    swap
    · exact Or.inr h
    rcases key P₂ {b, n + 1, n + 2} M₅ (show n ≤ n + 1 + 1 by omega)
      (by simp) h with h | h
    swap
    · exact Or.inr h
    rcases key P₁ {a, b, n + 1} M₅ (show n ≤ n + 1 by omega) (by simp) h with h | h
    swap
    · exact Or.inr h
    exact key P {a, b, e} M₅ le_rfl (fun _ hv _ => hv) h
  · intro p s hs hp
    have hout : ∀ m, n < m → m ∉ s := fun m hm h => by have := hs m h; omega
    refine s₁ _ s (hout _ (by omega)) ?_
    refine s₂ _ s (hout _ (by simp [starList, n])) ?_
    refine s₃ _ s (hout _ (by simp [starList, n]; omega)) ?_
    refine s₄ _ s (hout _ (by simp [starList, n]; omega)) ?_
    exact s₅ _ s (hout _ (by simp [starList, n]; omega)) hp
  · rintro p (hp | hp)
    · refine t₁ _ {a, b, n + 1} (by intro v; simp; omega) ?_
      refine t₂ _ {b, n + 1, n + 2} (by intro v; simp [starList, n]; omega) ?_
      refine t₃ _ {n + 1, n + 2, n + 3} (by intro v; simp [starList, n]; omega) ?_
      refine t₄ _ {n + 2, n + 3, n + 4} (by intro v; simp [starList, n]; omega) ?_
      exact t₅ _ _ (by intro v; simp [starList, n]; omega) hp
    · refine t₁ _ {b, e, n + 1} (by intro v; simp; omega) ?_
      refine s₂ _ _ (by simp [starList, n]; omega) ?_
      refine s₃ _ _ (by simp [starList, n]; omega) ?_
      refine s₄ _ _ (by simp [starList, n]; omega) ?_
      exact s₅ _ _ (by simp [starList, n]; omega) hp

/-- **Separate triangles in finitely many lone faces.** -/
theorem exists_separateTriangles (hP : IsTetrahedronList P) {m : ℕ} (f : Fin m → Finset ℕ)
    (w : Fin m → ℕ) (hf : ∀ k, IsLoneFace P (f k) (w k)) :
    ∃ (P' : ℕ × List (List ℕ)) (T : Fin m → Finset ℕ) (u : Fin m → ℕ)
      (h : tetrahedraSpace P' ≃ₜ tetrahedraSpace P), IsTetrahedronList P' ∧
      (∀ k, IsLoneFace P' (T k) (u k)) ∧ (∀ j k, j ≠ k → Disjoint (T j) (T k)) ∧
      (∀ M ∈ P'.2, ∀ j k, ∀ a ∈ M, a ∈ T j → ∀ b ∈ M, b ∈ T k → j = k) ∧
      ∀ k p, p.1 ∈ labelFace P'.1 (T k) → (h p).1 ∈ labelFace P.1 (f k) := by
  classical
  suffices H : ∀ n : ℕ, n ≤ m → ∃ (P' : ℕ × List (List ℕ)) (G : Fin m → Finset ℕ) (u : Fin m → ℕ)
      (h : tetrahedraSpace P' ≃ₜ tetrahedraSpace P), IsTetrahedronList P' ∧
      (∀ k, IsLoneFace P' (G k) (u k)) ∧
      (∀ j k : Fin m, (j : ℕ) < n → (k : ℕ) < n → j ≠ k → Disjoint (G j) (G k)) ∧
      (∀ j k : Fin m, (j : ℕ) < n → n ≤ (k : ℕ) → Disjoint (G j) (insert (u k) (G k))) ∧
      (∀ M ∈ P'.2, ∀ j k : Fin m, (j : ℕ) < n → (k : ℕ) < n →
        ∀ a ∈ M, a ∈ G j → ∀ b ∈ M, b ∈ G k → j = k) ∧
      ∀ k p, p.1 ∈ labelFace P'.1 (G k) → (h p).1 ∈ labelFace P.1 (f k) by
    obtain ⟨P', G, u, h, hP', hG, hd, -, hsep, himg⟩ := H m le_rfl
    exact ⟨P', G, u, h, hP', hG, fun j k => hd j k j.isLt k.isLt,
      fun M hM j k => hsep M hM j k j.isLt k.isLt, himg⟩
  intro n hn
  induction n with
  | zero =>
    exact ⟨P, f, w, Homeomorph.refl _, hP, hf, fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ hp => hp⟩
  | succ n ih =>
    obtain ⟨P₀, G, u, h₀, hP₀, hG, hd, hfree, hsep, himg⟩ := ih (by omega)
    set i : Fin m := ⟨n, by omega⟩ with hi
    obtain ⟨P₁, t, f', h₁, hP₁, -, ht, hf', htlab, hf'lab, hkeep, hmem, hold, hnew⟩ :=
      exists_cutTriangle hP₀ (hG i)
    have hdone : ∀ j : Fin m, (j : ℕ) < n → G j ≠ G i := fun j hj he => by
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < (G j).card by rw [(hG j).card_eq]; omega)
      exact Finset.disjoint_left.1 (hfree j i hj le_rfl) ha (Finset.mem_insert_of_mem (he ▸ ha))
    have hchoice : ∀ k, ∃ F v, IsLoneFace P₁ F v ∧
        (k = i → F = t) ∧ (k ≠ i → G k = G i → F = f' ∧ v = u i) ∧
        (k ≠ i → G k ≠ G i → F = G k ∧ (v = u k ∨ P₀.1 < v ∧ v ∉ t)) := by
      intro k
      by_cases hk : k = i
      · exact ⟨t, _, ht, fun _ => rfl, fun h => absurd hk h, fun h => absurd hk h⟩
      by_cases hg : G k = G i
      · exact ⟨f', _, hf', fun h => absurd h hk, fun _ _ => ⟨rfl, rfl⟩, fun _ h => absurd hg h⟩
      · obtain ⟨v, hv, hv'⟩ := hkeep _ _ (hG k) hg
        exact ⟨G k, v, hv, fun h => absurd h hk, fun _ h => absurd h hg, fun _ _ => ⟨rfl, hv'⟩⟩
    choose F v hF hFi hFsame hFother using hchoice
    have hFi' : F i = t := hFi i rfl
    have hFdone : ∀ j : Fin m, (j : ℕ) < n → F j = G j := fun j hj =>
      (hFother j (fun h => by simp [h, hi] at hj) (hdone j hj)).1
    have holdlab : ∀ j, ∀ a ∈ G j, a ≤ P₀.1 := fun j a ha => (hG j).le_of_mem hP₀ ha
    have htold : ∀ j, Disjoint (G j) t := fun j =>
      Finset.disjoint_left.2 fun a ha hat => by
        have := holdlab j a ha; have := htlab a hat; omega
    have hcases : ∀ j : Fin m, (j : ℕ) < n + 1 → (j : ℕ) < n ∨ j = i := fun j hj =>
      (Nat.lt_succ_iff_lt_or_eq.1 hj).imp id fun h => Fin.ext h
    refine ⟨P₁, F, v, h₁.trans h₀, hP₁, hF, ?_, ?_, ?_, ?_⟩
    · intro j k hj hk hjk
      rcases hcases j hj with hj | rfl <;> rcases hcases k hk with hk | rfl
      · rw [hFdone j hj, hFdone k hk]; exact hd j k hj hk hjk
      · rw [hFdone j hj, hFi']; exact htold j
      · rw [hFdone k hk, hFi']; exact (htold k).symm
      · exact absurd rfl hjk
    · intro j k hj hk
      have hki : k ≠ i := fun h => by simp [h, hi] at hk
      refine Finset.disjoint_right.2 fun a ha haj => ?_
      rcases hcases j hj with hj | rfl
      · rw [hFdone j hj] at haj
        by_cases hg : G k = G i
        · obtain ⟨e1, e2⟩ := hFsame k hki hg
          rw [e1, e2] at ha
          exact Finset.disjoint_left.1 (hfree j i hj le_rfl) haj
            ((hf'lab a ha).2 (holdlab j a haj))
        · obtain ⟨e1, e2⟩ := hFother k hki hg
          have hfr := Finset.disjoint_left.1 (hfree j k hj (by omega)) haj
          rw [e1, Finset.mem_insert] at ha
          rcases ha with rfl | ha
          · rcases e2 with e2 | e2
            · exact hfr (by rw [e2]; exact Finset.mem_insert_self _ _)
            · have := holdlab j _ haj; omega
          · exact hfr (Finset.mem_insert_of_mem ha)
      · rw [hFi'] at haj
        by_cases hg : G k = G i
        · obtain ⟨e1, e2⟩ := hFsame k hki hg
          rw [e1, e2] at ha
          exact (hf'lab a ha).1 haj
        · obtain ⟨e1, e2⟩ := hFother k hki hg
          rw [e1, Finset.mem_insert] at ha
          rcases ha with rfl | ha
          · rcases e2 with e2 | e2
            · have := htlab _ haj
              have := ((hG k).label_le hP₀ (Finset.mem_insert_self _ _)).2
              omega
            · exact e2.2 haj
          · exact Finset.disjoint_left.1 (htold k) ha haj
    · intro M hM j k hj hk a ha haj b hb hbk
      rcases hmem M hM with hM₀ | hM₀
      · have hlow : ∀ x ∈ M, x ∉ t := fun x hx hxt => by
          have := ((hP₀ M hM₀).2.2 x hx).2; have := htlab x hxt; omega
        rcases hcases j hj with hj | rfl
        swap
        · exact absurd (hFi' ▸ haj) (hlow a ha)
        rcases hcases k hk with hk | rfl
        swap
        · exact absurd (hFi' ▸ hbk) (hlow b hb)
        exact hsep M hM₀ j k hj hk a ha (hFdone j hj ▸ haj) b hb (hFdone k hk ▸ hbk)
      · have honly : ∀ l : Fin m, (l : ℕ) < n + 1 → ∀ x ∈ M, x ∈ F l → l = i := fun l hl x hx hxl =>
          (hcases l hl).resolve_left fun hl => by
            rw [hFdone l hl] at hxl
            exact Finset.disjoint_left.1 (hfree l i hl le_rfl) hxl (hM₀ x hx (holdlab l x hxl))
        rw [honly j hj a ha haj, honly k hk b hb hbk]
    · intro k p hp
      refine himg k _ ?_
      by_cases hk : k = i
      · rw [hk]
        exact hnew p (Or.inl (by rwa [hk, hFi'] at hp))
      by_cases hg : G k = G i
      · rw [hg]
        exact hnew p (Or.inr (by rwa [(hFsame k hk hg).1] at hp))
      · exact hold p _ (holdlab k) (by rwa [(hFother k hk hg).1] at hp)

end LowDimensionalTopology
