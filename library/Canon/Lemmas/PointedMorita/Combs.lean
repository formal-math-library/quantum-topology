import Canon.Lemmas.PointedMorita.Slabs

/-!
# Hyperplanes at integers

In one direction `d` of `ℝⁿ` let the hyperplanes be at consecutive integers.  A map of the simplex
category that keeps the first and the last vertex lies under a collapse map in the direction `d`, if
this moves the hyperplanes as the map of the simplex category says.

## Main definitions

* `FactorizationHomology.Stratification.comb`: the stratification.

## Main results

* `FactorizationHomology.Stratification.exists_comb_hom`: the collapse maps.
-/

open CategoryTheory HigherCat Set

noncomputable section

namespace FactorizationHomology

/-- The multi-index of a slice does not change in the other directions. -/
theorem isIso_sliceFunctor_map {l : ℕ} {i j : Fin l} (hij : j ≠ i) (K : Fin l → SimplexCategory)
    {a b : SimplexCategory} (θ : a ⟶ b) : IsIso ((sliceFunctor i K).map θ j) := by
  have key : ∀ {F : SimplexCategory ⥤ SimplexCategory} {c : SimplexCategory}
      (_ : F = (Functor.const _).obj c), IsIso (F.map θ) := by
    rintro _ c rfl
    exact IsIso.id c
  exact key (if_neg hij)

/-- A monotone surjection of the line extends to the extended line. -/
theorem exists_extendedLine_map {φ : ℝ → ℝ} (hφ : Monotone φ) (hφ' : Function.Surjective φ) :
    ∃ ψ : EReal →o EReal, Function.Surjective ψ ∧ ∀ z : ℝ, ψ z = φ z :=
  ⟨⟨WithBot.map (WithTop.map φ), hφ.withTop_map.withBot_map⟩, fun y => by
    induction y with
    | bot => exact ⟨⊥, rfl⟩
    | top => exact ⟨⊤, rfl⟩
    | coe y => exact (hφ' y).elim fun x h => ⟨x, congrArg ((↑) : ℝ → EReal) h⟩, fun _ => rfl⟩

namespace Stratification

variable {n m : ℕ}

/-- The stratification whose multi-index is `K` with the entry `a` in the direction `d` of space.
Its hyperplanes in this direction are at the integers from `s` on, those in the other directions at
the integers from `0` on. -/
def comb (d : Fin n) (K : Fin (n + 1 + m) → SimplexCategory) (a : SimplexCategory) (s : ℕ) :
    Stratification n m where
  index := (sliceFunctor (place m d) K).obj a
  cut e j := (j : ℕ) + if e = d then (s : ℝ) else 0
  strictMono_cut _ _ _ h := by simpa using h

theorem mem_range_cut_comb_iff {d e : Fin n} {K : Fin (n + 1 + m) → SimplexCategory}
    {a : SimplexCategory} {s : ℕ} {x : ℝ} : x ∈ range ((comb d K a s).cut e) ↔
      ∃ i < (if e = d then a else K (place m e)).len, x = i + if e = d then (s : ℝ) else 0 := by
  have h : ((comb d K a s).index (place m e)).len = (if e = d then a else K (place m e)).len := by
    rcases eq_or_ne e d with rfl | he
    · simp [comb, sliceFunctor]
    · simp [comb, sliceFunctor, he, place_injective.ne he]
  rw [← h]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi.symm⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx.symm⟩⟩

theorem mem_region_of_eq {F G : SimplexCategory ⥤ SimplexCategory} (hF : F = G)
    {a b : SimplexCategory} (θ : a ⟶ b) {c c' : ℕ → ℝ} {x y : ℝ}
    (h : ∀ j : Fin ((G.obj a).len + 1),
      (∀ i : Fin (G.obj a).len, (i.castSucc < j → c i < y) ∧ (j ≤ i.castSucc → y < c i)) →
        ∀ i : Fin (G.obj b).len, (i.castSucc < (G.map θ).toOrderHom j → c' i < x) ∧
          ((G.map θ).toOrderHom j ≤ i.castSucc → x < c' i)) {j : Fin ((F.obj a).len + 1)}
    (hj : ∀ i : Fin (F.obj a).len, (i.castSucc < j → c i < y) ∧ (j ≤ i.castSucc → y < c i))
    (i : Fin (F.obj b).len) : (i.castSucc < (F.map θ).toOrderHom j → c' i < x) ∧
      ((F.map θ).toOrderHom j ≤ i.castSucc → x < c' i) := by
  subst hF
  exact h j hj i

/-- A collapse map in the direction `d` that sends the hyperplane `i` to the hyperplane `σ i`. -/
theorem exists_comb_hom (d : Fin n) (K : Fin (n + 1 + m) → SimplexCategory) {a b : SimplexCategory}
    (θ : a ⟶ b) {s t : ℕ} {φ : EReal →o EReal} (hφ : Function.Surjective φ)
    (σ : Fin b.len → Fin a.len) (hσ : ∀ i j, i.castSucc < θ.toOrderHom j ↔ (σ i).castSucc < j)
    (h : ∀ i : Fin b.len, φ ((i + s : ℝ) : EReal) = ((σ i + t : ℝ) : EReal)) :
    ∃ f : comb d K b s ⟶ comb d K a t, f.index = (sliceFunctor (place m d) K).map θ ∧
      f.collapse d = φ ∧ ∀ e ≠ d, f.collapse e = OrderHom.id := by
  refine ⟨⟨(sliceFunctor (place m d) K).map θ, Function.update (fun _ => OrderHom.id) d φ,
    fun e => ?_, fun e x y j hxy hy => ?_⟩, rfl, Function.update_self d φ fun _ => OrderHom.id,
      fun e he => Function.update_of_ne he φ fun _ => OrderHom.id⟩
  · rcases eq_or_ne e d with rfl | he
    · rwa [Function.update_self]
    · rw [Function.update_of_ne he]
      exact Function.surjective_id
  · rcases eq_or_ne e d with rfl | he
    · rw [Function.update_self] at hxy
      refine mem_region_of_eq (if_pos rfl) θ (c := fun i => i + if e = e then (t : ℝ) else 0)
        (c' := fun i => i + if e = e then (s : ℝ) else 0) (fun j hj i => ?_) hy
      simp only [if_true] at hj ⊢
      refine ⟨fun hi => ?_, fun hi => ?_⟩
      · have := EReal.coe_lt_coe_iff.2 ((hj (σ i)).1 ((hσ i j).1 hi))
        rw [← h i, ← hxy] at this
        exact EReal.coe_lt_coe_iff.1 (φ.monotone.reflect_lt this)
      · have := EReal.coe_lt_coe_iff.2 ((hj (σ i)).2 (not_lt.1 ((hσ i j).not.1 hi.not_gt)))
        rw [← h i, ← hxy] at this
        exact EReal.coe_lt_coe_iff.1 (φ.monotone.reflect_lt this)
    · rw [Function.update_of_ne he] at hxy
      obtain rfl : x = y := EReal.coe_injective hxy
      refine mem_region_of_eq (if_neg fun h => he (place_injective h)) θ
        (c := fun i => i + if e = d then (t : ℝ) else 0)
        (c' := fun i => i + if e = d then (s : ℝ) else 0) (fun j hj i => ?_) hy
      have := hj i
      simp only [if_neg he] at this ⊢
      exact this

end Stratification

end FactorizationHomology
