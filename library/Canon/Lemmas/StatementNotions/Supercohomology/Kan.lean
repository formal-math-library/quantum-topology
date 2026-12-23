import Canon.Lemmas.StatementNotions.Supercohomology.Extension
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# The superspace of supercohomology is a Kan complex
-/

open CategoryTheory Simplicial SSet

namespace StatementNotions

open Supercocycle Supersimplex Cochain

/-- The cocycle of a simplex. -/
abbrev simplexCocycle {n : ℕ} (f : Δ[n] ⟶ supercohomologySpace.X) : Supersimplex (Fin (n + 1)) :=
  yonedaEquiv f

/-- The cocycle of a face of a simplex is the pullback of the cocycle of the simplex. -/
theorem simplexCocycle_delta {n : ℕ} (f : Δ[n + 1] ⟶ supercohomologySpace.X) (j : Fin (n + 2)) :
    simplexCocycle (stdSimplex.δ j ≫ f) = pullback j.succAbove (simplexCocycle f) :=
  stdSimplex.yonedaEquiv_δ_comp f j

/-- The face maps omitting two vertices agree in either order. -/
theorem succAbove_pred_castPred {m : ℕ} {j k : Fin (m + 3)} (hjk : j < k) (x : Fin (m + 1)) :
    j.succAbove ((k.pred (Fin.ne_zero_of_lt hjk)).succAbove x) =
      k.succAbove ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove x) := by
  obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
  obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
  exact (congrArg (fun g : ⦋m⦌ ⟶ ⦋m + 2⦌ => g.toOrderHom x)
    (SimplexCategory.δ_comp_δ (Fin.castSucc_lt_succ_iff.1 hjk))).symm

variable {n : ℕ} {i : Fin (n + 2)}
  {f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ supercohomologySpace.X}

theorem pullback_eq_of_lt (hf : horn.IsCompatible f) {κ : Type} {j k : Fin (n + 2)} (hj : j ≠ i)
    (hk : k ≠ i) (hjk : j < k) (w w' : κ → Fin (n + 1))
    (h : ∀ a, j.succAbove (w a) = k.succAbove (w' a)) :
    pullback w (simplexCocycle (f j hj)) = pullback w' (simplexCocycle (f k hk)) := by
  obtain _ | n := n
  · omega
  · have h1 : j.succAbove (k.pred (Fin.ne_zero_of_lt hjk)) = k := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by grind), Fin.succ_pred]
    have h2 : k.succAbove (j.castPred (Fin.ne_last_of_lt hjk)) = j := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa using hjk), Fin.castSucc_castPred]
    have h3 (a : κ) : ∃ x, (k.pred (Fin.ne_zero_of_lt hjk)).succAbove x = w a :=
      Fin.exists_succAbove_eq fun e => Fin.succAbove_ne k (w' a) (by rw [← h, e, h1])
    choose u hu using h3
    have hu' (a : κ) : (j.castPred (Fin.ne_last_of_lt hjk)).succAbove (u a) = w' a :=
      Fin.succAbove_right_injective (by rw [← h, ← hu, succAbove_pred_castPred hjk])
    have h4 := congrArg (fun g => pullback u (simplexCocycle g)) (hf.δ_pred_comp j k hj hk hjk)
    simp only [simplexCocycle_delta] at h4
    rw [← funext hu, ← funext hu']
    exact h4

theorem pullback_eq (hf : horn.IsCompatible f) {κ : Type} {j k : Fin (n + 2)} (hj : j ≠ i)
    (hk : k ≠ i) (w w' : κ → Fin (n + 1)) (h : ∀ a, j.succAbove (w a) = k.succAbove (w' a)) :
    pullback w (simplexCocycle (f j hj)) = pullback w' (simplexCocycle (f k hk)) := by
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · exact pullback_eq_of_lt hf hj hk hjk w w' h
  · rw [funext fun a => Fin.succAbove_right_injective (h a)]
  · exact (pullback_eq_of_lt hf hk hj hjk w' w fun a => (h a).symm).symm

/-- A tuple in the horn lies in a face that the horn contains. -/
theorem exists_face {m : ℕ} {v : Fin m → Fin (n + 2)} (hv : InHorn i v) :
    ∃ (j : Fin (n + 2)) (_ : j ≠ i) (w : Fin m → Fin (n + 1)), v = j.succAbove ∘ w := by
  obtain ⟨j, hj, h⟩ := hv
  choose w hw using fun a => Fin.exists_succAbove_eq (h a)
  exact ⟨j, hj, w, (funext hw).symm⟩

/-- A compatible family of simplices gives cocycles on the tuples in the horn. -/
theorem exists_hornFamily (hf : horn.IsCompatible f) :
    ∃ R : Family fun m (v : Fin m → Fin (n + 2)) => InHorn i v,
      ∀ (j : Fin (n + 2)) (hj : j ≠ i) {m : ℕ} (w : Fin m → Fin (n + 1))
        (h : InHorn i (j.succAbove ∘ w)),
        R.val (j.succAbove ∘ w) h = pullback w (simplexCocycle (f j hj)) := by
  choose J hJ W hW using fun (m : ℕ) (v : Fin m → Fin (n + 2)) (hv : InHorn i v) =>
    exists_face hv
  have key {m : ℕ} (v : Fin m → Fin (n + 2)) (hv : InHorn i v) (j : Fin (n + 2)) (hj : j ≠ i)
      (w : Fin m → Fin (n + 1)) (h : v = j.succAbove ∘ w) :
      pullback (W m v hv) (simplexCocycle (f _ (hJ m v hv))) =
        pullback w (simplexCocycle (f j hj)) :=
    pullback_eq hf _ _ _ _ fun a => congrFun ((hW m v hv).symm.trans h) a
  exact ⟨{
    val := fun {m} v hv => pullback (W m v hv) (simplexCocycle (f _ (hJ m v hv)))
    comp := fun {m l v} ⟨j, hj, h⟩ φ => ⟨j, hj, fun i => h (φ i)⟩
    val_comp := fun {m l} v hv φ => key _ _ _ (hJ m v hv) (W m v hv ∘ φ)
      (congrArg (· ∘ φ) (hW m v hv)) }, fun j hj {m} w h => key _ h j hj w rfl⟩

/-- The superspace of supercohomology is a Kan complex. -/
theorem kanComplex_supercohomologySpace : KanComplex supercohomologySpace.X :=
  KanComplex.iff.2 fun n i f hf => by
    obtain ⟨R, hR⟩ := exists_hornFamily hf
    obtain ⟨x, hx⟩ := R.exists_extension_horn
    refine ⟨yonedaEquiv.symm x, fun j hj => yonedaEquiv.injective ?_⟩
    have h : InHorn i (j.succAbove ∘ id) := ⟨j, hj, Fin.succAbove_ne j⟩
    have e := simplexCocycle_delta (yonedaEquiv.symm x : Δ[n + 1] ⟶ supercohomologySpace.X) j
    exact e.trans ((hx _ h).trans (hR j hj id h))

end StatementNotions
