import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.StatementNotions.Supercohomology.Kan
import Canon.Lemmas.StatementNotions.Supercohomology.Loops.TotalSpace

/-!
# The families of supercohomology cocycles form a contractible space

The boundary of a simplex prescribes the cocycle of a vertex on a horn, and horns have fillers in
`Σ⁴SH`.

## Main results

* `StatementNotions.trivialFibrations_toUnit_totalSpace`: the families of cocycles.
* `StatementNotions.trivialFibrations_toUnit_paritySpace`: the trivialisations of the twist.
-/

open CategoryTheory CartesianMonoidalCategory Simplicial SSet

namespace StatementNotions

open Supersimplex

/-- The family of cocycles of a simplex of the total space. -/
abbrev simplexFamily {n : ℕ} (f : Δ[n] ⟶ totalSpace.X) : TotalSimplex (Fin (n + 1)) :=
  yonedaEquiv f

/-- The family of a face of a simplex is the pullback of the family of the simplex. -/
theorem simplexFamily_delta {n : ℕ} (f : Δ[n + 1] ⟶ totalSpace.X) (j : Fin (n + 2)) :
    simplexFamily (stdSimplex.δ j ≫ f) = TotalSimplex.pullback j.succAbove (simplexFamily f) :=
  stdSimplex.yonedaEquiv_δ_comp f j

/-- The families of two faces of a boundary agree where the faces meet. -/
theorem pullback_boundary {n : ℕ} (s : (∂Δ[n + 2] : SSet.{0}) ⟶ totalSpace.X) {j k : Fin (n + 3)}
    (h : j < k) :
    TotalSimplex.pullback (k.pred (Fin.ne_zero_of_lt h)).succAbove
        (simplexFamily (boundary.ι j ≫ s)) =
      TotalSimplex.pullback (j.castPred (Fin.ne_last_of_lt h)).succAbove
        (simplexFamily (boundary.ι k ≫ s)) := by
  have e : stdSimplex.δ (k.pred (Fin.ne_zero_of_lt h)) ≫ boundary.ι.{0} j =
      stdSimplex.δ (j.castPred (Fin.ne_last_of_lt h)) ≫ boundary.ι k := by
    obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt h)
    obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, boundary.ι_ι,
      boundary.ι_ι, Fin.pred_succ, Fin.castPred_castSucc, stdSimplex.δ_comp_δ (by grind)]
  rw [← simplexFamily_delta, ← simplexFamily_delta, ← Category.assoc, e, Category.assoc]

/-- The boundary of a simplex prescribes the cocycle of a vertex on a horn, so it extends. -/
theorem exists_cocycle_boundary {n : ℕ} (s : (∂Δ[n + 1] : SSet.{0}) ⟶ totalSpace.X)
    (v : Fin (n + 2)) : ∃ y : Supersimplex (Fin (n + 2)), ∀ (j : Fin (n + 2)) (t : Fin (n + 1)),
      j.succAbove t = v → Supersimplex.pullback j.succAbove y =
        (simplexFamily (boundary.ι j ≫ s)).cocycle t := by
  choose t ht using fun (j : Fin (n + 2)) (hj : j ≠ v) => Fin.exists_succAbove_eq hj.symm
  let f (j : Fin (n + 2)) (hj : j ≠ v) : Δ[n] ⟶ supercohomologySpace.X :=
    yonedaEquiv.symm ((simplexFamily (boundary.ι j ≫ s)).cocycle (t j hj))
  have hf : horn.IsCompatible f := by
    obtain _ | n := n
    · trivial
    intro j k hj hk hjk
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (x := t j hj) (y := k.pred (Fin.ne_zero_of_lt hjk))
      fun e => hk (by rw [← ht j hj, e, Fin.succAbove_of_le_castSucc _ _ (by grind), Fin.succ_pred])
    have hr' : (j.castPred (Fin.ne_last_of_lt hjk)).succAbove r = t k hk :=
      Fin.succAbove_right_injective (by rw [ht, ← succAbove_pred_castPred hjk, hr, ht])
    refine yonedaEquiv.injective ((simplexCocycle_delta _ _).trans (Eq.trans ?_
      (simplexCocycle_delta _ _).symm))
    simp only [f, ← hr, ← hr']
    exact congrArg (fun x => TotalSimplex.cocycle x r) (pullback_boundary s hjk)
  have := kanComplex_supercohomologySpace
  obtain ⟨g, hg⟩ := hf.exists_lift_of_kanComplex
  refine ⟨yonedaEquiv g, fun j r hr => ?_⟩
  have hj : j ≠ v := hr ▸ (Fin.succAbove_ne j r).symm
  obtain rfl : r = t j hj := Fin.succAbove_right_injective (hr.trans (ht j hj).symm)
  exact (simplexCocycle_delta g j).symm.trans
    ((congrArg yonedaEquiv (hg j hj)).trans (Equiv.apply_symm_apply _ _))

/-- **The families of cocycles form a contractible space.** -/
theorem trivialFibrations_toUnit_totalSpace : trivialFibrations (toUnit totalSpace.X) := by
  refine (trivialFibrations_toUnit_iff_boundary _).2 fun n s => ?_
  obtain _ | n := n
  · exact ⟨yonedaEquiv.symm (TotalSimplex.const (zeroWith 0)), boundary.hom_ext₀⟩
  choose y hy using exists_cocycle_boundary s
  let x : TotalSimplex (Fin (n + 2)) := ⟨fun a => (y a).parity a, fun k =>
    withParity _ (y k), fun k => parity_withParity _ _⟩
  refine ⟨yonedaEquiv.symm x, boundary.hom_ext fun j => yonedaEquiv.injective ?_⟩
  let z := simplexFamily (boundary.ι j ≫ s)
  have hp : (fun a b => x.parity (j.succAbove a) (j.succAbove b)) = z.parity :=
    funext fun a => funext fun b =>
      (congrArg (fun u : Supersimplex _ => u.parity a b) (hy _ j a rfl)).trans
        (congrFun (congrFun (z.parity_cocycle a) a) b)
  refine (simplexFamily_delta _ j).trans ((congrArg (TotalSimplex.pullback _)
    (Equiv.apply_symm_apply _ x)).trans (TotalSimplex.ext hp (funext fun t => ?_)))
  refine (congrArg₂ withParity hp (hy _ j t rfl)).trans ?_
  rw [← z.parity_cocycle t]
  exact withParity_parity _

/-- The trivialisations of the twist form a contractible space. -/
theorem trivialFibrations_toUnit_paritySpace : trivialFibrations (toUnit paritySpace.X) := by
  let i : paritySpace.X ⟶ totalSpace.X :=
    { app := fun n => ↾fun p => TotalSimplex.const (zeroWith p)
      naturality := fun _ _ _ => rfl }
  let r : totalSpace.X ⟶ paritySpace.X :=
    { app := fun n => ↾TotalSimplex.parity
      naturality := fun _ _ _ => rfl }
  refine (trivialFibrations_toUnit_iff_boundary _).2 fun n s => ?_
  obtain ⟨d, hd⟩ := (trivialFibrations_toUnit_iff_boundary _).1
    trivialFibrations_toUnit_totalSpace n (s ≫ i)
  exact ⟨d ≫ r, by rw [← Category.assoc, hd]; rfl⟩

end StatementNotions
