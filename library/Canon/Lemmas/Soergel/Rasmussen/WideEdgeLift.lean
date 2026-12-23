import Canon.Lemmas.Soergel.Rasmussen.TowerMap
import Canon.Lemmas.Soergel.Rasmussen.TowerSum
import Canon.Lemmas.Soergel.Rasmussen.FreeCover
import Canon.Lemmas.Soergel.Rasmussen.RegularRow

/-!
# Lifting cycles along a wide edge on the last strand

Let `E` be a complex of graded bimodules over `n + 1` variables on which the last variable acts
alike on both sides, and let `B ⊗ E` be the complex with a wide edge on a strand `a` and the
last strand. This file proves that the cycles of the contraction with the first `n` rows on a
tower of Bott–Samelson functors over `E` lift to cycles of the contraction with all `n + 1`
rows on the tower over `B ⊗ E`, along the map induced by the multiplication `B ⊗ E → E`
(`Soergel.BimoduleComplex.exists_koszulDiff_eq_zero_bsOnMap`), when no letter of the tower
touches the last strand. This is the lifting hypothesis of
`Soergel.KoszulConcentrated.of_last` for a wide edge.
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

namespace BimoduleComplex

/-- **Cycles lift along the multiplication map of a wide edge on the last strand.** Let the
last variable act alike on both sides of `E`, let `a` be another strand, let `v` be a list of
generators that do not touch the last strand, and let `μ : B ⊗ E → E` be a map that restricts
to the evaluation `t ↦ x_a` on the free cover `E[t]` of `B ⊗ E`, `B` the wide edge on the
strands `a` and last (the multiplication map is one). Every cycle of the contraction with the
first `n` rows on the tower of `v` over `E` is the image, under the map induced by `μ`, of a
cycle of the contraction with all the rows on the tower of `v` over `B ⊗ E`.

The tower over `E[t]` with the rows of the first `n` variables and the row induced by
`x_a - t` has a regular last row with cokernel the tower over `E`, so the cycle lifts to it;
the map induced by `E[t] → B ⊗ E` carries these rows to the rows of the tower over `B ⊗ E`. -/
theorem exists_koszulDiff_eq_zero_bsOnMap (E : BimoduleComplex k (n + 1))
    (hE : E.xl (Fin.last n) = E.xr (Fin.last n)) (a : Fin (n + 1)) (hab : a ≠ Fin.last n)
    (v : List (Fin (n + 1 - 1)))
    (hv : ∀ i ∈ v, lo (n + 1) i ≠ Fin.last n ∧ hi (n + 1) i ≠ Fin.last n)
    (μ : (Bfun a (Fin.last n) E).carrier →ₗ[k] E.carrier)
    (hμ : ∀ w, μ (freeLeftToBfun a (Fin.last n) E w) = freeLeftEval a E w)
    (ψ : Finset (Fin n) → (bsOn v E).carrier)
    (hψ : koszulDiff (fun i : Fin n => (bsOn v E).theta i.castSucc) ψ = 0) :
    ∃ φ : Finset (Fin (n + 1)) → (bsOn v (Bfun a (Fin.last n) E)).carrier,
      koszulDiff (bsOn v (Bfun a (Fin.last n) E)).theta φ = 0 ∧
        (fun J => bsOnMap v μ (φ (up J))) = ψ := by
  -- the free cover `E[t]`, its tower, and the three maps
  set F : BimoduleComplex k (n + 1) := E.freeLeft a with hF
  set τ : (bsOn v F).carrier →ₗ[k] (bsOn v F).carrier := bsOnMap v (freeLeftTau a E) with hτ
  set q' : (bsOn v F).carrier →ₗ[k] (bsOn v E).carrier := bsOnMap v (freeLeftEval a E) with hq'
  set g : (bsOn v F).carrier →ₗ[k] (bsOn v (Bfun a (Fin.last n) E)).carrier :=
    bsOnMap v (freeLeftToBfun a (Fin.last n) E) with hg
  have hτl : ∀ p y, τ ((bsOn v F).xl p y) = (bsOn v F).xl p (τ y) := fun p y =>
    bsOnMap_xl v (fun _ => True) (fun _ _ => Iff.rfl) (fun p _ y => freeLeftTau_xl p y) p
      trivial y
  have hτr : ∀ p y, τ ((bsOn v F).xr p y) = (bsOn v F).xr p (τ y) := fun p y =>
    bsOnMap_xr v p (fun y => freeLeftTau_xr p y) y
  have hτθ : ∀ p y, τ ((bsOn v F).theta p y) = (bsOn v F).theta p (τ y) := fun p y =>
    map_theta τ p (hτl p) (hτr p) y
  have hq'θ : ∀ p y, q' ((bsOn v F).theta p y) = (bsOn v E).theta p (q' y) := fun p y =>
    map_theta q' p
      (bsOnMap_xl v (fun _ => True) (fun _ _ => Iff.rfl) (fun p _ y => freeLeftEval_xl p y) p
        trivial)
      (bsOnMap_xr v p (fun y => freeLeftEval_xr p y)) y
  -- the rows on the tower of the free cover: the last one is `x_a - t`
  set θ' : Fin (n + 1) → (bsOn v F).carrier →ₗ[k] (bsOn v F).carrier :=
    Function.update (bsOn v F).theta (Fin.last n) τ with hθ'
  have hθ'last : θ' (Fin.last n) = τ := Function.update_self _ _ _
  have hθ'ne : ∀ i, i ≠ Fin.last n → θ' i = (bsOn v F).theta i := fun i hi =>
    Function.update_of_ne hi _ _
  have hcomm : ∀ i j, θ' i ∘ₗ θ' j = θ' j ∘ₗ θ' i := by
    intro i j
    by_cases hi : i = Fin.last n
    · by_cases hj : j = Fin.last n
      · rw [hi, hj]
      · rw [hi, hθ'last, hθ'ne j hj]
        exact LinearMap.ext fun y => hτθ j y
    · by_cases hj : j = Fin.last n
      · rw [hj, hθ'last, hθ'ne i hi]
        exact LinearMap.ext fun y => (hτθ i y).symm
      · rw [hθ'ne i hi, hθ'ne j hj]
        exact LinearMap.ext fun y => (bsOn v F).theta_comm_apply i j y
  obtain ⟨φ', hφ', hφ'q⟩ := exists_koszulDiff_eq_zero_of_injective_last θ'
    (fun i : Fin n => (bsOn v E).theta i.castSucc) hcomm q'
    (bsOnMap_surjective v freeLeftEval_surjective)
    (by rw [hθ'last]; exact (range_bsOnMap_eq_ker v ker_freeLeftEval.symm).symm)
    (by rw [hθ'last]; exact bsOnMap_injective v freeLeftTau_injective)
    (fun i y => by rw [hθ'ne _ (Fin.castSucc_ne_last i)]; exact hq'θ i.castSucc y) ψ hψ
  -- push the cycle to the tower over `B ⊗ E`
  have hgθ : ∀ i y, g (θ' i y) = (bsOn v (Bfun a (Fin.last n) E)).theta i (g y) := by
    intro i y
    by_cases hi : i = Fin.last n
    · rw [hi, hθ'last, theta_apply, bsOn_xl_eq_bsOnMap v _ (Fin.last n) hv,
        bsOn_xr_eq_bsOnMap v _ (Fin.last n), ← LinearMap.sub_apply, ← bsOnMap_sub,
        hτ, hg, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← bsOnMap_comp, ← bsOnMap_comp]
      congr 2
      exact LinearMap.ext fun w => (theta_freeLeftToBfun hab hE w).symm
    · rw [hθ'ne i hi]
      exact map_theta g i
        (bsOnMap_xl v (fun p => p ≠ Fin.last n)
          (fun j hj => ⟨fun _ => (hv j hj).2, fun _ => (hv j hj).1⟩)
          (fun p hp w => freeLeftToBfun_xl hab p hp w) i hi)
        (bsOnMap_xr v i (fun w => freeLeftToBfun_xr i w)) y
  refine ⟨fun I => g (φ' I), ?_, ?_⟩
  · funext J
    rw [koszulDiff_comp θ' _ g hgθ φ' J, hφ']
    exact map_zero g
  · rw [← hφ'q]
    funext J
    show bsOnMap v μ (g (φ' (up J))) = q' (φ' (up J))
    rw [hg, hq', ← LinearMap.comp_apply, ← bsOnMap_comp]
    congr 2
    exact LinearMap.ext hμ

end BimoduleComplex

end Soergel
