import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Lemmas.SingularHomology.Reflection
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Linear maps on the local homology of `ℝ^ι` at zero

An invertible linear map of `ℝ^ι` acts on `H_k(ℝ^ι, ℝ^ι ∖ 0; R)` as the identity when its
determinant is positive, and as `-1` in the degree `k = |ι|` when it is negative.

## Main results

* `AlgebraicTopology.relativeHomology.map_mulVec_of_det_pos`,
  `AlgebraicTopology.relativeHomology.map_mulVec_of_det_neg`: the two cases.
* `AlgebraicTopology.relativeHomology.map_neg_coord`: changing the sign of one coordinate.
* `AlgebraicTopology.relativeHomology.map_comp_perm`: a permutation of the coordinates acts by
  its sign.
-/

open CategoryTheory Set Topology Matrix DoubleModels

universe v

namespace AlgebraicTopology

namespace relativeHomology

variable (R : Type v) [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A homeomorphism of pairs conjugates the induced maps:
if `h` intertwines `f` and `g` and `f` acts as `-1` then so does `g`. -/
theorem map_eq_neg_of_semiconj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {B : Set X}
    {B' : Set Y} (h : X ≃ₜ Y) (hB : MapsTo h B B') (hB' : MapsTo h.symm B' B) (f : C(X, X))
    (g : C(Y, Y)) (hf : MapsTo f B B) (hg : MapsTo g B' B') (hfg : ∀ x, g (h x) = h (f x))
    (k : ℕ)
    (hneg : relativeHomology.map R f (subset_univ B) (subset_univ B) (mapsTo_univ _ _) hf k =
      -𝟙 _) :
    relativeHomology.map R g (subset_univ B') (subset_univ B') (mapsTo_univ _ _) hg k = -𝟙 _ := by
  have e : g = ((h : C(X, Y)).comp f).comp (h.symm : C(Y, X)) := by
    ext y
    show g y = h (f (h.symm y))
    rw [← hfg, h.apply_symm_apply]
  subst e
  have hhf : MapsTo ((h : C(X, Y)).comp f) B B' := hB.comp hf
  rw [relativeHomology.map_comp R (h.symm : C(Y, X)) ((h : C(X, Y)).comp f) (subset_univ B')
      (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hB' (mapsTo_univ _ _) hhf k,
    relativeHomology.map_comp R f (h : C(X, Y)) (subset_univ B) (subset_univ B) (subset_univ B')
      (mapsTo_univ _ _) hf (mapsTo_univ _ _) hB k, hneg, Preadditive.neg_comp,
    Preadditive.comp_neg, Category.id_comp, neg_inj, ← relativeHomology.map_comp]
  exact (relativeHomology.map_congr R (ContinuousMap.ext h.apply_symm_apply) _ _ _ _
    (mapsTo_univ _ _) (mapsTo_id _) k).trans (relativeHomology.map_id R _ _ _ k)

/-- An invertible matrix maps non-zero vectors to non-zero vectors. -/
theorem mapsTo_mulVec {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) {g : C(ι → ℝ, ι → ℝ)}
    (hg : ∀ x, g x = A *ᵥ x) : MapsTo g ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ)) :=
  fun x hx h => hx (eq_zero_of_mulVec_eq_zero hA ((hg x).symm.trans h))

/-- **A linear map of positive determinant acts as the identity.** -/
theorem map_mulVec_of_det_pos {A : Matrix ι ι ℝ} (hA : 0 < A.det) {g : C(ι → ℝ, ι → ℝ)}
    (hg : ∀ x, g x = A *ᵥ x) (hm : MapsTo g ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ))) (k : ℕ) :
    relativeHomology.map R g (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hm k = 𝟙 _ := by
  obtain ⟨γ, hγ⟩ := joinedIn_detPos_one (n := ι) hA
  let H : C((ι → ℝ) × unitInterval, ι → ℝ) :=
    ⟨fun p => γ p.2 *ᵥ p.1, (γ.continuous.comp continuous_snd).matrix_mulVec continuous_fst⟩
  rw [relativeHomology.map_eq_of_homotopy R (g := ContinuousMap.id (ι → ℝ)) hm (mapsTo_id _) H
      (fun x => by
        show γ 0 *ᵥ x = g x
        rw [γ.source, hg])
      (fun x => by
        show γ 1 *ᵥ x = x
        rw [γ.target, one_mulVec])
      (fun x hx t h => hx (eq_zero_of_mulVec_eq_zero (ne_of_gt (hγ t)) h)) k]
  exact relativeHomology.map_id R _ _ _ k

/-- The change of sign of the first coordinate of `ℝ^(d+1)` acts as `-1` in the degree `d + 1`. -/
theorem map_neg_zero_coord (d : ℕ) {g : C(Fin (d + 1) → ℝ, Fin (d + 1) → ℝ)}
    (hg : ∀ x, g x = Function.update x 0 (-x 0))
    (hm : MapsTo g ({0}ᶜ : Set (Fin (d + 1) → ℝ)) ({0}ᶜ : Set (Fin (d + 1) → ℝ))) :
    relativeHomology.map R g (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hm (d + 1) =
      -𝟙 _ := by
  obtain ⟨q, hq, hneg⟩ := relativeHomology.exists_map_reflect_eq_neg R d
  let h : EuclideanSpace ℝ (Fin (d + 1)) ≃ₜ (Fin (d + 1) → ℝ) :=
    (EuclideanSpace.equiv (Fin (d + 1)) ℝ).toHomeomorph.trans (Homeomorph.addRight (-q.ofLp))
  have hh : ∀ x, h x = x.ofLp + -q.ofLp := fun x => rfl
  have hhq : h q = 0 := by rw [hh, add_neg_cancel]
  have hq0 : q 0 = 0 := by
    have e := congrArg (fun y : EuclideanSpace ℝ (Fin (d + 1)) => y 0) hq
    simp only [reflect_apply_zero] at e
    linarith
  refine map_eq_neg_of_semiconj R h (B := ({q}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (B' := ({0}ᶜ : Set (Fin (d + 1) → ℝ)))
    (fun x hx e => hx (h.injective (Eq.trans e hhq.symm)))
    (fun y hy e => hy ?_)
    ⟨reflect (d + 1), continuous_reflect (d + 1)⟩ g
    (fun x hx e => hx ?_) hm (fun x => ?_) (d + 1) ?_
  · show y = 0
    rw [← hhq, ← show h.symm y = q from e, h.apply_symm_apply]
  · show x = q
    rw [← reflect_reflect (d + 1) x, show reflect (d + 1) x = q from e, hq]
  · rw [hg]
    funext i
    by_cases hi : i = 0
    · subst hi
      simp [hh, reflect_apply_zero, hq0]
    · simp [hh, reflect_apply_of_ne, hi]
  · exact ModuleCat.hom_ext (LinearMap.ext fun α => hneg _ α)

/-- A reindexing of the coordinates, as a homeomorphism. -/
def coordHomeomorph {κ : Type} (e : ι ≃ κ) : (ι → ℝ) ≃ₜ (κ → ℝ) :=
  Homeomorph.piCongrLeft (Y := fun _ => ℝ) e

/-- **A change of the sign of one coordinate acts as `-1`.** -/
theorem map_neg_coord (i : ι) {g : C(ι → ℝ, ι → ℝ)} (hg : ∀ x, g x = Function.update x i (-x i))
    (hm : MapsTo g ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ))) :
    relativeHomology.map R g (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hm
      (Fintype.card ι) = -𝟙 _ := by
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card ι = d + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  let e₀ : ι ≃ Fin (d + 1) := Fintype.equivFinOfCardEq hd
  let e : Fin (d + 1) ≃ ι := (Equiv.swap 0 (e₀ i)).trans e₀.symm
  have he : e 0 = i := by simp [e]
  have hc : ∀ (x : Fin (d + 1) → ℝ) (j : ι), coordHomeomorph e x j = x (e.symm j) := by
    intro x j
    obtain ⟨a, rfl⟩ := e.surjective j
    rw [e.symm_apply_apply, coordHomeomorph, Homeomorph.piCongrLeft_apply_apply]
  have h0 : coordHomeomorph e 0 = 0 := funext fun j => hc 0 j
  let f : C(Fin (d + 1) → ℝ, Fin (d + 1) → ℝ) :=
    ⟨fun x => Function.update x 0 (-x 0), continuous_id.update 0 (continuous_apply 0).neg⟩
  have hf : MapsTo f ({0}ᶜ : Set (Fin (d + 1) → ℝ)) ({0}ᶜ : Set (Fin (d + 1) → ℝ)) := by
    intro x hx h
    refine hx (funext fun j => ?_)
    have hj := congrFun (show Function.update x 0 (-x 0) = 0 from h) j
    by_cases h' : j = 0
    · subst h'
      simpa using hj
    · simpa [h'] using hj
  rw [hd]
  refine map_eq_neg_of_semiconj R (coordHomeomorph e) (B := ({0}ᶜ : Set (Fin (d + 1) → ℝ)))
    (B' := ({0}ᶜ : Set (ι → ℝ))) (fun x hx h => hx ((coordHomeomorph e).injective (Eq.trans h h0.symm)))
    (fun y hy h => hy ?_) f g hf hm (fun x => ?_) (d + 1) (map_neg_zero_coord R d (fun _ => rfl) hf)
  · show y = 0
    rw [← h0, ← show (coordHomeomorph e).symm y = 0 from h, Homeomorph.apply_symm_apply]
  · rw [hg]
    funext j
    simp only [f, ContinuousMap.coe_mk, hc]
    by_cases hj : j = i
    · subst hj
      have : e.symm (e 0) = 0 := e.symm_apply_apply 0
      rw [he] at this
      simp [this]
    · have : e.symm j ≠ 0 := fun h' => hj (by rw [← he, ← h', e.apply_symm_apply])
      simp [hc, hj, this]

/-- **A linear map of negative determinant acts as `-1`.** -/
theorem map_mulVec_of_det_neg {A : Matrix ι ι ℝ} (hA : A.det < 0) {g : C(ι → ℝ, ι → ℝ)}
    (hg : ∀ x, g x = A *ᵥ x) (hm : MapsTo g ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ))) :
    relativeHomology.map R g (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hm
      (Fintype.card ι) = -𝟙 _ := by
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hA
    linarith
  let D : Matrix ι ι ℝ := diagonal (Function.update (fun _ => (1 : ℝ)) i (-1))
  have hDD : D * D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    by_cases hj : j = i <;> simp [hj]
  have hD : D.det = -1 := by
    rw [det_diagonal, Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hAD : 0 < (A * D).det := by
    rw [det_mul, hD]
    linarith
  let f₁ : C(ι → ℝ, ι → ℝ) :=
    ⟨fun x => Function.update x i (-x i), continuous_id.update i (continuous_apply i).neg⟩
  let f₂ : C(ι → ℝ, ι → ℝ) := ⟨fun x => (A * D) *ᵥ x, by fun_prop⟩
  have hD' : ∀ x, f₁ x = D *ᵥ x := by
    intro x
    funext j
    simp only [f₁, D, ContinuousMap.coe_mk, mulVec_diagonal]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have h₁ : MapsTo f₁ ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ)) :=
    mapsTo_mulVec (hD.trans_ne (by norm_num)) hD'
  have h₂ := mapsTo_mulVec (g := f₂) hAD.ne' fun _ => rfl
  have e : g = f₂.comp f₁ := by
    ext x
    simp [f₂, hD', hg, mulVec_mulVec, mul_assoc, hDD]
  subst e
  rw [relativeHomology.map_comp R f₁ f₂ (subset_univ _) (subset_univ ({0}ᶜ : Set (ι → ℝ)))
      (subset_univ _) (mapsTo_univ _ _) h₁ (mapsTo_univ _ _) h₂,
    map_neg_coord R i (fun _ => rfl) h₁, map_mulVec_of_det_pos R hAD (fun _ => rfl) h₂,
    Category.comp_id]

/-- **A permutation of the coordinates acts by its sign.** -/
theorem map_comp_perm (π : Equiv.Perm ι) {g : C(ι → ℝ, ι → ℝ)} (hg : ∀ x, g x = x ∘ π)
    (hm : MapsTo g ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ))) :
    relativeHomology.map R g (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hm
      (Fintype.card ι) = (Equiv.Perm.sign π : ℤ) • 𝟙 _ := by
  have hg' : ∀ x, g x = π.permMatrix ℝ *ᵥ x := fun x => by rw [hg, Matrix.permMatrix_mulVec]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · rw [map_mulVec_of_det_pos R (by rw [Matrix.det_permutation, h]; norm_num) hg' hm, h]
    simp
  · rw [map_mulVec_of_det_neg R (by rw [Matrix.det_permutation, h]; norm_num) hg' hm, h]
    simp

end relativeHomology

end AlgebraicTopology
