import Canon.Lemmas.SimplicialComplex.SimplexBoundaryOrientation

/-!
# The two orientations of the boundary of the standard simplex

For `n ≥ 1` the boundary `∂Δⁿ⁺¹` of the standard `(n + 1)`-simplex is connected: any two of its
`n`-simplices have a common face of dimension `n - 1`. So an orientation of `∂Δⁿ⁺¹` is fixed by
its value on one ordered `n`-simplex.

* `Geometry.SimplicialComplex.stdSimplexBoundary.toFun_perm`: every orientation takes on the
  list `e_{π 1}, …, e_{π (n + 1)}` the sign of the permutation `π` times its value on
  `e₁, …, eₙ₊₁`.
* `Geometry.SimplicialComplex.stdSimplexBoundary.toFun_succAbove`: on the increasing list of the
  vertices other than `eₖ` it takes `(-1) ^ k` times its value on `e₁, …, eₙ₊₁`.
* `Geometry.SimplicialComplex.stdSimplexBoundary.eq_orientation_or_eq_reverse`: the only
  orientations are the boundary orientation and its reverse.
-/

open Geometry Geometry.SimplicialComplex

namespace Geometry.SimplicialComplex.stdSimplexBoundary

noncomputable section

variable {n : ℕ}

/-- In `∂Δⁿ⁺²`, putting the missing vertex `e₀` in the place of the vertex in position `j` of the
list `e₁, …, eₙ₊₂` changes the sign that an orientation gives to the list. -/
theorem toFun_swap_zero_succ (ω : (stdSimplexBoundary (n + 2)).Orientation (n + 1))
    (j : Fin (n + 2)) :
    ω.toFun (fun i => Finsupp.single (Equiv.swap 0 j.succ i.succ) (1 : ℝ)) =
      -ω.toFun (fun i => Finsupp.single i.succ (1 : ℝ)) := by
  classical
  set ρ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 j with hρ
  set g : Fin (n + 1) → (Fin (n + 3) →₀ ℝ) :=
    fun i => Finsupp.single (ρ i.succ).succ (1 : ℝ) with hg
  have hne : ∀ l : Fin (n + 1), (ρ l.succ).succ ≠ j.succ := fun l h =>
    Fin.succ_ne_zero l (ρ.injective
      ((Fin.succ_injective _ h).trans (Equiv.swap_apply_left 0 j).symm))
  have h1 : (fun i : Fin (n + 2) => Finsupp.single i.succ (1 : ℝ)) ∘ ρ =
      Fin.cons (Finsupp.single j.succ (1 : ℝ)) g := by
    funext i
    refine Fin.cases ?_ (fun l => ?_) i
    · rw [Function.comp_apply, Fin.cons_zero, hρ, Equiv.swap_apply_left]
    · rw [Function.comp_apply, Fin.cons_succ]
  have h2 : (fun i : Fin (n + 2) => Finsupp.single (Equiv.swap 0 j.succ i.succ) (1 : ℝ)) ∘ ρ =
      Fin.cons (Finsupp.single 0 (1 : ℝ)) g := by
    funext i
    refine Fin.cases ?_ (fun l => ?_) i
    · rw [Function.comp_apply, Fin.cons_zero, hρ, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
    · rw [Function.comp_apply, Fin.cons_succ,
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (hne l)]
  have ha : (stdSimplexBoundary (n + 2)).IsOrderedFace
      (Fin.cons (Finsupp.single j.succ (1 : ℝ)) g : Fin (n + 2) → (Fin (n + 3) →₀ ℝ)) :=
    (isOrderedFace_iff _).2 ⟨fun i => (ρ i).succ, (Fin.succ_injective _).comp ρ.injective,
      h1.symm⟩
  have hb : (stdSimplexBoundary (n + 2)).IsOrderedFace
      (Fin.cons (Finsupp.single 0 (1 : ℝ)) g : Fin (n + 2) → (Fin (n + 3) →₀ ℝ)) :=
    (isOrderedFace_iff _).2 ⟨fun i => Equiv.swap 0 j.succ (ρ i).succ,
      (Equiv.injective _).comp ((Fin.succ_injective _).comp ρ.injective), h2.symm⟩
  have hface : Finset.univ.image g ∈ (stdSimplexBoundary (n + 2)).faces := by
    have himg : Finset.univ.image g =
        (Finset.univ.image fun i : Fin (n + 1) => (ρ i.succ).succ).image
          fun k => Finsupp.single k (1 : ℝ) := by
      rw [Finset.image_image]
      rfl
    rw [himg]
    refine (image_single_mem_faces_onFinsupp _ _).2 ⟨Finset.univ_nonempty.image _, fun hu => ?_⟩
    have h0 : (0 : Fin (n + 3)) ∈ Finset.univ.image fun i : Fin (n + 1) => (ρ i.succ).succ :=
      hu ▸ Finset.mem_univ _
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h0
    exact Fin.succ_ne_zero _ hi
  have key := ω.opposite (Finsupp.single j.succ (1 : ℝ)) (Finsupp.single 0 (1 : ℝ)) g
    (fun h => Fin.succ_ne_zero j (single_one_injective h)) hface ha hb
  rw [← h1, ← h2, ω.toFun_comp_perm, ω.toFun_comp_perm] at key
  rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h
  · rw [h, Units.val_one, one_mul, one_mul] at key
    rw [key, neg_neg]
  · rw [h, Units.val_neg, Units.val_one, neg_one_mul, neg_one_mul, neg_neg] at key
    exact key.symm

/-- Every orientation of `∂Δⁿ⁺²` takes, on the list `e_{π 1}, …, e_{π (n + 2)}` of the basis
vectors other than `e_{π 0}`, the sign of the permutation `π` times its value on the list
`e₁, …, eₙ₊₂`. -/
theorem toFun_perm (ω : (stdSimplexBoundary (n + 2)).Orientation (n + 1))
    (π : Equiv.Perm (Fin (n + 3))) :
    ω.toFun (fun i => Finsupp.single (π i.succ) (1 : ℝ)) =
      (Equiv.Perm.sign π : ℤ) * ω.toFun (fun i => Finsupp.single i.succ (1 : ℝ)) := by
  obtain ⟨⟨p, e⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective π
  have hcomp : (fun i : Fin (n + 2) =>
      Finsupp.single (Equiv.Perm.decomposeFin.symm (p, e) i.succ) (1 : ℝ)) =
        (fun i : Fin (n + 2) => Finsupp.single (Equiv.swap 0 p i.succ) (1 : ℝ)) ∘ e := by
    funext i
    rw [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ]
  rw [hcomp, ω.toFun_comp_perm, Equiv.Perm.decomposeFin.symm_sign]
  refine Fin.cases ?_ (fun j => ?_) p
  · rw [if_pos rfl, Equiv.swap_self, one_mul]
    rfl
  · rw [if_neg (Fin.succ_ne_zero j), toFun_swap_zero_succ, Units.val_mul, Units.val_neg,
      Units.val_one]
    ring

/-- Every orientation of `∂Δⁿ⁺²` takes, on the increasing list of the basis vectors other than
`eₖ`, the sign `(-1) ^ k` times its value on the list `e₁, …, eₙ₊₂`: the signs of the
`(n + 1)`-simplices alternate. -/
theorem toFun_succAbove (ω : (stdSimplexBoundary (n + 2)).Orientation (n + 1))
    (k : Fin (n + 3)) :
    ω.toFun (fun i => Finsupp.single (k.succAbove i) (1 : ℝ)) =
      (-1) ^ (k : ℕ) * ω.toFun (fun i => Finsupp.single i.succ (1 : ℝ)) := by
  have h := toFun_perm ω (Equiv.symm k.cycleRange)
  simp only [Fin.cycleRange_symm_succ] at h
  rw [h, Equiv.Perm.sign_symm, Fin.sign_cycleRange, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one]

/-- The boundary `∂Δⁿ⁺²` of the standard simplex has exactly two orientations in dimension
`n + 1`: the boundary orientation and its reverse. -/
theorem eq_orientation_or_eq_reverse (ω : (stdSimplexBoundary (n + 2)).Orientation (n + 1)) :
    ω = orientation (n + 1) ∨ ω = (orientation (n + 1)).reverse := by
  have hkey : ∀ f, ω.toFun f = ω.toFun (fun i => Finsupp.single i.succ (1 : ℝ)) *
      (orientation (n + 1)).toFun f := by
    intro f
    by_cases hf : (stdSimplexBoundary (n + 2)).IsOrderedFace f
    · obtain ⟨g, hg, rfl⟩ := (isOrderedFace_iff f).1 hf
      obtain ⟨m, hm⟩ := exists_notMem_range g
      have hinj : Function.Injective (Fin.cons m g : Fin (n + 3) → Fin (n + 3)) :=
        Fin.cons_injective_iff.2 ⟨hm, hg⟩
      have hπ : (fun i : Fin (n + 2) => Finsupp.single (g i) (1 : ℝ)) =
          fun i => Finsupp.single
            (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj) i.succ) (1 : ℝ) :=
        funext fun i => by rw [Equiv.ofBijective_apply, Fin.cons_succ]
      rw [hπ, toFun_perm ω, orientation_toFun_perm, mul_comm]
    · rw [ω.toFun_eq_zero f hf, (orientation (n + 1)).toFun_eq_zero f hf, mul_zero]
  have h0 : (stdSimplexBoundary (n + 2)).IsOrderedFace
      (fun i : Fin (n + 2) => Finsupp.single i.succ (1 : ℝ)) :=
    (isOrderedFace_iff _).2 ⟨Fin.succ, Fin.succ_injective _, rfl⟩
  rcases ω.toFun_eq_one_or _ h0 with h | h
  · left
    ext f
    rw [hkey f, h, one_mul]
  · right
    ext f
    rw [hkey f, h, neg_one_mul]
    rfl

end

end Geometry.SimplicialComplex.stdSimplexBoundary
