import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.MatrixFactorization.Homotopy
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Homogeneous parts of maps of factorizations

A linear map of graded free modules splits by the shifts of degree and parity of the monomials of
its matrix. Taking the part of one shift commutes with composing by homogeneous maps, so an
inverse up to homotopy of a map of factorizations may be found among all linear maps: its part of
degree `0` is an inverse up to homogeneous homotopy.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

namespace GradedFreeModule

variable {σ : Type} {M N P : GradedFreeModule σ}

/-- The monomials of the matrix of `f` shift degree and parity only by amounts in `A`. -/
def HasShiftsIn (f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) (A : ℤ → ZMod 2 → Prop) : Prop :=
  ∀ i j m, (N.basis.repr (f (M.basis i)) j).coeff m ≠ 0 →
    A (2 * (m.degree : ℤ) + N.degree j - M.degree i) (N.parity j - M.parity i)

/-- Being homogeneous is having one shift. -/
lemma isHomogeneousMap_iff_hasShiftsIn {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {k : ℤ}
    {p : ZMod 2} : IsHomogeneousMap f k p ↔ HasShiftsIn f fun l q => l = k ∧ q = p :=
  forall_congr' fun i => forall_congr' fun j => forall_congr' fun m => imp_congr_right fun _ =>
    ⟨fun h => ⟨by omega, by rw [h.1, add_sub_cancel_left]⟩,
      fun h => ⟨by rw [← h.2, add_sub_cancel], by omega⟩⟩

/-- The shifts of a composite are sums of shifts of the factors. -/
lemma HasShiftsIn.comp {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier}
    {g : N.Carrier →ₗ[MvPolynomial σ ℚ] P.Carrier} {A B C : ℤ → ZMod 2 → Prop}
    (hf : HasShiftsIn f A) (hg : HasShiftsIn g B)
    (hC : ∀ k p l q, A k p → B l q → C (k + l) (p + q)) : HasShiftsIn (g ∘ₗ f) C :=
        fun i j m h => by
  classical
  have hrepr : P.basis.repr (g (f (M.basis i))) j =
      ∑ a ∈ (N.basis.repr (f (M.basis i))).support,
        N.basis.repr (f (M.basis i)) a * P.basis.repr (g (N.basis a)) j := by
    conv_lhs => rw [← N.basis.linearCombination_repr (f (M.basis i))]
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [LinearMap.comp_apply, hrepr, coeff_sum] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at ha
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have := hC _ _ _ _ (hf i a _ (left_ne_zero_of_mul hne)) (hg a j _ (right_ne_zero_of_mul hne))
  rw [← Finset.mem_antidiagonal.1 hx, map_add, Nat.cast_add]
  convert this using 1 <;> ring

/-- The entries of the part of shift `(k, p)` of a map. -/
def shiftEntry (f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) (k : ℤ) (p : ZMod 2) (i : M.Index)
    (j : N.Index) : MvPolynomial σ ℚ :=
  ∑ m ∈ (N.basis.repr (f (M.basis i)) j).support.filter fun m =>
    N.parity j = M.parity i + p ∧ 2 * (m.degree : ℤ) + N.degree j = M.degree i + k,
    monomial m ((N.basis.repr (f (M.basis i)) j).coeff m)

/-- The coefficients of the part of shift `(k, p)`. -/
lemma coeff_shiftEntry (f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) (k : ℤ) (p : ZMod 2)
    (i : M.Index) (j : N.Index) (m : σ →₀ ℕ) :
    (shiftEntry f k p i j).coeff m =
      if N.parity j = M.parity i + p ∧ 2 * (m.degree : ℤ) + N.degree j = M.degree i + k
      then (N.basis.repr (f (M.basis i)) j).coeff m else 0 := by
  classical
  rw [shiftEntry, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter, mem_support_iff]
  by_cases h : (N.basis.repr (f (M.basis i)) j).coeff m = 0
  · simp [h]
  · simp [h]

/-- The part of shift `(k, p)` of a linear map. -/
def shiftPart (f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) (k : ℤ) (p : ZMod 2) :
    M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier :=
  M.basis.constr ℕ fun i => N.basis.repr.symm
    (Finsupp.onFinset (N.basis.repr (f (M.basis i))).support (shiftEntry f k p i) fun j hj => by
      refine Finsupp.mem_support_iff.2 fun h => hj (MvPolynomial.ext _ _ fun m => ?_)
      rw [coeff_shiftEntry, h]
      simp)

/-- The matrix of the part of shift `(k, p)`. -/
lemma repr_shiftPart (f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) (k : ℤ) (p : ZMod 2)
    (i : M.Index) (j : N.Index) :
    N.basis.repr (shiftPart f k p (M.basis i)) j = shiftEntry f k p i j := by
  rw [shiftPart, Module.Basis.constr_basis, LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply]

/-- Two maps with the same matrix are equal. -/
lemma ext_repr {f g : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier}
    (h : ∀ i j m, (N.basis.repr (f (M.basis i)) j).coeff m =
      (N.basis.repr (g (M.basis i)) j).coeff m) : f = g :=
  M.basis.ext fun i => N.basis.repr.injective <| Finsupp.ext fun j =>
    MvPolynomial.ext _ _ (h i j)

/-- The part of one shift is homogeneous. -/
lemma isHomogeneousMap_shiftPart (f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) (k : ℤ)
    (p : ZMod 2) : IsHomogeneousMap (shiftPart f k p) k p := fun i j m h => by
  rw [repr_shiftPart, coeff_shiftEntry] at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h

/-- The rest of a map has no component of the shift taken out. -/
lemma hasShiftsIn_sub_shiftPart (f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) (k : ℤ)
    (p : ZMod 2) : HasShiftsIn (f - shiftPart f k p) fun l q => ¬ (l = k ∧ q = p) :=
  fun i j m h => by
  rw [LinearMap.sub_apply, map_sub, Finsupp.sub_apply, MvPolynomial.coeff_sub, repr_shiftPart,
    coeff_shiftEntry] at h
  rintro ⟨hk, hp⟩
  rw [if_pos ⟨by rw [← hp, add_sub_cancel], by omega⟩, sub_self] at h
  exact h rfl

/-- Taking the part of one shift is additive. -/
lemma shiftPart_add (f g : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) (k : ℤ) (p : ZMod 2) :
    shiftPart (f + g) k p = shiftPart f k p + shiftPart g k p :=
  ext_repr fun i j m => by
    simp only [LinearMap.add_apply, map_add, Finsupp.add_apply, MvPolynomial.coeff_add,
      repr_shiftPart, coeff_shiftEntry]
    split_ifs <;> simp

/-- Taking the part of one shift respects differences. -/
lemma shiftPart_sub (f g : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) (k : ℤ) (p : ZMod 2) :
    shiftPart (f - g) k p = shiftPart f k p - shiftPart g k p := by
  rw [eq_sub_iff_add_eq, ← shiftPart_add, sub_add_cancel]

/-- A homogeneous map is its part of its own shift. -/
lemma IsHomogeneousMap.shiftPart_eq {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {k : ℤ}
    {p : ZMod 2} (hf : IsHomogeneousMap f k p) : shiftPart f k p = f :=
  ext_repr fun i j m => by
    rw [repr_shiftPart, coeff_shiftEntry]
    split_ifs with hc
    · rfl
    · by_contra h
      exact hc (hf i j m (Ne.symm h))

/-- A map without component of a shift has zero part there. -/
lemma shiftPart_eq_zero {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {k : ℤ} {p : ZMod 2}
    {A : ℤ → ZMod 2 → Prop} (hf : HasShiftsIn f A) (hA : ¬ A k p) : shiftPart f k p = 0 :=
  ext_repr fun i j m => by
    rw [repr_shiftPart, coeff_shiftEntry]
    split_ifs with hc
    · by_contra h
      obtain ⟨hp, hk⟩ := hc
      have := hf i j m (by simpa using h)
      rw [show N.parity j - M.parity i = p by rw [hp, add_sub_cancel_left],
        show 2 * (m.degree : ℤ) + N.degree j - M.degree i = k by omega] at this
      exact hA this
    · simp

/-- Parts of one shift commute with composition by a homogeneous map on the left. -/
lemma shiftPart_comp_left (f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier)
    {g : N.Carrier →ₗ[MvPolynomial σ ℚ] P.Carrier} {l : ℤ} {q : ZMod 2}
    (hg : IsHomogeneousMap g l q) (k : ℤ) (p : ZMod 2) :
    shiftPart (g ∘ₗ f) (k + l) (p + q) = g ∘ₗ shiftPart f k p := by
  conv_lhs => rw [← add_sub_cancel (shiftPart f k p) f, LinearMap.comp_add]
  rw [shiftPart_add, ((isHomogeneousMap_shiftPart f k p).comp hg).shiftPart_eq,
    shiftPart_eq_zero ((hasShiftsIn_sub_shiftPart f k p).comp
      (isHomogeneousMap_iff_hasShiftsIn.1 hg) (C := fun a b => ¬ (a = k + l ∧ b = p + q))
      fun a b c d hab hcd h => hab ⟨by omega, add_right_cancel (hcd.2 ▸ h.2)⟩)
      (fun h => h ⟨rfl, rfl⟩), add_zero]

/-- Parts of one shift commute with composition by a homogeneous map on the right. -/
lemma shiftPart_comp_right {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {k : ℤ} {p : ZMod 2}
    (hf : IsHomogeneousMap f k p) (g : N.Carrier →ₗ[MvPolynomial σ ℚ] P.Carrier) (l : ℤ)
    (q : ZMod 2) : shiftPart (g ∘ₗ f) (k + l) (p + q) = shiftPart g l q ∘ₗ f := by
  conv_lhs => rw [← add_sub_cancel (shiftPart g l q) g, LinearMap.add_comp]
  rw [shiftPart_add, (hf.comp (isHomogeneousMap_shiftPart g l q)).shiftPart_eq,
    shiftPart_eq_zero ((isHomogeneousMap_iff_hasShiftsIn.1 hf).comp
      (hasShiftsIn_sub_shiftPart g l q) (C := fun a b => ¬ (a = k + l ∧ b = p + q))
      fun a b c d hab hcd h => hcd ⟨by omega, add_left_cancel (hab.2 ▸ h.2)⟩)
      (fun h => h ⟨rfl, rfl⟩), add_zero]

end GradedFreeModule

open GradedFreeModule

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ} {M N : MatrixFactorization n w}

/-- The part of degree `0` of a linear map that commutes with the differentials. -/
def degreeZeroPart (g : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier)
    (hg : N.differential ∘ₗ g = g ∘ₗ M.differential) : M ⟶ N :=
  ⟨shiftPart g 0 0, isHomogeneousMap_shiftPart g 0 0, by
    rw [← shiftPart_comp_left g N.differential_isHomogeneous 0 0, hg,
      ← shiftPart_comp_right M.differential_isHomogeneous g 0 0, add_zero, zero_add, add_zero,
      zero_add]⟩

/-- The part of degree `0` of `d h + h d` is `d h₀ + h₀ d`. -/
lemma shiftPart_homotopy (h : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) :
    shiftPart (N.differential ∘ₗ h + h ∘ₗ M.differential) 0 0 =
      N.differential ∘ₗ shiftPart h (-(n + 1)) 1 + shiftPart h (-(n + 1)) 1 ∘ₗ M.differential := by
  have h1 := shiftPart_comp_left (g := N.differential) h N.differential_isHomogeneous
    (-((n : ℤ) + 1)) 1
  have h2 := shiftPart_comp_right M.differential_isHomogeneous h (-((n : ℤ) + 1)) 1
  rw [show -((n : ℤ) + 1) + (n + 1) = 0 by ring, show (1 : ZMod 2) + 1 = 0 by decide] at h1
  rw [show ((n : ℤ) + 1) + -(n + 1) = 0 by ring, show (1 : ZMod 2) + 1 = 0 by decide] at h2
  rw [shiftPart_add, h1, h2]

/-- An inverse up to homotopy among all linear maps gives one of degree `0`. -/
theorem exists_homotopy_inverse_of_linear (f : M ⟶ N)
    (g : N.Carrier →ₗ[MvPolynomial σ ℚ] M.Carrier)
    (hg : M.differential ∘ₗ g = g ∘ₗ N.differential)
    (h : M.Carrier →ₗ[MvPolynomial σ ℚ] M.Carrier)
    (hh : ∀ x, g (f.1 x) - x = M.differential (h x) + h (M.differential x))
    (h' : N.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier)
    (hh' : ∀ y, f.1 (g y) - y = N.differential (h' y) + h' (N.differential y)) :
    ∃ g₀ : N ⟶ M, g₀.1 = shiftPart g 0 0 ∧
      IsNullHomotopic (f ≫ g₀ - 𝟙 M) ∧ IsNullHomotopic (g₀ ≫ f - 𝟙 N) := by
  have key₁ : shiftPart (g ∘ₗ f.1 - LinearMap.id) 0 0 = shiftPart g 0 0 ∘ₗ f.1 - LinearMap.id := by
    rw [shiftPart_sub, isHomogeneousMap_id.shiftPart_eq]
    exact congrArg (· - LinearMap.id) (by simpa using shiftPart_comp_right f.2.1 g 0 0)
  have key₂ : shiftPart (f.1 ∘ₗ g - LinearMap.id) 0 0 = f.1 ∘ₗ shiftPart g 0 0 - LinearMap.id := by
    rw [shiftPart_sub, isHomogeneousMap_id.shiftPart_eq]
    exact congrArg (· - LinearMap.id) (by simpa using shiftPart_comp_left g f.2.1 0 0)
  have e₁ : g ∘ₗ f.1 - LinearMap.id = M.differential ∘ₗ h + h ∘ₗ M.differential :=
    LinearMap.ext hh
  have e₂ : f.1 ∘ₗ g - LinearMap.id = N.differential ∘ₗ h' + h' ∘ₗ N.differential :=
    LinearMap.ext hh'
  refine ⟨degreeZeroPart g hg, rfl, ⟨shiftPart h (-(n + 1)) 1,
      isHomogeneousMap_shiftPart _ _ _, ?_⟩,
    ⟨shiftPart h' (-(n + 1)) 1, isHomogeneousMap_shiftPart _ _ _, ?_⟩⟩
  · exact key₁.symm.trans ((congrArg (fun u => shiftPart u 0 0) e₁).trans (shiftPart_homotopy h))
  · exact key₂.symm.trans ((congrArg (fun u => shiftPart u 0 0) e₂).trans (shiftPart_homotopy h'))

end MatrixFactorization

end Canon.LinkHomology.KhovanovRozansky
