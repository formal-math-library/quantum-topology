import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.MatrixFactorization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Levels of the basis of a graded free module

A function `ν` from the basis of a graded free module to the integers grades it by levels. A map
raises levels by at least `s` if it sends a basis vector of level `l` to combinations of basis
vectors of levels `≥ l + s`; its component of shift `s` is the part of level exactly `l + s`.
Every homogeneous equation `b y = x` between vectors has, if solvable, a homogeneous solution of
the expected degree.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

namespace GradedFreeModule

variable {σ : Type} {M N P : GradedFreeModule σ}

/-! ### Homogeneous vectors -/

/-- A vector of degree `D` and parity `p`. -/
def IsHomogeneousVector (x : M.Carrier) (D : ℤ) (p : ZMod 2) : Prop :=
  ∀ j m, (M.basis.repr x j).coeff m ≠ 0 → M.parity j = p ∧ 2 * (m.degree : ℤ) + M.degree j = D

/-- The value of a homogeneous map at a basis vector is homogeneous. -/
lemma IsHomogeneousMap.isHomogeneousVector_basis {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier}
    {k : ℤ} {p : ZMod 2} (hf : IsHomogeneousMap f k p) (i : M.Index) :
    IsHomogeneousVector (f (M.basis i)) (M.degree i + k) (M.parity i + p) :=
  fun j m h => hf i j m h

/-- A map is homogeneous if its values at the basis vectors are. -/
lemma isHomogeneousMap_of_basis {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {k : ℤ}
    {p : ZMod 2}
    (h : ∀ i, IsHomogeneousVector (f (M.basis i)) (M.degree i + k) (M.parity i + p)) :
    IsHomogeneousMap f k p :=
  fun i j m hm => h i j m hm

/-- The zero vector is homogeneous of every degree. -/
lemma isHomogeneousVector_zero (D : ℤ) (p : ZMod 2) : IsHomogeneousVector (0 : M.Carrier) D p :=
  fun j m h => absurd (by simp) h

/-- A monomial times a vector is homogeneous if the vector is. -/
lemma IsHomogeneousVector.monomial_smul {x : M.Carrier} {D : ℤ} {p : ZMod 2}
    (hx : IsHomogeneousVector x D p) (a : σ →₀ ℕ) (c : ℚ) :
    IsHomogeneousVector ((monomial a c : MvPolynomial σ ℚ) • x) (2 * (a.degree : ℤ) + D) p :=
  fun j m h => by
    classical
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, coeff_monomial_mul'] at h
    split at h
    · next ha =>
      obtain ⟨h₁, h₂⟩ := hx j _ (right_ne_zero_of_mul h)
      refine ⟨h₁, ?_⟩
      have : m.degree = (m - a).degree + a.degree := by rw [← map_add, tsub_add_cancel_of_le ha]
      omega
    · exact absurd rfl h

/-- The part of degree `D` and parity `p` of a polynomial coordinate. -/
def coordinatePart (M : GradedFreeModule σ) (D : ℤ) (p : ZMod 2) (j : M.Index) :
    MvPolynomial σ ℚ →+ MvPolynomial σ ℚ :=
  if M.parity j = p then
    (weightedHomogeneousComponent (fun _ : σ => (2 : ℤ)) (D - M.degree j)).toAddMonoidHom
  else 0

lemma coeff_coordinatePart (D : ℤ) (p : ZMod 2) (j : M.Index) (r : MvPolynomial σ ℚ)
    (m : σ →₀ ℕ) : (M.coordinatePart D p j r).coeff m =
      if M.parity j = p ∧ 2 * (m.degree : ℤ) + M.degree j = D then r.coeff m else 0 := by
  classical
  have hw : Finsupp.weight (fun _ : σ => (2 : ℤ)) m = 2 * (m.degree : ℤ) := by
    rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    simp [mul_comm]
  unfold coordinatePart
  by_cases hp : M.parity j = p
  · rw [if_pos hp]
    show ((weightedHomogeneousComponent _ _) r).coeff m = _
    rw [coeff_weightedHomogeneousComponent, hw]
    refine if_congr ?_ rfl rfl
    simp only [hp, true_and]
    omega
  · rw [if_neg hp, if_neg fun h => hp h.1]
    simp

/-- The part of degree `D` and parity `p` of a vector. -/
def vectorPart (M : GradedFreeModule σ) (D : ℤ) (p : ZMod 2) : M.Carrier →+ M.Carrier where
  toFun x := M.basis.repr.symm <| Finsupp.onFinset (M.basis.repr x).support
    (fun j => M.coordinatePart D p j (M.basis.repr x j)) fun j hj =>
      Finsupp.mem_support_iff.2 fun h => hj (by simp [h])
  map_zero' := by
    apply M.basis.repr.injective
    ext j
    simp
  map_add' x y := by
    apply M.basis.repr.injective
    ext j
    simp

lemma repr_vectorPart (D : ℤ) (p : ZMod 2) (x : M.Carrier) (j : M.Index) :
    M.basis.repr (M.vectorPart D p x) j = M.coordinatePart D p j (M.basis.repr x j) := by
  simp [vectorPart]

/-- The part of a vector is homogeneous. -/
lemma isHomogeneousVector_vectorPart (D : ℤ) (p : ZMod 2) (x : M.Carrier) :
    IsHomogeneousVector (M.vectorPart D p x) D p := fun j m h => by
  rw [repr_vectorPart, coeff_coordinatePart] at h
  split at h
  · assumption
  · exact absurd rfl h

/-- The parts of a homogeneous vector. -/
lemma IsHomogeneousVector.vectorPart_eq {x : M.Carrier} {D : ℤ} {p : ZMod 2}
    (hx : IsHomogeneousVector x D p) (D' : ℤ) (p' : ZMod 2) :
    M.vectorPart D' p' x = if D' = D ∧ p' = p then x else 0 := by
  apply M.basis.repr.injective
  refine Finsupp.ext fun j => MvPolynomial.ext _ _ fun m => ?_
  rw [repr_vectorPart, coeff_coordinatePart]
  by_cases h0 : (M.basis.repr x j).coeff m = 0
  · split_ifs <;> simp [h0]
  · obtain ⟨rfl, rfl⟩ := hx j m h0
    by_cases h : D' = 2 * (m.degree : ℤ) + M.degree j ∧ p' = M.parity j
    · rw [if_pos h, if_pos ⟨h.2.symm, h.1.symm⟩]
    · rw [if_neg h, if_neg fun h' => h ⟨h'.2.symm, h'.1.symm⟩]
      simp

/-- Homogeneous maps commute with taking parts. -/
lemma IsHomogeneousMap.apply_vectorPart {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {k : ℤ}
    {q : ZMod 2} (hf : IsHomogeneousMap f k q) (D : ℤ) (p : ZMod 2) (x : M.Carrier) :
    f (M.vectorPart D p x) = N.vectorPart (D + k) (p + q) (f x) := by
  rw [← M.basis.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(M.basis.repr x i).as_sum, Finset.sum_smul]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  generalize (M.basis.repr x i).coeff a = c
  have hb : IsHomogeneousVector (M.basis i) (M.degree i) (M.parity i) := by
    simpa using (isHomogeneousMap_id (M := M)).isHomogeneousVector_basis i
  rw [(hb.monomial_smul a c).vectorPart_eq, map_smul,
    ((hf.isHomogeneousVector_basis i).monomial_smul a c).vectorPart_eq]
  have hiff : (D = 2 * (a.degree : ℤ) + M.degree i ∧ p = M.parity i) ↔
      (D + k = 2 * (a.degree : ℤ) + (M.degree i + k) ∧ p + q = M.parity i + q) :=
    and_congr (by omega) (add_left_inj q).symm
  by_cases h : D = 2 * (a.degree : ℤ) + M.degree i ∧ p = M.parity i
  · rw [if_pos h, if_pos (hiff.1 h), map_smul]
  · rw [if_neg h, if_neg fun h' => h (hiff.2 h'), map_zero]

/-! ### Levels -/

/-- The vectors of level `l`. -/
def levelPart (M : GradedFreeModule σ) (ν : M.Index → ℤ) (l : ℤ) :
    Submodule (MvPolynomial σ ℚ) M.Carrier :=
  (Finsupp.supported (MvPolynomial σ ℚ) (MvPolynomial σ ℚ) {i | ν i = l}).comap
    M.basis.repr.toLinearMap

variable {ν : M.Index → ℤ} {μ : N.Index → ℤ} {θ : P.Index → ℤ}

lemma mem_levelPart {x : M.Carrier} {l : ℤ} :
    x ∈ M.levelPart ν l ↔ ∀ i, M.basis.repr x i ≠ 0 → ν i = l := by
  simp [levelPart, Finsupp.mem_supported, Set.subset_def]

/-- A basis vector lies in its level. -/
lemma basis_mem_levelPart (i : M.Index) : M.basis i ∈ M.levelPart ν (ν i) := by
  classical
  refine mem_levelPart.2 fun j hj => ?_
  rw [Module.Basis.repr_self, Finsupp.single_apply] at hj
  split at hj
  · next h => rw [h]
  · exact absurd rfl hj

/-- Parts of a vector of one level have that level. -/
lemma vectorPart_mem_levelPart {x : M.Carrier} {l : ℤ} (hx : x ∈ M.levelPart ν l) (D : ℤ)
    (p : ZMod 2) : M.vectorPart D p x ∈ M.levelPart ν l :=
  mem_levelPart.2 fun i hi => mem_levelPart.1 hx i fun h => hi (by simp [repr_vectorPart, h])

/-- A linear map is determined on a level by its values at the basis vectors of that level. -/
lemma apply_eq_of_mem_levelPart {f g : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {l : ℤ}
    (h : ∀ i, ν i = l → f (M.basis i) = g (M.basis i)) {x : M.Carrier}
    (hx : x ∈ M.levelPart ν l) : f x = g x := by
  rw [← M.basis.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun i hi =>
    congrArg _ (h i (mem_levelPart.1 hx i (Finsupp.mem_support_iff.1 hi)))

variable (ν μ) in
/-- The map sends a basis vector of level `l` to levels `≥ l + s`. -/
def RaisesBy (f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) (s : ℤ) : Prop :=
  ∀ i j, N.basis.repr (f (M.basis i)) j ≠ 0 → ν i + s ≤ μ j

variable (ν μ) in
/-- The part of a map that raises levels by exactly `s`. -/
def levelComponent (f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) (s : ℤ) :
    M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier :=
  M.basis.constr (MvPolynomial σ ℚ) fun i =>
    N.basis.repr.symm ((N.basis.repr (f (M.basis i))).filter fun j => μ j = ν i + s)

open Classical in
lemma repr_levelComponent (f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) (s : ℤ) (i : M.Index)
    (j : N.Index) : N.basis.repr (levelComponent ν μ f s (M.basis i)) j =
      if μ j = ν i + s then N.basis.repr (f (M.basis i)) j else 0 := by
  rw [levelComponent, Module.Basis.constr_basis, LinearEquiv.apply_symm_apply,
    Finsupp.filter_apply]

/-- Two maps with equal coordinates at all pairs of basis vectors are equal. -/
lemma linearMap_ext_repr {f g : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier}
    (h : ∀ i j, N.basis.repr (f (M.basis i)) j = N.basis.repr (g (M.basis i)) j) : f = g :=
  M.basis.ext fun i => N.basis.repr.injective (Finsupp.ext (h i))

lemma IsHomogeneousMap.levelComponent {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {k : ℤ}
    {q : ZMod 2} (hf : IsHomogeneousMap f k q) (s : ℤ) :
    IsHomogeneousMap (GradedFreeModule.levelComponent ν μ f s) k q := fun i j m h => by
  classical
  rw [repr_levelComponent] at h
  split at h
  · exact hf i j m h
  · exact absurd (coeff_zero m) h

lemma raisesBy_zero (s : ℤ) :
    RaisesBy ν μ (0 : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) s := fun i j h =>
  absurd (by simp) h

lemma raisesBy_id : RaisesBy ν ν (LinearMap.id (M := M.Carrier) (R := MvPolynomial σ ℚ)) 0 :=
  fun i j h => by
    classical
    rw [LinearMap.id_apply, Module.Basis.repr_self, Finsupp.single_apply] at h
    split at h
    · next hij => simp [hij]
    · exact absurd rfl h

section Maps

variable {f g : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {s t : ℤ}

lemma RaisesBy.mono (hf : RaisesBy ν μ f s) (h : t ≤ s) : RaisesBy ν μ f t :=
  fun i j hj => le_trans (by omega) (hf i j hj)

lemma RaisesBy.add (hf : RaisesBy ν μ f s) (hg : RaisesBy ν μ g s) : RaisesBy ν μ (f + g) s :=
  fun i j h => by
    by_cases h' : N.basis.repr (f (M.basis i)) j = 0
    · exact hg i j (by simpa [h'] using h)
    · exact hf i j h'

lemma RaisesBy.neg (hf : RaisesBy ν μ f s) : RaisesBy ν μ (-f) s :=
  fun i j h => hf i j fun h0 => h (by simp [h0])

lemma RaisesBy.sub (hf : RaisesBy ν μ f s) (hg : RaisesBy ν μ g s) : RaisesBy ν μ (f - g) s := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma RaisesBy.smul (hf : RaisesBy ν μ f s) (r : MvPolynomial σ ℚ) : RaisesBy ν μ (r • f) s :=
  fun i j h => hf i j fun h0 => h (by simp [h0])

lemma RaisesBy.comp {h : N.Carrier →ₗ[MvPolynomial σ ℚ] P.Carrier} (hh : RaisesBy μ θ h t)
    (hf : RaisesBy ν μ f s) : RaisesBy ν θ (h ∘ₗ f) (s + t) := fun i l hl => by
  rw [LinearMap.comp_apply, ← N.basis.linearCombination_repr (f (M.basis i)),
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply] at hl
  obtain ⟨j, hj, hjl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] at hjl
  have := hh j l (right_ne_zero_of_mul hjl)
  have := hf i j (Finsupp.mem_support_iff.1 hj)
  omega

lemma levelComponent_add : levelComponent ν μ (f + g) s =
    levelComponent ν μ f s + levelComponent ν μ g s :=
  linearMap_ext_repr fun i j => by
    classical
    simp only [LinearMap.add_apply, map_add, Finsupp.add_apply, repr_levelComponent]
    split_ifs <;> simp

lemma levelComponent_neg : levelComponent ν μ (-f) s = -levelComponent ν μ f s :=
  linearMap_ext_repr fun i j => by
    classical
    simp only [LinearMap.neg_apply, map_neg, Finsupp.neg_apply, repr_levelComponent]
    split_ifs <;> simp

lemma levelComponent_sub : levelComponent ν μ (f - g) s =
    levelComponent ν μ f s - levelComponent ν μ g s := by
  rw [sub_eq_add_neg, levelComponent_add, levelComponent_neg, sub_eq_add_neg]

/-- A component takes a level to the shifted one. -/
lemma levelComponent_apply_mem {x : M.Carrier} {l : ℤ} (hx : x ∈ M.levelPart ν l) :
    levelComponent ν μ f s x ∈ N.levelPart μ (l + s) := by
  classical
  rw [← M.basis.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (mem_levelPart.2 fun j hj => ?_)
  rw [repr_levelComponent] at hj
  have hl := mem_levelPart.1 hx i (Finsupp.mem_support_iff.1 hi)
  split at hj
  · next h => omega
  · exact absurd rfl hj

/-- Removing the component of shift `s` from a map that raises by `s` raises by `s + 1`. -/
lemma RaisesBy.sub_levelComponent (hf : RaisesBy ν μ f s) :
    RaisesBy ν μ (f - levelComponent ν μ f s) (s + 1) := fun i j h => by
  classical
  rw [LinearMap.sub_apply, map_sub, Finsupp.sub_apply, repr_levelComponent] at h
  by_cases hj : μ j = ν i + s
  · rw [if_pos hj, sub_self] at h
    exact absurd rfl h
  · rw [if_neg hj, sub_zero] at h
    have := hf i j h
    omega

/-- A map that raises by more than `s` has no component of shift `s`. -/
lemma RaisesBy.levelComponent_eq_zero (hf : RaisesBy ν μ f t) (h : s < t) :
    GradedFreeModule.levelComponent ν μ f s = 0 :=
  linearMap_ext_repr fun i j => by
    classical
    rw [repr_levelComponent, LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
    split_ifs with hj
    · by_contra h0
      have := hf i j h0
      omega
    · rfl

/-- A map that raises by `s` and has no component of shift `s` raises by `s + 1`. -/
lemma RaisesBy.succ (hf : RaisesBy ν μ f s)
    (h : GradedFreeModule.levelComponent ν μ f s = 0) : RaisesBy ν μ f (s + 1) := by
  simpa [h] using hf.sub_levelComponent

lemma levelComponent_comp {h : N.Carrier →ₗ[MvPolynomial σ ℚ] P.Carrier}
    (hh : RaisesBy μ θ h t) (hf : RaisesBy ν μ f s) :
    levelComponent ν θ (h ∘ₗ f) (s + t) =
      levelComponent μ θ h t ∘ₗ levelComponent ν μ f s := by
  classical
  refine linearMap_ext_repr fun i l => ?_
  have key : ∀ (p : N.Carrier →ₗ[MvPolynomial σ ℚ] P.Carrier) (y : N.Carrier),
      P.basis.repr (p y) l =
        ∑ j ∈ (N.basis.repr y).support, N.basis.repr y j * P.basis.repr (p (N.basis j)) l := by
    intro p y
    conv_lhs => rw [← N.basis.linearCombination_repr y]
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  have hsub : (N.basis.repr (levelComponent ν μ f s (M.basis i))).support ⊆
      (N.basis.repr (f (M.basis i))).support := fun j hj => by
    rw [Finsupp.mem_support_iff, repr_levelComponent] at hj
    rw [Finsupp.mem_support_iff]
    intro h0
    exact hj (by simp [h0])
  rw [repr_levelComponent, LinearMap.comp_apply, LinearMap.comp_apply, key, key,
    Finset.sum_subset hsub fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, zero_mul]]
  have hsum : ∀ j, N.basis.repr (levelComponent ν μ f s (M.basis i)) j *
      P.basis.repr (levelComponent μ θ h t (N.basis j)) l =
      if θ l = ν i + (s + t) then
        N.basis.repr (f (M.basis i)) j * P.basis.repr (h (N.basis j)) l else 0 := by
    intro j
    rw [repr_levelComponent, repr_levelComponent]
    by_cases h0 : N.basis.repr (f (M.basis i)) j = 0
    · simp [h0]
    by_cases h1 : P.basis.repr (h (N.basis j)) l = 0
    · simp [h1]
    have := hf i j h0
    have := hh j l h1
    split_ifs <;> first | omega | simp
  rw [Finset.sum_congr rfl fun j _ => hsum j]
  split_ifs <;> simp

/-- A map that raises beyond all levels is zero. -/
lemma RaisesBy.eq_zero (hf : RaisesBy ν μ f s) {lo hi : ℤ} (hlo : ∀ i, lo ≤ ν i)
    (hhi : ∀ j, μ j ≤ hi) (h : hi < lo + s) : f = 0 :=
  linearMap_ext_repr fun i j => by
    rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
    by_contra h0
    have := hf i j h0
    have := hlo i
    have := hhi j
    omega

end Maps

/-- The identity is its component of shift `0`. -/
lemma levelComponent_id :
    levelComponent ν ν (LinearMap.id (M := M.Carrier) (R := MvPolynomial σ ℚ)) 0 =
      LinearMap.id :=
  linearMap_ext_repr fun i j => by
    classical
    rw [repr_levelComponent, LinearMap.id_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]

end GradedFreeModule

end Canon.LinkHomology.KhovanovRozansky
