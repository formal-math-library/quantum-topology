import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Primitive

/-!
# The maps between `B_i B_j B_i` and `B_j B_i B_j`

For neighbouring positions `i` and `j = i + 1` each of `B_i ⊗ B_j ⊗ B_i ⊗ M` and
`B_j ⊗ B_i ⊗ B_j ⊗ M` has eight coordinates.  In these coordinates we write down the maps between
the two (the six-valent vertex of Soergel calculus) and the maps that split off the copies of
`B_i` and `B_j`.
-/

universe u

open CategoryTheory MvPolynomial
open scoped TensorProduct

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ} {M N : GradedBimodule k n} {i j : Fin (n - 1)}

/-- `j` is the position after `i`. -/
abbrev Adjacent (i j : Fin (n - 1)) : Prop := BraidGroup.right i = BraidGroup.left j

theorem Adjacent.val_eq (h : Adjacent i j) : (i : ℕ) + 1 = j := by
  simpa [Adjacent, BraidGroup.left, BraidGroup.right, Fin.ext_iff] using h

variable (k) in
theorem left_mem_of_adjacent (h : Adjacent i j) :
    (X (BraidGroup.left i) : SoergelRing k n) ∈ symmetricInvariants k n j := by
  have := h.val_eq
  refine X_mem_of_ne k ?_ ?_ <;>
    (simp only [ne_eq, BraidGroup.left, BraidGroup.right, Fin.ext_iff]; omega)

variable (k) in
theorem right_mem_of_adjacent (h : Adjacent i j) :
    (X (BraidGroup.right j) : SoergelRing k n) ∈ symmetricInvariants k n i := by
  have := h.val_eq
  refine X_mem_of_ne k ?_ ?_ <;>
    (simp only [ne_eq, BraidGroup.left, BraidGroup.right, Fin.ext_iff]; omega)

/-- Left multiplication by the middle variable in coordinates at `i`. -/
theorem coord_middle_smul (h : Adjacent i j) (t : (M.soergelTensor i).carrier) :
    coord₀ ((X (BraidGroup.left j) : SoergelRing k n) • t) =
      (X (BraidGroup.left i) + X (BraidGroup.left j) : SoergelRing k n) • coord₀ t +
        (X (BraidGroup.left i) * X (BraidGroup.left j) : SoergelRing k n) • coord₁ t ∧
    coord₁ ((X (BraidGroup.left j) : SoergelRing k n) • t) = -coord₀ t := by
  rw [show BraidGroup.left j = BraidGroup.right i from h.symm]
  exact coord₀_right_smul t

/-- The element of `B_a ⊗ B_b ⊗ M` with four given coordinates. -/
def quad (M : GradedBimodule k n) (a b : Fin (n - 1)) (p q r s : M.carrier) :
    ((M.soergelTensor b).soergelTensor a).carrier :=
  pureTensor (M.soergelTensor b) a 1
      (pureTensor M b 1 p + pureTensor M b (X (BraidGroup.left b)) q) +
    pureTensor (M.soergelTensor b) a (X (BraidGroup.left a))
      (pureTensor M b 1 r + pureTensor M b (X (BraidGroup.left b)) s)

section

variable {a b : Fin (n - 1)} (p q r s : M.carrier)

@[simp]
theorem coord₀_coord₀_quad : coord₀ (coord₀ (quad M a b p q r s)) = p := by simp [quad]

@[simp]
theorem coord₁_coord₀_quad : coord₁ (coord₀ (quad M a b p q r s)) = q := by simp [quad]

@[simp]
theorem coord₀_coord₁_quad : coord₀ (coord₁ (quad M a b p q r s)) = r := by simp [quad]

@[simp]
theorem coord₁_coord₁_quad : coord₁ (coord₁ (quad M a b p q r s)) = s := by simp [quad]

end

/-- The element of `B_a ⊗ B_b ⊗ B_c ⊗ M` whose two outer coordinates are given. -/
def octet (M : GradedBimodule k n) (a : Fin (n - 1)) (v w : M.carrier) :
    (M.soergelTensor a).carrier :=
  pureTensor M a 1 v + pureTensor M a (X (BraidGroup.left a)) w

@[simp]
theorem coord₀_octet {a : Fin (n - 1)} (v w : M.carrier) : coord₀ (octet M a v w) = v := by
  simp [octet]

@[simp]
theorem coord₁_octet {a : Fin (n - 1)} (v w : M.carrier) : coord₁ (octet M a v w) = w := by
  simp [octet]

/-- Two elements of `B_a ⊗ B_b ⊗ B_c ⊗ M` with equal coordinates are equal. -/
theorem ext₃ {a b c : Fin (n - 1)}
    {s t : (((M.soergelTensor c).soergelTensor b).soergelTensor a).carrier}
    (h₁ : coord₀ (coord₀ (coord₀ s)) = coord₀ (coord₀ (coord₀ t)))
    (h₂ : coord₁ (coord₀ (coord₀ s)) = coord₁ (coord₀ (coord₀ t)))
    (h₃ : coord₀ (coord₁ (coord₀ s)) = coord₀ (coord₁ (coord₀ t)))
    (h₄ : coord₁ (coord₁ (coord₀ s)) = coord₁ (coord₁ (coord₀ t)))
    (h₅ : coord₀ (coord₀ (coord₁ s)) = coord₀ (coord₀ (coord₁ t)))
    (h₆ : coord₁ (coord₀ (coord₁ s)) = coord₁ (coord₀ (coord₁ t)))
    (h₇ : coord₀ (coord₁ (coord₁ s)) = coord₀ (coord₁ (coord₁ t)))
    (h₈ : coord₁ (coord₁ (coord₁ s)) = coord₁ (coord₁ (coord₁ t))) : s = t :=
  soergelTensor_ext (soergelTensor_ext (soergelTensor_ext h₁ h₂) (soergelTensor_ext h₃ h₄))
    (soergelTensor_ext (soergelTensor_ext h₅ h₆) (soergelTensor_ext h₇ h₈))

/-- The variable `x_i` in coordinates at `i`, at `j`, `x_{i+1}` and `x_{i+2}` likewise. -/
theorem adjacent_rules (h : Adjacent i j) {M' : GradedBimodule k n} :
    BraidGroup.right i = BraidGroup.left j ∧
    (∀ t : (M'.soergelTensor i).carrier,
      coord₀ ((X (BraidGroup.left j) : SoergelRing k n) • t) =
        (X (BraidGroup.left i) + X (BraidGroup.left j) : SoergelRing k n) • coord₀ t +
          (X (BraidGroup.left i) * X (BraidGroup.left j) : SoergelRing k n) • coord₁ t) ∧
    (∀ t : (M'.soergelTensor i).carrier,
      coord₁ ((X (BraidGroup.left j) : SoergelRing k n) • t) = -coord₀ t) ∧
    (∀ t : (M'.soergelTensor i).carrier,
      coord₀ ((X (BraidGroup.right j) : SoergelRing k n) • t) =
        (X (BraidGroup.right j) : SoergelRing k n) • coord₀ t) ∧
    (∀ t : (M'.soergelTensor i).carrier,
      coord₁ ((X (BraidGroup.right j) : SoergelRing k n) • t) =
        (X (BraidGroup.right j) : SoergelRing k n) • coord₁ t) ∧
    (∀ t : (M'.soergelTensor j).carrier,
      coord₀ ((X (BraidGroup.left i) : SoergelRing k n) • t) =
        (X (BraidGroup.left i) : SoergelRing k n) • coord₀ t) ∧
    ∀ t : (M'.soergelTensor j).carrier,
      coord₁ ((X (BraidGroup.left i) : SoergelRing k n) • t) =
        (X (BraidGroup.left i) : SoergelRing k n) • coord₁ t :=
  ⟨h, fun t ↦ (coord_middle_smul h t).1, fun t ↦ (coord_middle_smul h t).2,
    coord₀_invariant_smul (right_mem_of_adjacent k h),
    coord₁_invariant_smul (right_mem_of_adjacent k h),
    coord₀_invariant_smul (left_mem_of_adjacent k h),
    coord₁_invariant_smul (left_mem_of_adjacent k h)⟩

theorem left_coord₀ {m : Fin (n - 1)} (t : (M.soergelTensor m).carrier) :
    coord₀ ((X (BraidGroup.left m) : SoergelRing k n) • t) =
      -((X (BraidGroup.left m) * X (BraidGroup.right m) : SoergelRing k n) • coord₁ t) :=
  (coord₀_left_smul t).1

theorem left_coord₁ {m : Fin (n - 1)} (t : (M.soergelTensor m).carrier) :
    coord₁ ((X (BraidGroup.left m) : SoergelRing k n) • t) =
      coord₀ t + (X (BraidGroup.left m) + X (BraidGroup.right m) : SoergelRing k n) • coord₁ t :=
  (coord₀_left_smul t).2

theorem right_coord₀ {m : Fin (n - 1)} (t : (M.soergelTensor m).carrier) :
    coord₀ ((X (BraidGroup.right m) : SoergelRing k n) • t) =
      (X (BraidGroup.left m) + X (BraidGroup.right m) : SoergelRing k n) • coord₀ t +
        (X (BraidGroup.left m) * X (BraidGroup.right m) : SoergelRing k n) • coord₁ t :=
  (coord₀_right_smul t).1

theorem right_coord₁ {m : Fin (n - 1)} (t : (M.soergelTensor m).carrier) :
    coord₁ ((X (BraidGroup.right m) : SoergelRing k n) • t) = -coord₀ t :=
  (coord₀_right_smul t).2

theorem rightVar_comm (r : SoergelRing k n) (l : Fin n) (x : M.carrier) :
    (rightVar (k := k) l : EnvelopingRing k n) • r • x =
      r • (rightVar (k := k) l : EnvelopingRing k n) • x :=
  (smul_comm r _ x).symm

theorem k_comm (r : SoergelRing k n) (c : k) (x : M.carrier) : c • r • x = r • c • x :=
  smul_comm c r x

theorem coord₀_k_smul {m : Fin (n - 1)} (c : k) (t : (M.soergelTensor m).carrier) :
    coord₀ (c • t) = c • coord₀ t := (coord_k_smul c t).1

theorem coord₁_k_smul {m : Fin (n - 1)} (c : k) (t : (M.soergelTensor m).carrier) :
    coord₁ (c • t) = c • coord₁ t := (coord_k_smul c t).2

variable (h : Adjacent i j)

/-- Values on `1 ⊗ w` of the map `B_i B_j B_i ⊗ M → B_j B_i B_j ⊗ M`. -/
def hexFun (M : GradedBimodule k n) (i j : Fin (n - 1))
    (w : ((M.soergelTensor i).soergelTensor j).carrier) :
    (((M.soergelTensor j).soergelTensor i).soergelTensor j).carrier :=
  octet ((M.soergelTensor j).soergelTensor i) j
    (quad M i j (coord₀ (coord₀ w) -
        (X (BraidGroup.right j) : SoergelRing k n) • coord₁ (coord₀ w) +
      (X (BraidGroup.right j) : SoergelRing k n) • coord₀ (coord₁ w)) 0 (coord₁ (coord₀ w)) 0)
    (quad M i j (coord₁ (coord₀ w)) 0 (coord₁ (coord₁ w)) 0)

include h in
theorem hexFun_sum (v : ((M.soergelTensor i).soergelTensor j).carrier) :
    hexFun M i j ((X (BraidGroup.left i) + X (BraidGroup.right i) : SoergelRing k n) • v) =
      (X (BraidGroup.left i) + X (BraidGroup.right i) : SoergelRing k n) • hexFun M i j v := by
  obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
  obtain ⟨-, -, -, -, -, q₅, q₆⟩ := adjacent_rules h (M' := M.soergelTensor i)
  obtain ⟨-, s₁, s₂, s₃, s₄, -, -⟩ := adjacent_rules h (M' := M.soergelTensor j)
  obtain ⟨-, -, -, -, -, t₅, t₆⟩ :=
    adjacent_rules h (M' := (M.soergelTensor j).soergelTensor i)
  refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [hexFun, e, add_smul, mul_smul, smul_add, r₁, r₂, r₃, r₄, r₅, r₆, q₅, q₆, s₁, s₂, s₃,
      s₄, t₅, t₆, left_coord₀, left_coord₁, right_coord₀,
      right_coord₁] <;> module

include h in
theorem hexFun_prod (v : ((M.soergelTensor i).soergelTensor j).carrier) :
    hexFun M i j ((X (BraidGroup.left i) * X (BraidGroup.right i) : SoergelRing k n) • v) =
      (X (BraidGroup.left i) * X (BraidGroup.right i) : SoergelRing k n) • hexFun M i j v := by
  obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
  obtain ⟨-, -, -, -, -, q₅, q₆⟩ := adjacent_rules h (M' := M.soergelTensor i)
  obtain ⟨-, s₁, s₂, s₃, s₄, -, -⟩ := adjacent_rules h (M' := M.soergelTensor j)
  obtain ⟨-, -, -, -, -, t₅, t₆⟩ :=
    adjacent_rules h (M' := (M.soergelTensor j).soergelTensor i)
  refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [hexFun, e, add_smul, mul_smul, smul_add, r₁, r₂, r₃, r₄, r₅, r₆, q₅, q₆, s₁, s₂, s₃,
      s₄, t₅, t₆, left_coord₀, left_coord₁, right_coord₀,
      right_coord₁] <;> module

include h in
theorem hexFun_other (l : Fin n) (h₁ : l ≠ BraidGroup.left i) (h₂ : l ≠ BraidGroup.right i)
    (v : ((M.soergelTensor i).soergelTensor j).carrier) :
    hexFun M i j ((X l : SoergelRing k n) • v) =
      (X l : SoergelRing k n) • hexFun M i j v := by
  obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
  obtain ⟨-, s₁, s₂, s₃, s₄, -, -⟩ := adjacent_rules h (M' := M.soergelTensor j)
  by_cases h₃ : l = BraidGroup.right j
  · subst h₃
    refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [hexFun, add_smul, mul_smul, smul_add, smul_sub, r₁, r₂, r₃, r₄, r₅, r₆, s₁, s₂, s₃, s₄,
        left_coord₀, left_coord₁, right_coord₀, right_coord₁] <;> module
  · have hi := X_mem_of_ne k h₁ h₂
    have hj := X_mem_of_ne k (m := j) (e ▸ h₂) h₃
    refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [hexFun, coord₀_invariant_smul hi, coord₁_invariant_smul hi,
        coord₀_invariant_smul hj, coord₁_invariant_smul hj]
    module

/-- The data of the map `B_i B_j B_i ⊗ M → B_j B_i B_j ⊗ M`. -/
def hexDatum (M : GradedBimodule k n) :
    LiftDatum ((M.soergelTensor i).soergelTensor j)
      (((M.soergelTensor j).soergelTensor i).soergelTensor j) i where
  toFun :=
    { toFun := hexFun M i j
      map_add' := fun v w ↦ by
        refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [hexFun, smul_add]
        abel
      map_smul' := fun c v ↦ by
        refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp [hexFun, coord₀_k_smul, coord₁_k_smul, smul_add, smul_sub, k_comm] }
  map_sum v := hexFun_sum h v
  map_prod v := hexFun_prod h v
  map_other l h₁ h₂ v := hexFun_other h l h₁ h₂ v
  map_right l v := by
    change hexFun M i j (rightVar (k := k) l • v) = rightVar (k := k) l • hexFun M i j v
    refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [hexFun, coord₀_add_smul, smul_add, smul_sub, rightVar_comm]
  map_mem {d v} hv := by
    obtain ⟨h₀, h₁⟩ := coord_mem hv
    obtain ⟨ha, hb⟩ := coord_mem h₀
    obtain ⟨hc, hd⟩ := coord_mem h₁
    have hz : ∀ {x : M.carrier} {d : ℤ}, x ∈ M.grading d →
        (X (BraidGroup.right j) : SoergelRing k n) • x ∈ M.grading (d + 2) :=
      fun hx ↦ smul_mem_grading (isWeightedHomogeneous_X k _ _) hx
    change hexFun M i j v ∈ _
    have hb' := hz hb
    have hc' := hz hc
    rw [show d + 1 - 1 + 2 = d + 1 + 1 by ring] at hb'
    rw [show d - 1 + 1 + 2 = d + 1 + 1 by ring] at hc'
    refine mem_of_coord (mem_of_coord (mem_of_coord ?_ ?_) (mem_of_coord ?_ ?_))
      (mem_of_coord (mem_of_coord ?_ ?_) (mem_of_coord ?_ ?_))
    · simp only [hexFun, coord₀_octet, coord₀_coord₀_quad]
      rw [show d - 1 + 1 + 1 + 1 = d + 1 + 1 by ring]
      exact Submodule.add_mem _ (Submodule.sub_mem _ ha hb') hc'
    · simp [hexFun]
    · simp only [hexFun, coord₀_octet, coord₀_coord₁_quad]
      rwa [show d - 1 + 1 - 1 + 1 = d + 1 - 1 by ring]
    · simp [hexFun]
    · simp only [hexFun, coord₁_octet, coord₀_coord₀_quad]
      rwa [show d - 1 - 1 + 1 + 1 = d + 1 - 1 by ring]
    · simp [hexFun]
    · simp only [hexFun, coord₁_octet, coord₀_coord₁_quad]
      rwa [show d - 1 - 1 - 1 + 1 = d - 1 - 1 by ring]
    · simp [hexFun]

/-- Values on `1 ⊗ w` of the map `B_j B_i B_j ⊗ M → B_i B_j B_i ⊗ M`. -/
def hexFun' (M : GradedBimodule k n) (i j : Fin (n - 1))
    (w : ((M.soergelTensor j).soergelTensor i).carrier) :
    (((M.soergelTensor i).soergelTensor j).soergelTensor i).carrier :=
  octet ((M.soergelTensor i).soergelTensor j) i
    (quad M j i (coord₀ (coord₀ w)) 0 0 (-coord₁ (coord₁ w)))
    (quad M j i (coord₁ (coord₀ w) + coord₀ (coord₁ w)) (coord₁ (coord₁ w))
      (coord₁ (coord₁ w)) 0)

include h in
theorem hexFun'_sum (v : ((M.soergelTensor j).soergelTensor i).carrier) :
    hexFun' M i j ((X (BraidGroup.left j) + X (BraidGroup.right j) : SoergelRing k n) • v) =
      (X (BraidGroup.left j) + X (BraidGroup.right j) : SoergelRing k n) • hexFun' M i j v := by
  obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
  obtain ⟨-, q₁, q₂, q₃, q₄, q₅, q₆⟩ := adjacent_rules h (M' := M.soergelTensor i)
  obtain ⟨-, s₁, s₂, s₃, s₄, -, -⟩ := adjacent_rules h (M' := M.soergelTensor j)
  obtain ⟨-, t₁, t₂, t₃, t₄, -, -⟩ :=
    adjacent_rules h (M' := (M.soergelTensor i).soergelTensor j)
  refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [hexFun', e, add_smul, mul_smul, smul_add, r₁, r₂, r₃, r₄, r₅, r₆, q₅, q₆,
      s₁, s₂, s₃, s₄, t₁, t₂, t₃, t₄, left_coord₀, left_coord₁, right_coord₀, right_coord₁] <;>
    module

include h in
theorem hexFun'_prod (v : ((M.soergelTensor j).soergelTensor i).carrier) :
    hexFun' M i j ((X (BraidGroup.left j) * X (BraidGroup.right j) : SoergelRing k n) • v) =
      (X (BraidGroup.left j) * X (BraidGroup.right j) : SoergelRing k n) • hexFun' M i j v := by
  obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
  obtain ⟨-, q₁, q₂, q₃, q₄, q₅, q₆⟩ := adjacent_rules h (M' := M.soergelTensor i)
  obtain ⟨-, s₁, s₂, s₃, s₄, -, -⟩ := adjacent_rules h (M' := M.soergelTensor j)
  obtain ⟨-, t₁, t₂, t₃, t₄, -, -⟩ :=
    adjacent_rules h (M' := (M.soergelTensor i).soergelTensor j)
  refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [hexFun', e, add_smul, mul_smul, smul_add, r₁, r₂, r₃, r₄, r₅, r₆, q₅, q₆,
      s₁, s₂, s₃, s₄, t₁, t₂, t₃, t₄, left_coord₀, left_coord₁, right_coord₀, right_coord₁] <;>
    module

include h in
theorem hexFun'_other (l : Fin n) (h₁ : l ≠ BraidGroup.left j) (h₂ : l ≠ BraidGroup.right j)
    (v : ((M.soergelTensor j).soergelTensor i).carrier) :
    hexFun' M i j ((X l : SoergelRing k n) • v) =
      (X l : SoergelRing k n) • hexFun' M i j v := by
  obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
  obtain ⟨-, q₁, q₂, q₃, q₄, q₅, q₆⟩ := adjacent_rules h (M' := M.soergelTensor i)
  obtain ⟨-, s₁, s₂, s₃, s₄, -, -⟩ := adjacent_rules h (M' := M.soergelTensor j)
  obtain ⟨-, t₁, t₂, t₃, t₄, -, -⟩ :=
    adjacent_rules h (M' := (M.soergelTensor i).soergelTensor j)
  by_cases h₃ : l = BraidGroup.left i
  · subst h₃
    refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [hexFun', e, add_smul, mul_smul, smul_add, r₁, r₂, r₃, r₄, r₅, r₆, q₅, q₆,
        left_coord₀, left_coord₁] <;>
      module
  · have hj := X_mem_of_ne k h₁ h₂
    have hi := X_mem_of_ne k (m := i) h₃ (e.symm ▸ h₁)
    refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [hexFun', coord₀_invariant_smul hi, coord₁_invariant_smul hi,
        coord₀_invariant_smul hj, coord₁_invariant_smul hj]

/-- The data of the map `B_j B_i B_j ⊗ M → B_i B_j B_i ⊗ M`. -/
def hexDatum' (M : GradedBimodule k n) :
    LiftDatum ((M.soergelTensor j).soergelTensor i)
      (((M.soergelTensor i).soergelTensor j).soergelTensor i) j where
  toFun :=
    { toFun := hexFun' M i j
      map_add' := fun v w ↦ by
        refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [hexFun'] <;> abel
      map_smul' := fun c v ↦ by
        refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp [hexFun', coord₀_k_smul, coord₁_k_smul, smul_add] }
  map_sum v := hexFun'_sum h v
  map_prod v := hexFun'_prod h v
  map_other l h₁ h₂ v := hexFun'_other h l h₁ h₂ v
  map_right l v := by
    change hexFun' M i j (rightVar (k := k) l • v) = rightVar (k := k) l • hexFun' M i j v
    refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [hexFun', coord₀_add_smul, smul_add]
  map_mem {d v} hv := by
    obtain ⟨h₀, h₁⟩ := coord_mem hv
    obtain ⟨ha, hb⟩ := coord_mem h₀
    obtain ⟨hc, hd⟩ := coord_mem h₁
    change hexFun' M i j v ∈ _
    refine mem_of_coord (mem_of_coord (mem_of_coord ?_ ?_) (mem_of_coord ?_ ?_))
      (mem_of_coord (mem_of_coord ?_ ?_) (mem_of_coord ?_ ?_))
    · simp only [hexFun', coord₀_octet, coord₀_coord₀_quad]
      rwa [show d - 1 + 1 + 1 + 1 = d + 1 + 1 by ring]
    · simp [hexFun']
    · simp [hexFun']
    · simp only [hexFun', coord₀_octet, coord₁_coord₁_quad]
      rw [show d - 1 + 1 - 1 - 1 = d - 1 - 1 by ring]
      exact Submodule.neg_mem _ hd
    · simp only [hexFun', coord₁_octet, coord₀_coord₀_quad]
      rw [show d - 1 - 1 + 1 + 1 = d + 1 - 1 by ring]
      exact Submodule.add_mem _ hb (by rwa [show d + 1 - 1 = d - 1 + 1 by ring])
    · simp only [hexFun', coord₁_octet, coord₁_coord₀_quad]
      rwa [show d - 1 - 1 + 1 - 1 = d - 1 - 1 by ring]
    · simp only [hexFun', coord₁_octet, coord₀_coord₁_quad]
      rwa [show d - 1 - 1 - 1 + 1 = d - 1 - 1 by ring]
    · simp [hexFun']

/-- The map `B_i B_j B_i ⊗ M → B_j B_i B_j ⊗ M`. -/
def hexHom (M : GradedBimodule k n) :
    ((M.soergelTensor i).soergelTensor j).soergelTensor i ⟶
      ((M.soergelTensor j).soergelTensor i).soergelTensor j :=
  (hexDatum h M).extend

/-- The map `B_j B_i B_j ⊗ M → B_i B_j B_i ⊗ M`. -/
def hexHom' (M : GradedBimodule k n) :
    ((M.soergelTensor j).soergelTensor i).soergelTensor j ⟶
      ((M.soergelTensor i).soergelTensor j).soergelTensor i :=
  (hexDatum' h M).extend

theorem coord_hexHom (t : (((M.soergelTensor i).soergelTensor j).soergelTensor i).carrier) :
    coord₀ (coord₀ (coord₀ ((hexHom h M).toLinearMap t))) =
        coord₀ (coord₀ (coord₀ t)) -
          (X (BraidGroup.right j) : SoergelRing k n) • coord₁ (coord₀ (coord₀ t)) +
          (X (BraidGroup.right j) : SoergelRing k n) • coord₀ (coord₁ (coord₀ t)) ∧
      coord₁ (coord₀ (coord₀ ((hexHom h M).toLinearMap t))) =
        -((X (BraidGroup.left i) : SoergelRing k n) • coord₁ (coord₀ (coord₁ t))) ∧
      coord₀ (coord₁ (coord₀ ((hexHom h M).toLinearMap t))) =
        coord₁ (coord₀ (coord₀ t)) + coord₀ (coord₀ (coord₁ t)) +
          ((X (BraidGroup.left i) - X (BraidGroup.right j)) : SoergelRing k n) •
            coord₁ (coord₀ (coord₁ t)) +
          (X (BraidGroup.right j) : SoergelRing k n) • coord₀ (coord₁ (coord₁ t)) ∧
      coord₁ (coord₁ (coord₀ ((hexHom h M).toLinearMap t))) = coord₁ (coord₀ (coord₁ t)) ∧
      coord₀ (coord₀ (coord₁ ((hexHom h M).toLinearMap t))) = coord₁ (coord₀ (coord₀ t)) ∧
      coord₁ (coord₀ (coord₁ ((hexHom h M).toLinearMap t))) =
        -((X (BraidGroup.left i) : SoergelRing k n) • coord₁ (coord₁ (coord₁ t))) ∧
      coord₀ (coord₁ (coord₁ ((hexHom h M).toLinearMap t))) =
        coord₁ (coord₁ (coord₀ t)) + coord₁ (coord₀ (coord₁ t)) +
          (X (BraidGroup.left i) : SoergelRing k n) • coord₁ (coord₁ (coord₁ t)) ∧
      coord₁ (coord₁ (coord₁ ((hexHom h M).toLinearMap t))) = coord₁ (coord₁ (coord₁ t)) := by
  obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
  obtain ⟨-, -, -, -, -, q₅, q₆⟩ :=
    adjacent_rules h (M' := (M.soergelTensor j).soergelTensor i)
  rw [hexHom, LiftDatum.extend_apply]
  simp [hexDatum, hexFun, e, add_smul, sub_smul, mul_smul, r₅, r₆,
    q₅, q₆, left_coord₀, left_coord₁]
  constructor <;> module

theorem coord_hexHom' (t : (((M.soergelTensor j).soergelTensor i).soergelTensor j).carrier) :
    coord₀ (coord₀ (coord₀ ((hexHom' h M).toLinearMap t))) = coord₀ (coord₀ (coord₀ t)) ∧
      coord₁ (coord₀ (coord₀ ((hexHom' h M).toLinearMap t))) = coord₀ (coord₀ (coord₁ t)) ∧
      coord₀ (coord₁ (coord₀ ((hexHom' h M).toLinearMap t))) = coord₀ (coord₀ (coord₁ t)) ∧
      coord₁ (coord₁ (coord₀ ((hexHom' h M).toLinearMap t))) =
        -coord₁ (coord₁ (coord₀ t)) + coord₁ (coord₀ (coord₁ t)) + coord₀ (coord₁ (coord₁ t)) ∧
      coord₀ (coord₀ (coord₁ ((hexHom' h M).toLinearMap t))) =
        coord₁ (coord₀ (coord₀ t)) + coord₀ (coord₁ (coord₀ t)) - coord₀ (coord₀ (coord₁ t)) ∧
      coord₁ (coord₀ (coord₁ ((hexHom' h M).toLinearMap t))) = coord₁ (coord₁ (coord₀ t)) ∧
      coord₀ (coord₁ (coord₁ ((hexHom' h M).toLinearMap t))) = coord₁ (coord₁ (coord₀ t)) ∧
      coord₁ (coord₁ (coord₁ ((hexHom' h M).toLinearMap t))) = coord₁ (coord₁ (coord₁ t)) := by
  obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
  obtain ⟨-, q₁, q₂, q₃, q₄, q₅, q₆⟩ := adjacent_rules h (M' := M.soergelTensor i)
  obtain ⟨-, t₁, t₂, t₃, t₄, -, -⟩ :=
    adjacent_rules h (M' := (M.soergelTensor i).soergelTensor j)
  rw [hexHom', LiftDatum.extend_apply]
  simp [hexDatum', hexFun', e, add_smul, mul_smul, smul_add, r₁, r₂, r₃, r₄,
    q₅, q₆, t₁, t₂, left_coord₀, left_coord₁]
  constructor <;> module

end Canon.Lemmas.LinkHomology
