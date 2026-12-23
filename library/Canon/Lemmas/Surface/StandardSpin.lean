/-
Two further symmetries of the standard surface: the half turn about the third axis and the
quarter turn of the sphere.
-/
import Canon.Lemmas.Surface.StandardHalfTurnClass

/-!
# Symmetries of the standard surface that are not hyperelliptic involutions

The standard surface of genus `g` is cut out by an equation in `x²`-symmetric form: its holes are
placed symmetrically about the plane `x = 0`.  So the half turn `(x, y, z) ↦ (-x, -y, z)` about
the third coordinate axis maps the surface to itself.  It is an orientation-preserving
diffeomorphism of order two, and its fixed points lie on the third axis: there are at most two of
them, and exactly two in genus two, the points `(0, 0, ±2/9)`.

The rotation of the unit sphere `standard 0` by a quarter turn about the first axis is an
orientation-preserving diffeomorphism with exactly two fixed points, the points `(±1, 0, 0)`, but
its square is the half turn and not the identity.

## Main definitions and statements

* `Surface.Hyperelliptic.standardSpin g`: the half turn about the third axis, as a member of the
  group of orientation-preserving diffeomorphisms of the standard surface.
* `Surface.Hyperelliptic.ncard_fixedPoints_standardSpin_le`: it has at most two fixed points.
* `Surface.Hyperelliptic.ncard_fixedPoints_standardSpin_two`: in genus two it has exactly two.
* `Surface.Hyperelliptic.quarterTurn`: the quarter turn of the sphere.
* `Surface.Hyperelliptic.ncard_fixedPoints_quarterTurn`: it has exactly two fixed points.
* `Surface.Hyperelliptic.quarterTurn_quarterTurn_ne`: its square moves a point.
-/

open scoped Manifold ContDiff BigOperators

noncomputable section

namespace Surface

namespace Hyperelliptic

/-! ### The half turn about the third axis -/

/-- The centres of the holes of the standard surface are symmetric about the origin. -/
theorem centre_rev (g : ℕ) (i : Fin g) :
    (-1 + (2 * ((Fin.rev i : Fin g) : ℝ) + 1) / g : ℝ) = -(-1 + (2 * (i : ℝ) + 1) / g) := by
  have hg : (g : ℝ) ≠ 0 := (cast_pos_of_fin i).ne'
  have hi : (i : ℕ) + 1 ≤ g := i.isLt
  rw [Fin.val_rev, Nat.cast_sub hi]
  push_cast
  field_simp
  ring

/-- The polynomial whose square roots are the two sheets of the standard surface is even in its
first variable. -/
theorem profile_neg_left (g : ℕ) (x y : ℝ) :
    StandardModel.profile g (-x) y = StandardModel.profile g x y := by
  unfold StandardModel.profile
  congr 1
  · ring
  · rw [← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.revPerm_apply, centre_rev]
    ring

/-- The polynomial whose square roots are the two sheets of the standard surface is even in its
second variable. -/
theorem profile_neg_right (g : ℕ) (x y : ℝ) :
    StandardModel.profile g x (-y) = StandardModel.profile g x y := by
  unfold StandardModel.profile
  simp only [neg_sq]

/-- Changing the signs of the first two coordinates does not change the function cutting out the
standard surface. -/
theorem defect_coordFlip_spin (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    StandardModel.defect g (coordFlip ![true, true, false] q) = StandardModel.defect g q := by
  have h0 : coordFlip ![true, true, false] q 0 = -q 0 := by rw [coordFlip_apply]; rfl
  have h1 : coordFlip ![true, true, false] q 1 = -q 1 := by rw [coordFlip_apply]; rfl
  have h2 : coordFlip ![true, true, false] q 2 = q 2 := by rw [coordFlip_apply]; rfl
  unfold StandardModel.defect
  rw [h0, h1, h2, profile_neg_left, profile_neg_right]

/-- The half turn `(x, y, z) ↦ (-x, -y, z)` of the standard surface of genus `g` about the third
coordinate axis, as a homeomorphism. -/
def standardSpinHomeo (g : ℕ) : standard g ≃ₜ standard g :=
  standardSymm g (coordFlip ![true, true, false]) (defect_coordFlip_spin g)

/-- The coordinates of the image of a point under the half turn about the third axis. -/
theorem standardSpinHomeo_val (g : ℕ) (x : standard g) :
    (standardSpinHomeo g x : EuclideanSpace ℝ (Fin 3)) =
      !₂[-(x : EuclideanSpace ℝ (Fin 3)) 0, -(x : EuclideanSpace ℝ (Fin 3)) 1,
        (x : EuclideanSpace ℝ (Fin 3)) 2] := by
  ext i
  rw [standardSpinHomeo, standardSymm_val, coordFlip_apply]
  fin_cases i <;> simp

/-- The half turn about the third axis is an orientation-preserving diffeomorphism of the
standard surface: it is the restriction of a linear isometry of determinant one. -/
theorem standardSpinHomeo_mem_diffeoGroup (g : ℕ) :
    standardSpinHomeo g ∈ diffeoGroup (standardOrientation g) (∅ : Set (standard g)) := by
  refine ⟨⟨⟨contMDiff_standardSymm g _ _, contMDiff_standardSymm_symm g _ _,
    preserves_standardSymm_of_det_pos g _ _ ?_⟩, ?_⟩, Set.image_empty _⟩
  · rw [det_coordFlip, Fin.prod_univ_three]
    simp
  · intro x hx
    rw [boundary_standard] at hx
    exact absurd hx (Set.notMem_empty x)

/-- The half turn `(x, y, z) ↦ (-x, -y, z)` of the standard surface of genus `g`, as a member of
its group of orientation-preserving diffeomorphisms. -/
def standardSpin (g : ℕ) : diffeoGroup (standardOrientation g) (∅ : Set (standard g)) :=
  ⟨standardSpinHomeo g, standardSpinHomeo_mem_diffeoGroup g⟩

/-- The half turn about the third axis is an involution. -/
theorem standardSpin_standardSpin (g : ℕ) (x : standard g) :
    (standardSpin g : standard g ≃ₜ standard g) ((standardSpin g : standard g ≃ₜ standard g) x)
      = x := by
  apply Subtype.ext
  change (standardSpinHomeo g (standardSpinHomeo g x) : EuclideanSpace ℝ (Fin 3)) = x
  rw [standardSpinHomeo_val, standardSpinHomeo_val]
  ext i
  fin_cases i <;> simp

/-- A fixed point of the half turn about the third axis lies on that axis. -/
theorem eq_zero_of_mem_fixedPoints_standardSpin {g : ℕ} {x : standard g}
    (hx : x ∈ Function.fixedPoints (standardSpin g : standard g ≃ₜ standard g)) :
    (x : EuclideanSpace ℝ (Fin 3)) 0 = 0 ∧ (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
  have h : (standardSpinHomeo g x : EuclideanSpace ℝ (Fin 3)) = x := congrArg Subtype.val hx
  rw [standardSpinHomeo_val] at h
  have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) h) 0
  have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) h) 1
  simp at h0 h1
  constructor <;> linarith

/-- The fixed points of the half turn about the third axis are among the two points
`(0, 0, ±√w)`, where `w` is the value at the origin of the polynomial of the standard surface. -/
theorem fixedPoints_standardSpin_subset (g : ℕ) :
    Function.fixedPoints (standardSpin g : standard g ≃ₜ standard g) ⊆
      (Subtype.val : standard g → EuclideanSpace ℝ (Fin 3)) ⁻¹'
        ({!₂[0, 0, √(StandardModel.profile g 0 0)], !₂[0, 0, -√(StandardModel.profile g 0 0)]} :
          Set (EuclideanSpace ℝ (Fin 3))) := by
  intro x hx
  obtain ⟨h0, h1⟩ := eq_zero_of_mem_fixedPoints_standardSpin hx
  have hmem : (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = StandardModel.profile g 0 0 := by
    have := ((isRegularLevelSet_standard g).mem_iff _).1 x.2
    unfold StandardModel.defect at this
    rw [h0, h1] at this
    linarith
  have hw0 : 0 ≤ StandardModel.profile g 0 0 := hmem ▸ sq_nonneg _
  have hz : (x : EuclideanSpace ℝ (Fin 3)) 2 = √(StandardModel.profile g 0 0) ∨
      (x : EuclideanSpace ℝ (Fin 3)) 2 = -√(StandardModel.profile g 0 0) := by
    have h2 : (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = √(StandardModel.profile g 0 0) ^ 2 := by
      rw [Real.sq_sqrt hw0, hmem]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h2
  rcases hz with hz | hz
  · left
    ext i
    fin_cases i <;> simp [h0, h1, hz]
  · right
    ext i
    fin_cases i <;> simp [h0, h1, hz]

/-- The half turn about the third axis has finitely many fixed points. -/
theorem finite_fixedPoints_standardSpin (g : ℕ) :
    (Function.fixedPoints (standardSpin g : standard g ≃ₜ standard g)).Finite :=
  ((Set.toFinite _).preimage Subtype.val_injective.injOn).subset
    (fixedPoints_standardSpin_subset g)

/-- The half turn about the third axis has at most two fixed points, in every genus. -/
theorem ncard_fixedPoints_standardSpin_le (g : ℕ) :
    (Function.fixedPoints (standardSpin g : standard g ≃ₜ standard g)).ncard ≤ 2 :=
  calc (Function.fixedPoints (standardSpin g : standard g ≃ₜ standard g)).ncard
      ≤ ({!₂[0, 0, √(StandardModel.profile g 0 0)], !₂[0, 0, -√(StandardModel.profile g 0 0)]} :
          Set (EuclideanSpace ℝ (Fin 3))).ncard :=
        Set.ncard_le_ncard_of_injOn Subtype.val (fixedPoints_standardSpin_subset g)
          Subtype.val_injective.injOn
    _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)

/-- The point `(0, 0, z)` lies on the standard surface of genus two when `z² = (2/9)²`. -/
theorem axisPoint_mem {z : ℝ} (hz : z ^ 2 = (2 / 9) ^ 2) :
    (!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3)) ∈ standard 2 := by
  change (!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = _
  simp only [Fin.prod_univ_two]
  simp
  rw [hz]
  norm_num

/-- The two points `(0, 0, 2/9)` and `(0, 0, -2/9)` in which the third axis meets the standard
surface of genus two. -/
def axisPoint (s : Bool) : standard 2 :=
  ⟨!₂[0, 0, if s then 2 / 9 else -(2 / 9)], axisPoint_mem (by split_ifs <;> norm_num)⟩

/-- The two points of the standard surface of genus two on the third axis are distinct. -/
theorem axisPoint_injective : Function.Injective axisPoint := by
  intro s t h
  have h2 := congrFun (congrArg (fun p : standard 2 =>
    ((p : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ)) h) 2
  cases s <;> cases t <;> simp [axisPoint] at h2 ⊢ <;> linarith

/-- The two points of the standard surface of genus two on the third axis are fixed by the half
turn about that axis. -/
theorem axisPoint_mem_fixedPoints (s : Bool) :
    axisPoint s ∈ Function.fixedPoints (standardSpin 2 : standard 2 ≃ₜ standard 2) := by
  apply Subtype.ext
  change (standardSpinHomeo 2 (axisPoint s) : EuclideanSpace ℝ (Fin 3)) = _
  rw [standardSpinHomeo_val]
  ext i
  fin_cases i <;> simp [axisPoint]

/-- In genus two the half turn about the third axis has exactly two fixed points, the points
`(0, 0, ±2/9)`. -/
theorem ncard_fixedPoints_standardSpin_two :
    (Function.fixedPoints (standardSpin 2 : standard 2 ≃ₜ standard 2)).ncard = 2 := by
  refine le_antisymm (ncard_fixedPoints_standardSpin_le 2) ?_
  calc 2 = (Set.range axisPoint).ncard := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ axisPoint_injective, Set.ncard_univ]
        simp
    _ ≤ _ := Set.ncard_le_ncard (by
        rintro _ ⟨s, rfl⟩
        exact axisPoint_mem_fixedPoints s) (finite_fixedPoints_standardSpin 2)

/-! ### The quarter turn of the sphere -/

/-- The rotation `(x, y, z) ↦ (x, -z, y)` of the unit sphere `standard 0` by a quarter turn about
the first axis, as a member of its group of orientation-preserving diffeomorphisms. -/
def quarterTurn : diffeoGroup (standardOrientation 0) (∅ : Set (standard 0)) :=
  ⟨sphereRot (Real.pi / 2), sphereRot_mem_diffeoGroup _⟩

/-- The coordinates of the image of a point under the quarter turn. -/
theorem quarterTurn_val (x : standard 0) :
    ((quarterTurn : standard 0 ≃ₜ standard 0) x : EuclideanSpace ℝ (Fin 3)) =
      !₂[(x : EuclideanSpace ℝ (Fin 3)) 0, -(x : EuclideanSpace ℝ (Fin 3)) 2,
        (x : EuclideanSpace ℝ (Fin 3)) 1] := by
  change (sphereRot (Real.pi / 2) x : EuclideanSpace ℝ (Fin 3)) = _
  rw [sphereRot_val]
  simp

/-- The points `(1, 0, 0)` and `(-1, 0, 0)` of the unit sphere `standard 0`. -/
def pole (s : Bool) : standard 0 :=
  ⟨!₂[if s then 1 else -1, 0, 0], by
    change (!₂[if s then (1 : ℝ) else -1, 0, 0] : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = _
    split_ifs <;> simp⟩

/-- The two poles are distinct. -/
theorem pole_injective : Function.Injective pole := by
  intro s t h
  have h0 := congrFun (congrArg (fun p : standard 0 =>
    ((p : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ)) h) 0
  cases s <;> cases t <;> simp [pole] at h0 ⊢ <;> linarith

/-- The fixed points of the quarter turn are exactly the two poles `(±1, 0, 0)`. -/
theorem fixedPoints_quarterTurn :
    Function.fixedPoints (quarterTurn : standard 0 ≃ₜ standard 0) = Set.range pole := by
  ext x
  constructor
  · intro hx
    have h : ((quarterTurn : standard 0 ≃ₜ standard 0) x : EuclideanSpace ℝ (Fin 3)) = x :=
      congrArg Subtype.val hx
    rw [quarterTurn_val] at h
    have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) h) 1
    have h2 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) h) 2
    simp at h1 h2
    have hy : (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by linarith
    have hz : (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by linarith
    have hmem : (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 =
        (1 - (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 - (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) *
          ∏ i : Fin 0, _ := x.2
    rw [hy, hz] at hmem
    simp at hmem
    have hx0 : ((x : EuclideanSpace ℝ (Fin 3)) 0 - 1) * ((x : EuclideanSpace ℝ (Fin 3)) 0 + 1)
        = 0 := by linarith
    rcases mul_eq_zero.1 hx0 with h' | h'
    · refine ⟨true, Subtype.ext ?_⟩
      ext i
      fin_cases i
      · simp [pole]; linarith
      · simp [pole, hy]
      · simp [pole, hz]
    · refine ⟨false, Subtype.ext ?_⟩
      ext i
      fin_cases i
      · simp [pole]; linarith
      · simp [pole, hy]
      · simp [pole, hz]
  · rintro ⟨s, rfl⟩
    apply Subtype.ext
    rw [quarterTurn_val]
    ext i
    fin_cases i <;> simp [pole]

/-- The quarter turn of the sphere has exactly two fixed points. -/
theorem ncard_fixedPoints_quarterTurn :
    (Function.fixedPoints (quarterTurn : standard 0 ≃ₜ standard 0)).ncard = 2 := by
  rw [fixedPoints_quarterTurn, ← Set.image_univ,
    Set.ncard_image_of_injective _ pole_injective, Set.ncard_univ]
  simp

/-- The point `(0, 1, 0)` of the unit sphere `standard 0`. -/
def equatorPoint : standard 0 :=
  ⟨!₂[0, 1, 0], by
    change (!₂[(0 : ℝ), 1, 0] : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = _
    simp⟩

/-- The square of the quarter turn is not the identity: it maps `(0, 1, 0)` to `(0, -1, 0)`. -/
theorem quarterTurn_quarterTurn_ne :
    (quarterTurn : standard 0 ≃ₜ standard 0) ((quarterTurn : standard 0 ≃ₜ standard 0)
      equatorPoint) ≠ equatorPoint := by
  intro h
  have h' := congrArg (fun p : standard 0 => (p : EuclideanSpace ℝ (Fin 3))) h
  simp only [quarterTurn_val] at h'
  have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) h') 1
  simp [equatorPoint] at h1
  linarith

end Hyperelliptic

end Surface
