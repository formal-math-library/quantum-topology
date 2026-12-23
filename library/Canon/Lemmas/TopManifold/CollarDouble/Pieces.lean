/-
The complement of the lift of a subset in the double with a collar, and its two pieces.
-/
import Canon.Lemmas.TopManifold.CollarDouble.Basic
import Canon.Lemmas.Topology.HomotopyEquivPathConnected

/-!
# The complement of a lifted subset in the double with a collar

Let `Y` and `D` be subsets of a space `X`.  The points of the double of `X` along `Y` lying over
`D` form the lift of `D`, the double of `D` along `D ∩ Y`.  Its complement is invariant under the
reflection, retracts onto its upper half by folding, and is covered by two open pieces, exchanged
by the reflection, which meet in a collar `(Y ∖ D) × (-1/2, 1/2)` of the equator `Y ∖ D`.

## Main definitions and statements

* `TopManifold.CollarDouble.lift Y D`: the points of the double lying over `D`.
* `TopManifold.CollarDouble.reflectCompl`: the reflection of the complement of the lift.
* `TopManifold.CollarDouble.foldSqueeze`: the retraction `(x, s) ↦ (x, max (2 |s| - 1) 0)` of
  the complement onto its upper half, which collapses the collar onto the equator and is
  invariant under the reflection.
* `TopManifold.CollarDouble.upperPiece`, `TopManifold.CollarDouble.lowerPiece`: the two pieces;
  their intersection is the collar.
* `TopManifold.CollarDouble.equatorCompl`, `TopManifold.CollarDouble.collarProj`,
  `TopManifold.CollarDouble.collarSlide`: the inclusion of the equator, the projection of the
  collar onto the equator, and the deformation of the collar onto the equator along the fibres of
  the projection.
* `TopManifold.CollarDouble.upperPieceHomotopyEquiv`: the upper piece deformation retracts onto
  the complement of `D` in the top copy of `X`.
* `TopManifold.CollarDouble.exists_joinedIn_upperPiece`: when the complement is path connected,
  every point of the upper piece is joined inside the upper piece to a point of the equator.
-/

open Set
open scoped unitInterval

namespace TopManifold

namespace CollarDouble

variable {X : Type*}

section Sets

variable (Y D : Set X)

/-- The lift to the double along `Y` of a subset `D` of `X`: the points of the double lying over
`D`, that is, two copies of `D` joined by the cylinder on `D ∩ Y`. -/
def lift : Set ↥(collarDouble Y) :=
  {z | z.1.1 ∈ D}

variable {Y D}

/-- The double is invariant under `(x, s) ↦ (x, |s|)`. -/
theorem abs_mem_collarDouble {z : X × ℝ} (hz : z ∈ collarDouble Y) :
    (z.1, |z.2|) ∈ collarDouble Y := by
  show |(|z.2|)| = 1 ∨ z.1 ∈ Y ∧ |(|z.2|)| ≤ 1
  rw [abs_abs]
  exact hz

/-- The double is invariant under `(x, s) ↦ (x, max (2 |s| - 1) 0)`. -/
theorem squeeze_mem_collarDouble {z : X × ℝ} (hz : z ∈ collarDouble Y) :
    (z.1, max (2 * |z.2| - 1) 0) ∈ collarDouble Y := by
  rcases hz with h | ⟨hx, h⟩
  · refine Or.inl ?_
    show |max (2 * |z.2| - 1) 0| = 1
    rw [h]
    norm_num
  · refine Or.inr ⟨hx, ?_⟩
    show |max (2 * |z.2| - 1) 0| ≤ 1
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) zero_le_one

/-- The squeezing function vanishes on `[-1/2, 1/2]`. -/
theorem squeeze_eq_zero {s : ℝ} (hs : |s| ≤ 1 / 2) : max (2 * |s| - 1) 0 = 0 :=
  max_eq_right (by linarith)

/-- The collar `Y × (-1/2, 1/2)` is invariant under shrinking the second coordinate. -/
theorem mul_mem_collarDouble {z : X × ℝ} (hz : z ∈ collarDouble Y) (hs : -(1 / 2) < z.2)
    (hs' : z.2 < 1 / 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (z.1, (1 - t) * z.2) ∈ collarDouble Y ∧
      -(1 / 2) < (1 - t) * z.2 ∧ (1 - t) * z.2 < 1 / 2 := by
  have h1 : |(1 - t) * z.2| ≤ |z.2| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 ht1)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have h2 : |z.2| < 1 / 2 := abs_lt.2 ⟨hs, hs'⟩
  have h3 : |(1 - t) * z.2| < 1 / 2 := lt_of_le_of_lt h1 h2
  have hx : z.1 ∈ Y := fst_mem_of_abs_snd_lt_one hz (by linarith)
  exact ⟨Or.inr ⟨hx, by linarith⟩, abs_lt.1 h3⟩

variable (Y D)

/-- The folding of the complement of the lift onto its closed upper half. -/
def foldUp (u : ↥(lift Y D)ᶜ) : ↥(lift Y D)ᶜ :=
  ⟨⟨(u.1.1.1, |u.1.1.2|), abs_mem_collarDouble u.1.2⟩, u.2⟩

/-- The folding fixes the closed upper half. -/
theorem foldUp_of_nonneg {u : ↥(lift Y D)ᶜ} (hu : 0 ≤ u.1.1.2) : foldUp Y D u = u :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (abs_of_nonneg hu)))

/-- The folding takes its values in the closed upper half. -/
theorem foldUp_snd_nonneg (u : ↥(lift Y D)ᶜ) : 0 ≤ (foldUp Y D u).1.1.2 :=
  abs_nonneg _

/-- The retraction of the complement of the lift onto its closed upper half, after squeezing a
collar of the equator onto the equator: `(x, s) ↦ (x, max (2 |s| - 1) 0)`. -/
def foldSqueeze (u : ↥(lift Y D)ᶜ) : ↥(lift Y D)ᶜ :=
  ⟨⟨(u.1.1.1, max (2 * |u.1.1.2| - 1) 0), squeeze_mem_collarDouble u.1.2⟩, u.2⟩

/-- The upper piece of the complement of the lift: the points `(x, s)` with `-1/2 < s`. -/
def upperPiece : Set ↥(lift Y D)ᶜ :=
  {u | -(1 / 2) < u.1.1.2}

/-- The lower piece of the complement of the lift: the points `(x, s)` with `s < 1/2`. -/
def lowerPiece : Set ↥(lift Y D)ᶜ :=
  {u | u.1.1.2 < 1 / 2}

/-- The two pieces cover the complement of the lift. -/
theorem upperPiece_union_lowerPiece : upperPiece Y D ∪ lowerPiece Y D = univ :=
  eq_univ_of_forall fun u => (lt_or_ge (-(1 / 2) : ℝ) u.1.1.2).imp id fun h =>
    lt_of_le_of_lt h (by norm_num)

/-- The points of the closed upper half lie in the upper piece. -/
theorem mem_upperPiece_of_nonneg {u : ↥(lift Y D)ᶜ} (hu : 0 ≤ u.1.1.2) : u ∈ upperPiece Y D :=
  lt_of_lt_of_le (by norm_num) hu

/-- The inclusion of the equator: the complement of `D` in `Y`, at the level `0` of the
cylinder. -/
def equatorCompl (y : ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ) : ↥(lift Y D)ᶜ :=
  ⟨⟨(((y : ↥Y) : X), 0), Or.inr ⟨y.1.2, by rw [abs_zero]; exact zero_le_one⟩⟩, y.2⟩

@[simp]
theorem equatorCompl_snd (y : ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ) :
    (equatorCompl Y D y).1.1.2 = 0 :=
  rfl

/-- The squeezed retraction fixes the points of the equator. -/
@[simp]
theorem foldSqueeze_equatorCompl (y : ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ) :
    foldSqueeze Y D (equatorCompl Y D y) = equatorCompl Y D y :=
  Subtype.ext (Subtype.ext (Prod.ext rfl
    (squeeze_eq_zero (by rw [equatorCompl_snd, abs_zero]; norm_num))))

/-- The folding fixes the points of the equator. -/
@[simp]
theorem foldUp_equatorCompl (y : ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ) :
    foldUp Y D (equatorCompl Y D y) = equatorCompl Y D y :=
  foldUp_of_nonneg Y D le_rfl

/-- The points of the equator lie in both pieces. -/
theorem equatorCompl_mem (y : ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ) :
    equatorCompl Y D y ∈ upperPiece Y D ∩ lowerPiece Y D :=
  ⟨show -(1 / 2) < (0 : ℝ) by norm_num, show (0 : ℝ) < 1 / 2 by norm_num⟩

/-- The points of the collar, the intersection of the two pieces, lie over `Y`. -/
theorem fst_mem_of_mem_inter {u : ↥(lift Y D)ᶜ} (hu : u ∈ upperPiece Y D ∩ lowerPiece Y D) :
    u.1.1.1 ∈ Y :=
  fst_mem_of_abs_snd_lt_one u.1.2
    (abs_lt.2 ⟨lt_trans (by norm_num) hu.1, lt_trans hu.2 (by norm_num)⟩)

/-- The projection of the collar, the intersection of the two pieces, onto the equator. -/
def collarProj (w : ↥(upperPiece Y D ∩ lowerPiece Y D)) : ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ :=
  ⟨⟨w.1.1.1.1, fst_mem_of_mem_inter Y D w.2⟩, w.1.2⟩

/-- On the collar, the squeezed retraction is the projection onto the equator. -/
theorem equatorCompl_collarProj (w : ↥(upperPiece Y D ∩ lowerPiece Y D)) :
    equatorCompl Y D (collarProj Y D w) = foldSqueeze Y D w :=
  Subtype.ext (Subtype.ext (Prod.ext rfl
    (squeeze_eq_zero (le_of_lt (abs_lt.2 ⟨w.2.1, w.2.2⟩))).symm))

/-- The projection of the collar onto the equator fixes the points of the equator. -/
theorem collarProj_equatorCompl (y : ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ)
    (hy : equatorCompl Y D y ∈ upperPiece Y D ∩ lowerPiece Y D) :
    collarProj Y D ⟨equatorCompl Y D y, hy⟩ = y :=
  rfl

/-- The deformation of the collar onto the equator: `(t, (x, s)) ↦ (x, (1 - t) s)`. -/
def collarSlide (p : I × ↥(upperPiece Y D ∩ lowerPiece Y D)) :
    ↥(upperPiece Y D ∩ lowerPiece Y D) :=
  ⟨⟨⟨(p.2.1.1.1.1, (1 - (p.1 : ℝ)) * p.2.1.1.1.2),
      (mul_mem_collarDouble p.2.1.1.2 p.2.2.1 p.2.2.2 p.1.2.1 p.1.2.2).1⟩, p.2.1.2⟩,
    (mul_mem_collarDouble p.2.1.1.2 p.2.2.1 p.2.2.2 p.1.2.1 p.1.2.2).2⟩

/-- At time `0` the deformation is the identity. -/
@[simp]
theorem collarSlide_zero (w : ↥(upperPiece Y D ∩ lowerPiece Y D)) : collarSlide Y D (0, w) = w :=
  Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl
    (show (1 - ((0 : I) : ℝ)) * w.1.1.1.2 = w.1.1.1.2 by
      rw [Set.Icc.coe_zero, sub_zero, one_mul]))))

/-- At time `1` the deformation is the projection onto the equator. -/
theorem collarSlide_one (w : ↥(upperPiece Y D ∩ lowerPiece Y D)) :
    (collarSlide Y D (1, w) : ↥(lift Y D)ᶜ) = equatorCompl Y D (collarProj Y D w) :=
  Subtype.ext (Subtype.ext (Prod.ext rfl
    (show (1 - ((1 : I) : ℝ)) * w.1.1.1.2 = 0 by
      rw [Set.Icc.coe_one, sub_self, zero_mul])))

/-- The deformation moves the points along the fibres of the projection onto the equator. -/
@[simp]
theorem collarProj_collarSlide (p : I × ↥(upperPiece Y D ∩ lowerPiece Y D)) :
    collarProj Y D (collarSlide Y D p) = collarProj Y D p.2 :=
  rfl

end Sets

variable [TopologicalSpace X] (Y D : Set X)

/-- The lift of a closed set is closed. -/
theorem isClosed_lift {D : Set X} (hD : IsClosed D) : IsClosed (lift Y D) :=
  hD.preimage (continuous_fst_val Y)

/-- The second coordinate is continuous on the complement of the lift. -/
theorem continuous_snd_compl : Continuous fun u : ↥(lift Y D)ᶜ => u.1.1.2 :=
  (continuous_snd_val Y).comp continuous_subtype_val

/-- The first coordinate is continuous on the complement of the lift. -/
theorem continuous_fst_compl : Continuous fun u : ↥(lift Y D)ᶜ => u.1.1.1 :=
  (continuous_fst_val Y).comp continuous_subtype_val

/-- The reflection of the complement of the lift of `D`. -/
def reflectCompl : ↥(lift Y D)ᶜ ≃ₜ ↥(lift Y D)ᶜ where
  toFun u := ⟨reflect Y u.1, u.2⟩
  invFun u := ⟨reflect Y u.1, u.2⟩
  left_inv u := Subtype.ext (reflect_reflect Y u.1)
  right_inv u := Subtype.ext (reflect_reflect Y u.1)
  continuous_toFun := ((reflect Y).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((reflect Y).continuous.comp continuous_subtype_val).subtype_mk _

/-- The reflection is an involution. -/
@[simp]
theorem reflectCompl_reflectCompl (u : ↥(lift Y D)ᶜ) :
    reflectCompl Y D (reflectCompl Y D u) = u :=
  Subtype.ext (reflect_reflect Y u.1)

theorem continuous_foldUp : Continuous (foldUp Y D) :=
  Continuous.subtype_mk (Continuous.subtype_mk
    ((continuous_fst_compl Y D).prodMk (continuous_snd_compl Y D).abs) _) _

theorem continuous_foldSqueeze : Continuous (foldSqueeze Y D) :=
  Continuous.subtype_mk (Continuous.subtype_mk
    ((continuous_fst_compl Y D).prodMk
      (((continuous_const.mul (continuous_snd_compl Y D).abs).sub continuous_const).max
        continuous_const)) _) _

/-- The squeezed retraction is invariant under the reflection. -/
@[simp]
theorem foldSqueeze_reflectCompl (u : ↥(lift Y D)ᶜ) :
    foldSqueeze Y D (reflectCompl Y D u) = foldSqueeze Y D u :=
  Subtype.ext (Subtype.ext (Prod.ext rfl
    (show max (2 * |-u.1.1.2| - 1) 0 = max (2 * |u.1.1.2| - 1) 0 by rw [abs_neg])))

theorem isOpen_upperPiece : IsOpen (upperPiece Y D) :=
  isOpen_lt continuous_const (continuous_snd_compl Y D)

theorem isOpen_lowerPiece : IsOpen (lowerPiece Y D) :=
  isOpen_lt (continuous_snd_compl Y D) continuous_const

/-- The reflection carries a point into the lower piece exactly when the point lies in the upper
piece. -/
theorem reflectCompl_mem_lowerPiece {u : ↥(lift Y D)ᶜ} :
    reflectCompl Y D u ∈ lowerPiece Y D ↔ u ∈ upperPiece Y D :=
  show -u.1.1.2 < 1 / 2 ↔ -(1 / 2) < u.1.1.2 from neg_lt

/-- The reflection carries a point into the upper piece exactly when the point lies in the lower
piece. -/
theorem reflectCompl_mem_upperPiece {u : ↥(lift Y D)ᶜ} :
    reflectCompl Y D u ∈ upperPiece Y D ↔ u ∈ lowerPiece Y D :=
  show -(1 / 2) < -u.1.1.2 ↔ u.1.1.2 < 1 / 2 from neg_lt_neg_iff

/-- The reflection carries the upper piece onto the lower piece. -/
theorem reflectCompl_image_upperPiece : reflectCompl Y D '' upperPiece Y D = lowerPiece Y D := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (reflectCompl_mem_lowerPiece Y D).2 hw
  · intro hu
    exact ⟨reflectCompl Y D u, (reflectCompl_mem_upperPiece Y D).2 hu,
      reflectCompl_reflectCompl Y D u⟩

/-- The reflection carries the lower piece onto the upper piece. -/
theorem reflectCompl_image_lowerPiece : reflectCompl Y D '' lowerPiece Y D = upperPiece Y D := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (reflectCompl_mem_upperPiece Y D).2 hw
  · intro hu
    exact ⟨reflectCompl Y D u, (reflectCompl_mem_lowerPiece Y D).2 hu,
      reflectCompl_reflectCompl Y D u⟩

theorem continuous_equatorCompl : Continuous (equatorCompl Y D) :=
  Continuous.subtype_mk (Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const) _) _

theorem continuous_collarProj : Continuous (collarProj Y D) :=
  Continuous.subtype_mk (Continuous.subtype_mk
    ((continuous_fst_compl Y D).comp continuous_subtype_val) _) _

theorem continuous_collarSlide : Continuous (collarSlide Y D) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
    (Continuous.prodMk ?_ ?_) _) _) _
  · exact (continuous_fst_compl Y D).comp (continuous_subtype_val.comp continuous_snd)
  · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_snd_compl Y D).comp (continuous_subtype_val.comp continuous_snd))

/-- **The upper piece deformation retracts onto the complement of `D` in the top copy of `X`**:
the first projection is a homotopy equivalence from the upper piece of the complement of the lift
of `D` to the complement of `D` in `X`, with homotopy inverse the inclusion of the top. -/
def upperPieceHomotopyEquiv : ContinuousMap.HomotopyEquiv ↥(upperPiece Y D) ↥Dᶜ where
  toFun := ⟨fun u => ⟨u.1.1.1.1, u.1.2⟩,
    Continuous.subtype_mk ((continuous_fst_compl Y D).comp continuous_subtype_val) _⟩
  invFun := ⟨fun x => ⟨⟨top Y x.1, x.2⟩, show -(1 / 2) < (1 : ℝ) by norm_num⟩,
    Continuous.subtype_mk (Continuous.subtype_mk
      ((continuous_top Y).comp continuous_subtype_val) _) _⟩
  left_inv :=
    ⟨{ toFun := fun p => ⟨⟨⟨(p.2.1.1.1.1, 1 - (p.1 : ℝ) * (1 - p.2.1.1.1.2)),
          (slide_mem p.2.1.1.2 (lt_trans (by norm_num) p.2.2) p.1.2.1 p.1.2.2).1⟩, p.2.1.2⟩,
          lt_of_lt_of_le p.2.2
            (slide_mem p.2.1.1.2 (lt_trans (by norm_num) p.2.2) p.1.2.1 p.1.2.2).2⟩
       continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
          (Continuous.prodMk ?_ ?_) _) _) _
        · exact (continuous_fst_compl Y D).comp (continuous_subtype_val.comp continuous_snd)
        · exact continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_const.sub
              ((continuous_snd_compl Y D).comp (continuous_subtype_val.comp continuous_snd))))
       map_zero_left := fun _ =>
        Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl (by simp))))
       map_one_left := fun _ =>
        Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl (by simp)))) }⟩
  right_inv := ContinuousMap.Homotopic.refl _

/-- The upper piece is path connected when the complement of `D` in `X` is. -/
theorem isPathConnected_upperPiece [PathConnectedSpace ↥Dᶜ] : IsPathConnected (upperPiece Y D) :=
  isPathConnected_iff_pathConnectedSpace.2 (upperPieceHomotopyEquiv Y D).pathConnectedSpace

/-- The lower piece is path connected when the complement of `D` in `X` is. -/
theorem isPathConnected_lowerPiece [PathConnectedSpace ↥Dᶜ] :
    IsPathConnected (lowerPiece Y D) := by
  rw [← reflectCompl_image_upperPiece]
  exact (isPathConnected_upperPiece Y D).image (reflectCompl Y D).continuous

/-- **The complement of the lift of `D` is path connected** when the complement of `D` in `X` is
path connected and `Y` is not contained in `D`: the two pieces are path connected and meet on the
equator. -/
theorem pathConnectedSpace_compl_lift [PathConnectedSpace ↥Dᶜ]
    (y₀ : ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ) : PathConnectedSpace ↥(lift Y D)ᶜ := by
  rw [pathConnectedSpace_iff_univ, ← upperPiece_union_lowerPiece Y D]
  exact (isPathConnected_upperPiece Y D).union (isPathConnected_lowerPiece Y D)
    ⟨equatorCompl Y D y₀, equatorCompl_mem Y D y₀⟩

/-- Every point of the upper piece is joined inside the upper piece to a point of the equator,
when the complement of the lift is path connected and the equator is nonempty. -/
theorem exists_joinedIn_upperPiece [PathConnectedSpace ↥(lift Y D)ᶜ]
    (y₀ : ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ) {u : ↥(lift Y D)ᶜ} (hu : u ∈ upperPiece Y D) :
    ∃ y : ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ, JoinedIn (upperPiece Y D) u (equatorCompl Y D y) := by
  rcases le_or_gt 0 u.1.1.2 with h | h
  · -- fold a path of the complement onto the closed upper half
    let γ : Path u (equatorCompl Y D y₀) := PathConnectedSpace.somePath _ _
    exact ⟨y₀, (γ.map (continuous_foldUp Y D)).cast (foldUp_of_nonneg Y D h).symm
      (foldUp_equatorCompl Y D y₀).symm, fun t =>
        mem_upperPiece_of_nonneg Y D (foldUp_snd_nonneg Y D _)⟩
  · -- slide a point of the collar to the equator
    have hc : u ∈ upperPiece Y D ∩ lowerPiece Y D := ⟨hu, lt_trans h (by norm_num)⟩
    exact ⟨collarProj Y D ⟨u, hc⟩,
      { toFun := fun t => (collarSlide Y D (t, ⟨u, hc⟩) : ↥(lift Y D)ᶜ)
        continuous_toFun := continuous_subtype_val.comp ((continuous_collarSlide Y D).comp
          (continuous_id.prodMk continuous_const))
        source' := by rw [collarSlide_zero]
        target' := collarSlide_one Y D ⟨u, hc⟩ }, fun t => (collarSlide Y D (t, ⟨u, hc⟩)).2.1⟩

end CollarDouble

end TopManifold
