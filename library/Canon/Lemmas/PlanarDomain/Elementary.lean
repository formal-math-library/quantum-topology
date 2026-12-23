/-
The closed unit disc and the disc with two holes, as planar regions with collars.
-/
import Canon.Lemmas.PlanarDomain.Collar

/-!
# The disc and the pair of pants in the plane

Two round regions of the plane with the collars of their boundary circles:

* `discRegion`, the closed unit disc, with the collar `discCollar` of the unit circle;
* `pantsRegion`, the closed unit disc with the open discs of radius `1 / 12` about `-1 / 4` and
  `1 / 4` removed, with the collar `pantsCollar` of its three boundary circles.

The lemmas are the hypotheses of `BordismB.ofPlanarCollar` for these collars, with the unit
circle as the outgoing end.
-/

open Set Function Manifold Topology
open scoped Manifold ContDiff

noncomputable section

namespace PlanarDomain

/-! ### The disc -/

/-- The empty family of centres of holes. -/
def noCentre (i : Empty) : ℂ :=
  i.elim

/-- The empty family of radii of holes. -/
def noRadius (i : Empty) : ℝ :=
  i.elim

theorem noRadius_pos (i : Empty) : 0 < noRadius i :=
  i.elim

theorem noCentre_lt (i : Empty) : ‖noCentre i‖ + 3 * noRadius i / 2 < 1 / 2 :=
  i.elim

/-- The closed unit disc of the plane, as the round region without holes. -/
abbrev discRegion : Set ℂ :=
  region noCentre noRadius

/-- The region without holes is the closed unit disc. -/
theorem discRegion_eq : discRegion = Metric.closedBall 0 1 := by
  ext z
  simp [discRegion, region]

/-- The closed unit disc is compact. -/
theorem isCompact_discRegion : IsCompact discRegion :=
  isCompact_region _ _

section Disc

variable (B : Type) [IsEmpty B]

/-- The collar of the boundary of the closed unit disc, on the half-infinite cylinder over
`B ⊕ Circle` for an empty `B`: the collar of the unit circle. -/
def discCollar : EuclideanHalfSpace 1 × (B ⊕ Circle) → discRegion :=
  BordismB.elimCollar (fun p => isEmptyElim p.2) (outerCollar noRadius_pos noCentre_lt)

/-- The collar of the closed unit disc on the half-infinite cylinder over the circle. -/
theorem discCollar_inr (p : EuclideanHalfSpace 1 × Circle) :
    discCollar B (p.1, Sum.inr p.2) = outerCollar noRadius_pos noCentre_lt p :=
  rfl

/-- The closed unit disc is covered by its interior and the image of its collar. -/
theorem cover_discCollar (z : discRegion) :
    (z : ℂ) ∈ interior discRegion ∨ z ∈ range (discCollar B) := by
  rcases mem_interior_or_mem_range (hsep := fun i => i.elim) noRadius_pos noCentre_lt z
    with h | ⟨i, -⟩ | h
  · exact Or.inl h
  · exact i.elim
  · refine Or.inr ?_
    rw [discCollar, BordismB.range_elimCollar]
    exact Or.inr h

/-- The collar of the closed unit disc reverses orientation on the outgoing part, the
half-infinite cylinder over the counterclockwise circle. -/
theorem reverses_discCollar_inr :
    (BordismB.halfLine.prod Surface.circleOrientation).Reverses planeOrientation
      (fun p => (discCollar B (p.1, Sum.inr p.2) : ℂ)) :=
  reverses_outerCollar noRadius_pos noCentre_lt

variable [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B]

/-- The collar of the closed unit disc is a planar collar. -/
theorem isPlanarCollar_discCollar : BordismB.IsPlanarCollar discRegion (discCollar B) := by
  refine (BordismB.IsPlanarCollar.of_isEmpty _).elim
    (isPlanarCollar_outerCollar noRadius_pos noCentre_lt) ?_
  rw [Set.disjoint_left]
  rintro z ⟨p, -⟩
  exact isEmptyElim p.2

/-- The collar of the closed unit disc preserves orientation on the incoming part, which is
empty. -/
theorem preserves_discCollar_inl (o : Manifold.Orientation (𝓡 1) B) :
    (BordismB.halfLine.prod o).Preserves planeOrientation
      (fun p => (discCollar B (p.1, Sum.inl p.2) : ℂ)) :=
  fun p => isEmptyElim p.2

end Disc

/-! ### The pair of pants -/

/-- The centres of the two holes of the pair of pants: `-1 / 4` and `1 / 4`. -/
def pantsCentre : Fin 2 → ℂ :=
  ![-1 / 4, 1 / 4]

/-- The radii of the two holes of the pair of pants: both `1 / 12`. -/
def pantsRadius (_ : Fin 2) : ℝ :=
  1 / 12

theorem pantsRadius_pos (i : Fin 2) : 0 < pantsRadius i := by
  norm_num [pantsRadius]

theorem pantsCentre_lt (i : Fin 2) : ‖pantsCentre i‖ + 3 * pantsRadius i / 2 < 1 / 2 := by
  fin_cases i <;> norm_num [pantsCentre, pantsRadius]

theorem pantsCentre_sep :
    Pairwise fun i j => 3 * pantsRadius i / 2 + 3 * pantsRadius j / 2 <
      ‖pantsCentre i - pantsCentre j‖ := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [pantsCentre, pantsRadius]

/-- The pair of pants in the plane: the closed unit disc with the open discs of radius `1 / 12`
about `-1 / 4` and `1 / 4` removed. -/
abbrev pantsRegion : Set ℂ :=
  region pantsCentre pantsRadius

/-- Membership in the planar pair of pants, spelled out. -/
theorem mem_pantsRegion {z : ℂ} :
    z ∈ pantsRegion ↔ ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖ := by
  simp only [pantsRegion, mem_region, Fin.forall_fin_two, pantsRadius, pantsCentre,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num [sub_eq_add_neg, neg_div]

/-- The planar pair of pants is compact. -/
theorem isCompact_pantsRegion : IsCompact pantsRegion :=
  isCompact_region _ _

/-- The collar of the boundary of the planar pair of pants, on the half-infinite cylinder over
`(Circle ⊕ Circle) ⊕ Circle`: the collars of the holes about `-1 / 4` and `1 / 4`, then the
collar of the unit circle. -/
def pantsCollar : EuclideanHalfSpace 1 × ((Circle ⊕ Circle) ⊕ Circle) → pantsRegion :=
  BordismB.elimCollar
    (BordismB.elimCollar (holeCollar pantsRadius_pos pantsCentre_lt pantsCentre_sep 0)
      (holeCollar pantsRadius_pos pantsCentre_lt pantsCentre_sep 1))
    (outerCollar pantsRadius_pos pantsCentre_lt)

/-- The collar of the planar pair of pants is a planar collar. -/
theorem isPlanarCollar_pantsCollar : BordismB.IsPlanarCollar pantsRegion pantsCollar := by
  refine (((isPlanarCollar_holeCollar pantsRadius_pos pantsCentre_lt pantsCentre_sep 0).elim
    (isPlanarCollar_holeCollar pantsRadius_pos pantsCentre_lt pantsCentre_sep 1)
    (disjoint_range_holeCollar _ _ _ (by decide))).elim
    (isPlanarCollar_outerCollar pantsRadius_pos pantsCentre_lt) ?_)
  rw [BordismB.range_elimCollar, Set.disjoint_union_left]
  exact ⟨disjoint_range_holeCollar_outerCollar _ _ _ 0,
    disjoint_range_holeCollar_outerCollar _ _ _ 1⟩

/-- The planar pair of pants is covered by its interior and the image of its collar. -/
theorem cover_pantsCollar (z : pantsRegion) :
    (z : ℂ) ∈ interior pantsRegion ∨ z ∈ range pantsCollar := by
  rw [pantsCollar, BordismB.range_elimCollar, BordismB.range_elimCollar]
  rcases mem_interior_or_mem_range pantsRadius_pos pantsCentre_lt pantsCentre_sep z
    with h | ⟨i, h⟩ | h
  · exact Or.inl h
  · fin_cases i
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
  · exact Or.inr (Or.inr h)

/-- The collar of the planar pair of pants preserves orientation on the incoming part, the
half-infinite cylinder over two counterclockwise circles. -/
theorem preserves_pantsCollar_inl :
    (BordismB.halfLine.prod (Surface.circleOrientation.sum Surface.circleOrientation)).Preserves
      planeOrientation (fun p => (pantsCollar (p.1, Sum.inl p.2) : ℂ)) :=
  (Manifold.Orientation.preserves_prod_sum_iff _ _ _ _ _).2
    ⟨preserves_holeCollar pantsRadius_pos pantsCentre_lt pantsCentre_sep 0,
      preserves_holeCollar pantsRadius_pos pantsCentre_lt pantsCentre_sep 1⟩

/-- The collar of the planar pair of pants reverses orientation on the outgoing part, the
half-infinite cylinder over the counterclockwise circle. -/
theorem reverses_pantsCollar_inr :
    (BordismB.halfLine.prod Surface.circleOrientation).Reverses planeOrientation
      (fun p => (pantsCollar (p.1, Sum.inr p.2) : ℂ)) :=
  reverses_outerCollar pantsRadius_pos pantsCentre_lt

end PlanarDomain
