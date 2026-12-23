/-
The realisation of a framed flow category is built from cells.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Family

/-!
# The realisation of a framed flow category is built from cells

The realisation of a framed flow category is a compact Hausdorff space that is built from the cells
of the objects.

## Main results

* `StatementNotions.KhovanovFlow.isGluing`: the cells are glued by the rules for a gluing.
* `StatementNotions.KhovanovFlow.isCellular_realization`: the realisation is built from the cells.
-/

universe v u

open CategoryTheory Set Topology

namespace StatementNotions.KhovanovFlow

variable {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ} {N : ℕ}
  {d : Fin N → ℕ} {J : FlowFraming C g d} (T : J.Thickening)

/-- The boundary of the cell of an object. -/
def cellBoundary (x : C) : Set (T.cell (g x)) :=
  {a | a.1 ∉ T.interior (g x)}

/-- A single framing is a continuous family over a point. -/
theorem isContinuousFamily_const : IsContinuousFamily fun _ : PUnit.{1} => T where
  immersion x y := (J.continuous_immersion x y).comp continuous_snd
  frame x y k := (J.continuous_frame x y k).comp continuous_snd
  radius := continuous_const
  bound := continuous_const

/-- The cells of a framed flow category are glued by the rules for a gluing. -/
theorem isGluing : IsGluing g (cellBoundary T) fun _ _ a b => T.Glues a b := by
  have := J.compactSpace
  refine (isContinuousFamily_const T).isGluing.comap
    (fun x a => ⟨(PUnit.unit, a.1), a.2⟩) (fun x => by fun_prop) (fun x a b hab => ?_)
    (fun x a => Iff.rfl) (fun x y a b => ?_) fun x y a b h => ?_
  · exact Subtype.ext (congrArg (fun z => z.1.2) hab)
  · exact ⟨fun h => ⟨rfl, h⟩, fun ⟨_, h⟩ => h⟩
  · exact ⟨⟨b.1.2, b.2⟩, rfl⟩

/-- The cells of a framed flow category are cubes. -/
noncomputable def cellHomeomorph (m : ℕ) : (BoxCoordinate d m → unitInterval) ≃ₜ T.cell m :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun s => ⟨boxPoint T.bound T.radius m s, boxPoint_mem_cell T.bound_pos T.radius_pos m s⟩)
      ⟨fun _ _ h => boxPoint_injective T.bound_pos T.radius_pos m (congrArg Subtype.val h),
        fun b => (exists_boxPoint_eq T.bound_pos T.radius_pos b.2).imp fun _ h => Subtype.ext h⟩)
    (((continuous_boxPoint m).comp (Continuous.prodMk_right (T.bound, T.radius))).subtype_mk _)

instance (m : ℕ) : CompactSpace (T.cell m) :=
  (cellHomeomorph T m).compactSpace

/-- The boundary of the cell of an object is cofibred. -/
theorem cofibred_cellBoundary (x : C) : Cofibred (cellBoundary T x) := by
  convert (cofibred_cubeBoundary_of_finite (BoxCoordinate d (g x))).image_homeomorph
    (cellHomeomorph T (g x)) using 1
  ext a
  obtain ⟨s, rfl⟩ := (cellHomeomorph T (g x)).surjective a
  rw [(cellHomeomorph T (g x)).injective.mem_set_image]
  change boxPoint _ _ _ s ∉ T.interior (g x) ↔ _
  rw [boxPoint_mem_interior_iff T.bound_pos T.radius_pos, not_forall]
  refine exists_congr fun κ => ?_
  rw [not_and_or, not_not, not_not]

/-- The realisation of a framed flow category is a Hausdorff space. -/
instance t2Space_realization : T2Space T.realization.right := by
  have := J.finite
  exact (isGluing T).t2Space

/-- **The realisation of a framed flow category is built from the cells of the objects.** -/
theorem isCellular_realization : IsCellular g (cellBoundary T) T.realization.pt T.point :=
  (isGluing T).isCellular

end StatementNotions.KhovanovFlow
