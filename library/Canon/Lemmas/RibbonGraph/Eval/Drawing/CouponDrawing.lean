/-
The drawing of a coupon with legs as a ribbon diagram with one ribbon for every leg.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram

/-!
# The drawing of a coupon as a diagram

The legs and the square of a coupon from a row `X` to a row `Y` form a ribbon diagram with one
coupon whose ribbons are the legs, each in the parameter of its curve, numbered from the legs
below the coupon to the legs above it. Its figure is the figure of the coupon.

* `RibbonDiagramB.couponGraph`: the ribbon graph.
* `RibbonDiagramB.couponDrawing`: the diagram.
* `RibbonDiagramB.figure_couponDrawing`: its figure.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (X Y : FreeMonoidalCategory (C × Bool))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The numbers of the legs of a coupon: those below it, then those above it. -/
abbrev legEquivFin : Leg X Y ≃ Fin ((ends X).length + (ends Y).length) :=
  finSumFinEquiv

/-- The ribbon graph of one coupon with a leg for every entry of two rows. -/
def couponGraph : RibbonGraphB where
  ribbons := (ends X).length + (ends Y).length
  coupons := 1
  dir r := legDir ((legEquivFin X Y).symm r)
  annular _ := false
  legs _ top := (legList X Y top).map fun z => (legEquivFin X Y z.1, z.2)
  legs_nodup _ top := by
    refine List.Nodup.map ?_ ?_
    · intro z z' h
      exact Prod.ext ((legEquivFin X Y).injective (congrArg Prod.fst h)) (congrArg Prod.snd h :)
    · cases top
      · exact List.nodup_ofFn.2 fun i j h => by simpa using h
      · exact List.nodup_ofFn.2 fun i j h => by simpa using h
  legs_disjoint c top c' top' hne z hz hz' := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    obtain ⟨w', hw', e⟩ := List.mem_map.1 hz'
    obtain rfl : w' = w :=
      Prod.ext ((legEquivFin X Y).injective (congrArg Prod.fst e)) (congrArg Prod.snd e :)
    refine hne (Prod.ext (Subsingleton.elim (α := Fin 1) c c') ?_)
    rcases mem_legList_iff.1 hw with ⟨h1, j, rfl⟩ | ⟨h1, j, rfl⟩ <;>
      rcases mem_legList_iff.1 hw' with ⟨h2, j', h⟩ | ⟨h2, j', h⟩ <;>
      first
        | exact h1.trans h2.symm
        | simp at h
  annular_not_leg _ _ _ _ h := by simp at h

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A base of a leg is attached exactly when it is the base at the coupon. -/
theorem mem_couponGraph_legs {c : Fin (couponGraph X Y).coupons} {top : Bool}
    {p : Leg X Y} {e : Bool} :
    (legEquivFin X Y p, e) ∈ (couponGraph X Y).legs c top ↔ (p, e) ∈ legList X Y top := by
  show (legEquivFin X Y p, e) ∈ (legList X Y top).map (fun z => (legEquivFin X Y z.1, z.2)) ↔ _
  constructor
  · intro h
    obtain ⟨w, hw, e'⟩ := List.mem_map.1 h
    obtain rfl : w = (p, e) :=
      Prod.ext ((legEquivFin X Y).injective (congrArg Prod.fst e')) (congrArg Prod.snd e' :)
    exact hw
  · exact fun h => List.mem_map.2 ⟨_, h, rfl⟩

/-- The object carried by a base of the coupon. -/
theorem couponGraph_baseColour (c : Fin (couponGraph X Y).coupons) (top : Bool) :
    (couponGraph X Y).baseColour (fun r => legCol ((legEquivFin X Y).symm r)) c top =
      tensorList (if top then endObjs Y else endObjs X) := by
  have key : ((couponGraph X Y).legs c top).map
      ((couponGraph X Y).legColour (fun r => legCol ((legEquivFin X Y).symm r)) (!top)) =
      (legList X Y top).map (pieceColour (legDir (X := X) (Y := Y)) legCol (!top)) := by
    show ((legList X Y top).map _).map _ = _
    refine List.map_map.trans (List.map_congr_left fun z _ => ?_)
    simp only [pieceColour]
    show (if ((z.2 == legDir ((legEquivFin X Y).symm (legEquivFin X Y z.1))) == !top) = true then
        legCol ((legEquivFin X Y).symm (legEquivFin X Y z.1)) else
        (legCol ((legEquivFin X Y).symm (legEquivFin X Y z.1)))ᘁ) = _
    rw [Equiv.symm_apply_apply]
  refine (congrArg tensorList key).trans ?_
  cases top
  · exact tensorList_legList_false
  · exact tensorList_legList_true

variable {X Y}

/-- **The drawing of a coupon as a diagram**: the legs, as ribbons, and the square. -/
def couponDrawing (f : obj X ⟶ obj Y) : Diagram (boundary X) (boundary Y) where
  graph := couponGraph X Y
  colouring :=
    { ribbon := fun r => legCol ((legEquivFin X Y).symm r)
      coupon := fun c => eqToHom (couponGraph_baseColour X Y c false) ≫
        ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) ≫ eqToHom (couponGraph_baseColour X Y c true).symm }
  strand r := legCurve ((legEquivFin X Y).symm r)
  framing _ _ := (1, 0, 0)
  plaque _ := square
  boundary_covered := by
    intro top a ha
    obtain ⟨⟨p, e⟩, -, hlegs, hpt⟩ := (couponAssembly X Y f).boundary_covered top a ha
    refine ⟨(legEquivFin X Y p, e),
      ⟨rfl, fun c top' hm => hlegs () top' ((mem_couponGraph_legs X Y).1 hm)⟩, ?_⟩
    show legCurve ((legEquivFin X Y).symm (legEquivFin X Y p)) (level e) = _
    rw [Equiv.symm_apply_apply]
    exact hpt
  plaque_upward _ q hq := (couponAssembly X Y f).plaque_upward () q hq
  strand_contDiff _ := (couponAssembly X Y f).curve_contDiff _
  framing_contDiff _ := contDiff_const
  plaque_contDiff _ := (couponAssembly X Y f).plaque_contDiff ()
  framing_independent r s hs := (couponAssembly X Y f).independent _ s hs
  plaque_immersion _ q hq := (couponAssembly X Y f).plaque_immersion () q hq
  annular_periodic _ hr := by simp [couponGraph] at hr
  strand_injective r r' s s' hs hs' h := by
    rcases (couponAssembly X Y f).curve_injective _ _ s s' hs hs' h with
      ⟨h1, h2⟩ | ⟨_, _, -, -, h1, h2⟩
    · exact ⟨(legEquivFin X Y).symm.injective h1, Or.inl h2⟩
    · exact absurd h1 h2
  plaque_injective c c' q q' hq hq' h :=
    ⟨Subsingleton.elim (α := Fin 1) c c',
      ((couponAssembly X Y f).plaque_injective () () q q' hq hq' h).2⟩
  strand_plaque r c s q hs hq h := by
    obtain ⟨e, top, hm, h1, h2⟩ := (couponAssembly X Y f).curve_plaque _ () s q hs hq h
    refine ⟨e, top, ?_, h1, h2⟩
    rw [← (legEquivFin X Y).apply_symm_apply r]
    exact (mem_couponGraph_legs X Y).2 hm
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := (couponAssembly X Y f).legs_attached () top
    refine ⟨xs, h1, h2, ?_⟩
    show List.Forall₂ _ ((legList X Y top).map fun z => (legEquivFin X Y z.1, z.2)) xs
    refine List.forall₂_map_left_iff.2 ?_
    exact h3.imp fun z x h => by
      show IsLegAt (legCurve ((legEquivFin X Y).symm (legEquivFin X Y z.1))) _ _ z.2 top x
      rw [Equiv.symm_apply_apply]
      exact h
  strand_mem_openCube r s hs h := by
    refine (couponAssembly X Y f).curve_mem_openCube _ s hs fun e _ hl => h e ⟨rfl, ?_⟩
    intro c top hm
    rw [← (legEquivFin X Y).apply_symm_apply r] at hm
    exact hl () top ((mem_couponGraph_legs X Y).1 hm)
  plaque_mem_openCube _ q hq := (couponAssembly X Y f).plaque_mem_openCube () q hq
  free_end b hb := by
    obtain ⟨r, e⟩ := b
    obtain ⟨top, a, ha, hc, hd, hv⟩ := (couponAssembly X Y f).outer_end
      ((legEquivFin X Y).symm r, e) rfl fun c top hm => hb.2 (0 : Fin 1) top (by
        rw [← (legEquivFin X Y).apply_symm_apply r]
        exact (mem_couponGraph_legs X Y).2 hm)
    exact ⟨top, a, ha, hc, hd, hv⟩

/-- **The figure of the drawing of a coupon.** -/
theorem figure_couponDrawing (f : obj X ⟶ obj Y) :
    (couponDrawing f).figure = (RibbonDiagramB.coupon X Y f).figure := by
  refine Prod.ext ?_ ?_
  · ext w
    show (∃ r : Fin ((ends X).length + (ends Y).length), ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ),
        ∃ b > (0 : ℝ), ∃ c : ℝ, w = (legCurve ((legEquivFin X Y).symm r) s,
          (a * outward (legDir ((legEquivFin X Y).symm r))) •
            deriv (legCurve ((legEquivFin X Y).symm r)) s,
          b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • deriv (legCurve ((legEquivFin X Y).symm r)) s,
          legCol ((legEquivFin X Y).symm r))) ↔
      w ∈ ((⨆ z ∈ (places X).zip (ends X), legFigure false z.1 z.2).1 ∪
        (⨆ z ∈ (places Y).zip (ends Y), legFigure true z.1 z.2).1) ∪ ∅
    rw [union_empty, mem_union, mem_iSup_legFigure_iff, mem_iSup_legFigure_iff]
    refine Iff.trans ((legEquivFin X Y).symm.exists_congr_left) ?_
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply, Sum.exists]
    rfl
  · show (range fun c : Fin 1 => (unitSquare.domRestrict square,
        Arrow.mk (eqToHom (couponGraph_baseColour X Y c false) ≫
          ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) ≫
            eqToHom (couponGraph_baseColour X Y c true).symm))) =
      ((⨆ z ∈ (places X).zip (ends X), legFigure false z.1 z.2).2 ∪
        (⨆ z ∈ (places Y).zip (ends Y), legFigure true z.1 z.2).2) ∪
        {(unitSquare.domRestrict square, Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv))}
    rw [iSup_legFigure_snd, iSup_legFigure_snd, union_empty, empty_union]
    have : Nonempty (Fin 1) := ⟨0⟩
    refine (congrArg range ?_).trans (range_const (ι := Fin 1))
    funext c
    exact Prod.ext rfl (Assembly.arrow_mk_eqToHom _ _ _)

end RibbonDiagramB

end
