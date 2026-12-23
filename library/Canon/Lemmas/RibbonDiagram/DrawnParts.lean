import Canon.Lemmas.RibbonDiagram.CouponArrows
import Canon.Lemmas.RibbonDiagram.ZeroColour
import Canon.Lemmas.RibbonGraph.Eval.Drawing.CouponDrawing
import Canon.Lemmas.RibbonGraph.ColouredLegs

/-!
# The edges and coupons of a drawn expression

An expression in elementary graphs is drawn in the cube. The drawing has the colours of the
expression, and its coupons are those of the expression, with their rows of signed colours at the
bottom and at the top.

## Main definitions

* `RibbonGraphB.Diagram.couponRow`: the edges at a coupon, with the colour of the coupon.
* `RibbonDiagramB.couponRows`: the rows and the colours of the coupons of an expression.

## Main results

* `RibbonDiagramB.couponRow_mem_couponRows`: the coupons of a drawing are those of the expression.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe v u

noncomputable section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace RibbonGraphB.Diagram

variable {A B A' B' : Boundary C} {D : Diagram A B} {D' : Diagram A' B'}

/-- The colours of the edges at a base of a coupon, with `true` for those that are directed upwards
there, in order. -/
def legRow (D : Diagram A B) (c : Fin D.graph.coupons) (top : Bool) : List (C × Bool) :=
  (D.graph.legs c top).map fun b => (D.colouring.ribbon b.1, D.graph.upward b !top)

/-- The edges at the bottom and at the top of a coupon, and the colour of the coupon. -/
def couponRow (D : Diagram A B) (c : Fin D.graph.coupons) :
    List (C × Bool) × List (C × Bool) × Arrow C :=
  (D.legRow c false, D.legRow c true, Arrow.mk (D.colouring.coupon c))

/-- If a part of a diagram is the image of a diagram and the rest lies apart, then a coupon of the
one that is carried onto a coupon of the other has the same edges and the same colour. -/
theorem couponRow_eq_of_map {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : Differentiable ℝ h)
    (hinj : Function.Injective h) {T : Figure C} (hD : D'.figure = D.figure.map h ⊔ T)
    (hT : ∀ z ∈ T.1, ∀ p ∈ openCube, h p ≠ z.1) {c : Fin D.graph.coupons}
    {c' : Fin D'.graph.coupons}
    (hc : (h ∘ unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) =
      (unitSquare.domRestrict (D'.plaque c'), Arrow.mk (D'.colouring.coupon c'))) :
    D'.couponRow c' = D.couponRow c := by
  have key := map_legs_eq_of_image_near (g := id) hh
    (fun q hq => (congrFun (congrArg Prod.fst hc) ⟨q, hq⟩).symm)
    (fun q hq => D.plaque_mem_openCube c q hq) hinj.injOn (by
      rw [hD]
      ext z
      constructor
      · rintro ⟨⟨z, hz, rfl⟩ | hz, p, hp, hpz⟩
        exacts [⟨z, ⟨hz, hinj hpz ▸ hp⟩, rfl⟩, (hT z hz p hp hpz).elim]
      · rintro ⟨z, ⟨hz, hp⟩, rfl⟩
        exact ⟨.inl ⟨z, hz, rfl⟩, z.1, hp, rfl⟩)
  exact Prod.ext (key false) (Prod.ext (key true) (congrArg Prod.snd hc).symm)

/-- If a part of a diagram is the image of a diagram and the rest lies apart, then the coupons of
that part are those of the diagram. -/
theorem exists_couponRow_eq {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : Differentiable ℝ h)
    (hinj : Function.Injective h) {T : Figure C} (hD : D'.figure = D.figure.map h ⊔ T)
    (hT : ∀ z ∈ T.1, ∀ p ∈ openCube, h p ≠ z.1) {c' : Fin D'.graph.coupons}
    (hc : (unitSquare.domRestrict (D'.plaque c'), Arrow.mk (D'.colouring.coupon c')) ∈
      (D.figure.map h).2) : ∃ c, D'.couponRow c' = D.couponRow c := by
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hc
  exact ⟨c, couponRow_eq_of_map hh hinj hD hT hc⟩

/-- If a part of a diagram is the image of a diagram and the rest lies apart, then the coupons of
the diagram are coupons of that part. -/
theorem exists_couponRow_eq_of_map {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : Differentiable ℝ h)
    (hinj : Function.Injective h) {T : Figure C} (hD : D'.figure = D.figure.map h ⊔ T)
    (hT : ∀ z ∈ T.1, ∀ p ∈ openCube, h p ≠ z.1) (c : Fin D.graph.coupons) :
    ∃ c', D'.couponRow c' = D.couponRow c := by
  have hc : (h ∘ unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) ∈
      D'.figure.2 := hD ▸ .inl ⟨_, ⟨c, rfl⟩, rfl⟩
  obtain ⟨c', hc'⟩ := hc
  exact ⟨c', couponRow_eq_of_map hh hinj hD hT hc'.symm⟩

end RibbonGraphB.Diagram

namespace RibbonDiagramB

/-- The rows of signed colours at the bottom and at the top of the coupons of an expression, and
the colours of the coupons in its drawing. -/
def couponRows : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y →
    Set (List (C × Bool) × List (C × Bool) × Arrow C)
  | _, _, .comp f g => couponRows f ∪ couponRows g
  | _, _, .tensor f g => couponRows f ∪ couponRows g
  | X, Y, .coupon _ _ f => {(ends X, ends Y, Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv))}
  | _, _, _ => ∅

/-- The rows at the coupon of the drawing of a coupon. -/
theorem legRow_couponDrawing {X Y : FreeMonoidalCategory (C × Bool)} (f : obj X ⟶ obj Y)
    (c : Fin (couponDrawing f).graph.coupons) (top : Bool) :
    (couponDrawing f).legRow c top = if top then ends Y else ends X := by
  have h : (couponDrawing f).legRow c top = (legList X Y top).map fun z =>
      (legCol z.1, (z.2 == legDir z.1) == !top) := by
    refine List.map_map.trans (List.map_congr_left fun z _ => ?_)
    show (legCol ((legEquivFin X Y).symm (legEquivFin X Y z.1)),
      (z.2 == legDir ((legEquivFin X Y).symm (legEquivFin X Y z.1))) == !top) = _
    rw [Equiv.symm_apply_apply]
  have hb : ∀ (b : Bool) (a : C × Bool), (a.1, ((!b) == a.2) == !b) = a := by
    rintro (_ | _) ⟨V, _ | _⟩ <;> rfl
  rw [h]
  cases top
  · simp only [legList, Bool.false_eq_true, if_false, List.map_ofFn]
    refine (congrArg List.ofFn (funext fun j => ?_)).trans List.ofFn_getElem
    exact hb false (rowEnd X j)
  · simp only [legList, if_true, List.map_ofFn]
    refine (congrArg List.ofFn (funext fun j => ?_)).trans List.ofFn_getElem
    exact hb true (rowEnd Y j)

/-- The two halves of a stack lie apart. -/
theorem squeeze_ne {A B : Boundary C} (D : Diagram A B) (b : Bool) :
    ∀ z ∈ (D.figure.map (squeeze !b)).1, ∀ p ∈ openCube, squeeze b p ≠ z.1 := by
  rintro _ ⟨z, hz, rfl⟩ p hp e
  obtain ⟨h1, h2⟩ := (D.mem_openSquare_and_mem_Icc_of_mem_support
    (D.fst_mem_support_of_mem_figure hz)).2
  have h3 : (level b + p.2.2) / 2 = (level (!b) + z.1.2.2) / 2 := congrArg (fun p => p.2.2) e
  obtain ⟨-, h4, h5⟩ := hp
  cases b <;> simp [level] at h3 <;> linarith

/-- The two halves of a juxtaposition lie apart. -/
theorem tube_ne {A B : Boundary C} (D : Diagram A B) (b : Bool) :
    ∀ z ∈ (D.figure.map (Block.tube fun _ => if b then Block.lHalf else Block.rHalf)).1,
      ∀ p ∈ openCube, Block.tube (fun _ => if b then Block.rHalf else Block.lHalf) p ≠ z.1 := by
  rintro _ ⟨z, hz, rfl⟩ p hp e
  obtain ⟨-, h1, h2⟩ := (D.mem_openSquare_and_mem_Icc_of_mem_support
    (D.fst_mem_support_of_mem_figure hz)).1
  have h3 := congrArg (fun p => p.2.1) e
  obtain ⟨⟨-, h4, h5⟩, -⟩ := hp
  cases b <;>
    simp [Block.tube, Block.app, Block.lHalf, Block.rHalf, Block.rect] at h3 h1 h2 h4 h5 <;>
    linarith

/-- **The coupons of a drawing** are the coupons of the expression. -/
theorem couponRow_mem_couponRows {X Y : FreeMonoidalCategory (C × Bool)}
    (T : RibbonDiagramB C X Y) {D : Diagram (boundary X) (boundary Y)}
    (h : D.figure = T.figure) (c : Fin D.graph.coupons) : D.couponRow c ∈ couponRows T := by
  have hs : ∀ b, Differentiable ℝ (squeeze b) := fun b =>
    (contDiff_squeeze b).differentiable (by simp)
  have hm : ∀ m : Block, Differentiable ℝ (Block.tube fun _ => m) := fun m =>
    (Block.contDiff_tube_const m).differentiable (by simp)
  have hc : (unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) ∈ T.figure.2 :=
    h ▸ ⟨c, rfl⟩
  induction T with
  | comp f g ihf ihg =>
    obtain ⟨E, hE⟩ := f.isDrawn
    obtain ⟨G, hG⟩ := g.isDrawn
    rw [figure, ← hE, ← hG] at h hc
    rcases hc with hc | hc
    · obtain ⟨c', hc'⟩ := Diagram.exists_couponRow_eq (hs false) (squeeze_injective false) h
        (squeeze_ne G false) hc
      exact .inl (hc' ▸ ihf hE c' (hE ▸ ⟨c', rfl⟩))
    · obtain ⟨c', hc'⟩ := Diagram.exists_couponRow_eq (hs true) (squeeze_injective true)
        (h.trans (sup_comm _ _)) (squeeze_ne E true) hc
      exact .inr (hc' ▸ ihg hG c' (hG ▸ ⟨c', rfl⟩))
  | tensor f g ihf ihg =>
    obtain ⟨E, hE⟩ := f.isDrawn
    obtain ⟨G, hG⟩ := g.isDrawn
    rw [figure, ← hE, ← hG] at h hc
    rcases hc with hc | hc
    · obtain ⟨c', hc'⟩ := Diagram.exists_couponRow_eq (hm Block.lHalf)
        (Block.tube_const_injective (by simp [Block.lHalf])) h (tube_ne G false) hc
      exact .inl (hc' ▸ ihf hE c' (hE ▸ ⟨c', rfl⟩))
    · obtain ⟨c', hc'⟩ := Diagram.exists_couponRow_eq (hm Block.rHalf)
        (Block.tube_const_injective (by simp [Block.rHalf])) (h.trans (sup_comm _ _))
        (tube_ne E true) hc
      exact .inr (hc' ▸ ihg hG c' (hG ▸ ⟨c', rfl⟩))
  | coupon X Y f =>
    rw [← figure_couponDrawing, ← Figure.map_id (couponDrawing f).figure] at h hc
    obtain ⟨c', hc'⟩ := Diagram.exists_couponRow_eq differentiable_id Function.injective_id
      (h.trans (sup_bot_eq _).symm) (fun _ h => (notMem_empty _ h).elim) hc
    rw [hc', Diagram.couponRow, legRow_couponDrawing, legRow_couponDrawing]
    exact congrArg (fun f => (ends X, ends Y, f)) (Assembly.arrow_mk_eqToHom _ _ _)
  | _ => exact ((arrows_figure _).le ⟨_, hc, rfl⟩).elim

/-- **The coupons of an expression** are the coupons of its drawing. -/
theorem exists_couponRow_eq_of_mem_couponRows {X Y : FreeMonoidalCategory (C × Bool)}
    (T : RibbonDiagramB C X Y) {D : Diagram (boundary X) (boundary Y)}
    (h : D.figure = T.figure) {x : List (C × Bool) × List (C × Bool) × Arrow C}
    (hx : x ∈ couponRows T) : ∃ c, D.couponRow c = x := by
  have hs : ∀ b, Differentiable ℝ (squeeze b) := fun b =>
    (contDiff_squeeze b).differentiable (by simp)
  have hm : ∀ m : Block, Differentiable ℝ (Block.tube fun _ => m) := fun m =>
    (Block.contDiff_tube_const m).differentiable (by simp)
  induction T with
  | comp f g ihf ihg =>
    obtain ⟨E, hE⟩ := f.isDrawn
    obtain ⟨G, hG⟩ := g.isDrawn
    rw [figure, ← hE, ← hG] at h
    rcases hx with hx | hx
    · obtain ⟨c, rfl⟩ := ihf hE hx
      exact Diagram.exists_couponRow_eq_of_map (hs false) (squeeze_injective false) h
        (squeeze_ne G false) c
    · obtain ⟨c, rfl⟩ := ihg hG hx
      exact Diagram.exists_couponRow_eq_of_map (hs true) (squeeze_injective true)
        (h.trans (sup_comm _ _)) (squeeze_ne E true) c
  | tensor f g ihf ihg =>
    obtain ⟨E, hE⟩ := f.isDrawn
    obtain ⟨G, hG⟩ := g.isDrawn
    rw [figure, ← hE, ← hG] at h
    rcases hx with hx | hx
    · obtain ⟨c, rfl⟩ := ihf hE hx
      exact Diagram.exists_couponRow_eq_of_map (hm Block.lHalf)
        (Block.tube_const_injective (by simp [Block.lHalf])) h (tube_ne G false) c
    · obtain ⟨c, rfl⟩ := ihg hG hx
      exact Diagram.exists_couponRow_eq_of_map (hm Block.rHalf)
        (Block.tube_const_injective (by simp [Block.rHalf])) (h.trans (sup_comm _ _))
        (tube_ne E true) c
  | coupon X Y f =>
    obtain ⟨c, -⟩ : (unitSquare.domRestrict square,
        Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)) ∈ D.figure.2 := h ▸ .inr rfl
    exact ⟨c, (couponRow_mem_couponRows (.coupon X Y f) h c).trans hx.symm⟩
  | _ => exact hx.elim

end RibbonDiagramB

end
