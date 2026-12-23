/-
Stacking and juxtaposition of families of ribbon diagrams inside the tubes of paths of block
configurations (Cooke, Excision of skein categories and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.TubeIsotopy
import Canon.Lemmas.RibbonGraph.Paths
import Canon.Lemmas.RibbonGraph.Stacking
import Canon.Lemmas.RibbonGraph.StackLaws

/-!
# Calculus of diagrams inside tubes

A finite family of diagrams, each carried along the path of one block of a path of block
configurations, forms one diagram, whose isomorphism class depends only on the classes of the
diagrams and on the homotopy class of the path. This file relates this construction to stacking
and to juxtaposition.

## Main results

* `RibbonGraphB.Diagram.IsStack.figure_tubes`: the stack of two families inside tubes is the
  family of the stacks inside the tubes of the concatenated path.
* `RibbonGraphB.isomorphic_tubes`: isomorphic families along homotopic paths give isomorphic
  diagrams.
* `RibbonGraphB.Diagram.IsTensor.isomorphic_congr`, `RibbonGraphB.Diagram.IsTensor.isVertical`,
  `RibbonGraphB.Diagram.IsTensor.isStack`: juxtaposition respects isomorphism, takes vertical
  ribbons to vertical ribbons and commutes with stacking.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-! ### Figures -/

/-- The image of the union of two figures under a map of space is the union of the images. -/
theorem Figure.map_sup (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T U : Figure C) :
    (T ⊔ U).map f = T.map f ⊔ U.map f :=
  Prod.ext (image_union _ _ _) (image_union _ _ _)

namespace Block

/-- The map of space given by a path of blocks after the map given by another is the map given
by the path of the composite blocks. -/
theorem tube_comp_tube (P Q : ℝ → Block) :
    tube P ∘ tube Q = tube fun t => (P t).comp (Q t) := by
  funext p
  simp only [Function.comp_apply, tube, app_comp]

/-- The map of space given by a path of blocks after a retraction of the cube onto a half is
the retraction after the map given by the path run at half speed. -/
theorem tube_comp_squeeze (R : ℝ → Block) (top : Bool) :
    tube R ∘ squeeze top = squeeze top ∘ tube fun t => R ((level top + t) / 2) := by
  funext p
  simp only [Function.comp_apply, tube, squeeze]

end Block

/-- The image, under the map of space given by a path of blocks, of the image of a figure under
the map given by another path is the image under the map given by the composite blocks. -/
theorem Figure.map_tube_tube {P Q : ℝ → Block} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (T : Figure C) :
    (T.map (Block.tube Q)).map (Block.tube P) = T.map (Block.tube fun t => (P t).comp (Q t)) := by
  rw [Figure.map_map ((Block.contDiff_tube hQ).differentiable (by simp))
    ((Block.contDiff_tube hP).differentiable (by simp)), Block.tube_comp_tube]

/-- Moving a figure by a fixed block at all heights commutes with retracting it onto a half of
the cube. -/
theorem Figure.map_tube_const_squeeze (m : Block) (top : Bool) (T : Figure C) :
    (T.map (squeeze top)).map (Block.tube fun _ => m) =
      (T.map (Block.tube fun _ => m)).map (squeeze top) := by
  have d1 : Differentiable ℝ (squeeze top) := (contDiff_squeeze top).differentiable (by simp)
  have d2 : Differentiable ℝ (Block.tube fun _ => m) :=
    (Block.contDiff_tube_const m).differentiable (by simp)
  rw [Figure.map_map d1 d2, Figure.map_map d2 d1, Block.tube_comp_squeeze]

variable [MonoidalCategory C] [RightRigidCategory C]

/-- A diagram is the stack of two diagrams exactly when its figure is the union of their
figures retracted onto the two halves of the cube. -/
theorem Diagram.isStack_iff {A B D : Boundary C} {F : Diagram A B} {G : Diagram B D}
    {H : Diagram A D} :
    F.IsStack G H ↔ H.figure = F.figure.map (squeeze false) ⊔ G.figure.map (squeeze true) :=
  ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

/-- A diagram carried along a path of blocks and then retracted onto a half of the cube is the
diagram retracted and then carried along any path which, at the heights of that half, runs
along the first path at double speed. -/
theorem Diagram.figure_map_tube_map_squeeze {A B : Boundary C} (F : Diagram A B)
    {P R : ℝ → Block} (hR : ContDiff ℝ ∞ R) (top : Bool) {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ t ∈ Ioo (-δ) (1 + δ), R ((level top + t) / 2) = P t) :
    (F.figure.map (Block.tube P)).map (squeeze top) =
      (F.figure.map (squeeze top)).map (Block.tube R) := by
  have hR' : ContDiff ℝ ∞ fun t : ℝ => R ((level top + t) / 2) :=
    hR.comp ((contDiff_const.add contDiff_id).div_const 2)
  have d1 : Differentiable ℝ (squeeze top) := (contDiff_squeeze top).differentiable (by simp)
  have d2 : Differentiable ℝ (Block.tube R) := (Block.contDiff_tube hR).differentiable (by simp)
  have d3 : Differentiable ℝ (Block.tube fun t => R ((level top + t) / 2)) :=
    (Block.contDiff_tube hR').differentiable (by simp)
  rw [Figure.map_map d1 d2, Block.tube_comp_squeeze, ← Figure.map_map d3 d1]
  congr 1
  have key : ∀ q ∈ F.support,
      Block.tube P =ᶠ[𝓝 q] Block.tube fun t => R ((level top + t) / 2) := by
    intro q hq
    have hq' := (F.mem_openSquare_and_mem_Icc_of_mem_support hq).2
    have ho : IsOpen {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioo (-δ) (1 + δ)} :=
      isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)
    filter_upwards [ho.mem_nhds (show q.2.2 ∈ Ioo (-δ) (1 + δ) from
      ⟨by linarith [hq'.1], by linarith [hq'.2]⟩)] with p hp
    simp only [Block.tube, h p.2.2 hp]
  exact Figure.map_congr (fun z hz => key _ (F.fst_mem_support_of_mem_figure hz))
    (fun w hw q => (key _ (F.apply_mem_support_of_mem_figure hw q)).eq_of_nhds)

/-! ### Stacks of diagrams inside tubes -/

/-- **Stacking inside tubes.** Let two families of diagrams be carried along two paths of block
configurations, the second path starting where the first ends. The stack of the two diagrams
that they form consists of the stacks of the members of the two families, carried along the
concatenation of the two paths. -/
theorem Diagram.IsStack.figure_tubes {κ : Type} [Fintype κ] {A B E : κ → Boundary C}
    {D : ∀ j, Diagram (A j) (B j)} {D' : ∀ j, Diagram (B j) (E j)}
    {S : ∀ j, Diagram (A j) (E j)} (hS : ∀ j, (D j).IsStack (D' j) (S j))
    {P Q : ℝ → κ → Block} (hP : Block.IsPath P) (hQ : Block.IsPath Q) (h : P 1 = Q 0)
    {X Y Z : Boundary C} {T₁ : Diagram X Y} {T₂ : Diagram Y Z} {T : Diagram X Z}
    (h₁ : T₁.figure = ⨆ j, (D j).figure.map (Block.tube fun t => P t j))
    (h₂ : T₂.figure = ⨆ j, (D' j).figure.map (Block.tube fun t => Q t j))
    (hT : T₁.IsStack T₂ T) :
    T.figure = ⨆ j, (S j).figure.map (Block.tube fun t => Block.concat P Q t j) := by
  obtain ⟨δ₁, hδ₁, -, hP1⟩ := hP.const_near
  obtain ⟨δ₂, hδ₂, hQ0, -⟩ := hQ.const_near
  have hc : ∀ j, ContDiff ℝ ∞ fun t => Block.concat P Q t j :=
    fun j => contDiff_pi.1 (hP.concat hQ h).contDiff j
  rw [Diagram.isStack_iff.1 hT, h₁, h₂, Figure.map_iSup, Figure.map_iSup, ← iSup_sup_eq]
  refine iSup_congr fun j => ?_
  rw [Diagram.isStack_iff.1 (hS j), Figure.map_sup]
  congr 1
  · refine (D j).figure_map_tube_map_squeeze (hc j) false hδ₂ fun t ht => ?_
    have e2 : (level false + t) / 2 = t / 2 := by simp [level]
    have e : Q (2 * (t / 2) - 1) = Q 0 := hQ0 _ (by linarith [ht.2])
    have e3 : 2 * (t / 2) = t := by ring
    rw [e2]
    show (P (2 * (t / 2)) + Q (2 * (t / 2) - 1) - Q 0) j = P t j
    rw [e, add_sub_cancel_right, e3]
  · refine (D' j).figure_map_tube_map_squeeze (hc j) true hδ₁ fun t ht => ?_
    have e2 : (level true + t) / 2 = (1 + t) / 2 := by simp [level]
    have e : P (2 * ((1 + t) / 2)) = Q 0 := by
      rw [← h]
      exact hP1 _ (by linarith [ht.1])
    have e3 : 2 * ((1 + t) / 2) - 1 = t := by ring
    rw [e2]
    show (P (2 * ((1 + t) / 2)) + Q (2 * ((1 + t) / 2) - 1) - Q 0) j = Q t j
    rw [e, add_sub_cancel_left, e3]

/-- **Diagrams inside tubes, up to isomorphism.** Two diagrams formed by families of diagrams
inside the tubes of two paths of block configurations are isomorphic when the members of the two
families are isomorphic and the two paths are homotopic. -/
theorem isomorphic_tubes {κ : Type} [Fintype κ] {A B : κ → Boundary C}
    {D D' : ∀ j, Diagram (A j) (B j)} (hD : ∀ j, (D j).Isomorphic (D' j))
    {P P' : ℝ → κ → Block} (hP : Block.IsPath P) (hPP' : Block.Homotopic P P')
    {X Y : Boundary C} (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (B j).pts) {E E' : Diagram X Y}
    (hE : E.figure = ⨆ j, (D j).figure.map (Block.tube fun t => P t j))
    (hE' : E'.figure = ⨆ j, (D' j).figure.map (Block.tube fun t => P' t j)) :
    E.Isomorphic E' := by
  obtain ⟨M, hM⟩ := exists_diagram_tubes D' hP X Y hX hY
  exact Relation.EqvGen.trans _ _ _ (isomorphic_tubes_congr D D' hD hP hX hY E M hE hM)
    (isomorphic_of_homotopic_tubes D' hP hPP' hX hY M E' hM hE')

/-! ### Vertical ribbons inside tubes -/

/-- Along the constant path at a block, the world line of a point of the square is vertical. -/
theorem Block.deriv_tube_const_height (m : Block) (x y t : ℝ) :
    deriv (fun s => Block.tube (fun _ => m) (x, y, s)) t = (0, 0, 1) := by
  have h : HasDerivAt (fun s : ℝ => Block.tube (fun _ => m) (x, y, s)) ((0 : ℝ), (0 : ℝ), (1 : ℝ))
      t := by
    simp only [Block.tube]
    exact (hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))
  exact h.deriv

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure of vertical ribbons over an object whose points are the points of a family of
objects, each moved by a block, is the union of the figures of vertical ribbons over the
objects of the family, each moved by its block at all heights. -/
theorem Boundary.cylinder_eq_iSup {κ : Type*} (A : κ → Boundary C) (c : κ → Block)
    {X : Boundary C} (hX : X.pts = ⋃ j, Boundary.movePt (c j) '' (A j).pts) :
    X.cylinder = ⨆ j, (A j).tubeFigure fun _ => c j := by
  have key : ∀ (m : Block) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (t x y w : ℝ),
      ((((Boundary.movePt m a).1.1, (Boundary.movePt m a).1.2, t),
        ((0 : ℝ), (0 : ℝ), x * outward (Boundary.movePt m a).2.2.2),
        (y * (Boundary.movePt m a).2.1.1, y * (Boundary.movePt m a).2.1.2, w),
        (Boundary.movePt m a).2.2.1) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =
      (Block.tube (fun _ => m) (a.1.1, a.1.2, t),
        (x * outward a.2.2.2) • deriv (fun s => Block.tube (fun _ => m) (a.1.1, a.1.2, s)) t,
        y • ((m.lin a.2.1).1, (m.lin a.2.1).2, (0 : ℝ)) +
          w • deriv (fun s => Block.tube (fun _ => m) (a.1.1, a.1.2, s)) t, a.2.2.1) := by
    intro m a t x y w
    rw [Block.deriv_tube_const_height]
    simp [Boundary.movePt, Block.tube]
  refine Prod.ext ?_ ?_
  · ext z
    rw [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion]
    simp only [Boundary.mem_tubeFigure_fst _ contDiff_const]
    constructor
    · rintro ⟨a', ha', t, ht, x, hx, y, hy, w, rfl⟩
      rw [hX, mem_iUnion] at ha'
      obtain ⟨j, a, ha, rfl⟩ := ha'
      exact ⟨j, a, ha, t, ht, x, hx, y, hy, w, key (c j) a t x y w⟩
    · rintro ⟨j, a, ha, t, ht, x, hx, y, hy, w, rfl⟩
      exact ⟨Boundary.movePt (c j) a, by rw [hX]; exact mem_iUnion.2 ⟨j, a, ha, rfl⟩,
        t, ht, x, hx, y, hy, w, (key (c j) a t x y w).symm⟩
  · rw [Prod.snd_iSup]
    simp [Boundary.tubeFigure_snd, Boundary.cylinder]

/-- A family of diagrams of vertical ribbons inside the tubes of a constant path of block
configurations forms a diagram of vertical ribbons. -/
theorem Diagram.isVertical_of_tubes_const {κ : Type*} {A : κ → Boundary C}
    {D : ∀ j, Diagram (A j) (A j)} (hD : ∀ j, (D j).IsVertical) (c : κ → Block)
    {X : Boundary C} (hX : X.pts = ⋃ j, Boundary.movePt (c j) '' (A j).pts) {E : Diagram X X}
    (hE : E.figure = ⨆ j, (D j).figure.map (Block.tube fun _ => c j)) : E.IsVertical := by
  show E.figure = X.cylinder
  rw [hE, Boundary.cylinder_eq_iSup A c hX]
  refine iSup_congr fun j => ?_
  rw [show (D j).figure = (A j).cylinder from hD j]
  rfl

/-! ### Juxtaposition -/

/-- The two halves of the square in the second coordinate form a block configuration. -/
theorem Block.isConfig_halves : Block.IsConfig ![Block.lHalf, Block.rHalf] := by
  have hy : Block.YBelow Block.lHalf Block.rHalf := by
    norm_num [Block.YBelow, Block.lHalf, Block.rHalf, Block.rect]
  refine Block.isConfig_of_isRect (fun j => ?_) (fun i j hij => ?_)
  · fin_cases j
    · exact Block.isRect_lHalf
    · exact Block.isRect_rHalf
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨0, hy⟩
    · exact ⟨1, hy⟩
    · exact absurd rfl hij

/-- The constant path at the two halves of the square is a path of block configurations. -/
theorem Block.isPath_halves : Block.IsPath fun _ : ℝ => ![Block.lHalf, Block.rHalf] :=
  Block.isPath_const Block.isConfig_halves

/-- The family of two diagrams. -/
def Diagram.pair {A B A' B' : Boundary C} (F : Diagram A B) (G : Diagram A' B') :
    ∀ j : Fin 2, Diagram (![A, A'] j) (![B, B'] j)
  | 0 => F
  | 1 => G

/-- A diagram is the juxtaposition of two diagrams exactly when it is formed by the family of
the two inside the tubes of the constant path at the two halves of the square. -/
theorem Diagram.isTensor_iff {A B A' B' : Boundary C} {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram (A.tensor A') (B.tensor B')} :
    F.IsTensor G H ↔ H.figure = ⨆ j, (Diagram.pair F G j).figure.map
      (Block.tube fun _ => ![Block.lHalf, Block.rHalf] j) := by
  rw [iSup_fin_two]
  rfl

/-- Juxtapositions of isomorphic diagrams are isomorphic. -/
theorem Diagram.IsTensor.isomorphic_congr {A B A' B' : Boundary C} {F F' : Diagram A B}
    {G G' : Diagram A' B'} (hF : F.Isomorphic F') (hG : G.Isomorphic G')
    {H H' : Diagram (A.tensor A') (B.tensor B')} (h : F.IsTensor G H) (h' : F'.IsTensor G' H') :
    H.Isomorphic H' := by
  refine isomorphic_tubes_congr (Diagram.pair F G) (Diagram.pair F' G') (fun j => ?_)
    Block.isPath_halves (Boundary.tensor_pts_eq_iUnion A A') (Boundary.tensor_pts_eq_iUnion B B')
    H H' (Diagram.isTensor_iff.1 h) (Diagram.isTensor_iff.1 h')
  fin_cases j
  · exact hF
  · exact hG

/-- The juxtaposition of two diagrams of vertical ribbons is a diagram of vertical ribbons. -/
theorem Diagram.IsTensor.isVertical {A A' : Boundary C} {E : Diagram A A} {E' : Diagram A' A'}
    (hE : E.IsVertical) (hE' : E'.IsVertical) {H : Diagram (A.tensor A') (A.tensor A')}
    (h : E.IsTensor E' H) : H.IsVertical := by
  refine Diagram.isVertical_of_tubes_const (D := Diagram.pair E E') (fun j => ?_)
    ![Block.lHalf, Block.rHalf] (Boundary.tensor_pts_eq_iUnion A A') (Diagram.isTensor_iff.1 h)
  fin_cases j
  · exact hE
  · exact hE'

/-- Juxtaposition commutes with stacking: the juxtaposition of two stacks is the stack of the
juxtapositions. -/
theorem Diagram.IsTensor.isStack {A₁ B₁ D₁ A₂ B₂ D₂ : Boundary C} {F₁ : Diagram A₁ B₁}
    {G₁ : Diagram B₁ D₁} {S₁ : Diagram A₁ D₁} {F₂ : Diagram A₂ B₂} {G₂ : Diagram B₂ D₂}
    {S₂ : Diagram A₂ D₂} (h₁ : F₁.IsStack G₁ S₁) (h₂ : F₂.IsStack G₂ S₂)
    {TF : Diagram (A₁.tensor A₂) (B₁.tensor B₂)} {TG : Diagram (B₁.tensor B₂) (D₁.tensor D₂)}
    {TS : Diagram (A₁.tensor A₂) (D₁.tensor D₂)} (hF : F₁.IsTensor F₂ TF)
    (hG : G₁.IsTensor G₂ TG) (hS : S₁.IsTensor S₂ TS) : TF.IsStack TG TS := by
  rw [Diagram.isStack_iff]
  have hF' : TF.figure = _ := hF
  have hG' : TG.figure = _ := hG
  have hS' : TS.figure = _ := hS
  rw [hS', hF', hG', Diagram.isStack_iff.1 h₁, Diagram.isStack_iff.1 h₂]
  simp only [Figure.map_sup, Figure.map_tube_const_squeeze]
  exact sup_sup_sup_comm _ _ _ _

end RibbonGraphB

end
