/-
Special ribbon graphs: the condition on the coupons does not depend on the diagram of a class,
the signs of the boundary points, and the coupons of some ribbon graphs.
-/
import Canon.RibbonGraph.Surface.Special
import Canon.Lemmas.ComplementaryLemmas.RibbonGraph.CouponDirections
import Canon.Lemmas.RibbonGraph.Surface.UnitDisc
import Canon.Lemmas.RibbonGraph.Dumbbell
import Canon.Lemmas.RibbonGraph.ForkLoop
import Canon.Lemmas.RibbonGraph.Theta
import Canon.Lemmas.RibbonGraph.Diagrams

/-!
# Special ribbon graphs

A special ribbon graph between two framed sets of points is a class of diagrams, between these
sets with their signs reversed, that has a diagram all of whose coupons are special. The
directions of the ribbons at the coupons are the same for isotopic diagrams, so then all the
diagrams of the class have special coupons only.

## Main results

* `RibbonGraphB.SurfaceDiagram.isSpecial_iff_of_ribbonIsotopic`: of two isotopic diagrams one is
  special exactly when the other is.
* `RibbonGraphB.SurfaceBoundary.neg_neg`: reversing the signs twice gives back a framed set of
  points.
* `RibbonGraphB.SurfaceDiagram.sign_eq_not_upward`: in a diagram between framed sets of points
  with reversed signs, a point is positive exactly when its ribbon is directed downwards.
* `RibbonGraphB.exists_specialRibbonGraph_iff`: the class of a diagram is a special ribbon
  graph exactly when the diagram is special.
* `RibbonGraphB.SpecialRibbonGraph.eq_iff_ribbonIsotopic`: two special ribbon graphs are equal
  exactly when their diagrams are isotopic.
* `RibbonGraphB.SurfaceDiagram.exists_neg`: every diagram over a surface is a diagram between
  framed sets of points with reversed signs.
* `RibbonGraphB.forkGraph_isSpecialCoupon_iff`, `RibbonGraphB.dumbbellGraph_isSpecialCoupon`,
  `RibbonGraphB.elementaryGraph_not_isSpecialCoupon`, `RibbonGraphB.thetaGraph_isSpecialCoupon_iff`,
  `RibbonGraphB.splitGraph_not_isSpecialCoupon`: the special coupons of five ribbon graphs.
* `RibbonGraphB.Diagram.figure_toSurface_ne_of_cylinder_isStack`: stacking vertical ribbons
  below a diagram with one coupon changes its figure.
* `RibbonGraphB.Colouring.eq_of_dot`: a ribbon graph has one colouring by the category with one
  object and one morphism.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace Published5
open scoped ContDiff Topology Manifold

universe v u

namespace RibbonGraphB

/-- All the coupons of a ribbon graph are special exactly when every pair of lists of
directions of the ribbons along the two bases of a coupon has `N` terms in all, which are all
`true` or all `false`, and one of the two lists is empty. -/
theorem forall_isSpecialCoupon_iff (Γ : RibbonGraphB) (N : ℕ) :
    (∀ c, Γ.IsSpecialCoupon N c) ↔
      (∀ w ∈ Γ.couponDirections, w.1.length + w.2.length = N ∧
        ((∀ f ∈ w.1 ++ w.2, f = true) ∨ ∀ f ∈ w.1 ++ w.2, f = false)) ∧
      ∀ w ∈ Γ.couponDirections, w.1 = [] ∨ w.2 = [] := by
  have h2 : (∀ w ∈ Γ.couponDirections, w.1 = [] ∨ w.2 = []) ↔
      ∀ c, Γ.legs c false = [] ∨ Γ.legs c true = [] := by
    rw [couponDirections, Set.forall_mem_range]
    simp
  rw [forall_mem_couponDirections_iff, h2, ← forall_and]
  refine forall_congr' fun c => ⟨?_, ?_⟩
  · rintro ⟨⟨side, hN, h0⟩, hd⟩
    cases side <;> simp_all
  · rintro ⟨⟨hN, hd⟩, h0 | h0⟩
    · exact ⟨⟨true, by simpa [h0] using hN, h0⟩, hd⟩
    · exact ⟨⟨false, by simpa [h0] using hN, h0⟩, hd⟩

/-- The coupon of the ribbon graph of a coupon with two ribbons below it is special exactly for
the number `2`: the two ribbons are directed into it. -/
theorem forkGraph_isSpecialCoupon_iff (N : ℕ) (c : Fin 1) :
    (forkGraph false).IsSpecialCoupon N c ↔ N = 2 := by
  have h : (forkGraph false).IsSpecialCoupon N c ↔ 2 = N := by
    simp [IsSpecialCoupon, Bool.forall_bool]
  exact h.trans eq_comm

/-- The coupons of the graph of two coupons joined by one ribbon are special for the number `1`. -/
theorem dumbbellGraph_isSpecialCoupon (ε : Bool) (c : Fin 2) :
    (dumbbellGraph ε).IsSpecialCoupon 1 c := by
  fin_cases c <;> cases ε <;> simp [IsSpecialCoupon, Bool.forall_bool]

/-- The coupon of the ribbon graph of a morphism is not special: one ribbon is directed into
it and one out of it. -/
theorem elementaryGraph_not_isSpecialCoupon (N : ℕ) (c : Fin 1) :
    ¬ elementaryGraph.IsSpecialCoupon N c := by
  simp [IsSpecialCoupon, Bool.forall_bool]

/-- The ribbon graph of one coupon with one ribbon below it and one above it, both directed
into the coupon. -/
abbrev splitGraph : RibbonGraphB :=
  { elementaryGraph with dir := ![true, false] }

/-- The coupon of `RibbonGraphB.splitGraph` is not special: although both of its ribbons are
directed into it, they sit on opposite bases. -/
theorem splitGraph_not_isSpecialCoupon (N : ℕ) (c : Fin 1) :
    ¬ splitGraph.IsSpecialCoupon N c := by
  simp [IsSpecialCoupon]

/-- The diagram of one coupon with a ribbon below it and a ribbon above it, both directed into
the coupon, coloured in the category with one object and one morphism. -/
noncomputable def Diagram.split :
    Diagram (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) Dot.pt.{0} true)
      (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) Dot.pt.{0} false) :=
  let D : Diagram.{0, 0} _ _ := Diagram.elementary (𝟙 Dot.pt.{0})
  { graph := splitGraph
    colouring := ⟨fun _ => Dot.pt, fun _ => PUnit.unit⟩
    strand := D.strand
    framing := D.framing
    plaque := D.plaque
    boundary_covered := fun top a ha => by
      obtain ⟨b, hb, h⟩ := D.boundary_covered top (a.1, a.2.1, Dot.pt, true) (by
        cases top <;> simp [Boundary.single] at ha ⊢ <;> simp [ha])
      exact ⟨b, hb, h⟩
    plaque_upward := D.plaque_upward
    strand_contDiff := D.strand_contDiff
    framing_contDiff := D.framing_contDiff
    plaque_contDiff := D.plaque_contDiff
    framing_independent := D.framing_independent
    plaque_immersion := D.plaque_immersion
    annular_periodic := D.annular_periodic
    strand_injective := D.strand_injective
    plaque_injective := D.plaque_injective
    strand_plaque := D.strand_plaque
    legs_attached := D.legs_attached
    strand_mem_openCube := D.strand_mem_openCube
    plaque_mem_openCube := D.plaque_mem_openCube
    free_end := fun b hb => by
      rcases (elementaryGraph_isFree_iff b).1 hb with rfl | rfl
      · exact ⟨false, ((1 / 2, 1 / 2), (1, 0), Dot.pt, true), rfl, rfl, rfl,
          isVerticalEnd_vsegment (1 / 2, 1 / 2) (1, 0) 0 (1 / 3) false false rfl⟩
      · exact ⟨true, ((1 / 2, 1 / 2), (1, 0), Dot.pt, false), rfl, rfl, rfl,
          isVerticalEnd_vsegment (1 / 2, 1 / 2) (1, 0) (2 / 3) 1 true true rfl⟩ }

/-- The two coupons of the theta graph are special exactly for the number `3` and when the
three ribbons have the same direction: then they are directed out of the one coupon and into
the other. -/
theorem thetaGraph_isSpecialCoupon_iff (ε : Fin 3 → Bool) (N : ℕ) :
    (∀ c, (thetaGraph ε).IsSpecialCoupon N c) ↔ N = 3 ∧ ε 0 = ε 1 ∧ ε 1 = ε 2 := by
  have h : (∀ c, (thetaGraph ε).IsSpecialCoupon N c) ↔ 3 = N ∧ ε 0 = ε 1 ∧ ε 1 = ε 2 := by
    rw [Fin.forall_fin_two]
    cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;>
      simp [IsSpecialCoupon, Bool.forall_bool, h0, h1, h2]
  exact h.trans (and_congr_left' eq_comm)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {N : ℕ}

/-- Of two isotopic diagrams over a surface one is special exactly when the other is. -/
theorem SurfaceDiagram.isSpecial_iff_of_ribbonIsotopic {T T' : SurfaceDiagram U A B}
    (h : RibbonIsotopic T T') (N : ℕ) : T.IsSpecial N ↔ T'.IsSpecial N := by
  unfold SurfaceDiagram.IsSpecial
  rw [forall_isSpecialCoupon_iff, forall_isSpecialCoupon_iff,
    ComplementaryLemmas.couponDirections_eq_of_ribbonIsotopic h]

/-- Two diagrams over a surface have the same class exactly when they are isotopic. -/
theorem SurfaceDiagram.isotopyClass_eq_iff {T T' : SurfaceDiagram U A B} :
    T.isotopyClass = T'.isotopyClass ↔ RibbonIsotopic T T' :=
  ⟨fun h => (Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩

/-- A diagram without coupons is special for every number. -/
theorem SurfaceDiagram.isSpecial_of_coupons_eq_zero {T : SurfaceDiagram U A B}
    (h : T.graph.coupons = 0) (N : ℕ) : T.IsSpecial N :=
  fun c => (Fin.cast h c).elim0

/-! ### Signs -/

section Neg

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M]

/-- A point lies in a framed set of points with reversed signs exactly when the point with the
other sign lies in the framed set of points. -/
theorem SurfaceBoundary.mem_neg_iff {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool} :
    a ∈ A.neg.pts ↔ (a.1, a.2.1, !a.2.2) ∈ A.pts := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa using hb
  · intro h
    exact ⟨_, h, by simp⟩

/-- Reversing the signs of a framed set of points twice gives it back. -/
theorem SurfaceBoundary.neg_neg (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) : A.neg.neg = A :=
  SurfaceBoundary.ext_pts (Set.ext fun a => by
    rw [SurfaceBoundary.mem_neg_iff, SurfaceBoundary.mem_neg_iff]
    simp)

/-- Every framed set of points is one with its signs reversed. -/
theorem SurfaceBoundary.exists_neg_eq (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    ∃ A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C, A.neg = X :=
  ⟨X.neg, X.neg_neg⟩

/-- The framed set of points with reversed signs of a single point. -/
theorem SurfaceBoundary.neg_pts_of_eq_singleton {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M} {X : C}
    {ε : Bool} (h : A.pts = {(ξ, X, ε)}) : A.neg.pts = {(ξ, X, !ε)} := by
  change (fun a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool => (a.1, a.2.1, !a.2.2)) '' A.pts = _
  rw [h, image_singleton]

end Neg

/-- At a free base of a diagram between two framed sets of points with reversed signs, over a
point of the bottom or of the top, the sign of the point is `+` exactly when the ribbon is
directed downwards there. -/
theorem SurfaceDiagram.sign_eq_not_upward (T : SurfaceDiagram U A.neg B.neg) (top : Bool)
    {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool} (ha : a ∈ (if top then B else A).pts)
    {b : Fin T.graph.ribbons × Bool} (hb : T.graph.IsFree b)
    (hs : T.strand b.1 (level b.2) = (a.1.proj, level top)) :
    a.2.2 = !T.graph.upward b top := by
  obtain ⟨top', a', ha', -, hdir, hv, -⟩ := T.free_end b hb
  rw [hs] at hv
  obtain rfl : top = top' := level_injective (congrArg Prod.snd hv)
  have hp : a.1.proj = a'.1.proj := congrArg Prod.fst hv
  rw [← hdir]
  cases top
  · rw [A.position_injective _ ha _ (SurfaceBoundary.mem_neg_iff.1 ha') hp]
  · rw [B.position_injective _ ha _ (SurfaceBoundary.mem_neg_iff.1 ha') hp]

/-! ### The class -/

section Class

variable {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U Dot.{0}}

/-- Every diagram of a special ribbon graph is special. -/
theorem SpecialRibbonGraph.isSpecial_of_eq (R : SpecialRibbonGraph N A B)
    {T : SurfaceDiagram.{0, 0} U A.neg B.neg} (h : R.1 = T.isotopyClass) : T.IsSpecial N := by
  obtain ⟨T₀, h₀, e⟩ := R.2
  exact (SurfaceDiagram.isSpecial_iff_of_ribbonIsotopic
    (SurfaceDiagram.isotopyClass_eq_iff.1 (e.trans h)) N).1 h₀

/-- The class of a diagram is a special ribbon graph exactly when the diagram is special. -/
theorem exists_specialRibbonGraph_iff {T : SurfaceDiagram.{0, 0} U A.neg B.neg} :
    (∃ R : SpecialRibbonGraph N A B, R.1 = T.isotopyClass) ↔ T.IsSpecial N :=
  ⟨fun ⟨R, h⟩ => R.isSpecial_of_eq h, fun h => ⟨⟨T.isotopyClass, T, h, rfl⟩, rfl⟩⟩

/-- Two special ribbon graphs are equal exactly when their diagrams are isotopic. -/
theorem SpecialRibbonGraph.eq_iff_ribbonIsotopic {R R' : SpecialRibbonGraph N A B}
    {T T' : SurfaceDiagram.{0, 0} U A.neg B.neg} (h : R.1 = T.isotopyClass)
    (h' : R'.1 = T'.isotopyClass) : R = R' ↔ RibbonIsotopic T T' :=
  ⟨fun e => SurfaceDiagram.isotopyClass_eq_iff.1 (h.symm.trans ((congrArg _ e).trans h')),
    fun e => Subtype.ext (h.trans ((Quot.sound e).trans h'.symm))⟩

/-- Every diagram over a surface is a diagram of ribbon graphs between two framed sets of
points: it has the same ribbon graph and draws the same figure as a diagram between framed
sets of points with reversed signs, whose class is a special ribbon graph exactly when the
diagram is special. -/
theorem SurfaceDiagram.exists_neg {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U Dot.{0}}
    (T₀ : SurfaceDiagram.{0, 0} U X Y) :
    ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U Dot.{0}) (T : SurfaceDiagram.{0, 0} U A.neg B.neg),
      T.graph = T₀.graph ∧ T.figure = T₀.figure ∧
        ∀ N, (∃ R : SpecialRibbonGraph N A B, R.1 = T.isotopyClass) ↔ T₀.IsSpecial N := by
  obtain ⟨A, rfl⟩ := X.exists_neg_eq
  obtain ⟨B, rfl⟩ := Y.exists_neg_eq
  exact ⟨A, B, T₀, rfl, rfl, fun _ => exists_specialRibbonGraph_iff⟩

/-- A diagram over a surface that is special exactly for the numbers with the property `p` has
the same ribbon graph and draws the same figure as a diagram between framed sets of points with
reversed signs, whose class is a special ribbon graph exactly for these numbers. -/
theorem SurfaceDiagram.exists_neg_of_isSpecial_iff {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U Dot.{0}}
    (T₀ : SurfaceDiagram.{0, 0} U X Y) {p : ℕ → Prop} (h : ∀ N, T₀.IsSpecial N ↔ p N) :
    ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U Dot.{0}) (T : SurfaceDiagram.{0, 0} U A.neg B.neg),
      T.graph = T₀.graph ∧ T.figure = T₀.figure ∧
        ∀ N, (∃ R : SpecialRibbonGraph N A B, R.1 = T.isotopyClass) ↔ p N := by
  obtain ⟨A, B, T, hg, hf, hT⟩ := T₀.exists_neg
  exact ⟨A, B, T, hg, hf, fun N => (hT N).trans (h N)⟩

/-- A diagram over a surface that is not special for any number has the same ribbon graph and
draws the same figure as a diagram between framed sets of points with reversed signs, whose
class is not a special ribbon graph for any number. -/
theorem SurfaceDiagram.exists_neg_of_not_isSpecial {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U Dot.{0}}
    (T₀ : SurfaceDiagram.{0, 0} U X Y) (h : ∀ N, ¬ T₀.IsSpecial N) :
    ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U Dot.{0}) (T : SurfaceDiagram.{0, 0} U A.neg B.neg),
      T.graph = T₀.graph ∧ T.figure = T₀.figure ∧
        ∀ N, ¬ ∃ R : SpecialRibbonGraph N A B, R.1 = T.isotopyClass := by
  obtain ⟨A, B, T, hg, hf, hT⟩ := T₀.exists_neg
  exact ⟨A, B, T, hg, hf, fun N hR => h N ((hT N).1 hR)⟩

/-- Two special diagrams over a surface with the same bottom and top give two special ribbon graphs,
which have diagrams that draw the same figures, and with them every property `p` of the two
diagrams. These ribbon graphs are equal exactly when the two diagrams are isotopic. -/
theorem SurfaceDiagram.exists_neg_pair
    (p : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U Dot.{0}}, SurfaceDiagram.{0, 0} U X Y →
      SurfaceDiagram.{0, 0} U X Y → Prop)
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U Dot.{0}} {T₀ T₀' : SurfaceDiagram.{0, 0} U X Y}
    (h : T₀.IsSpecial N) (h' : T₀'.IsSpecial N) (hp : p T₀ T₀') :
    ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U Dot.{0}) (T T' : SurfaceDiagram.{0, 0} U A.neg B.neg)
      (R R' : SpecialRibbonGraph N A B), T.figure = T₀.figure ∧ T'.figure = T₀'.figure ∧
        R.1 = T.isotopyClass ∧ R'.1 = T'.isotopyClass ∧ p T T' ∧
          (R = R' ↔ RibbonIsotopic T₀ T₀') := by
  obtain ⟨A, rfl⟩ := X.exists_neg_eq
  obtain ⟨B, rfl⟩ := Y.exists_neg_eq
  exact ⟨A, B, T₀, T₀', ⟨T₀.isotopyClass, T₀, h, rfl⟩, ⟨T₀'.isotopyClass, T₀', h', rfl⟩, rfl, rfl,
    rfl, rfl, hp, SpecialRibbonGraph.eq_iff_ribbonIsotopic rfl rfl⟩

end Class

/-! ### Stacks -/

/-- Stacking vertical ribbons below a diagram over the square that has one coupon changes its
figure: the coupon is moved to another height. -/
theorem Diagram.figure_ne_of_cylinder_isStack {A₀ B₀ : Boundary C} (E : Diagram A₀ A₀)
    (F S : Diagram A₀ B₀) (hE : E.IsVertical) (hS : E.IsStack F S)
    (h1 : F.graph.coupons = 1) : S.figure ≠ F.figure := by
  intro hfig
  have c : Fin F.graph.coupons := ⟨0, by omega⟩
  have hsub : ∀ c' : Fin F.graph.coupons, c' = c := fun c' =>
    Fin.ext (by have := c.2; have := c'.2; omega)
  have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hmem : (unitSquare.domRestrict (F.plaque c), Arrow.mk (F.colouring.coupon c)) ∈
      S.figure.2 := by
    rw [hfig]
    exact ⟨c, rfl⟩
  rw [hS.2] at hmem
  rcases hmem with ⟨w, hw, -⟩ | ⟨_, ⟨c₁, rfl⟩, hw⟩
  · have hE2 : E.figure.2 = ∅ := congrArg Prod.snd hE
    rw [hE2] at hw
    exact hw
  · have h2 : squeeze true (F.plaque c₁ (0, 0)) = F.plaque c (0, 0) :=
      congrFun (congrArg Prod.fst hw) ⟨(0, 0), hq⟩
    rw [hsub c₁] at h2
    have h3 : (level true + (F.plaque c (0, 0)).2.2) / 2 = (F.plaque c (0, 0)).2.2 :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h2
    have h4 := (F.plaque_mem_openCube c (0, 0) hq).2
    simp only [level, if_true] at h3
    linarith [h4.2]

/-- Stacking vertical ribbons below a diagram over the square that has one coupon changes the
figure of its diagram over the open square. -/
theorem Diagram.figure_toSurface_ne_of_cylinder_isStack {A₀ B₀ : Boundary C} (E : Diagram A₀ A₀)
    (F S : Diagram A₀ B₀) (hE : E.IsVertical) (hS : E.IsStack F S)
    (h1 : F.graph.coupons = 1) : S.toSurface.figure ≠ F.toSurface.figure := by
  rw [Diagram.figure_toSurface, Diagram.figure_toSurface]
  exact fun h => Diagram.figure_ne_of_cylinder_isStack E F S hE hS h1
    (Figure.toSurface_injective h)

/-! ### The category with one object -/

/-- A ribbon graph has only one colouring by the category with one object and one morphism. -/
theorem Colouring.eq_of_dot (Γ : RibbonGraphB) (col col' : Γ.Colouring Dot.{u}) :
    col = col' := by
  obtain ⟨f, g⟩ := col
  obtain ⟨f', g'⟩ := col'
  obtain rfl : f = f' := funext fun r => by
    cases f r
    cases f' r
    rfl
  exact congrArg _ (funext fun c => (PUnit.ext _ _ : (g c : PUnit) = g' c))

end RibbonGraphB
