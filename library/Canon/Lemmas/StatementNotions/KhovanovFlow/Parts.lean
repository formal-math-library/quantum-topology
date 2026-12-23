/-
The parts of a flow category with no morphisms between them.
-/
import Canon.Lemmas.Burnside.Restrict
import Canon.Lemmas.StatementNotions.FlowCategory.Laws
import Canon.StatementNotions.FlowFraming

/-!
# The parts of a flow category with no morphisms between them

Let the objects of the flow category of a diagram on the cube be divided into classes, such that
there are no morphisms between objects of different classes. Then every class is the set of objects
of the flow category of a smaller diagram, and the space that Cohen, Jones and Segal build is the
wedge of the spaces of the classes.

## Main definitions

* `StatementNotions.FlowCategory.part hc i`: the diagram that belongs to the class `i`.

## Main results

* `StatementNotions.IsFlowRealization.exists_isColimit`: a realisation is the wedge of realisations of
  the classes.
-/

universe w u

open CategoryTheory Burnside

namespace StatementNotions

variable {n N : ℕ} {d : Fin N → ℕ} {I : Type w}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}

/-- The points of the cell of an object depend continuously on the coordinates. -/
theorem continuous_flowPoint {C : Type u} [Category* C] (g : C → ℕ)
    (ι : ∀ ⦃x y : C⦄, (x ⟶ y) → FlowSpace d)
    (φ : ∀ ⦃x y : C⦄, (x ⟶ y) → (Σ i : Fin N, Fin (d i)) → FlowSpace d) (ε R : ℝ) (x : C) :
    Continuous (flowPoint g ι φ ε R x) :=
  continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)

namespace FlowCategory

variable {c : FlowCategory F → I}

/-- The objects of one class `i` form a convex family, if there are no sheets between objects of
different classes. -/
theorem isConvexFamily (hc : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → c x = c y) (i : I) :
    IsConvexFamily F fun v => {a | c (mk v a) = i} :=
  fun x y _ f _ a _ _ ha _ =>
    (hc (x := ⟨x, _⟩) (y := ⟨y, _⟩) ⟨f, a, rfl, rfl⟩).symm.trans ha

/-- The diagram that belongs to the class `i` of objects. -/
def part (hc : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → c x = c y) (i : I) :
    StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u} :=
  restrict F _ (isConvexFamily hc i)

variable (hc : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → c x = c y) (i : I)

/-- The inclusion of the flow category of a class of objects. -/
def inclusion : FlowCategory (part hc i) ⥤ FlowCategory F where
  obj x := mk x.vertex x.element.1
  map f := (⟨f.1.1, f.1.2.1.1, congrArg Subtype.val f.1.2.2.1, congrArg Subtype.val f.1.2.2.2⟩, f.2)
  map_id _ := eq_of_heq (Sigma.mk.inj ((eq_id_or_weight_lt _).resolve_right (lt_irrefl _))).2
  map_comp _ _ := rfl

variable {hc i}

/-- The objects of the class are in the image of the inclusion. -/
theorem exists_obj_inclusion_eq {x : FlowCategory F} (hx : c x = i) :
    ∃ y, (inclusion hc i).obj y = x :=
  ⟨mk x.vertex ⟨x.element, hx⟩, rfl⟩

/-- The inclusion of a class is full. -/
theorem exists_map_inclusion_eq {x y : FlowCategory (part hc i)}
    (f : (inclusion hc i).obj x ⟶ (inclusion hc i).obj y) :
    ∃ g : x ⟶ y, (inclusion hc i).map g = f := by
  obtain ⟨⟨g, a, hs, ht⟩, p⟩ := f
  exact ⟨(⟨g, ⟨a, hs ▸ x.element.2, ht ▸ y.element.2⟩, Subtype.ext hs, Subtype.ext ht⟩, p), rfl⟩

/-- The inclusion of a class is injective on morphisms. -/
theorem eq_of_map_inclusion {x y x' y' : FlowCategory (part hc i)} (f : x ⟶ y) (f' : x' ⟶ y')
    (h : (⟨_, _, (inclusion hc i).map f⟩ : Σ x y : FlowCategory F, x ⟶ y) =
      ⟨_, _, (inclusion hc i).map f'⟩) :
    (⟨x, y, f⟩ : Σ x y : FlowCategory (part hc i), x ⟶ y) = ⟨x', y', f'⟩ := by
  obtain ⟨v, a, ha⟩ := x
  obtain ⟨w, b, hb⟩ := y
  obtain ⟨v', a', ha'⟩ := x'
  obtain ⟨w', b', hb'⟩ := y'
  obtain ⟨⟨g, ⟨e, he⟩, hs, ht⟩, p⟩ := f
  obtain ⟨⟨g', ⟨e', he'⟩, hs', ht'⟩, p'⟩ := f'
  cases h
  rfl

/-- The points and the vectors of the morphisms of one class fit together. -/
theorem IsCoherent.comp_inclusion {b : ℕ} {ι : PointMap F d} {φ : FrameMap F d}
    (h : IsCoherent b ι φ) : IsCoherent b (fun _ _ f => ι ((inclusion hc i).map f))
      fun _ _ f => φ ((inclusion hc i).map f) := by
  intro x y f
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h ((inclusion hc i).map f)
  refine ⟨h₁, h₂, h₃, fun z g => h₄ ((inclusion hc i).map g), h₅, fun j hj hj' =>
    (h₆ j hj hj').trans ⟨?_, ?_⟩⟩
  · rintro ⟨z, g, g', hz, hf⟩
    obtain ⟨z, rfl⟩ := exists_obj_inclusion_eq (hc := hc) ((hc g.1).symm.trans x.element.2)
    obtain ⟨g, rfl⟩ := exists_map_inclusion_eq g
    obtain ⟨g', rfl⟩ := exists_map_inclusion_eq g'
    have := eq_of_map_inclusion (g ≫ g') f
      (congrArg (fun f => (⟨_, _, f⟩ : Σ x y : FlowCategory F, x ⟶ y)) hf)
    exact ⟨z, g, g', hz, eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj this).2)).2⟩
  · rintro ⟨z, g, g', hz, rfl⟩
    exact ⟨_, (inclusion hc i).map g, (inclusion hc i).map g', hz, rfl⟩

/-- A smooth family of framed neat immersions restricts to the morphisms of one class. -/
theorem IsFramedFamily.comp_inclusion {b : ℕ} {ι : unitInterval → PointMap F d}
    {φ : unitInterval → FrameMap F d} (h : IsFramedFamily b ι φ) :
    IsFramedFamily b (fun t _ _ f => ι t ((inclusion hc i).map f))
      fun t _ _ f => φ t ((inclusion hc i).map f) :=
  ⟨fun t => (h.1 t).comp_inclusion, fun x y s => h.2 (x := (inclusion hc i).obj x)
    (y := (inclusion hc i).obj y)
    ⟨s.1, s.2.1.1, congrArg Subtype.val s.2.2.1, congrArg Subtype.val s.2.2.2⟩⟩

/-- The numbers `ε` and `R` are good for the morphisms of one class too. -/
theorem IsThickening.comp_inclusion {b : ℕ} {ι : PointMap F d} {φ : FrameMap F d} {ε R : ℝ}
    (h : IsThickening b ι φ ε R) : IsThickening b (fun _ _ f => ι ((inclusion hc i).map f))
      (fun _ _ f => φ ((inclusion hc i).map f)) ε R := by
  refine ⟨h.1, h.2.1, fun x y f r hl hr => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.2.2 ((inclusion hc i).map f) r hl hr
  refine ⟨h₁, h₂, h₃, fun x' y' f' r' hx hy hr' e => ?_⟩
  obtain ⟨h₅, h₆⟩ := h₄ ((inclusion hc i).map f') r' hx hy hr' e
  exact ⟨eq_of_map_inclusion f f' h₅, h₆⟩

/-- An embedding restricts to the morphisms of one class. -/
theorem IsEmbedding.comp_inclusion {b : ℕ} {ι : PointMap F d} (h : IsEmbedding b ι) :
    IsEmbedding b fun _ _ f => ι ((inclusion hc i).map f) :=
  fun _ _ _ _ f f' hx hy hxy e => eq_of_map_inclusion f f' (h _ _ hx hy hxy e)

/-- An isotopy restricts to the morphisms of one class. -/
theorem IsIsotopy.comp_inclusion {b : ℕ} {ι : unitInterval → PointMap F d}
    {φ : unitInterval → FrameMap F d} (h : IsIsotopy b ι φ) :
    IsIsotopy b (fun t _ _ f => ι t ((inclusion hc i).map f))
      fun t _ _ f => φ t ((inclusion hc i).map f) :=
  ⟨h.1.comp_inclusion, fun t => (h.2 t).comp_inclusion⟩

/-- A cubical embedding restricts to the morphisms of one class. -/
theorem IsCubicalEmbedding.comp_inclusion {b : ℕ} {δ : ℝ} {ι₀ : PointMap (pointDiagram.{u} n) d}
    {φ₀ : FrameMap (pointDiagram.{u} n) d} {ι : PointMap F d} {φ : FrameMap F d}
    (h : IsCubicalEmbedding b δ ι₀ φ₀ ι φ) :
    IsCubicalEmbedding b δ ι₀ φ₀ (fun _ _ f => ι ((inclusion hc i).map f))
      fun _ _ f => φ ((inclusion hc i).map f) :=
  ⟨h.1.comp_inclusion, fun _ _ f => h.2 ((inclusion hc i).map f)⟩

variable {b : ℕ} {ι : PointMap F d} {φ : FrameMap F d} {ε R : ℝ}

variable (hc i b ι φ ε R) in
/-- The space of the flow category of one class of objects. -/
noncomputable abbrev partRealization : PointedTopCat.{u} :=
  flowRealization (level b) (fun _ _ f => ι ((inclusion hc i).map f))
    (fun _ _ f => φ ((inclusion hc i).map f)) ε R

variable (hc i b ε R) in
/-- The inclusion of the cells of one class of objects. -/
def cellInclusion (a : FlowCells (C := FlowCategory (part hc i)) (level b) ε R d) :
    FlowCells (C := FlowCategory F) (level b) ε R d :=
  a.map id fun z => ⟨(inclusion hc i).obj z.1, z.2⟩

/-- Two points of cells of one class are glued in the space of all objects if and only if they are
glued in the space of the class. -/
theorem flowGlues_inclusion_iff {x y : FlowCategory (part hc i)}
    {p : FlowSpace.cell d ε R (level b x)} {q : FlowSpace.cell d ε R (level b y)} :
    FlowGlues (C := FlowCategory F) (x := (inclusion hc i).obj x) (y := (inclusion hc i).obj y)
        (level b) (flowTube ι φ) ε R p q ↔
      FlowGlues (level b) (flowTube (fun _ _ f => ι ((inclusion hc i).map f))
        fun _ _ f => φ ((inclusion hc i).map f)) ε R p q := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    obtain ⟨f, rfl⟩ := exists_map_inclusion_eq f
    exact ⟨f, fun κ => hf κ⟩
  · rintro ⟨f, hf⟩
    exact ⟨(inclusion hc i).map f, fun κ => hf κ⟩

/-- The inclusion of the cells of one class respects the identifications. -/
theorem flowRel_cellInclusion {a a' : FlowCells (C := FlowCategory (part hc i)) (level b) ε R d}
    (h : FlowRel (level b) (flowTube (fun _ _ f => ι ((inclusion hc i).map f))
      fun _ _ f => φ ((inclusion hc i).map f)) ε R a a') :
    FlowRel (C := FlowCategory F) (level b) (flowTube ι φ) ε R (cellInclusion hc i b ε R a)
      (cellInclusion hc i b ε R a') := by
  obtain ⟨x, y, p, q, hpq, rfl, rfl⟩ | ⟨x, p, hp, hg, rfl, rfl⟩ := h
  · exact .inl ⟨(inclusion hc i).obj x, (inclusion hc i).obj y, p, q,
      flowGlues_inclusion_iff.2 hpq, rfl, rfl⟩
  · refine .inr ⟨(inclusion hc i).obj x, p, hp, fun y q hpq => ?_, rfl, rfl⟩
    obtain ⟨-, f, -⟩ := id hpq
    obtain ⟨y, rfl⟩ := exists_obj_inclusion_eq (hc := hc) ((hc f.1).symm.trans x.element.2)
    exact hg y q (flowGlues_inclusion_iff.1 hpq)

variable (hc i b ι φ ε R) in
/-- The inclusion of the space of one class of objects. -/
noncomputable def partInclusion :
    partRealization hc i b ι φ ε R ⟶ flowRealization (level b) ι φ ε R :=
  Under.homMk (TopCat.ofHom ⟨Quot.map (cellInclusion hc i b ε R) fun _ _ => flowRel_cellInclusion,
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_id.sumMap
      (continuous_sigma fun x => continuous_sigmaMk
        (σ := fun x : FlowCategory F => FlowSpace.cell d ε R (level b x))
        (i := (inclusion hc i).obj x))))⟩) rfl

variable {T : PointedTopCat.{u}} (f : ∀ i, partRealization hc i b ι φ ε R ⟶ T)

/-- The map on the cells of all objects that is given by maps on the spaces of the classes. -/
noncomputable def cellDesc (a : FlowCells (C := FlowCategory F) (level b) ε R d) : T.right :=
  a.elim (fun _ => T.pt) fun z => (f (c z.1)).right
    (flowPoint (level b) _ _ ε R (mk z.1.vertex ⟨z.1.element, rfl⟩ : FlowCategory (part hc _)) z.2)

/-- The value of the map at a point of a cell of an object of the class `i`. -/
theorem cellDesc_inclusion (x : FlowCategory (part hc i)) (p : FlowSpace.cell d ε R (level b x)) :
    cellDesc f (.inr ⟨(inclusion hc i).obj x, p⟩) =
      (f i).right (flowPoint (level b) _ _ ε R x p) := by
  obtain ⟨v, a, ha⟩ := x
  subst ha
  rfl

/-- The map is compatible with the identifications. -/
theorem cellDesc_eq {a a' : FlowCells (C := FlowCategory F) (level b) ε R d}
    (h : FlowRel (level b) (flowTube ι φ) ε R a a') : cellDesc f a = cellDesc f a' := by
  obtain ⟨x, y, p, q, hpq, rfl, rfl⟩ | ⟨x, p, hp, hg, rfl, rfl⟩ := h
  · obtain ⟨i, hi⟩ : ∃ i, c x = i := ⟨_, rfl⟩
    obtain ⟨-, g, -⟩ := id hpq
    obtain ⟨y, rfl⟩ := exists_obj_inclusion_eq (hc := hc) ((hc g.1).symm.trans hi)
    obtain ⟨x, rfl⟩ := exists_obj_inclusion_eq (hc := hc) hi
    exact (cellDesc_inclusion f x p).trans ((congrArg (f i).right (Quot.sound
      (.inl ⟨x, y, p, q, flowGlues_inclusion_iff.1 hpq, rfl, rfl⟩))).trans
        (cellDesc_inclusion f y q).symm)
  · obtain ⟨i, hi⟩ : ∃ i, c x = i := ⟨_, rfl⟩
    obtain ⟨x, rfl⟩ := exists_obj_inclusion_eq (hc := hc) hi
    exact (cellDesc_inclusion f x p).trans ((congrArg (f i).right (Quot.sound
      (.inr ⟨x, p, hp, fun y q hpq => hg ((inclusion hc i).obj y) q
        (flowGlues_inclusion_iff.2 hpq), rfl, rfl⟩))).trans
        (congrArg (fun g => g.hom PUnit.unit) (Under.w (f i))))

variable (hc b ι φ ε R) in
/-- The space of the flow category is the wedge of the spaces of the classes. -/
theorem nonempty_isColimit : Nonempty (Limits.IsColimit (Limits.Cofan.mk
    (flowRealization (level b) ι φ ε R) fun i => partInclusion hc i b ι φ ε R)) := by
  refine ⟨Limits.Cofan.IsColimit.mk _ (fun s => Under.homMk (TopCat.ofHom ⟨Quot.lift
    (cellDesc s.inj) fun _ _ => cellDesc_eq s.inj, continuous_quot_lift _ ?_⟩) ?_) ?_ ?_⟩
  · refine continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun x => ?_⟩
    exact (s.inj (c x)).right.hom.continuous.comp (continuous_flowPoint (d := d) (level b)
      (fun _ _ f => ι ((inclusion hc (c x)).map f)) (fun _ _ f => φ ((inclusion hc (c x)).map f))
      ε R (mk x.vertex ⟨x.element, rfl⟩))
  · rfl
  · intro s i
    ext a
    obtain ⟨⟨⟩ | ⟨x, p⟩, rfl⟩ := Quot.exists_rep a
    · exact (congrArg (fun g => g.hom PUnit.unit) (Under.w (s.inj i))).symm
    · exact cellDesc_inclusion s.inj x p
  · intro s m hm
    ext a
    obtain ⟨⟨⟩ | ⟨x, p⟩, rfl⟩ := Quot.exists_rep a
    · exact congrArg (fun g => g.hom PUnit.unit) (Under.w m)
    · exact congrArg (fun g => g.right
        (flowPoint (level b) _ _ ε R (mk x.vertex ⟨x.element, rfl⟩) p)) (hm (c x))

end FlowCategory

open FlowCategory in
/-- **A realisation is a wedge.** If there are no morphisms between the objects of different
classes, then a realisation of the flow category is the wedge of realisations of the classes, with
the same desuspension. -/
theorem IsFlowRealization.exists_isColimit {c : FlowCategory F → I}
    (hc : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → c x = c y) {X : Topology.FormalSuspension.{u}}
    (h : IsFlowRealization F X) : ∃ (Y : I → PointedTopCat.{u}) (f : ∀ i, Y i ⟶ X.space),
      (∀ i, IsFlowRealization (part hc i) ⟨Y i, X.degree⟩) ∧
        Nonempty (Limits.IsColimit (Limits.Cofan.mk X.space f)) := by
  obtain ⟨N, b, d, ι₀, φ₀, δ, T, ι, φ, ε, R, hb, h₁, h₂, h₃, h₄, h₅, rfl⟩ := h
  exact ⟨fun i => partRealization hc i b (ι 1) (φ 1) ε R, fun i => partInclusion hc i b _ _ ε R,
    fun i => ⟨N, b, d, ι₀, φ₀, δ, T, _, _, ε, R, hb, h₁, h₂,
      h₃.comp_inclusion (hc := hc) (i := i), h₄.comp_inclusion, h₅.comp_inclusion, rfl⟩,
    nonempty_isColimit hc b _ _ ε R⟩

end StatementNotions
