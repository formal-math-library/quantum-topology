/-
Resolution moduli spaces exist.
-/
import Canon.Lemmas.Khovanov.SpectrumExists
import Canon.Lemmas.StatementNotions.KhovanovFlow.OfFunctor
import Canon.Lemmas.StatementNotions.ResolutionFlow.ModuliCategory
import Canon.Lemmas.StatementNotions.ResolutionFlow.Partner

/-!
# Resolution moduli spaces exist

The space of a decorated resolution configuration is the space of morphisms, in a Khovanov flow
category, between two generators that restrict to the configuration.  It does not depend on the
generators, up to homeomorphisms that respect the composition.

## Main results

* `StatementNotions.exists_isModuli`: every link diagram has resolution moduli spaces.
-/

open CategoryTheory Burnside Diagram KhovanovB

namespace StatementNotions

open ResolutionFlow

variable {D : PD}

/-- Two generators that restrict to a decorated resolution configuration. -/
structure DecoratedConfiguration.Lift (K : DecoratedConfiguration D) where
  /-- The labels over the lower state. -/
  Y : D.Circle K.bottom → Bool
  /-- The labels over the upper state. -/
  X : D.Circle K.top → Bool
  /-- The first generator restricts to the lower labelling. -/
  Y_eq : (fun Z : CutCircle D K.bottom K.top K.bottom => Y Z.1) = K.y
  /-- The second generator restricts to the upper labelling. -/
  X_eq : (fun Z : CutCircle D K.bottom K.top K.top => X Z.1) = K.x
  /-- The second generator follows the first. -/
  precedes : Precedes ⟨K.bottom, Y⟩ ⟨K.top, X⟩

/-- Every decorated resolution configuration comes from two generators. -/
theorem DecoratedConfiguration.nonempty_lift (K : DecoratedConfiguration D) : Nonempty K.Lift := by
  obtain ⟨Y, X, hY, hX, h⟩ := K.exists_precedes
  exact ⟨⟨Y, X, hY, hX, h⟩⟩

/-- Two generators that restrict to a given decorated resolution configuration. -/
noncomputable def DecoratedConfiguration.lift (K : DecoratedConfiguration D) : K.Lift :=
  K.nonempty_lift.some

/-- Three generators that restrict to a decorated resolution configuration and a labelled
configuration between its ends. -/
structure DecoratedConfiguration.Between.Lift {K : DecoratedConfiguration D} (E : K.Between) where
  /-- The labels over the lower state. -/
  Y : D.Circle K.bottom → Bool
  /-- The labels over the state between the two. -/
  Z : D.Circle E.state → Bool
  /-- The labels over the upper state. -/
  X : D.Circle K.top → Bool
  /-- The first generator restricts to the lower labelling. -/
  Y_eq : (fun Z : CutCircle D K.bottom K.top K.bottom => Y Z.1) = K.y
  /-- The second generator restricts to the labelling between the two. -/
  Z_eq : (fun C : CutCircle D K.bottom K.top E.state => Z C.1) = E.z
  /-- The third generator restricts to the upper labelling. -/
  X_eq : (fun Z : CutCircle D K.bottom K.top K.top => X Z.1) = K.x
  /-- The second generator follows the first. -/
  left : Precedes ⟨K.bottom, Y⟩ ⟨E.state, Z⟩
  /-- The third generator follows the second. -/
  right : Precedes ⟨E.state, Z⟩ ⟨K.top, X⟩

namespace DecoratedConfiguration.Between

variable {K : DecoratedConfiguration D} (E : K.Between)

/-- Every labelled configuration between the ends comes from three generators. -/
theorem nonempty_lift : Nonempty E.Lift := by
  obtain ⟨Y, Z, X, hY, hZ, hX, h₁, h₂⟩ := E.exists_precedes
  exact ⟨⟨Y, Z, X, hY, hZ, hX, h₁, h₂⟩⟩

variable {E}

/-- Between two generators there is one that restricts to a given labelled configuration. -/
theorem exists_label (r : K.Lift) : ∃ Z : D.Circle E.state → Bool,
    (fun C : CutCircle D K.bottom K.top E.state => Z C.1) = E.z ∧
      Precedes ⟨K.bottom, r.Y⟩ ⟨E.state, Z⟩ ∧ Precedes ⟨E.state, Z⟩ ⟨K.top, r.X⟩ := by
  obtain ⟨t⟩ := E.nonempty_lift
  obtain ⟨Z, ⟨hZ, h₁, h₂⟩, -⟩ := existsUnique_relabel t.left t.right r.precedes
    (fun C => (congrFun r.Y_eq C).trans (congrFun t.Y_eq C).symm)
    fun C => (congrFun r.X_eq C).trans (congrFun t.X_eq C).symm
  exact ⟨Z, (funext hZ).trans t.Z_eq, h₁, h₂⟩

/-- The first and the last generator. -/
def Lift.outer (t : E.Lift) : K.Lift :=
  ⟨t.Y, t.X, t.Y_eq, t.X_eq, t.left.trans t.right⟩

/-- The last two generators. -/
def Lift.upper (t : E.Lift) : E.upper.Lift :=
  ⟨t.Z, t.X, funext fun C => congrFun t.Z_eq (C.ofLe _), funext fun C => congrFun t.X_eq (C.ofLe _),
    t.right⟩

/-- The first two generators. -/
def Lift.lower (t : E.Lift) : E.lower.Lift :=
  ⟨t.Y, t.Z, funext fun C => congrFun t.Y_eq (C.ofLe _), funext fun C => congrFun t.Z_eq (C.ofLe _),
    t.left⟩

end DecoratedConfiguration.Between

/-- The generators `y ≼ x` restrict to their configuration. -/
abbrev Precedes.lift {y x : EnhancedState D} (h : Precedes y x) : h.configuration.Lift :=
  ⟨y.label, x.label, rfl, rfl, h⟩

/-- The generators `y ≼ z ≼ x` restrict to their configurations. -/
abbrev Precedes.betweenLift {y z x : EnhancedState D} (h : Precedes y z) (h' : Precedes z x) :
    (h.between h').Lift :=
  ⟨y.label, z.label, x.label, rfl, rfl, rfl, h, h'⟩

namespace ResolutionFlow

variable {o : D.Orientation} {C : Type} [Category.{0} C] [∀ x y : C, TopologicalSpace (x ⟶ y)]
  {P : C ⥤ CubeFlowCategory.{0} D.numCrossings} {e : C ≃ KhovanovGenerator D o Set.univ}
  {K : DecoratedConfiguration D}

/-- The object of a generator. -/
abbrev objOf (e : C ≃ KhovanovGenerator D o Set.univ) (x : EnhancedState D) : C :=
  e.symm ⟨x, trivial⟩

/-- The space of morphisms between the two generators. -/
abbrev LiftHom (e : C ≃ KhovanovGenerator D o Set.univ) (r : K.Lift) : Type :=
  objOf e ⟨K.top, r.X⟩ ⟶ objOf e ⟨K.bottom, r.Y⟩

/-- The relation between morphisms that belong to one configuration. -/
abbrev LiftMatch (P : C ⥤ CubeFlowCategory.{0} D.numCrossings)
    (e : C ≃ KhovanovGenerator D o Set.univ) (r r' : K.Lift) {x y x' y' : C} (f : x ⟶ y)
    (f' : x' ⟶ y') : Prop :=
  Match P P (fun z z' => IsPartner r.Y r'.Y r.X r'.X (e z).1 (e z').1) f f'

variable (h : IsKhovanovFlowCategory D o Set.univ P e)

include h

/-- The generators between two lifts are matched with each other. -/
theorem isMatching_lift (r r' : K.Lift) :
    IsMatching (joined C) (joined C) (vertexOf P) (vertexOf P) fun z z' =>
      IsPartner r.Y r'.Y r.X r'.X (e z).1 (e z').1 :=
  isMatching_isPartner h r.precedes r'.precedes
    (fun Z => (congrFun r'.Y_eq Z).trans (congrFun r.Y_eq Z).symm)
    fun Z => (congrFun r'.X_eq Z).trans (congrFun r.X_eq Z).symm

/-- The spaces of morphisms between two lifts of one configuration are homeomorphic. -/
theorem exists_liftHom_homeomorph (r r' : K.Lift) :
    ∃ φ : LiftHom e r ≃ₜ LiftHom e r', ∀ f, LiftMatch P e r r' f (φ f) := by
  have := h.isTopologicalCategory
  refine exists_homeomorph h.isCubicalCover h.isCubicalCover (fun hxy => (h.hom_of_isEdge hxy).1)
    (fun hxy => (h.hom_of_isEdge hxy).1) (isMatching_lift h r r') ?_ ?_
  · rw [e.apply_symm_apply, e.apply_symm_apply]
    exact .mk r.precedes .refl r'.precedes .refl fun Z =>
      (congrFun r'.X_eq Z).trans (congrFun r.X_eq Z).symm
  · rw [e.apply_symm_apply, e.apply_symm_apply]
    exact .mk .refl r.precedes .refl r'.precedes fun Z =>
      (congrFun r'.Y_eq Z).trans (congrFun r.Y_eq Z).symm

/-- The homeomorphism from the space of a configuration to the space of morphisms between two
generators that restrict to it. -/
noncomputable def evaluate (r : K.Lift) : LiftHom e K.lift ≃ₜ LiftHom e r :=
  (exists_liftHom_homeomorph h K.lift r).choose

/-- A point of the space of a configuration matches its values. -/
theorem liftMatch_evaluate (r : K.Lift) (f : LiftHom e K.lift) :
    LiftMatch P e K.lift r f (evaluate h r f) :=
  (exists_liftHom_homeomorph h K.lift r).choose_spec f

/-- The morphisms between two lifts that belong to one point match. -/
theorem liftMatch_evaluate_evaluate (r r' : K.Lift) (f : LiftHom e K.lift) :
    LiftMatch P e r r' (evaluate h r f) (evaluate h r' f) := by
  have := h.isTopologicalCategory
  exact (liftMatch_evaluate h r f).trans_left h.isCubicalCover h.isCubicalCover
    (fun hxy => (h.hom_of_isEdge hxy).1) (fun hxy => (h.hom_of_isEdge hxy).1)
    (fun _ _ => (isMatching_lift h K.lift r).vertex_eq) (isMatching_lift h K.lift r')
    (fun _ _ _ => IsPartner.trans_left) (liftMatch_evaluate h r' f)

variable {E : K.Between}

/-- Composites of matching morphisms match. -/
theorem liftMatch_comp (t t' : E.Lift) {x y z x' y' z' : C} {f : x ⟶ y} {g : y ⟶ z} {f' : x' ⟶ y'}
    {g' : y' ⟶ z'} (hf : LiftMatch P e t.upper t'.upper f f')
    (hg : LiftMatch P e t.lower t'.lower g g') :
    LiftMatch P e t.outer t'.outer (f ≫ g) (f' ≫ g') := by
  have hZ : IsPartner t.Y t'.Y t.X t'.X ⟨E.state, t.Z⟩ ⟨E.state, t'.Z⟩ :=
    .mk t.left t.right t'.left t'.right fun C => (congrFun t'.Z_eq C).trans (congrFun t.Z_eq C).symm
  have hX : IsPartner t.Y t'.Y t.X t'.X ⟨K.top, t.X⟩ ⟨K.top, t'.X⟩ :=
    .mk (t.left.trans t.right) .refl (t'.left.trans t'.right) .refl fun C =>
      (congrFun t'.X_eq C).trans (congrFun t.X_eq C).symm
  have hY : IsPartner t.Y t'.Y t.X t'.X ⟨K.bottom, t.Y⟩ ⟨K.bottom, t'.Y⟩ :=
    .mk .refl (t.left.trans t.right) .refl (t'.left.trans t'.right) fun C =>
      (congrFun t'.Y_eq C).trans (congrFun t.Y_eq C).symm
  exact .comp (fun _ _ => (isMatching_lift h t.outer t'.outer).vertex_eq)
    (hf.mono fun _ _ => .mono hZ hX) (hg.mono fun _ _ => .mono hY hZ)

/-- The composition of the spaces. -/
noncomputable def compose (E : K.Between) (f : LiftHom e E.upper.lift)
    (g : LiftHom e E.lower.lift) : LiftHom e K.lift :=
  (evaluate h E.nonempty_lift.some.outer).symm
    (evaluate h E.nonempty_lift.some.upper f ≫ evaluate h E.nonempty_lift.some.lower g)

/-- The composition of the spaces is the composition of morphisms, for all lifts. -/
theorem evaluate_compose (t : E.Lift) (f : LiftHom e E.upper.lift) (g : LiftHom e E.lower.lift) :
    evaluate h t.outer (compose h E f g) = evaluate h t.upper f ≫ evaluate h t.lower g := by
  have := h.isTopologicalCategory
  have h₁ := liftMatch_evaluate_evaluate h E.nonempty_lift.some.outer t.outer (compose h E f g)
  rw [compose, Homeomorph.apply_symm_apply] at h₁
  have hs {x y : C} (hxy : Cube.IsEdge (vertexOf P x) (vertexOf P y)) : Subsingleton (x ⟶ y) :=
    (h.hom_of_isEdge hxy).1
  exact (existsUnique_match h.isCubicalCover h.isCubicalCover hs hs (isMatching_lift h _ _)
    h₁.2.source h₁.2.target _).unique h₁ (liftMatch_comp h _ t
      (liftMatch_evaluate_evaluate h _ t.upper f) (liftMatch_evaluate_evaluate h _ t.lower g))

/-- The vertex of the object of a generator. -/
theorem vertexOf_objOf (x : EnhancedState D) : vertexOf P (objOf e x) = ⟨x.state⟩ := by
  rw [h.vertexOf_eq, e.apply_symm_apply]

/-- The map to the cube flow category. -/
noncomputable def toCubeOf (K : DecoratedConfiguration D) :
    (P.obj (objOf e ⟨K.top, K.lift.X⟩) ⟶ P.obj (objOf e ⟨K.bottom, K.lift.Y⟩)) ≃ₜ
      (cubeVertex K.top ⟶ cubeVertex K.bottom) :=
  (exists_transport (Y' := cubeVertex K.bottom) (vertexOf_objOf h _) (vertexOf_objOf h _)).choose

/-- The map to the cube flow category keeps the points. -/
theorem toCubeOf_point (r : K.Lift) (f : LiftHom e K.lift) :
    (toCubeOf h K (P.map f)).2.1 = (P.map (evaluate h r f)).2.1 :=
  ((exists_transport (Y' := cubeVertex K.bottom) (vertexOf_objOf h _)
    (vertexOf_objOf h _)).choose_spec _).trans (liftMatch_evaluate h r f).1

/-- The spaces of the decorated resolution configurations that belong to a Khovanov flow
category. -/
noncomputable def spacesOf : ResolutionSpaces D where
  Space K := LiftHom e K.lift
  toCube {K} f := toCubeOf h K (P.map f)
  comp E := compose h E
  toCube_comp {K} E f g := by
    obtain ⟨t⟩ := E.nonempty_lift
    have key {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
        (P.map (f ≫ g)).2.1 = (P.map f ≫ P.map g).2.1 := by
      rw [P.map_comp]
    refine cubeHom_ext ?_
    rw [toCubeOf_point h t.outer, evaluate_compose]
    exact (key (evaluate h t.upper f) (evaluate h t.lower g)).trans
      (comp_point_eq (vertexOf_objOf h _) (vertexOf_objOf h _) (vertexOf_objOf h _)
        (toCubeOf_point h t.upper f).symm (toCubeOf_point h t.lower g).symm)
  id {x} hx := (evaluate h hx.lift).symm (𝟙 (objOf e x))
  id_comp {y x} h₁ h₂ f := by
    let a : objOf e x ⟶ objOf e y := evaluate h h₁.lift f
    exact (evaluate h h₁.lift).injective ((evaluate_compose h (h₁.betweenLift h₂) _ f).trans
      ((congrArg (· ≫ a) ((evaluate h h₂.lift).apply_symm_apply (𝟙 (objOf e x)))).trans
        (Category.id_comp a)))
  comp_id {y x} h₁ h₂ f := by
    let a : objOf e x ⟶ objOf e y := evaluate h h₁.lift f
    exact (evaluate h h₁.lift).injective ((evaluate_compose h (h₂.betweenLift h₁) f _).trans
      ((congrArg (a ≫ ·) ((evaluate h h₂.lift).apply_symm_apply (𝟙 (objOf e y)))).trans
        (Category.comp_id a)))
  assoc {w y z x} h₁ h₂ h₃ f g k := by
    let a : objOf e x ⟶ objOf e z := evaluate h h₃.lift f
    let b : objOf e z ⟶ objOf e y := evaluate h h₂.lift g
    let c : objOf e y ⟶ objOf e w := evaluate h h₁.lift k
    have e₁ : evaluate h (Precedes.lift (h₂.trans h₃)) (compose h (h₂.between h₃) f g) = a ≫ b :=
      evaluate_compose h (h₂.betweenLift h₃) f g
    have e₂ : evaluate h (Precedes.lift (h₁.trans h₂)) (compose h (h₁.between h₂) g k) = b ≫ c :=
      evaluate_compose h (h₁.betweenLift h₂) g k
    have e₃ : evaluate h (Precedes.lift (h₁.trans (h₂.trans h₃))) (compose h
        (h₁.between (h₂.trans h₃)) (compose h (h₂.between h₃) f g) k) = (a ≫ b) ≫ c :=
      (evaluate_compose h (h₁.betweenLift (h₂.trans h₃)) _ k).trans (congrArg (· ≫ c) e₁)
    have e₄ : evaluate h (Precedes.lift (h₁.trans (h₂.trans h₃))) (compose h
        (Precedes.between (h₁.trans h₂) h₃) f (compose h (h₁.between h₂) g k)) = a ≫ b ≫ c :=
      (evaluate_compose h (Precedes.betweenLift (h₁.trans h₂) h₃) f _).trans (congrArg (a ≫ ·) e₂)
    exact (evaluate h (Precedes.lift (h₁.trans (h₂.trans h₃)))).injective
      (e₃.trans ((Category.assoc a b c).trans e₄.symm))

/-- The space of a configuration with at most one arc is a point. -/
theorem card_liftHom (r : K.Lift) (hK : {c | K.bottom c ≠ K.top c}.Subsingleton) :
    Nat.card (LiftHom e r) = 1 := by
  have hp := r.precedes
  refine Nat.card_eq_one_iff_unique.2 ?_
  by_cases hv : K.bottom = K.top
  · rw [LiftHom, hp.eq hv]
    exact ⟨⟨fun f g => eq_of_heq (Sigma.mk.inj ((h.eq_id f rfl).trans (h.eq_id g rfl).symm)).2⟩,
      ⟨𝟙 _⟩⟩
  · obtain ⟨c, hc⟩ := Function.ne_iff.1 hv
    have hb : K.bottom c = false ∧ K.top c = true := by
      have hle : K.bottom c ≤ K.top c := hp.state_le c
      revert hle hc
      generalize K.bottom c = a
      generalize K.top c = b
      revert a b
      decide
    have ht : K.top = Function.update K.bottom c true := by
      funext d
      rcases eq_or_ne d c with rfl | hd
      · rw [Function.update_self, hb.2]
      · rw [Function.update_of_ne hd]
        by_contra hne
        exact hd (hK (Ne.symm hne) hc)
    have := h.hom_edge (x := objOf e ⟨K.top, r.X⟩) (y := objOf e ⟨K.bottom, r.Y⟩) (c := c)
      (by rw [e.apply_symm_apply]; exact hb.1)
      (by rw [e.apply_symm_apply, e.apply_symm_apply]; exact ht)
    rw [e.apply_symm_apply, e.apply_symm_apply] at this
    exact ⟨this.1, this.2.2 ((precedes_iff_of_edge hb.1 ht).1 hp)⟩

/-- A point over a composite is a composite in exactly one way. -/
theorem existsUnique_compose (r : K.Lift) (f : LiftHom e K.lift) {w : D.State}
    (g : cubeVertex K.top ⟶ cubeVertex w) (k : cubeVertex w ⟶ cubeVertex K.bottom)
    (hgk : g ≫ k = toCubeOf h K (P.map f)) :
    ∃! p : Σ E : K.Between, LiftHom e E.upper.lift × LiftHom e E.lower.lift,
      p.1.state = w ∧ compose h p.1 p.2.1 p.2.2 = f := by
  obtain ⟨t₁, h₁⟩ := exists_transport (X := cubeVertex K.top) (Y := cubeVertex w)
    (vertexOf_objOf h ⟨K.top, r.X⟩).symm (rfl : _ = (cubeVertex w).vertex)
  obtain ⟨t₂, h₂⟩ := exists_transport (X := cubeVertex w) (Y := cubeVertex K.bottom)
    (rfl : _ = (cubeVertex w).vertex) (vertexOf_objOf h ⟨K.bottom, r.Y⟩).symm
  obtain ⟨⟨z, a, b⟩, ⟨hz, hab⟩, hu⟩ := h.existsUnique_comp (evaluate h r f) (t₁ g) (t₂ k) <|
    cubeHom_ext <| (comp_point_eq (vertexOf_objOf h _) rfl (vertexOf_objOf h _) (h₁ g)
      (h₂ k)).trans ((congrArg (fun q => q.2.1) hgk).trans (toCubeOf_point h r f))
  have hs : (e z).1.state = w := congrArg Cube.vertex ((h.vertexOf_eq z).symm.trans
    (congrArg StatementNotions.FlowCategory.vertex hz))
  obtain ⟨Z, hZ⟩ := exists_eq_mk hs
  obtain rfl : z = objOf e ⟨w, Z⟩ := (e.symm_apply_eq.2 (Subtype.ext hZ.symm)).symm
  have pa := precedes_of_hom h a
  have pb := precedes_of_hom h b
  rw [e.apply_symm_apply, e.apply_symm_apply] at pa pb
  let E : K.Between := ⟨w, fun C => Z C.1, r.Y, Z, r.X, r.Y_eq, rfl, r.X_eq, pb, pa⟩
  let t : E.Lift := ⟨r.Y, Z, r.X, r.Y_eq, rfl, r.X_eq, pb, pa⟩
  refine ⟨⟨E, (evaluate h t.upper).symm a, (evaluate h t.lower).symm b⟩, ⟨rfl, ?_⟩, ?_⟩
  · exact (evaluate h r).injective ((evaluate_compose h t _ _).trans ((congrArg₂
      (fun (p : objOf e ⟨K.top, r.X⟩ ⟶ objOf e ⟨w, Z⟩)
        (q : objOf e ⟨w, Z⟩ ⟶ objOf e ⟨K.bottom, r.Y⟩) => p ≫ q)
      ((evaluate h t.upper).apply_symm_apply a) ((evaluate h t.lower).apply_symm_apply b)).trans
        hab))
  · rintro ⟨⟨w', z', hz'⟩, a', b'⟩ ⟨hE, hf⟩
    obtain rfl : w' = w := hE
    obtain ⟨Z', rfl, p₁, p₂⟩ : ∃ Z' : D.Circle w' → Bool,
        (fun C : CutCircle D K.bottom K.top w' => Z' C.1) = z' ∧
          Precedes ⟨K.bottom, r.Y⟩ ⟨w', Z'⟩ ∧ Precedes ⟨w', Z'⟩ ⟨K.top, r.X⟩ :=
      DecoratedConfiguration.Between.exists_label (E := ⟨w', z', hz'⟩) r
    let t' : DecoratedConfiguration.Between.Lift (K := K) ⟨w', fun C => Z' C.1, hz'⟩ :=
      ⟨r.Y, Z', r.X, r.Y_eq, rfl, r.X_eq, p₁, p₂⟩
    have key := hu ⟨objOf e ⟨w', Z'⟩, evaluate h t'.upper a', evaluate h t'.lower b'⟩
      ⟨cube_ext (vertexOf_objOf h _), (evaluate_compose h t' a' b').symm.trans
        (congrArg (evaluate h r) hf)⟩
    obtain ⟨hz, he⟩ := Sigma.mk.inj key
    obtain rfl : Z' = Z := eq_of_heq
      (EnhancedState.mk.inj (congrArg Subtype.val (e.symm.injective hz))).2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq he)
    exact congrArg (Sigma.mk E) (Prod.ext ((evaluate h t.upper).symm_apply_apply a').symm
      ((evaluate h t.lower).symm_apply_apply b').symm)

/-- **The spaces that belong to a Khovanov flow category are resolution moduli spaces.** -/
theorem isModuli_spacesOf : (spacesOf h).IsModuli where
  compactSpace K := h.compactSpace _ _
  continuous_comp E := (evaluate h _).symm.continuous.comp ((h.continuous_comp _ _ _).comp
    (((evaluate h E.nonempty_lift.some.upper).continuous.comp continuous_fst).prodMk
      ((evaluate h E.nonempty_lift.some.lower).continuous.comp continuous_snd)))
  existsUnique_comp {K} f w g k hgk := existsUnique_compose h K.lift f g k hgk
  isCoveringMap K := (h.isCoveringMap _ _).homeomorph_comp (toCubeOf h K)
  card_space hK := card_liftHom h _ hK
  isFlowInterval {s a b} hab ha hb w l l' m h₁ h₂ h₁' h₂' f g f' g' H := by
    have hc : compose h (h₁'.between h₂') f' g' ∈
        connectedComponent (compose h (h₁.between h₂) f g) := H.symm ▸ mem_connectedComponent
    have key := connectedComponent_eq ((evaluate h (Precedes.lift
      (h₁.trans h₂))).continuous.mapsTo_connectedComponent _ hc)
    rw [show evaluate h (Precedes.lift (h₁.trans h₂)) (compose h (h₁.between h₂) f g) = _ from
      evaluate_compose h (h₁.betweenLift h₂) f g,
      show evaluate h (Precedes.lift (h₁.trans h₂)) (compose h (h₁'.between h₂') f' g') = _ from
      evaluate_compose h (h₁'.betweenLift h₂') f' g'] at key
    have := h.isFlowInterval hab ha hb (x := objOf e ⟨_, m⟩) (z := objOf e ⟨_, l⟩)
      (z' := objOf e ⟨_, l'⟩) (y := objOf e ⟨s, w⟩) (by rw [e.apply_symm_apply])
      (by rw [e.apply_symm_apply]) (by rw [e.apply_symm_apply]) (by rw [e.apply_symm_apply])
      _ _ _ _ key
    rwa [e.apply_symm_apply] at this

end ResolutionFlow

/-- **Resolution moduli spaces exist.** -/
theorem exists_isModuli (D : PD) (o : D.Orientation) : ∃ M : ResolutionSpaces D, M.IsModuli := by
  obtain ⟨F, hF⟩ := exists_isBurnsideFunctor D o Set.univ
  obtain ⟨e, he⟩ := exists_isKhovanovFlowCategory_toCube hF
  exact ⟨spacesOf he, isModuli_spacesOf he⟩

end StatementNotions
