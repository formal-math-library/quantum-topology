import Canon.Lemmas.StatementNotions.Supercohomology.ComponentClasses
import Canon.Lemmas.SSet.DiscreteOfNullSpheres

/-!
# Classes of maps and components

The homotopy classes of maps from a superspace are the families of classes of maps from its
components.  If all components of `K` have the same classes of maps to them as `S`, then a class of
maps to `K` is given by the components of its values and a class of maps to `S`.

## Main definitions

* `HigherFusion.Superspace.ofCopies`: the class of maps to `K`.

## Main results

* `HigherFusion.Superspace.bijective_restrict`: the classes of maps from the components.
* `HigherFusion.Superspace.bijective_ofCopies`: the classes of maps to `K`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

universe u

namespace HigherFusion.Superspace

variable {P Q Y : Superspace.{u}}

/-- The component in which a simplex lies. -/
noncomputable def componentOf {n : SimplexCategoryᵒᵖ} (y : P.X.obj n) : SSet.π₀ P.X :=
  SSet.π₀.mk (P.X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op y)

theorem mk_eq_componentOf {n : SimplexCategoryᵒᵖ} (y : P.X.obj n) (f : n ⟶ op ⦋0⦌) :
    SSet.π₀.mk (P.X.map f y) = componentOf y := by
  rw [← Quiver.Hom.op_unop f, SimplexCategory.eq_const_of_zero f.unop]
  exact π₀_mk_vertex_eq y _ _

variable [SSet.KanComplex Y.X]

/-- The values of maps from the components on a simplex. -/
theorem glue_app {n c : SimplexCategoryᵒᵖ}
    (f : ∀ d, (mapSpace (P.component d) Y).obj n) (b : n ⟶ c)
    (e : (homotopyFixedPoints.universalSpace BZTwo.{u}.X).obj c) (y : P.X.obj c) {d : SSet.π₀ P.X}
    (h : ∀ g : c ⟶ op ⦋0⦌, SSet.π₀.mk (P.X.map g y) = d) :
    (f (componentOf y)).1.app c b (e, ⟨y, mk_eq_componentOf y⟩) = (f d).1.app c b (e, ⟨y, h⟩) := by
  obtain rfl : componentOf y = d := h _
  rfl

/-- The map with given restrictions to the components. -/
noncomputable def glue {n : SimplexCategoryᵒᵖ} (f : ∀ d, (mapSpace (P.component d) Y).obj n) :
    (mapSpace P Y).obj n :=
  ⟨{ app := fun c b => ↾fun p =>
       (f (componentOf p.2)).1.app c b (p.1, ⟨p.2, mk_eq_componentOf p.2⟩)
     naturality := fun {c d} θ b => by
      ext p
      refine (glue_app f (b ≫ θ) _ (P.X.map θ p.2) fun g => ?_).trans
        (congrArg (fun m => m (p.1, ⟨p.2, mk_eq_componentOf p.2⟩))
          ((f (componentOf p.2)).1.naturality θ b))
      rw [← Functor.map_comp_apply]
      exact mk_eq_componentOf _ _ },
    fun c b z p => (glue_app f b _ (smulApp BZTwo.X P.X z p.2) fun g =>
      (congrArg _ (map_smulApp_vertex P g z p.2)).trans (mk_eq_componentOf p.2 g)).trans
        ((f (componentOf p.2)).2 c b z (p.1, ⟨p.2, mk_eq_componentOf p.2⟩))⟩

/-- The restrictions of the glued map. -/
theorem restrict_glue {n : SimplexCategoryᵒᵖ} (f : ∀ d, (mapSpace (P.component d) Y).obj n)
    (d : SSet.π₀ P.X) : (mapSpacePre (P.componentι d) Y).app n (glue f) = f d := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  exact glue_app f b p.1 p.2.1 p.2.2

/-- A map is determined by its restrictions to the components. -/
theorem eq_of_restrict {n : SimplexCategoryᵒᵖ} {f g : (mapSpace P Y).obj n}
    (h : ∀ d, (mapSpacePre (P.componentι d) Y).app n f = (mapSpacePre (P.componentι d) Y).app n g) :
    f = g := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  exact congrArg (fun f => f.1.app c b (p.1, ⟨p.2, mk_eq_componentOf p.2⟩)) (h (componentOf p.2))

variable (P Y) in
/-- **The classes of maps from a superspace** are the families of classes of maps from its
components. -/
theorem bijective_restrict : Function.Bijective
    fun (a : SSet.π₀ (mapSpace P Y)) d => SSet.mapπ₀ (mapSpacePre (P.componentι d) Y) a := by
  constructor
  · intro a b h
    obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective b
    have he (d) : Nonempty (SSet.Edge ((mapSpacePre (P.componentι d) Y).app (op ⦋0⦌) f)
        ((mapSpacePre (P.componentι d) Y).app (op ⦋0⦌) g)) := by
      have := FurtherProofs.kanComplex_mapSpace (P.component d) (Y := Y)
      exact SSet.exists_edge_of_π₀_eq (congrFun h d)
    let e d := (he d).some
    refine SSet.π₀.sound ⟨glue fun d => (e d).edge, eq_of_restrict fun d => ?_,
      eq_of_restrict fun d => ?_⟩
    · refine Eq.trans ?_ (e d).src_eq
      exact congrArg ((mapSpace (P.component d) Y).δ 1) (restrict_glue (fun d => (e d).edge) d)
    · refine Eq.trans ?_ (e d).tgt_eq
      exact congrArg ((mapSpace (P.component d) Y).δ 0) (restrict_glue (fun d => (e d).edge) d)
  · intro a
    choose f hf using fun d => SSet.π₀.mk_surjective (a d)
    exact ⟨SSet.π₀.mk (glue f), funext fun d =>
      (congrArg SSet.π₀.mk (restrict_glue f d)).trans (hf d)⟩

/-- The component of a value depends only on the component of the argument. -/
theorem values_eq_of_mk_eq (a : SSet.π₀ (mapSpace P Y)) {p q : Vertices P}
    (h : SSet.π₀.mk p = SSet.π₀.mk q) : values a p = values a q := by
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective a
  let U := homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ P.X
  have key {p q : Vertices P} (e : SSet.Edge p q) :
      values (SSet.π₀.mk f) p = values (SSet.π₀.mk f) q := by
    let y := f.1.app (op ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op e.edge
    have hy (i : Fin 2) : Y.X.δ i y = f.1.app (op ⦋0⦌) (𝟙 _) (U.δ i e.edge) := by
      refine (ihom_app_map f.1 _ (SimplexCategory.δ i).op e.edge).symm.trans ?_
      exact congrArg (fun b => f.1.app _ b _) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    exact SSet.π₀.sound ⟨y, (hy 1).trans (congrArg _ e.src_eq), (hy 0).trans (congrArg _ e.tgt_eq)⟩
  have h' := (SSet.π₀.mk_eq_mk_iff p q).1 h
  clear h
  induction h' with
  | rel _ _ e => exact key e.some
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem nonempty_vertices_component (d : SSet.π₀ P.X) : Nonempty (Vertices (P.component d)) := by
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective d
  exact ⟨(fun _ => oneApp BZTwo.X _, ⟨x, fun f => by
    rw [(Quiver.Hom.unop_inj (Subsingleton.elim _ _) : f = 𝟙 _), Functor.map_id_apply]⟩)⟩

/-- A class of maps from a component has values in one component. -/
theorem exists_values_eq_component {d : SSet.π₀ P.X} (a : SSet.π₀ (mapSpace (P.component d) Y)) :
    ∃ c, ∀ p, values a p = c := by
  obtain ⟨q⟩ := nonempty_vertices_component d
  refine ⟨values a q, fun p => values_eq_of_mk_eq a (π₀_mk_prod_eq ?_ ?_)⟩
  · exact SSet.π₀.sound ⟨universalSpaceEdge _ p.1 q.1, universalSpaceEdge_δ_one _ _ _,
      universalSpaceEdge_δ_zero _ _ _⟩
  · exact (subsingleton_component _).elim _ _

/-- The restriction of a map of superspaces to a component. -/
noncomputable def componentMap (f : P ⟶ Q) (d : SSet.π₀ P.X) :
    P.component d ⟶ Q.component (SSet.mapπ₀ f.hom d) :=
  liftComponent (P.componentι d ≫ f) _ fun y => congrArg (SSet.mapπ₀ f.hom) (mk_component y)

theorem mapπ₀_pre_pre {P Q R : Superspace.{u}} (f : P ⟶ Q) (g : Q ⟶ R)
    (a : SSet.π₀ (mapSpace R Y)) :
    SSet.mapπ₀ (mapSpacePre f Y) (SSet.mapπ₀ (mapSpacePre g Y) a) =
      SSet.mapπ₀ (mapSpacePre (f ≫ g) Y) a := by
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  rfl

theorem mapπ₀_pre_post {P Q Y Z : Superspace.{u}} [SSet.KanComplex Y.X] [SSet.KanComplex Z.X]
    (f : P ⟶ Q) (g : Y ⟶ Z) (a : SSet.π₀ (mapSpace Q Y)) :
    SSet.mapπ₀ (mapSpacePre f Z) (SSet.mapπ₀ (mapSpacePost Q g) a) =
      SSet.mapπ₀ (mapSpacePost P g) (SSet.mapπ₀ (mapSpacePre f Y) a) := by
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  rfl

section Copies

variable {K S : Superspace.{u}} [SSet.KanComplex K.X] [SSet.KanComplex S.X]
  (e : ∀ (c : SSet.π₀ K.X) (P : Superspace.{u}),
    SSet.π₀ (mapSpace P S) ≃ SSet.π₀ (mapSpace P (K.component c)))

/-- The class of maps with given components of the values and a given class of maps to `S`. -/
noncomputable def ofCopies (P : Superspace.{u})
    (x : (SSet.π₀ P.X → SSet.π₀ K.X) × SSet.π₀ (mapSpace P S)) : SSet.π₀ (mapSpace P K) :=
  (Equiv.ofBijective _ (bijective_restrict P K)).symm fun d =>
    SSet.mapπ₀ (mapSpacePost _ (K.componentι (x.1 d)))
      (e (x.1 d) _ (SSet.mapπ₀ (mapSpacePre (P.componentι d) S) x.2))

/-- The restrictions to the components of the source. -/
theorem restrict_ofCopies (P : Superspace.{u})
    (x : (SSet.π₀ P.X → SSet.π₀ K.X) × SSet.π₀ (mapSpace P S)) (d : SSet.π₀ P.X) :
    SSet.mapπ₀ (mapSpacePre (P.componentι d) K) (ofCopies e P x) =
      SSet.mapπ₀ (mapSpacePost _ (K.componentι (x.1 d)))
        (e (x.1 d) _ (SSet.mapπ₀ (mapSpacePre (P.componentι d) S) x.2)) :=
  congrFun ((Equiv.ofBijective _ (bijective_restrict P K)).apply_symm_apply _) d

theorem bijective_ofCopies (P : Superspace.{u}) : Function.Bijective (ofCopies e P) := by
  constructor
  · rintro ⟨s, b⟩ ⟨s', b'⟩ h
    have h1 (d) := (restrict_ofCopies e P (s, b) d).symm.trans
      ((congrArg _ h).trans (restrict_ofCopies e P (s', b') d))
    obtain rfl : s = s' := by
      funext d
      obtain ⟨p⟩ := nonempty_vertices_component d
      exact (mem_range_post_componentι_iff.1 ⟨_, rfl⟩ p).symm.trans
        ((congrArg (values · p) (h1 d)).trans (mem_range_post_componentι_iff.1 ⟨_, rfl⟩ p))
    refine Prod.ext rfl ((bijective_restrict P S).1 (funext fun d => ?_))
    exact (e _ _).injective (injective_post_componentι _ (h1 d))
  · intro a
    have h (d : SSet.π₀ P.X) : ∃ c b, SSet.mapπ₀ (mapSpacePre (P.componentι d) K) a =
        SSet.mapπ₀ (mapSpacePost _ (K.componentι c)) (e c _ b) := by
      obtain ⟨c, hc⟩ := exists_values_eq_component (SSet.mapπ₀ (mapSpacePre (P.componentι d) K) a)
      obtain ⟨b, hb⟩ := mem_range_post_componentι_iff.2 hc
      exact ⟨c, (e c _).symm b, by rw [Equiv.apply_symm_apply, hb]⟩
    choose s b h using h
    obtain ⟨b', hb'⟩ := (bijective_restrict P S).2 b
    refine ⟨(s, b'), (bijective_restrict P K).1 (funext fun d => ?_)⟩
    refine (restrict_ofCopies e P (s, b') d).trans (Eq.trans ?_ (h d).symm)
    rw [← hb']

variable {e} (he : ∀ c {P Q : Superspace.{u}} (f : P ⟶ Q) a,
  e c P (SSet.mapπ₀ (mapSpacePre f S) a) = SSet.mapπ₀ (mapSpacePre f _) (e c Q a))

include he

/-- The classes of maps to `K` are natural. -/
theorem ofCopies_pre {P Q : Superspace.{u}} (f : P ⟶ Q)
    (x : (SSet.π₀ Q.X → SSet.π₀ K.X) × SSet.π₀ (mapSpace Q S)) :
    ofCopies e P (x.1 ∘ SSet.mapπ₀ f.hom, SSet.mapπ₀ (mapSpacePre f S) x.2) =
      SSet.mapπ₀ (mapSpacePre f K) (ofCopies e Q x) := by
  refine (bijective_restrict P K).1 (funext fun d => ?_)
  refine (restrict_ofCopies e P _ d).trans ?_
  have h : P.componentι d ≫ f = componentMap f d ≫ Q.componentι _ := rfl
  dsimp only
  rw [mapπ₀_pre_pre, mapπ₀_pre_pre, h, ← mapπ₀_pre_pre, ← mapπ₀_pre_pre, restrict_ofCopies,
    mapπ₀_pre_post, he]
  rfl

end Copies

end HigherFusion.Superspace
