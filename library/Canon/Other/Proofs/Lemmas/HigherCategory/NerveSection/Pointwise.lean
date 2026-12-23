import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtended
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Cylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ConstantCylinder

/-!
# Left extended sections, object by object

Whether a section over the nerve of `D` is left extended along `j : D₀ ⥤ D` is read at each `d`
off the cocone it gives in the value at the base of `d`; at objects in the image of a full and
faithful `j` this cocone is always a colimit cocone.

## Main results

* `Canon.NerveSection.isLeftExtended_of_atObject`
* `Canon.NerveSection.isColimitCylinder_atObject_obj`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Limits

universe u

namespace Canon.NerveSection

variable {I D D₀ : Type} [SmallCategory I] [SmallCategory D] [SmallCategory D₀]

/-- The arrows of the prism on the objects over `d` to `d`. -/
abbrev commaToConst (j : D₀ ⥤ D) (d : D) : commaProj j d ⟶ (Functor.const _).obj d :=
  mk₁ToConst _

variable {G : D ⥤ I} {F : I ⥤ SSet.{u}} (j : D₀ ⥤ D) (d : D)

/-- A section over the prism on the objects over `d`, pushed forward to the base of `d`. -/
def atObject (T : NerveSection (nerveMap (commaProj j d ⋙ G)) F) :
    SSet.uliftFunctor.{u, 0}.obj (nerve (Fin 2 × CostructuredArrow j d)) ⟶ F.obj (G.obj d) :=
  pushforwardNerve T
    { app := fun w ↦ G.map ((commaToConst j d).app w)
      naturality := fun _ _ φ ↦
        ((G.map_comp _ _).symm.trans (congrArg G.map
          (((commaToConst j d).naturality φ).trans (Category.comp_id _)))).trans
            (Category.comp_id _).symm }

/-- The diagram on the objects of `D₀` over `d` that a section over `D₀` gives in the value at the
base of `d`. -/
def leftDiagram (t₀ : NerveSection (nerveMap j ≫ nerveMap G) F) :
    SSet.uliftFunctor.{u, 0}.obj (nerve (CostructuredArrow j d)) ⟶ F.obj (G.obj d) :=
  pushforwardNerve (G := CostructuredArrow.proj j d ⋙ j ⋙ G)
    (t₀.pullback (nerveMap (CostructuredArrow.proj j d)))
    { app := fun x ↦ G.map x.hom
      naturality := fun _ _ f ↦
        ((G.map_comp _ _).symm.trans (congrArg G.map (CostructuredArrow.w f))).trans
          (Category.comp_id _).symm }

variable {j d}

/-- Pushing forward along an arrow out of the base of `d` factors through the value at `d`. -/
theorem pushforwardNerve_eq_atObject (T : NerveSection (nerveMap (commaProj j d ⋙ G)) F) {c : I}
    (h : G.obj d ⟶ c) (β : commaProj j d ⋙ G ⟶ (Functor.const _).obj c)
    (hβ : ∀ x : CostructuredArrow j d, HEq (β.app (1, x)) h) :
    pushforwardNerve T β = atObject j d T ≫ F.map h := by
  have hc : ∀ (e : Fin 2) (x : CostructuredArrow j d),
      (commaProj j d).map (X := (e, x)) (Y := (Fin.last 1, x))
        (CategoryTheory.Prod.mkHom (homOfLE (Fin.le_last e)) (𝟙 x)) =
          (commaToConst j d).app (e, x) := fun e x ↦
    match e with
    | 0 => Category.comp_id _
    | 1 => Category.comp_id _
  have key : ∀ w, β.app w = G.map ((commaToConst j d).app w) ≫ h := by
    rintro ⟨e, x⟩
    let φ : ((e, x) : Fin 2 × CostructuredArrow j d) ⟶ (Fin.last 1, x) :=
      CategoryTheory.Prod.mkHom (homOfLE (Fin.le_last e)) (𝟙 x)
    have hn : G.map ((commaProj j d).map φ) ≫ β.app (Fin.last 1, x) = β.app (e, x) :=
      (β.naturality φ).trans (Category.comp_id _)
    exact hn.symm.trans (congr_arg₂ (· ≫ ·) (congrArg G.map (hc e x)) (eq_of_heq (hβ x)))
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨w⟩ ↦ ?_
  refine (congrArg (fun q ↦ (F.map q).app m (T.app w)) (key _)).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) m) _

/-- A section is left extended if at each object, after every arrow out of its base, the cocone in
its value there is a colimit cocone. -/
theorem isLeftExtended_of_atObject (t : NerveSection (nerveMap G) F)
    (ht : ∀ (d : D) (c : I) (h : G.obj d ⟶ c), SSet.IsColimitCylinder
      (nerveCylinder _ ≫ atObject j d (t.pullback (nerveMap (commaProj j d))) ≫ F.map h)
      ((F.map h).app _ (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d)))) :
    t.IsLeftExtended j := fun d c h β hβ ↦ by
  have key : ∀ φ, φ = atObject j d (t.pullback (nerveMap (commaProj j d))) ≫ F.map h →
      ∃ H : SSet.Homotopy (SSet.ι₀ ≫ nerveCylinder _ ≫ φ)
        (SSet.const ((F.map h).app _ (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d)))),
        H.h = nerveCylinder _ ≫ φ ∧ SSet.IsColimitCocone_o (SSet.coconeSpace_o.ofHomotopy H) := by
    rintro _ rfl
    exact (ht d c h).exists_homotopy
  exact key _ (pushforwardNerve_eq_atObject _ h β hβ)

/-- At a constant chain, a section has the degeneracy of its value at the vertex. -/
theorem app_vertex (t : NerveSection (nerveMap G) F) {m : SimplexCategoryᵒᵖ}
    (θ : op ⦋0⦌ ⟶ m) {w : ComposableArrows D m.unop.len}
    (e : (w : (nerve D).obj m) = (nerve D).map θ (ComposableArrows.mk₀ d)) (a : w.right ⟶ d)
    (ha : HEq a (𝟙 d)) :
    (F.map (G.map a)).app m (t.app (m := m) w) =
      (F.obj (G.obj d)).map θ (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d)) := by
  subst e
  obtain rfl := eq_of_heq ha
  refine Eq.trans ?_ (t.compat θ (ComposableArrows.mk₀ d : (nerve D).obj (op ⦋0⦌)))
  refine congrArg (fun q ↦ (F.map q).app m _) ?_
  exact (Category.id_comp _).symm

/-- At a chain over a constant one, the map into the value at `d` has the degeneracy of the value
at `d`. -/
theorem atObject_app_vertex (t : NerveSection (nerveMap G) F) {m : SimplexCategoryᵒᵖ}
    (θ : op ⦋0⦌ ⟶ m) (w : ComposableArrows (Fin 2 × CostructuredArrow j d) m.unop.len)
    (e : (w ⋙ commaProj j d : ComposableArrows D m.unop.len) =
      ((nerve D).map θ (ComposableArrows.mk₀ d) : ComposableArrows D m.unop.len))
    (ha : HEq ((commaToConst j d).app w.right) (𝟙 d)) :
    (atObject j d (t.pullback (nerveMap (commaProj j d)))).app m ⟨w⟩ =
      (F.obj (G.obj d)).map θ (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d)) :=
  app_vertex t θ (w := w ⋙ commaProj j d) e ((commaToConst j d).app w.right) ha

/-- The cocone of a section at `d` has the value at `d` as its point. -/
theorem ι₁_atObject (t : NerveSection (nerveMap G) F) :
    SSet.ι₁ ≫ nerveCylinder.{u} _ ≫ atObject j d (t.pullback (nerveMap (commaProj j d))) =
      SSet.const (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d)) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨y⟩ ↦ ?_
  let w : ComposableArrows (Fin 2 × CostructuredArrow j d) m.unop.len :=
    ((nerveCylinder.{u} _).app m ((SSet.ι₁ : _ ⟶ _ ⊗ Δ[1]).app m
      (⟨y⟩ : (SSet.uliftFunctor.{u, 0}.obj (nerve (CostructuredArrow j d))).obj m))).down
  refine atObject_app_vertex t (SimplexCategory.const m.unop ⦋0⦌ 0).op w ?_ HEq.rfl
  exact nerve_eq_const _ d (fun _ ↦ rfl) fun _ ↦ (Category.id_comp _).trans rfl

/-- At an object in the image the cocone of a section is a colimit cocone. -/
theorem isColimitCylinder_atObject_obj [j.Full] [j.Faithful] (t : NerveSection (nerveMap G) F)
    (d₀ : D₀) {c : I} [SSet.Quasicategory (F.obj c)] (h : G.obj (j.obj d₀) ⟶ c) :
    SSet.IsColimitCylinder
      (nerveCylinder _ ≫ atObject j _ (t.pullback (nerveMap (commaProj j (j.obj d₀)))) ≫ F.map h)
      ((F.map h).app _ (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ (j.obj d₀)))) := by
  let T : CostructuredArrow j (j.obj d₀) := CostructuredArrow.mk (𝟙 _)
  let Φ : Discrete PUnit.{1} ⥤ CostructuredArrow j (j.obj d₀) := (Functor.const _).obj T
  have huniq : ∀ {x : CostructuredArrow j (j.obj d₀)} (f g : x ⟶ T), f = g := fun f g ↦
    CostructuredArrow.hom_ext _ _ (j.map_injective
      ((((Category.comp_id _).symm.trans (CostructuredArrow.w f))).trans
        ((Category.comp_id _).symm.trans (CostructuredArrow.w g)).symm))
  have hΦ : ∀ x, IsWeakEquivalence (terminal.from (nerve (StructuredArrow x Φ))) := fun x ↦ by
    let X₀ : StructuredArrow x Φ := StructuredArrow.mk (Y := ⟨⟨⟩⟩)
      (CostructuredArrow.homMk (j.preimage x.hom)
        ((Category.comp_id _).trans (j.map_preimage _)) : x ⟶ T)
    exact isWeakEquivalence_terminalFrom_nerve_of_natTrans (𝟭 _) X₀ (𝟙 _)
      { app := fun Y ↦ StructuredArrow.homMk (Discrete.eqToHom (Subsingleton.elim _ _)) (huniq _ _)
        naturality := fun _ _ _ ↦ StructuredArrow.ext _ _ (Subsingleton.elim _ _) }
  have hk : SSet.ι₁ ≫ nerveCylinder.{u} _ ≫
      atObject j _ (t.pullback (nerveMap (commaProj j (j.obj d₀)))) ≫ F.map h =
        SSet.const ((F.map h).app _ (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ (j.obj d₀)))) := by
    rw [reassoc_of% ι₁_atObject t]
    exact SSet.const_comp _ _
  refine (SSet.IsColimitCylinder.precomp_iff hk (SSet.uliftFunctor.{u, 0}.map (nerveMap Φ))
    fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final Φ hΦ H H').1 ?_
  convert isColimitCylinder_const
    (isWeakEquivalence_terminalFrom_nerve_of_natTrans (D := Discrete PUnit.{1}) (𝟭 _) ⟨⟨⟩⟩ (𝟙 _)
      { app := fun _ ↦ Discrete.eqToHom (Subsingleton.elim _ _)
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ })
    ((F.map h).app _ (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ (j.obj d₀)))) using 1
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨y⟩, e⟩ ↦ ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply (F.map h) (SimplexCategory.const m.unop ⦋0⦌ 0).op _)
  let w : ComposableArrows (Fin 2 × CostructuredArrow j (j.obj d₀)) m.unop.len :=
    ((nerveCylinder.{u} _).app m ((SSet.uliftFunctor.{u, 0}.map (nerveMap Φ) ▷ Δ[1]).app m
      ((⟨y⟩, e) : (SSet.uliftFunctor.{u, 0}.obj (nerve (Discrete PUnit.{1})) ⊗ Δ[1]).obj m))).down
  have hT : ∀ (s s' : Fin 2) (hle : s ≤ s')
      (pf : (commaProj j (j.obj d₀)).obj (s, T) = (commaProj j (j.obj d₀)).obj (s', T)),
      (commaProj j (j.obj d₀)).map (X := (s, T)) (Y := (s', T))
        (CategoryTheory.Prod.mkHom (homOfLE hle) (𝟙 T)) = eqToHom pf := fun s s' hle pf ↦ by
    match s, s' with
    | 0, 0 => exact (Category.id_comp _).trans (j.map_id _)
    | 0, 1 => exact Category.id_comp _
    | 1, 0 => exact absurd hle (by decide)
    | 1, 1 => exact Category.id_comp _
  refine congrArg ((F.map h).app m)
    (atObject_app_vertex t (SimplexCategory.const m.unop ⦋0⦌ 0).op w ?_ ?_)
  · refine nerve_eq_const _ (j.obj d₀) (fun i ↦ ?_) fun {i i'} f ↦ ?_
    · show (commaProj j (j.obj d₀)).obj ((SSet.stdSimplex.objEquiv e).toOrderHom i, T) = _
      generalize (SSet.stdSimplex.objEquiv e).toOrderHom i = s
      match s with
      | 0 => rfl
      | 1 => rfl
    · exact hT ((SSet.stdSimplex.objEquiv e).toOrderHom i)
        ((SSet.stdSimplex.objEquiv e).toOrderHom i')
        ((SSet.stdSimplex.objEquiv e).toOrderHom.monotone f.le) _
  · show HEq ((commaToConst j (j.obj d₀)).app
      ((SSet.stdSimplex.objEquiv e).toOrderHom (Fin.last _), T)) _
    generalize (SSet.stdSimplex.objEquiv e).toOrderHom (Fin.last _) = s
    match s with
    | 0 => exact HEq.rfl
    | 1 => exact HEq.rfl

end Canon.NerveSection
