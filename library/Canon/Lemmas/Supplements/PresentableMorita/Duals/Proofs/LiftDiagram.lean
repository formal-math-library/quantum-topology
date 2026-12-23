import Canon.Bridge.Proofs.InfinityCat.Rectification.Diagram
import Canon.Lemmas.FurtherTheory.GammaSectionsEvaluation
import Canon.Lemmas.InfinityCat.FamilySheaves.MemberTransfer
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RigidDiagrams

/-!
# The lifts of a diagram

For a coCartesian fibration `w : W ⟶ V` the lifts to `W` of the values of a diagram in `V` are a
diagram of infinity-categories, whose maps are given by coCartesian edges.

## Main definitions and results

* `Supplements.liftDiagram`
* `Supplements.restrictLiftDiagram`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat InfinityCat.Rectification InfinityCat.Straightening
open SSet hiding core coreMap
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace Supplements

section Values

variable {C D C' D' : SSet.{u}} {F : C ⟶ D} {F' : C' ⟶ D'} {a : C ⟶ C'} {b : D ⟶ D'} {d : D _⦋0⦌}

/-- The values are those of the functor of homotopy categories. -/
theorem isValue_iff [Quasicategory D] : IsValue F d ↔ (hoFunctor.map F).toFunctor.essImage
    (HomotopyCategory.mk (V := (truncation 2).obj D) d) := by
  constructor
  · rintro ⟨c, e, he⟩
    have h := (isInvertibleEdge_iff_isIso_homMk e).1 ((isInvertibleEdge_iff_edge e).1 he)
    exact ⟨HomotopyCategory.mk c, ⟨@asIso _ _ _ _ _ h⟩⟩
  · rintro ⟨X, ⟨i⟩⟩
    obtain ⟨c, rfl⟩ := HomotopyCategory.mk_surjective X
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := D) (x := F.app _ c) (y := d) i.hom
    refine ⟨c, e, (isInvertibleEdge_iff_edge e).2 ((isInvertibleEdge_iff_isIso_homMk e).2 ?_)⟩
    exact he ▸ i.isIso_hom

/-- Equivalences on both sides keep the values. -/
theorem isValue_iff_of_square (ha : IsEquivalence a) (hb : IsEquivalence b)
    (h : AreNaturallyEquivalent (F ≫ b) (a ≫ F')) : IsValue F d ↔ IsValue F' (b.app _ d) := by
  have := ha.1
  have := hb.1
  have := hb.2.1
  obtain ⟨i⟩ := h.nonempty_iso_hoFunctor
  have hA := isEquivalence_hoFunctor_map ha
  have hB := isEquivalence_hoFunctor_map hb
  rw [isValue_iff, isValue_iff]
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    exact ⟨(hoFunctor.map a).toFunctor.obj X,
      ⟨(i.app X).symm ≪≫ (hoFunctor.map b).toFunctor.mapIso e⟩⟩
  · rintro ⟨X, ⟨e⟩⟩
    let Y := (hoFunctor.map a).toFunctor.objPreimage X
    exact ⟨Y, ⟨(hoFunctor.map b).toFunctor.preimageIso (i.app Y ≪≫
      (hoFunctor.map F').toFunctor.mapIso ((hoFunctor.map a).toFunctor.objObjPreimageIso X) ≪≫ e)⟩⟩

end Values

section CoCartesianValues

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- The target of a coCartesian edge is equivalent to the value of the functor given by the edge. -/
theorem isValue_of_isCoCartesianEdge (hp : IsCoCartesianFibration p) {s t : S _⦋0⦌} {f : Edge s t}
    {T : (fibre p s : SSet.{u}) ⟶ fibre p t} (hT : IsAssociatedFunctor p f T) {ε : X _⦋1⦌}
    (hε : IsCoCartesianEdge p ε) (hf : p.app _ ε = f.edge) {y : (fibre p t : SSet.{u}) _⦋0⦌}
    (hy : X.δ 0 ε = y.1) : IsValue T y := by
  obtain ⟨h, hh, h₀, h₁⟩ := hT
  let x : (fibre p s : SSet.{u}) _⦋0⦌ := ⟨X.δ 1 ε, (vertex_mem_fibre_iff p _ _).2 <|
    (δ_naturality_apply p 1 ε).trans ((congrArg (S.δ 1) hf).trans f.src_eq)⟩
  have key : AreNaturallyEquivalent (SSet.const x ≫ T : Δ[0] ⟶ _) (SSet.const y) := by
    refine areNaturallyEquivalent_of_transformations hp f.tgt_eq (G := SSet.const x ▷ Δ[1] ≫ h)
      (G' := snd _ _ ≫ SSet.yonedaEquiv.symm ε) ⟨?_, fun k => ?_⟩ ⟨?_, fun k => ?_⟩ ?_ ?_ ?_
    · rw [Category.assoc, hh.1, whiskerRight_snd_assoc]
    · refine (congrArg (IsCoCartesianEdge p) ?_).mp (hh.2 x)
      rw [lift_whiskerRight_assoc, const_comp, InfinityCat.const_app_vertex]
    · rw [Category.assoc, yonedaEquiv_symm_comp, hf]
    · rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
      exact hε
    · rw [ι₀_comp_assoc, h₀, ι₀_snd_yonedaEquiv_symm, const_comp]
      rfl
    · rw [ι₁_comp_assoc, h₁, Category.assoc]
    · rw [ι₁_snd_yonedaEquiv_symm, hy, const_comp]
      rfl
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨e, he⟩ := key.exists_edge v
  exact (congrArg (IsValue T) (InfinityCat.const_app_vertex y v)).mp ⟨(SSet.const x).app _ v, e, he⟩

end CoCartesianValues

section Restriction

variable {I J : Type u} [Category.{0} I] [Category.{0} J] {C C' : SSet.{u}} {p : C ⟶ nerve I}
  {p' : C' ⟶ nerve J} {t : C' ⟶ C} {G : J ⥤ I}

/-- Arrows out of an object go to arrows out of its image, naturally. -/
theorem post_map (G : J ⥤ I) {j j' : J} (g : j ⟶ j') :
    Under.post (X := j') G ⋙ Under.map (G.map g) = Under.map g ⋙ Under.post (X := j) G :=
  CategoryTheory.Functor.ext (fun f => congrArg Under.mk (G.map_comp g f.hom).symm) fun f f' a =>
    Under.UnderMorphism.ext <| by
      refine Eq.trans ?_ (congrArg₂ (fun x y => x ≫ G.map a.right ≫ y)
        (under_eqToHom_right _) (under_eqToHom_right _)).symm
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Families of lifts restrict along functors, over the nerves. -/
theorem whiskerLeft_post_comp {j : J} {A : SSet.{u}} {s : A ⊗ nerve (Under (G.obj j)) ⟶ C}
    (hs : IsUnderSection p (G.obj j) s) :
    (A ◁ nerveMap (Under.post (X := j) G) ≫ s) ≫ p =
      (snd _ _ ≫ nerveMap (Under.forget j)) ≫ nerveMap G := by
  rw [Category.assoc, hs.1]
  rfl

/-- Families of lifts pull back along functors. -/
theorem isUnderSection_lift (hp : IsCoCartesianFibration p) (sq : IsPullback t p' p (nerveMap G))
    {j : J} {A : SSet.{u}} {s : A ⊗ nerve (Under (G.obj j)) ⟶ C}
    (hs : IsUnderSection p (G.obj j) s) :
    IsUnderSection p' j (sq.lift _ _ (whiskerLeft_post_comp hs)) := by
  refine ⟨sq.lift_snd _ _ _, fun v e => ?_⟩
  refine (isCoCartesianEdge_app_iff_of_isPullback hp sq _).1 ?_
  have := ConcreteCategory.congr_hom (NatTrans.congr_app
    (sq.lift_fst _ _ (whiskerLeft_post_comp hs)) (op ⦋1⦌))
    ((A.σ 0 v, e) : (A ⊗ nerve (Under j)).obj (op ⦋1⦌))
  exact (congrArg (IsCoCartesianEdge p) this).mpr (hs.2 v _)

/-- The lifts over a functor, restricted along the functor. -/
def restrictLiftSections (hp : IsCoCartesianFibration p) (sq : IsPullback t p' p (nerveMap G)) :
    G ⋙ straighten p ⟶ straighten p' where
  app j :=
    { app := fun m => ↾fun s => ⟨sq.lift _ _ (whiskerLeft_post_comp s.2),
        isUnderSection_lift hp sq s.2⟩
      naturality := fun m m' f => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext <| by
        refine sq.hom_ext ?_ ?_
        · refine (sq.lift_fst _ _ _).trans ?_
          exact (congrArg (SSet.stdSimplex.map f.unop ▷ _ ≫ ·)
            (sq.lift_fst _ _ (whiskerLeft_post_comp s.2))).symm
        · refine (sq.lift_snd _ _ _).trans ?_
          exact (congrArg (SSet.stdSimplex.map f.unop ▷ _ ≫ ·)
            (sq.lift_snd _ _ (whiskerLeft_post_comp s.2))).symm }
  naturality j j' g := NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun s =>
    Subtype.ext <| by
      refine sq.hom_ext ?_ ?_
      · refine (sq.lift_fst _ _ _).trans ?_
        refine Eq.trans ?_ (congrArg (_ ◁ nerveMap (Under.map g) ≫ ·)
          (sq.lift_fst _ _ (whiskerLeft_post_comp s.2))).symm
        refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
        refine congrArg (s.1.app Δ) (Prod.ext rfl ?_)
        exact congrArg (z.2 ⋙ ·) (post_map G g)
      · refine (sq.lift_snd _ _ _).trans ?_
        exact (congrArg (_ ◁ nerveMap (Under.map g) ≫ ·)
          (sq.lift_snd _ _ (whiskerLeft_post_comp s.2))).symm)

/-- The identity of an object goes to that of its image. -/
theorem idChain_post (G : J ⥤ I) (j : J) (Δ : SimplexCategoryᵒᵖ) :
    idChain j Δ ⋙ Under.post (X := j) G = idChain (G.obj j) Δ :=
  CategoryTheory.Functor.ext (fun _ => congrArg Under.mk (G.map_id j)) fun _ _ _ =>
    Under.UnderMorphism.ext <| by
      refine Eq.trans ?_ (congrArg₂ (fun x y => x ≫ 𝟙 (G.obj j) ≫ y)
        (under_eqToHom_right _) (under_eqToHom_right _)).symm
      refine Eq.trans (G.map_id j) ?_
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An object as a vertex of the nerve. -/
abbrev nervePoint (i : I) : (nerve I) _⦋0⦌ := nerveEquiv.symm i

/-- The vertex of an object goes to that of its image. -/
theorem nerveMap_nervePoint (G : J ⥤ I) (j : J) :
    (nerveMap G).app (op ⦋0⦌) (nervePoint j) = nervePoint (G.obj j) :=
  ComposableArrows.ext₀ rfl

/-- The comparison of the fibres over an object and over its image. -/
def fibreMap (sq : IsPullback t p' p (nerveMap G)) (j : J) :
    (fibre p' (nervePoint j) : SSet.{u}) ⟶ fibre p (nervePoint (G.obj j)) :=
  Subcomplex.lift ((fibre p' (nervePoint j)).ι ≫ t) (range_le_fibre p _ _ <| by
    rw [Category.assoc, sq.w, ← Category.assoc, fibre_ι_comp, const_comp, nerveMap_nervePoint])

/-- The fibres over an object and over its image agree. -/
theorem isIso_fibreMap (sq : IsPullback t p' p (nerveMap G)) (j : J) : IsIso (fibreMap sq j) := by
  have key : ∀ (s : (nerve I) _⦋0⦌) (h : (nerveMap G).app (op ⦋0⦌) (nervePoint j) = s)
      (φ : (fibre p' (nervePoint j) : SSet.{u}) ⟶ fibre p s),
      φ ≫ (fibre p s).ι = (fibre p' (nervePoint j)).ι ≫ t → IsIso φ := by
    rintro _ rfl φ hφ
    have : φ = (fibreIsoOfIsPullback sq (nervePoint j)).hom :=
      (cancel_mono (fibre p _).ι).1 (hφ.trans (fibreIsoOfIsPullback_hom_ι sq _).symm)
    rw [this]
    infer_instance
  exact key _ (nerveMap_nervePoint G j) _ (Subcomplex.lift_ι _ _)

/-- Evaluation at the identity, into the fibre. -/
abbrev evalPoint (p : C ⟶ nerve I) (i : I) :
    (straighten p).obj i ⟶ (fibre p (nervePoint i) : SSet.{u}) :=
  evalFibre p i

/-- Restriction along a functor keeps the value at the identity. -/
theorem restrictLiftSections_evalPoint (hp : IsCoCartesianFibration p)
    (sq : IsPullback t p' p (nerveMap G)) (j : J) :
    (restrictLiftSections hp sq).app j ≫ evalPoint p' j ≫ fibreMap sq j = evalPoint p
    (G.obj j) := by
  refine (cancel_mono (fibre p (nervePoint (G.obj j))).ι).1 ?_
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun s => ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (sq.lift_fst _ _ (whiskerLeft_post_comp s.2)) Δ)
      ((genericSimplex Δ, idChain j Δ) :
        (SSet.stdSimplex.obj Δ.unop ⊗ nerve (Under j) : SSet.{u}).obj Δ)).trans ?_
  exact congrArg (s.1.app Δ) (Prod.ext rfl (idChain_post G j Δ))

/-- Evaluation at the identity is an equivalence. -/
theorem isEquivalence_evalPoint (hp : IsCoCartesianFibration p) (i : I) :
    IsEquivalence (evalPoint p i) := by
  have := hp.1
  have := quasicategory_fibre p (nervePoint i)
  have : Quasicategory ((straighten p).obj i) := quasicategory_straightenObj hp i
  exact isEquivalence_of_trivialFibration _ fun k =>
    rlp_evalFibre hp i _ (MorphismProperty.monomorphisms.infer_property _)

/-- **Restriction of lifts along a functor is an equivalence.** -/
theorem isEquivalence_restrictLiftSections (hp : IsCoCartesianFibration p)
    (sq : IsPullback t p' p (nerveMap G)) (j : J) :
    IsEquivalence ((restrictLiftSections hp sq).app j) := by
  have := isIso_fibreMap sq j
  have h := isEquivalence_evalPoint hp (G.obj j)
  have h' := isEquivalence_evalPoint (hp.of_isPullback sq) j
  rw [← restrictLiftSections_evalPoint hp sq j, ← Category.assoc] at h
  have e := h.iso_comp_iso (Iso.refl _) (asIso (fibreMap sq j)).symm
  simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom, asIso_inv, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id] at e
  exact h'.of_comp_right e

end Restriction

section Lifts

variable {I J : Type u} [Category.{0} I] [Category.{0} J] {W V : SSet.{u}} {w : W ⟶ V}

/-- The diagram of the lifts to `W` of the values of a diagram in `V`. -/
def liftDiagram (w : W ⟶ V) (A : nerve I ⟶ V) : I ⥤ SSet.{u} :=
  straighten (pullback.snd w A)

variable (hw : IsCoCartesianFibration w) (A : nerve I ⟶ V)

include hw in
/-- The base change to the diagram is a coCartesian fibration. -/
theorem isCoCartesianFibration_snd : IsCoCartesianFibration (pullback.snd w A) :=
  hw.of_isPullback (IsPullback.of_hasPullback w A)

include hw in
/-- The lifts form infinity-categories. -/
theorem quasicategory_liftDiagram (i : I) : Quasicategory ((liftDiagram w A).obj i) :=
  quasicategory_straightenObj (isCoCartesianFibration_snd hw A) i

/-- The value of a lift, in the fibre. -/
def liftFibre (w : W ⟶ V) (A : nerve I ⟶ V) (i : I) :
    (liftDiagram w A).obj i ⟶ (fibre w (A.app _ (nervePoint i)) : SSet.{u}) :=
  evalPoint _ i ≫ (fibreIsoOfIsPullback (IsPullback.of_hasPullback w A) (nervePoint i)).hom

include hw in
/-- A lift is determined by its value. -/
theorem isEquivalence_liftFibre (i : I) : IsEquivalence (liftFibre w A i) := by
  have h := (isEquivalence_evalPoint (isCoCartesianFibration_snd hw A) i).iso_comp_iso
    (Iso.refl _) (fibreIsoOfIsPullback (IsPullback.of_hasPullback w A) (nervePoint i))
  rwa [Iso.refl_hom, Category.id_comp] at h

include hw in
/-- The maps of the diagram of lifts are given by coCartesian edges. -/
theorem areNaturallyEquivalent_liftFibre {i j : I} (f : i ⟶ j)
    {T : (fibre w (A.app _ (nervePoint i)) : SSet.{u}) ⟶ fibre w (A.app _ (nervePoint j))}
    (hT : IsAssociatedFunctor w ((nerve.edgeMk f).map A) T) :
    AreNaturallyEquivalent ((liftDiagram w A).map f ≫ liftFibre w A j) (liftFibre w A i ≫ T) := by
  have sq := IsPullback.of_hasPullback w A
  have h : AreNaturallyEquivalent ((liftDiagram w A).map f ≫ evalPoint _ j)
      (evalPoint _ i ≫ (fibreIsoOfIsPullback sq (nervePoint i)).hom ≫ T ≫
        (fibreIsoOfIsPullback sq (nervePoint j)).inv) :=
    areNaturallyEquivalent_map_evalFibre (isCoCartesianFibration_snd hw A) f
      (hT.of_isPullback sq (nerve.edgeMk f))
  have key : ∀ {X Y Z Z' Z'' : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (T : Z ⟶ Z') (e : Z'' ≅ Z'),
      (a ≫ b ≫ T ≫ e.inv) ≫ e.hom = (a ≫ b) ≫ T := by simp
  exact (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _) (key _ _ _ _)).mp
    (h.comp_right (fibreIsoOfIsPullback sq (nervePoint j)).hom)

include hw in
/-- The values of the maps of the diagram of lifts. -/
theorem isValue_liftDiagram_map_iff {i j : I} (f : i ⟶ j)
    {T : (fibre w (A.app _ (nervePoint i)) : SSet.{u}) ⟶ fibre w (A.app _ (nervePoint j))}
    (hT : IsAssociatedFunctor w ((nerve.edgeMk f).map A) T)
    (y : ((liftDiagram w A).obj j) _⦋0⦌) :
    IsValue ((liftDiagram w A).map f) y ↔ IsValue T ((liftFibre w A j).app _ y) :=
  isValue_iff_of_square (isEquivalence_liftFibre hw A i) (isEquivalence_liftFibre hw A j)
    (areNaturallyEquivalent_liftFibre hw A f hT)

/-- Equivalences on both sides keep decompositions into products. -/
theorem isEquivalence_pi_lift_of_square {ι : Type} {X X' : SSet.{u}} {Y Y' : ι → SSet.{u}}
    {a : X ⟶ X'} {b : ∀ c, Y c ⟶ Y' c} {G : ∀ c, X ⟶ Y c} {F : ∀ c, X' ⟶ Y' c}
    (ha : IsEquivalence a) (hb : ∀ c, IsEquivalence (b c)) (hF : IsEquivalence (Pi.lift F))
    (h : ∀ c, AreNaturallyEquivalent (G c ≫ b c) (a ≫ F c)) : IsEquivalence (Pi.lift G) := by
  have := fun c => (hb c).1
  have := fun c => (hb c).2.1
  have hb' : IsEquivalence (Limits.Pi.map b) :=
    IsEquivalence.piMap hb (quasicategory_pi _) (quasicategory_pi _)
  refine hb'.of_comp_right ((ha.comp hF).of_areNaturallyEquivalent ?_)
  have e₁ : a ≫ Pi.lift F = Pi.lift fun c => a ≫ F c := Pi.hom_ext _ _ fun c => by simp
  have e₂ : Pi.lift G ≫ Limits.Pi.map b = Pi.lift fun c => G c ≫ b c :=
    Pi.hom_ext _ _ fun c => by simp
  rw [e₁, e₂]
  exact AreNaturallyEquivalent.pi_lift fun c => (h c).symm

include hw in
/-- The lifts decompose into a product when the fibres do. -/
theorem isEquivalence_liftDiagram_pi {ι : Type} {i : I} {j : ι → I} (f : ∀ c, i ⟶ j c)
    {T : ∀ c, (fibre w (A.app _ (nervePoint i)) : SSet.{u}) ⟶
      fibre w (A.app _ (nervePoint (j c)))}
    (hT : ∀ c, IsAssociatedFunctor w ((nerve.edgeMk (f c)).map A) (T c))
    (h : IsEquivalence (Pi.lift T)) :
    IsEquivalence (Pi.lift fun c => (liftDiagram w A).map (f c)) :=
  isEquivalence_pi_lift_of_square (isEquivalence_liftFibre hw A i)
    (fun c => isEquivalence_liftFibre hw A (j c)) h
    fun c => areNaturallyEquivalent_liftFibre hw A (f c) (hT c)

include hw in
/-- Invertible edges give equivalences of the lifts. -/
theorem isEquivalence_liftDiagram_map [Quasicategory V] {i j : I} (f : i ⟶ j)
    (h : V.IsInvertibleEdge ((nerve.edgeMk f).map A).edge) :
    IsEquivalence ((liftDiagram w A).map f) := by
  obtain ⟨T, hT⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hw
    ((nerve.edgeMk f).map A)
  have hT' := hT.isEquivalence_of_isInvertibleEdge hw h
  have := hT'.2.1
  exact (isEquivalence_liftFibre hw A j).of_comp_right
    (((isEquivalence_liftFibre hw A i).comp hT').of_areNaturallyEquivalent
      (areNaturallyEquivalent_liftFibre hw A f hT).symm)

/-- The base change to a restricted diagram is a base change. -/
theorem isPullback_restrictDiagram (w : W ⟶ V) (A : nerve I ⟶ V) (G : J ⥤ I) :
    IsPullback (pullback.lift (pullback.fst w (nerveMap G ≫ A)) (pullback.snd _ _ ≫ nerveMap G)
        (by rw [pullback.condition, Category.assoc])) (pullback.snd w (nerveMap G ≫ A))
      (pullback.snd w A) (nerveMap G) := by
  refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback w A)
  · rw [pullback.lift_fst]
    exact IsPullback.of_hasPullback w _
  · exact pullback.lift_snd _ _ _

/-- The lifts of the values of a diagram and of a restricted diagram. -/
def restrictLiftDiagram (hw : IsCoCartesianFibration w) (A : nerve I ⟶ V) (G : J ⥤ I) :
    G ⋙ liftDiagram w A ⟶ liftDiagram w (nerveMap G ≫ A) :=
  restrictLiftSections (isCoCartesianFibration_snd hw A) (isPullback_restrictDiagram w A G)

/-- The lifts of the values of a restricted diagram are those of the values of the diagram. -/
theorem isEquivalence_restrictLiftDiagram (hw : IsCoCartesianFibration w) (A : nerve I ⟶ V)
    (G : J ⥤ I) (j : J) : IsEquivalence ((restrictLiftDiagram hw A G).app j) :=
  isEquivalence_restrictLiftSections _ _ j

end Lifts

end Supplements
