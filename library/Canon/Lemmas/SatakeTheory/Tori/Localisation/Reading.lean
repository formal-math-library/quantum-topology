import Canon.Lemmas.LanglandsSpectral.CF.SectionsPullback
import Canon.Lemmas.SatakeTheory.Tori.Scalars.CorrespondenceSpan

/-!
# Sections of a family on correspondences given by points

Let `g : D ⥤ O` be a functor to a category of operators whose values have one position, which the
values of maps keep, and let `K` be a space over `B` to which the points over the images of the
operations of `D` map.  A coCartesian section of the coefficients along `K` is read at these points,
and gives a section over `N(D)` of the family on correspondences: at an object the section of the
points over its identity, and along a map the identity at the points over its image.

The construction is strictly natural: in `D`, in `K`, and under the maps of families over spans.

## Main definitions and results

* `SatakeTheory.HasOnePosition`: the condition on `g`.
* `SatakeTheory.imagePoints`: the points over the images of operations.
* `SatakeTheory.reading`: the sections given by points.
* `SatakeTheory.lift_const_reading`: their value at an object.
* `SatakeTheory.whiskerLeft_reading`: the restriction along a functor to `D`.
* `SatakeTheory.whiskerRight_reading`: sections restricted along a map of spaces.
* `SatakeTheory.reading_span`: the map of families over a span.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace SatakeTheory

variable {D O : Type w} [Category.{0} D] [Category.{0} O] {π : O ⥤ FinPtd.{w}} {g : D ⥤ O} {n m : ℕ}

/-- Every value has one position, and the maps keep it. -/
structure HasOnePosition (F : D ⥤ FinPtd.{w}) : Prop where
  /-- There is one position. -/
  card (d : D) : (F.obj d).card = 1
  /-- It is kept. -/
  isSome {d d' : D} (f : d ⟶ d') (s : Fin (F.obj d).card) : (positionMap F f s).isSome

namespace HasOnePosition

variable (h : HasOnePosition (g ⋙ π))
include h

/-- Positions are equal. -/
theorem eq {d : D} (r s : Fin (π.obj (g.obj d)).card) : r = s :=
  (Fin.cast_injective (h.card d)) (Subsingleton.elim _ _)

/-- Every position lies under the output of a part. -/
theorem leaves {σ : ComposableArrows D n} (x : SubOperation π (σ ⋙ g)) :
    x.leaves = Finset.univ := by
  refine Finset.eq_univ_iff_forall.2 fun s => SubOperation.mem_leaves.2 ?_
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (h.isSome (σ.map (homOfLE x.le_last)) s)
  exact ht.trans (congrArg some (h.eq t _))

/-- A part has one position. -/
theorem card_leaves {σ : ComposableArrows D n} (x : SubOperation π (σ ⋙ g)) :
    x.leaves.card = 1 :=
  (congrArg Finset.card (h.leaves x)).trans ((Finset.card_univ.trans (Fintype.card_fin _)).trans
    (h.card _))

/-- The positions of the parts of a chain are constant. -/
theorem toFinPtd_eq (σ : ComposableArrows D n) : SubOperation.toFinPtd (π := π) (σ ⋙ g) =
    (Functor.const (SubOperation π (σ ⋙ g))).obj (FinPtd.of.{w} 1) := by
  refine CategoryTheory.Functor.hext (fun x => congrArg FinPtd.of (h.card_leaves x)) fun x y f => ?_
  have key : ∀ {c c' : ℕ} (_ : c = 1) (_ : c' = 1) (g : Fin c → Option (Fin c')),
      (∀ i, (g i).isSome) → HEq g (some : Fin 1 → Option (Fin 1)) := by
    rintro _ _ rfl rfl g hg
    exact heq_of_eq (funext fun i => by
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hg i)
      rw [hj, Subsingleton.elim j i])
  refine key (h.card_leaves x) (h.card_leaves y) (SubOperation.leavesMap f) fun i => ?_
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1
    (h.isSome (σ.map (homOfLE f.level_le)) (x.leaves.orderEmbOfFin rfl i))
  rw [SubOperation.leavesMap, show positionMap π ((σ ⋙ g).map (homOfLE f.level_le)) _ = some t from
    ht, Option.bind_some, dif_pos ((h.leaves y).symm ▸ Finset.mem_univ t)]
  rfl

end HasOnePosition

variable (g) in
/-- The parts of the image of a chain as parts of the chain. -/
def imageParts (σ : ComposableArrows D n) : SubOperation π (σ ⋙ g) ⥤ SubOperation (g ⋙ π) σ where
  obj x := ⟨x.first, x.level, x.last, x.first_le, x.le_last, x.root⟩
  map f := ⟨f.first_le, f.level_le, f.last_le, f.map_root⟩

variable {B E W K : SSet.{w}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B)
  (p : E ⟶ B ⊗ NFin.{w}) (a : K ⟶ B)

variable (g) in
/-- The points over the images of operations. -/
abbrev imagePoints : SSet.{w} :=
  pullback (nerveMap (Operation.along g π)) ω

/-- The points over the parts of the image of a chain, over images of operations. -/
def toImagePoints (σ : ComposableArrows D n) : partPoints ω (σ ⋙ g) ⟶ imagePoints g ω :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (imageParts g σ ⋙ SubOperation.toOperation σ))
    (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition)

variable (h : HasOnePosition (g ⋙ π)) (ζ : imagePoints g ω ⟶ K) (hζ : ζ ≫ a = pullback.snd _ _ ≫ β)

/-- The points over the parts of the image of a chain in the space `K`, with their level. -/
def readPoints (σ : ComposableArrows D n) : partPoints ω (σ ⋙ g) ⟶ K ⊗ Δ[n] :=
  lift (toImagePoints ω σ ≫ ζ) (pullback.fst _ _ ≫ SubOperation.levelMap _)

/-- The sections of the coefficients along `K`. -/
abbrev sectionsAlong : SSet.{w} :=
  underlying (coCartesianSectionsProj p (a ▷ NFin.{w}))

/-- An edge at which the levels of a section are constant goes to an edge of a vertex. -/
theorem lift_whiskerLeft_app {P K L S E : SSet.{w}} (f : P ⟶ K) (l : P ⟶ L) (s : L ⟶ S)
    (e : K ⊗ S ⟶ E) {v : S _⦋0⦌} {z : P _⦋1⦌}
    (h : s.app _ (l.app _ z) = (SSet.const v : K ⟶ S).app _ (f.app _ z)) :
    (lift f l ≫ K ◁ s ≫ e).app _ z = e.app _ ((lift (𝟙 K) (SSet.const v)).app _ (f.app _ z)) :=
  congrArg (e.app _) (Prod.ext rfl h)

/-- A simplex at a constant edge. -/
theorem yonedaEquiv_symm_app_const {K S : SSet.{w}} {m : SimplexCategory} (x : S.obj (op m))
    (i : Fin (m.len + 1)) (z : K _⦋1⦌) :
    (SSet.yonedaEquiv.symm x).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ m i)) =
      (SSet.const (S.map (SimplexCategory.const ⦋0⦌ m i).op x) : K ⟶ S).app (op ⦋1⦌) z :=
  (S.map_comp_apply (SimplexCategory.const ⦋0⦌ m i).op _ x : _)

/-- The values of a simplex of sections at the points over the parts of the image of a chain. -/
def readSimplex {d : SimplexCategoryᵒᵖ} (x : (sectionsAlong p a).obj d)
    (σ : ComposableArrows D d.unop.len) : partPoints ω (σ ⋙ g) ⟶ E :=
  readPoints ω ζ σ ≫ K ◁ SSet.yonedaEquiv.symm x ≫ sectionsEvaluation p a

include h hζ in
/-- They form a section on correspondences. -/
theorem isCorrespondenceSection_readSimplex {d : SimplexCategoryᵒᵖ} (x : (sectionsAlong p a).obj d)
    (σ : ComposableArrows D d.unop.len) :
    IsCorrespondenceSection ω β p (σ ⋙ g) (readSimplex ω p a ζ x σ) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [readSimplex, Category.assoc, Category.assoc, sectionsEvaluation_comp, partPoints.base,
      readPoints]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst_assoc, lift_fst_assoc, hζ]
      rw [toImagePoints, pullback.lift_snd_assoc]
    · simp only [Category.assoc, lift_snd, SSet.comp_const]
      rw [h.toFinPtd_eq]
      rfl
  · exact Eq.mpr (congrArg (IsCoCartesianEdge p) (lift_whiskerLeft_app _ _ _ _
      ((congrArg ((SSet.yonedaEquiv.symm x).app (op ⦋1⦌))
        (SubOperation.levelMap_eq_of_isLevelEdge _ he)).trans (yonedaEquiv_symm_app_const _ _ _))))
      (isCoCartesianEdge_sectionsEvaluation p a _ _)

/-- The points over the parts of a restricted chain are restricted. -/
theorem restrict_toImagePoints (σ : ComposableArrows D n) (τ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints.restrict ω (σ ⋙ g) τ ≫ toImagePoints ω σ =
      toImagePoints ω (σ.whiskerLeft τ.monotone.functor) := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (partPoints.restrict ω (σ ⋙ g) τ ≫ ·)
      (pullback.lift_fst _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (imageParts g σ ⋙
      SubOperation.toOperation σ)) (pullback.lift_fst _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).trans (pullback.lift_fst _ _ _).symm
  · exact (Category.assoc _ _ _).trans ((congrArg (partPoints.restrict ω (σ ⋙ g) τ ≫ ·)
      (pullback.lift_snd _ _ _)).trans ((pullback.lift_snd _ _ _).trans
        (pullback.lift_snd _ _ _).symm))

/-- So are their points of `K` with the levels. -/
theorem restrict_readPoints {d d' : SimplexCategory} (θ : d ⟶ d')
    (σ : ComposableArrows D d'.len) :
    partPoints.restrict ω (σ ⋙ g) θ.toOrderHom ≫ readPoints ω ζ σ =
      readPoints ω ζ (σ.whiskerLeft θ.toOrderHom.monotone.functor) ≫
        K ◁ SSet.stdSimplex.map θ := by
  rw [readPoints, readPoints, comp_lift, lift_whiskerLeft, ← restrict_toImagePoints, Category.assoc]
  refine congrArg (lift _) ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ SubOperation.levelMap _) (pullback.lift_fst _ _ _)).trans ?_
  exact (Category.assoc _ _ _).trans (Category.assoc _ _ _).symm

/-- Values are natural in the simplex and the chain. -/
theorem restrict_readSimplex {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : (sectionsAlong p a).obj d)
    (σ : ComposableArrows D d.unop.len) :
    partPoints.restrict ω (σ ⋙ g) θ.unop.toOrderHom ≫ readSimplex ω p a ζ x σ =
      readSimplex ω p a ζ ((sectionsAlong p a).map θ x)
        (σ.whiskerLeft θ.unop.toOrderHom.monotone.functor) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (restrict_readPoints ω ζ θ.unop σ)).trans ((Category.assoc _ _ _).trans ?_))
  refine congrArg (readPoints ω ζ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ sectionsEvaluation p a) ?_))
  refine (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (K ◁ ·) ?_)
  exact SSet.yonedaEquiv.injective rfl

/-- **The sections of a family on correspondences given by points**: a section of the coefficients
along `K` is read at the points over the images of operations. -/
def reading : sectionsAlong p a ⊗ nerve D ⟶ correspondenceFamily ω β p where
  app d := ↾fun y => ⟨(y.2 : ComposableArrows D d.unop.len) ⋙ g, readSimplex ω p a ζ y.1 y.2,
    isCorrespondenceSection_readSimplex ω β p a h ζ hζ y.1 y.2⟩
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun y => ?_
    exact congrArg (Sigma.mk (((nerve D).map θ y.2 : ComposableArrows D d'.unop.len) ⋙ g))
      (Subtype.ext (restrict_readSimplex ω p a ζ θ y.1 y.2).symm)

/-- They lie over the images. -/
theorem reading_proj : reading ω β p a h ζ hζ ≫ correspondenceFamily.proj ω β p =
    snd _ _ ≫ nerveMap g :=
  rfl

section Value

/-- The points over the identity of a value, over the image of the identity. -/
def identityPoints (d : D) (r : Fin (π.obj (g.obj d)).card) :
    pullback (SSet.const (nerveEquiv.symm (Operation.identity (g.obj d) r)) :
      Δ[0] ⟶ nerve (Operation π)) ω ⟶ imagePoints g ω :=
  pullback.lift (SSet.const (nerveEquiv.symm (Operation.identity (π := g ⋙ π) d r)))
    (pullback.snd _ _) (by
      have e : (Operation.along g π).obj (Operation.identity (π := g ⋙ π) d r) =
          Operation.identity (g.obj d) r :=
        congrArg (fun f => (⟨g.obj d, g.obj d, f, r⟩ : Operation π)) (g.map_id d)
      refine (SSet.const_comp _ _).trans (Eq.trans ?_ pullback.condition)
      refine Eq.trans ?_ (SSet.comp_const _ _).symm
      exact congrArg SSet.const (ComposableArrows.ext₀ e))

variable {ω β p a ζ}

/-- The points over the parts of a chain depend on the chain alone. -/
theorem eqToHom_partPoints_fst {τ τ' : ComposableArrows O n} (e : τ = τ') :
    eqToHom (congrArg (partPoints ω) e) ≫ pullback.fst _ _ ≫ SubOperation.levelMap τ' =
      pullback.fst _ _ ≫ SubOperation.levelMap τ := by
  subst e
  exact Category.id_comp _

/-- So do their points. -/
theorem eqToHom_partPoints_snd {τ τ' : ComposableArrows O n} (e : τ = τ') :
    eqToHom (congrArg (partPoints ω) e) ≫ pullback.snd (nerveMap (SubOperation.toOperation τ')) ω =
      pullback.snd _ _ := by
  subst e
  exact Category.id_comp _

/-- The points over the parts of a constant chain are points over the identity. -/
theorem toImagePoints_constChain (d : D) {r : Fin (π.obj (g.obj d)).card} (hr : ∀ s, s = r) (n : ℕ)
    (e : constChain d n ⋙ g = constChain (g.obj d) n) :
    toImagePoints ω (constChain d n) = eqToHom (congrArg (partPoints ω) e) ≫
      partPoints.toIdentity hr ω n ≫ identityPoints ω d r := by
  refine pullback.hom_ext ((pullback.lift_fst _ _ _).trans ?_) ((pullback.lift_snd _ _ _).trans ?_)
  · refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (SSet.comp_const _ _))))).symm
    rw [SubOperation.toOperation_constChain (π := g ⋙ π) hr]
    refine Eq.trans ?_ (SSet.comp_const (eqToHom (congrArg (partPoints ω) e)) (Z := nerve _)
      (nerveEquiv.symm (Operation.identity (π := g ⋙ π) d r))).symm
    rfl
  · refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))))).symm
    exact (eqToHom_partPoints_snd e).symm

/-- **The value at an object** is the section read at the points over its identity. -/
theorem lift_const_reading (d : D) {r : Fin (π.obj (g.obj d)).card} (hr : ∀ s, s = r) :
    lift (𝟙 _) (SSet.const (nerveEquiv.symm d)) ≫ reading ω β p a h ζ hζ =
      correspondenceFamily.ofSections hr ω β p a (identityPoints ω d r ≫ ζ) (by
        rw [Category.assoc, hζ, identityPoints, pullback.lift_snd_assoc]) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  have e : constChain d m.unop.len ⋙ g = constChain (g.obj d) m.unop.len := by
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq ?_
    exact g.map_id d
  refine CorrespondenceSimplex.ext ω β p e ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ K ◁ SSet.yonedaEquiv.symm x ≫ sectionsEvaluation p a) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (lift_fst _ _).trans ?_
    refine (congrArg (· ≫ ζ) (toImagePoints_constChain d hr m.unop.len e)).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))).symm
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  · refine (lift_snd _ _).trans ((eqToHom_partPoints_fst e).symm.trans ?_)
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))).symm

end Value

section Change

variable {ω β a ζ} {D' : Type w} [Category.{0} D'] (F : D' ⥤ D)

variable (ω g) in
/-- The points over images of images. -/
def imagePointsMap : imagePoints (F ⋙ g) ω ⟶ imagePoints g ω :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (Operation.along F (g ⋙ π))) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

include hζ in
/-- The composed map lies over the base. -/
theorem imagePointsMap_base : (imagePointsMap g ω F ≫ ζ) ≫ a = pullback.snd _ _ ≫ β := by
  rw [Category.assoc, hζ, imagePointsMap, pullback.lift_snd_assoc]

/-- The points over the parts of the image of an image. -/
theorem toImagePoints_map (σ : ComposableArrows D' n) :
    toImagePoints (g := F ⋙ g) ω σ ≫ imagePointsMap g ω F = toImagePoints (g := g) ω (σ ⋙ F) := by
  refine pullback.hom_ext ?_ ?_
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (Operation.along F (g ⋙ π)))
        (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _))))).trans
          (pullback.lift_fst _ _ _).symm
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd _ _ _))).trans (pullback.lift_snd _ _ _).symm

/-- **Sections given by points, along a functor.** -/
theorem whiskerLeft_reading (h' : HasOnePosition ((F ⋙ g) ⋙ π)) :
    sectionsAlong p a ◁ nerveMap F ≫ reading ω β p a h ζ hζ =
      reading ω β p a h' (imagePointsMap g ω F ≫ ζ) (imagePointsMap_base hζ F) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  refine congrArg (· ≫ K ◁ SSet.yonedaEquiv.symm x.1 ≫ sectionsEvaluation p a) ?_
  exact congrArg₂ lift ((congrArg (· ≫ ζ) (toImagePoints_map F _).symm).trans
    (Category.assoc _ _ _)) rfl

omit hζ in
/-- **Sections given by points, for sections restricted along a map of spaces.** -/
theorem whiskerRight_reading {K' : SSet.{w}} {a' : K' ⟶ B} {c : K' ⟶ K}
    (R : sectionsAlong p a ⟶ sectionsAlong p a')
    (hR : R ≫ (underlying (coCartesianSectionsProj p (a' ▷ NFin.{w}))).ι ≫
        (coCartesianSections p (a' ▷ NFin.{w})).ι ≫ fst _ _ =
      (underlying (coCartesianSectionsProj p (a ▷ NFin.{w}))).ι ≫
        (coCartesianSections p (a ▷ NFin.{w})).ι ≫ fst _ _ ≫ (MonoidalClosed.pre c).app E)
    (ζ' : imagePoints g ω ⟶ K')
    (hζ' : ζ' ≫ a' = pullback.snd _ _ ≫ β) (hζc : (ζ' ≫ c) ≫ a = pullback.snd _ _ ≫ β) :
    R ▷ nerve D ≫ reading ω β p a' h ζ' hζ' = reading ω β p a h (ζ' ≫ c) hζc := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  change readPoints ω ζ' _ ≫ K' ◁ SSet.yonedaEquiv.symm (R.app _ x.1) ≫ sectionsEvaluation p a' =
    readPoints ω (ζ' ≫ c) _ ≫ K ◁ SSet.yonedaEquiv.symm x.1 ≫ sectionsEvaluation p a
  rw [← SSet.yonedaEquiv_symm_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    LanglandsSpectral.sectionsEvaluation_restrict p R hR, MonoidalCategory.whisker_exchange_assoc,
    ← Category.assoc]
  refine congrArg (· ≫ K ◁ SSet.yonedaEquiv.symm x.1 ≫ sectionsEvaluation p a) ?_
  exact (lift_whiskerRight _ _ _).trans (congrArg₂ lift (Category.assoc _ _ _) rfl)

end Change

section Span

variable {O₁ O₂ : Type w} [Category.{0} O₁] [Category.{0} O₂] {Ψ₁ : O ⥤ O₁} {Ψ₂ : O ⥤ O₂}
  {π₁ : O₁ ⥤ FinPtd.{w}} {π₂ : O₂ ⥤ FinPtd.{w}} (ι : PositionEmbedding Ψ₂ (Ψ₁ ⋙ π₁) π₂)
  {W₁ W₂ : SSet.{w}} {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B}
  {ω₂ : W₂ ⟶ nerve (Operation π₂)} {β₂ : W₂ ⟶ B}

variable (g) in
/-- An operation of the second values as one of the first values. -/
def keepImage : Operation ((g ⋙ Ψ₂) ⋙ π₂) ⥤ Operation ((g ⋙ Ψ₁) ⋙ π₁) where
  obj ρ := ⟨ρ.src, ρ.tgt, ρ.hom, ι.toFun _ ρ.root⟩
  map f := ⟨f.pre, f.post, f.fac, (ι.map_eq_some (g.map f.post) _ _).2 ⟨_, rfl, f.map_root⟩⟩

variable (g) in
/-- An operation of the second values as a kept operation. -/
def imageKept : Operation ((g ⋙ Ψ₂) ⋙ π₂) ⥤ KeptOperation ι where
  obj ρ := ⟨g.obj ρ.src, g.obj ρ.tgt, g.map ρ.hom, ρ.root⟩
  map f := ⟨g.map f.pre, g.map f.post, by rw [← g.map_comp, ← g.map_comp, f.fac],
    (ι.map_eq_some (g.map f.post) _ _).2 ⟨_, rfl, f.map_root⟩⟩
  map_id _ := Operation.Hom.ext (g.map_id _) (g.map_id _)
  map_comp _ _ := Operation.Hom.ext (g.map_comp _ _) (g.map_comp _ _)

variable (α : pullback (nerveMap (KeptOperation.toKept ι)) ω₂ ⟶ W₁)
  (hω : α ≫ ω₁ =
    pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁))
  (hβ : α ≫ β₁ = pullback.snd _ _ ≫ β₂)

variable (g) in
/-- The points over second values with their kept operations. -/
def imagePointsKept : imagePoints (g ⋙ Ψ₂) ω₂ ⟶ pullback (nerveMap (KeptOperation.toKept ι)) ω₂ :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (imageKept g ι)) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

variable (g) in
/-- The points over second values as points over first values. -/
def imagePointsSpan : imagePoints (g ⋙ Ψ₂) ω₂ ⟶ imagePoints (g ⋙ Ψ₁) ω₁ :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (keepImage g ι)) (imagePointsKept g ι ≫ α) (by
    rw [Category.assoc, Category.assoc, hω, imagePointsKept, pullback.lift_fst_assoc,
      Category.assoc]
    rfl)

/-- The points over the parts of a chain under the span. -/
theorem span_toImagePoints (σ : ComposableArrows D n) :
    partPoints.span ι α hω (σ ⋙ g) ≫ toImagePoints (g := g ⋙ Ψ₁) ω₁ σ =
      toImagePoints (g := g ⋙ Ψ₂) ω₂ σ ≫ imagePointsSpan g ι α hω := by
  refine pullback.hom_ext ?_ ?_
  · simp only [toImagePoints, imagePointsSpan, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (imageParts (g ⋙ Ψ₁) σ ⋙
      SubOperation.toOperation σ)) (partPoints.span_fst ι α hω (σ ⋙ g))).trans ?_)
    exact Category.assoc _ _ _
  · simp only [toImagePoints, imagePointsSpan, Category.assoc, pullback.lift_snd]
    refine (partPoints.span_snd ι α hω (σ ⋙ g)).trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ α) (pullback.hom_ext ?_ ?_)
    · simp only [partPoints.toKept, imagePointsKept, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
      rfl
    · simp only [partPoints.toKept, imagePointsKept, Category.assoc, pullback.lift_snd]
      rfl

variable {p a} (h₁ : HasOnePosition ((g ⋙ Ψ₁) ⋙ π₁)) (h₂ : HasOnePosition ((g ⋙ Ψ₂) ⋙ π₂))
  {ξ : imagePoints (g ⋙ Ψ₁) ω₁ ⟶ K} (hξ : ξ ≫ a = pullback.snd _ _ ≫ β₁)

include hβ hξ in
/-- The composed map lies over the base. -/
theorem imagePointsSpan_base :
    (imagePointsSpan g ι α hω ≫ ξ) ≫ a = pullback.snd _ _ ≫ β₂ := by
  rw [Category.assoc, hξ, imagePointsSpan, pullback.lift_snd_assoc, Category.assoc, hβ,
    imagePointsKept, pullback.lift_snd_assoc]

/-- **Sections given by points, under a map of families over a span.** -/
theorem reading_span :
    pullback.lift (snd _ _ ≫ nerveMap g) (reading ω₁ β₁ p a h₁ ξ hξ) (Category.assoc _ _ _) ≫
        correspondenceFamily.span ι p α hω hβ =
      reading ω₂ β₂ p a h₂ (imagePointsSpan g ι α hω ≫ ξ) (imagePointsSpan_base ι α hω hβ hξ) := by
  have e₁ := pullback.lift_fst (f := nerveMap Ψ₁) (g := correspondenceFamily.proj ω₁ β₁ p)
    (snd (sectionsAlong p a) _ ≫ nerveMap g) (reading ω₁ β₁ p a h₁ ξ hξ) (Category.assoc _ _ _)
  have e₂ := pullback.lift_snd (f := nerveMap Ψ₁) (g := correspondenceFamily.proj ω₁ β₁ p)
    (snd (sectionsAlong p a) _ ≫ nerveMap g) (reading ω₁ β₁ p a h₁ ξ hξ) (Category.assoc _ _ _)
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (correspondenceFamily.span_app ι p α hω hβ _ ((x.2 : ComposableArrows D _) ⋙ g)
    (ConcreteCategory.congr_hom (NatTrans.congr_app e₁ m) x)
    ⟨_, isCorrespondenceSection_readSimplex ω₁ β₁ p a h₁ ξ hξ x.1 x.2⟩
    (ConcreteCategory.congr_hom (NatTrans.congr_app e₂ m) x)).trans ?_
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  refine (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ K ◁ SSet.yonedaEquiv.symm x.1 ≫ sectionsEvaluation p a) ?_)
  refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ξ)
      (span_toImagePoints ι α hω x.2)).trans (Category.assoc _ _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ SubOperation.levelMap _)
      (partPoints.span_fst ι α hω _)).trans (Category.assoc _ _ _))

end Span

end SatakeTheory

end
