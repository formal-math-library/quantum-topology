import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadingEdges
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionPairing
import Mathlib.CategoryTheory.Category.ULift

/-!
# Sections over the values of a diagram, read at points over operations

Let `g : D ⥤ O` be a functor to a category of operators whose values have one position, and let `P`
be a contravariant diagram on `D`.  If the points over the parts of the images of chains of `D` map
to the replacement of `P`, over their levels, then families of coCartesian sections over the values
of `P` are read at these points, and give simplices of the family on correspondences.

## Main definitions and results

* `SatakeTheory.LabelledPoints`: the maps to the replacement.
* `SatakeTheory.LabelledPoints.readFamily`: the map from the families of sections to the family on
  correspondences.
* `SatakeTheory.LabelledPoints.isCoCartesianEdge_readFamily`: it keeps coCartesian edges.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.replacement LanglandsSpectral
open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

namespace SatakeTheory

variable {D O : Type w} [Category.{0} D] [Category.{0} O] {π : O ⥤ FinPtd.{w}} {g : D ⥤ O} {n m : ℕ}
  {B E W K : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {ζ : imagePoints g ω ⟶ K} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {P : (ULiftHom.{w} D)ᵒᵖ ⥤ SSet.{w}}
  {ε : P ⟶ (Functor.const _).obj K}

/-- A chain with lifted homs. -/
abbrev liftChain (σ : ComposableArrows D n) : (nerve (ULiftHom.{w} D)).obj (op ⦋n⦌) :=
  σ ⋙ (ULiftHom.up : D ⥤ ULiftHom.{w} D)

variable (D) in
/-- The nerve of the category with lifted homs. -/
def lowerNerve : nerve (ULiftHom.{w} D) ≅ nerve D where
  hom := { app n := ↾fun c : ComposableArrows (ULiftHom.{w} D) n.unop.len =>
            c ⋙ (ULiftHom.down : ULiftHom.{w} D ⥤ D) }
  inv := { app n := ↾fun c : ComposableArrows D n.unop.len =>
            c ⋙ (ULiftHom.up : D ⥤ ULiftHom.{w} D) }

variable (ζ ε) in
/-- Maps from the points over the parts of the images of chains to the replacement of a diagram,
over the levels of the parts and the base of the diagram. -/
structure LabelledPoints where
  /-- The maps. -/
  map {n : ℕ} (σ : ComposableArrows D n) : partPoints ω (σ ⋙ g) ⟶ replacement P
  map_proj {n : ℕ} (σ : ComposableArrows D n) : map σ ≫ replacement.proj P =
    pullback.fst _ _ ≫ SubOperation.levelMap _ ≫ SSet.yonedaEquiv.symm (liftChain σ)
  restrict_map {d d' : SimplexCategory} (θ : d ⟶ d') (σ : ComposableArrows D d'.len) :
    partPoints.restrict ω (σ ⋙ g) θ.toOrderHom ≫ map σ =
      map (σ.whiskerLeft θ.toOrderHom.monotone.functor)
  map_desc {n : ℕ} (σ : ComposableArrows D n) : map σ ≫ desc ε = toImagePoints ω σ ≫ ζ

namespace LabelledPoints

variable (Λ : LabelledPoints ζ ε)

/-- The chain of a family of sections. -/
abbrev lowerChain {d : SimplexCategory}
    (r : RelativeNerveSimplex (sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε) d) :
    ComposableArrows D d.len :=
  r.chain ⋙ (ULiftHom.down : ULiftHom.{w} D ⥤ D)

/-- The families at the levels of the points. -/
abbrev levels (ω : W ⟶ nerve (Operation π)) (g : D ⥤ O) {d : SimplexCategory}
    (r : RelativeNerveSimplex (sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε) d) :
    partPoints ω (lowerChain r ⋙ g) ⟶
      relativeNerve (sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε) :=
  pullback.fst _ _ ≫ SubOperation.levelMap _ ≫ SSet.yonedaEquiv.symm r

/-- The families and the points lie over the same chains. -/
theorem levels_proj {d : SimplexCategory}
    (r : RelativeNerveSimplex (sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε) d) :
    levels ω g r ≫ Export.relativeNerve.proj _ = Λ.map (lowerChain r) ≫ replacement.proj P := by
  rw [Λ.map_proj, Category.assoc, Category.assoc]
  exact congrArg (fun t => pullback.fst _ _ ≫ SubOperation.levelMap _ ≫ t)
    (SSet.yonedaEquiv_symm_comp r (Export.relativeNerve.proj _))

/-- The values of a family of sections at the points over the parts. -/
def readSection {d : SimplexCategory}
    (r : RelativeNerveSimplex (sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε) d) :
    partPoints ω (lowerChain r ⋙ g) ⟶ E :=
  pairing (levels ω g r) (Λ.map (lowerChain r)) (Λ.levels_proj r)

variable (h : HasOnePosition (g ⋙ π)) (hζ : ζ ≫ a = pullback.snd _ _ ≫ β) [Quasicategory B]
  (hp : IsCoCartesianFibration p)

include h hζ hp in
/-- They form a section on correspondences. -/
theorem isCorrespondenceSection_readSection {d : SimplexCategory}
    (r : RelativeNerveSimplex (sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε) d) :
    IsCorrespondenceSection ω β p (lowerChain r ⋙ g) (Λ.readSection r) := by
  have := quasicategory_tensor_NFin B
  refine ⟨?_, fun e he => ?_⟩
  · rw [readSection, pairing_comp, partPoints.base]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst]
      rw [← Category.assoc, Λ.map_desc, Category.assoc, hζ]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ β) (pullback.lift_snd _ _ _))
    · simp only [Category.assoc, lift_snd, SSet.comp_const]
      rw [h.toFinPtd_eq]
      rfl
  · refine isCoCartesianEdge_pairing _ _ _ hp ?_
    have h₁ := SubOperation.levelMap_eq_of_isLevelEdge _ he
    let F := sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε
    have h₂ := isCoCartesianEdge_σ (Monadicity.innerFibration_proj F fun _ =>
      MarkedPair.quasicategory_sectionsOver hp.1 _) ((relativeNerve F).map
        (SimplexCategory.const ⦋0⦌ d ((((pullback.fst (nerveMap
          (SubOperation.toOperation _)) ω).app _ e).obj 0).level)).op r)
    refine Eq.mp (congrArg (IsCoCartesianEdge _) ?_) h₂
    let ρ : (Δ[d.len] : SSet.{w}) ⟶ relativeNerve F := SSet.yonedaEquiv.symm r
    refine Eq.trans ?_ (congrArg (ρ.app (op ⦋1⦌)) h₁).symm
    exact ((relativeNerve F).map_comp_apply _ _ r).symm.trans rfl

/-- Values depend on the family and the points alone. -/
theorem pairing_congr {J : Type w} [SmallCategory J] {P : Jᵒᵖ ⥤ SSet.{w}} {K L X S : SSet.{w}}
    {q : X ⟶ S} {v : K ⟶ S} {ε : P ⟶ (Functor.const Jᵒᵖ).obj K}
    {r r' : L ⟶ relativeNerve (sectionsDiagram q v ε)} {s s' : L ⟶ replacement P}
    (h : r ≫ Export.relativeNerve.proj _ = s ≫ replacement.proj P)
    (h' : r' ≫ Export.relativeNerve.proj _ = s' ≫ replacement.proj P) (hr : r = r') (hs : s = s') :
    pairing r s h = pairing r' s' h' := by
  subst hr hs
  rfl

omit [Quasicategory B] in
/-- The levels of the points over the parts of a restricted chain. -/
theorem restrict_level {d d' : SimplexCategory} (σ : ComposableArrows O d.len) (θ : d' ⟶ d)
    {L : SSet.{w}} (l : SSet.stdSimplex.obj d ⟶ L) :
    partPoints.restrict ω σ θ.toOrderHom ≫ pullback.fst _ _ ≫ SubOperation.levelMap σ ≫ l =
      pullback.fst _ _ ≫ SubOperation.levelMap _ ≫ SSet.stdSimplex.map θ ≫ l := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ SubOperation.levelMap σ ≫ l)
    (pullback.lift_fst _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).trans
    (congrArg (fun t => pullback.fst _ _ ≫ t ≫ l) (SubOperation.restrict_levelMap σ θ))

omit [Quasicategory B] in
/-- Values are natural in the family of sections. -/
theorem restrict_readSection {d d' : SimplexCategory} (θ : d' ⟶ d)
    (r : RelativeNerveSimplex (sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε) d) :
    partPoints.restrict ω (lowerChain r ⋙ g) θ.toOrderHom ≫ Λ.readSection r =
      Λ.readSection ((relativeNerve _).map θ.op r :
        RelativeNerveSimplex (sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε) d') := by
  refine (comp_pairing _ _ _ _).trans (pairing_congr _ _ ?_ (Λ.restrict_map θ _))
  exact (restrict_level (lowerChain r ⋙ g) θ _).trans (congrArg (fun t => pullback.fst _ _ ≫
    SubOperation.levelMap _ ≫ t) (SSet.yonedaEquiv_symm_naturality_left (X := relativeNerve _) θ r))

/-- **Families of sections over the values of the diagram, read at the points over operations.** -/
def readFamily : relativeNerve (sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε) ⟶
    correspondenceFamily ω β p where
  app d := ↾fun r => ⟨lowerChain (d := d.unop) r ⋙ g, Λ.readSection (d := d.unop) r,
    Λ.isCorrespondenceSection_readSection h hζ hp r⟩
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun r => ?_
    exact congrArg (Sigma.mk (lowerChain (d := d'.unop) ((relativeNerve _).map θ r) ⋙ g))
      (Subtype.ext (Λ.restrict_readSection θ.unop r).symm)

/-- They lie over the images of the chains. -/
theorem readFamily_proj : Λ.readFamily h hζ hp ≫ correspondenceFamily.proj ω β p =
    Export.relativeNerve.proj _ ≫ (lowerNerve D).hom ≫ nerveMap g :=
  rfl

/-- The edges of the levels of a coCartesian edge are coCartesian. -/
theorem isCoCartesianEdge_yoneda {X S : SSet.{w}} [Quasicategory S] {q : X ⟶ S}
    (hq : InnerFibration q) {e : X _⦋1⦌} (he : IsCoCartesianEdge q e)
    (i : (Δ[1] : SSet.{w}) _⦋1⦌) :
    IsCoCartesianEdge q ((SSet.yonedaEquiv.symm e : Δ[1] ⟶ X).app _ i) := by
  obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective i
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
  have key : ∀ a b : Fin 2, a ≤ b → a = b ∨ a = 0 ∧ b = 1 := by decide
  obtain h | ⟨h₀, h₁⟩ := key _ _ (φ.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide))
  · have hφ : φ = SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ (φ.toOrderHom 0) :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
        fin_cases j
        exacts [rfl, h.symm]))
    rw [hφ, op_comp, Functor.map_comp_apply]
    exact isCoCartesianEdge_σ hq _
  · obtain rfl : φ = 𝟙 _ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
      fin_cases j
      exacts [h₀, h₁]))
    rw [op_id, Functor.map_id_apply]
    exact he

/-- **CoCartesian families of sections are read as coCartesian edges** where the spaces depend only
on the output. -/
theorem isCoCartesianEdge_readFamily (hW : leftFibrations (lift ω β)) (hO : LiftsAlongOutputs ω β)
    (hpart : HasPartitionExtensions p)
    {e : (relativeNerve (sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε)) _⦋1⦌}
    (he : IsCoCartesianEdge (Export.relativeNerve.proj _) e) :
    IsCoCartesianEdge (correspondenceFamily.proj ω β p) ((Λ.readFamily h hζ hp).app _ e) := by
  have := quasicategory_tensor_NFin B
  refine isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW hp hpart)
    (extendsFromEdge_of_coCartesian hW hO hp hpart fun z => ?_)
  exact isCoCartesianEdge_pairing (levels ω g e) (Λ.map (lowerChain e)) (Λ.levels_proj e) hp
    (isCoCartesianEdge_yoneda (Monadicity.innerFibration_proj _ fun _ =>
      MarkedPair.quasicategory_sectionsOver hp.1 _) he _)

end LabelledPoints

end SatakeTheory

end
