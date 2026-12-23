import Canon.Lemmas.InfinityCat.PathFibreProduct.FibreNaturality
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.Evaluation

/-!
# Loops of families at a constant one

Let `g` be a section of `W` and `G` its loops, the fibre product by paths of `g` with itself.  On
the fibres over a vertex the loops of the families in `W` at the constant family of `g` are the
families in `G`, and evaluation of loops is evaluation in `G`.

## Main definitions and results

* `InfinityCat.mappingFibration.constantFamilyPoint`,
  `InfinityCat.mappingFibration.sectionFibrePoint`
* `InfinityCat.mappingFibration.constantsSection`: the constant families of a section.
* `InfinityCat.mappingFibration.exists_loops_constantFamilyPoint`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet hiding IsWeakEquivalence
open SSet.ArrowRetraction HigherCat InfinityCat.LeftLocalization

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.mappingFibration

open _root_.InfinityCat _root_.InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W : Over S} (g : Over.mk (𝟙 S) ⟶ W) (σ : Over.mk (𝟙 S) ⟶ N)
  (s : S _⦋0⦌)

instance isIso_fibre_terminal :
    IsIso (stdSimplex.isTerminalObj₀.from
      (pullback (mappingFibration N (Over.mk (𝟙 S))).hom (SSet.const (X := Δ[0]) s))) := by
  have h : ∀ {K : SSet.{u}} (p : K ⟶ S) (n : SimplexCategoryᵒᵖ)
      (u v : (mapOver p (𝟙 S)).obj n), u = v := fun p n u v ↦ Subtype.ext
    (((Category.comp_id _).symm.trans u.2).trans ((Category.comp_id _).symm.trans v.2).symm)
  let F := pullback (mappingFibration N (Over.mk (𝟙 S))).hom (SSet.const (X := Δ[0]) s)
  let φ : (Δ[0] : SSet.{u}) ⟶ F :=
    (SSet.yonedaEquiv (X := mapOver (pullback.snd N.hom (sliceEnd s) ≫ sliceEnd s) (𝟙 S))).symm
        ⟨fst _ _ ≫ pullback.snd N.hom (sliceEnd s) ≫ sliceEnd s, Category.comp_id _⟩ ≫
        inv (fibrePairs (N := N) (W := Over.mk (𝟙 S)) s)
  refine ⟨φ, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  rw [← cancel_mono (fibrePairs (N := N) (W := Over.mk (𝟙 S)) s)]
  exact NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun a ↦ h _ n _ _)

/-- The point of the constant family of a section in a fibre. -/
def constantFamilyPoint : Δ[0] ⟶ pullback (mappingFibration N W).hom (SSet.const (X := Δ[0]) s) :=
  inv (stdSimplex.isTerminalObj₀.from
      (pullback (mappingFibration N (Over.mk (𝟙 S))).hom (SSet.const (X := Δ[0]) s))) ≫
    pullbackFibreMap (postcomp N g).left (Over.w _) _

/-- The value of a section at a vertex, as a point of the fibre. -/
def sectionFibrePoint : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) s) :=
  pullback.lift (SSet.const s ≫ g.left) (𝟙 _) (by
    rw [Category.assoc, Over.w g, Category.id_comp]
    exact Category.comp_id _)

/-- The fibre of the terminal object maps by a section to its value. -/
theorem fibreMap_section :
    pullbackFibreMap g.left (Over.w g) (SSet.const (X := Δ[0]) s) =
      stdSimplex.isTerminalObj₀.from _ ≫ sectionFibrePoint g s := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [pullbackFibreMap_fst, Category.assoc, sectionFibrePoint, pullback.lift_fst, ← Category.assoc]
  refine congrArg (· ≫ g.left) ?_
  rw [← Category.comp_id (pullback.fst (Over.mk (𝟙 S)).hom _)]
  refine pullback.condition.trans ?_
  exact congrArg (· ≫ SSet.const s) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The constant family is evaluated to the value of the section. -/
theorem constantFamilyPoint_evalSection :
    constantFamilyPoint g s ≫ pullbackFibreMap (evalSection σ W).left (Over.w _) _ =
      sectionFibrePoint g s := by
  rw [constantFamilyPoint, Category.assoc,
    pathFibreProduct.fibreMap_comm (postcomp_comp_evalSection σ g) s, fibreMap_section,
    ← Category.assoc, ← Category.assoc]
  exact (congrArg (· ≫ sectionFibrePoint g s) (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
    (Category.id_comp _)

/-- A section keeps its value under a map. -/
theorem sectionFibrePoint_comp {M M' : Over S} (c : Over.mk (𝟙 S) ⟶ M) (e : M ⟶ M')
    (s : S _⦋0⦌) :
    sectionFibrePoint c s ≫ pullbackFibreMap e.left (Over.w e) _ =
      sectionFibrePoint (c ≫ e) s := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [sectionFibrePoint, Category.assoc, pullback.lift_fst_assoc,
    pullback.lift_fst, Over.comp_left]

/-- The constant families of a section, as a section. -/
def constantsSection (N : Over S) {W : Over S} (g : Over.mk (𝟙 S) ⟶ W) :
    Over.mk (𝟙 S) ⟶ mappingFibration N W :=
  ofAdjunct (Over.homMk (arrowTriples.hom (𝟙 S) N.hom ≫ g.left) (by
    rw [Category.assoc, Over.w g]
    exact Category.comp_id _))

/-- Constant families of a composite. -/
theorem constantsSection_comp {W' : Over S} (e : W ⟶ W') :
    constantsSection N (g ≫ e) = constantsSection N g ≫ postcomp N e :=
  ((ofAdjunct_postcomp _ _).trans (congrArg ofAdjunct (Over.OverMorphism.ext
    (Category.assoc _ _ _)))).symm

/-- Constant families are evaluated to their values. -/
theorem constantsSection_evalSection : constantsSection N g ≫ evalSection σ W = g := by
  refine Over.OverMorphism.ext ?_
  rw [comp_evalSection_eq_sectionTriple, constantsSection, adjunctMap_ofAdjunct]
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ g.left) (sectionTriple_hom (Over.mk (𝟙 S)) σ)).trans (Category.id_comp _)

/-- The value of the constant families of a section is the point of its constant family. -/
theorem sectionFibrePoint_constantsSection :
    sectionFibrePoint (constantsSection N g) s = constantFamilyPoint g s := by
  conv_lhs => rw [← Category.id_comp g, constantsSection_comp, ← sectionFibrePoint_comp]
  refine congrArg (· ≫ _) ?_
  rw [← cancel_mono (stdSimplex.isTerminalObj₀.from
    (pullback (mappingFibration N (Over.mk (𝟙 S))).hom (SSet.const (X := Δ[0]) s)))]
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The constant loop of a section. -/
def reflLoopsSection : Over.mk (𝟙 S) ⟶ pathFibreProduct g g :=
  pathFibreProduct.ofPath (𝟙 _) (𝟙 _) (fst _ _ ≫ g.left)
    (by rw [Category.assoc, Over.w g])
    (by rw [ι₀_fst_assoc]; rfl) (by rw [ι₁_fst_assoc]; rfl)

/-- The value of the section with two given components and the constant path has the constant
path. -/
theorem sectionFibrePoint_ofPath_path {X U V : Over S} {f : X ⟶ V} {f' : U ⟶ V}
    (x : Over.mk (𝟙 S) ⟶ X) (y : Over.mk (𝟙 S) ⟶ U) (c : Over.mk (𝟙 S) ⟶ V)
    (hG : (fst _ _ ≫ c.left) ≫ V.hom = fst (Over.mk (𝟙 S)).left Δ[1] ≫ (Over.mk (𝟙 S)).hom)
    (h₀ : SSet.ι₀ ≫ fst _ _ ≫ c.left = x.left ≫ f.left)
    (h₁ : SSet.ι₁ ≫ fst _ _ ≫ c.left = y.left ≫ f'.left) :
    sectionFibrePoint (pathFibreProduct.ofPath x y (fst _ _ ≫ c.left) hG h₀ h₁) s ≫
        pathFibreProduct.toFibreHoPullback f f' s ≫ hoPullback.path _ _ =
      sectionFibrePoint c s ≫ pathSpace.const _ := by
  simp only [pathFibreProduct.toFibreHoPullback, hoPullback.mk_path]
  rw [← MonoidalClosed.curry_natural_left, pathSpace.const, ← MonoidalClosed.curry_natural_left]
  refine congrArg MonoidalClosed.curry (pullback.hom_ext ?_
    (stdSimplex.isTerminalObj₀.hom_ext _ _))
  simp only [pathFibreProduct.fibrePath, Category.assoc, pullback.lift_fst]
  rw [BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight_assoc]
  let r := pathFibreProduct.ofPath x y (fst _ _ ≫ c.left) hG h₀ h₁
  have h : sectionFibrePoint r s ≫ pullback.fst _ _ = SSet.const s ≫ r.left :=
    pullback.lift_fst _ _ _
  rw [h, comp_whiskerRight_assoc]
  refine (congrArg (fun m => (β_ _ _).hom ≫ (SSet.const s ▷ Δ[1]) ≫ m)
    (pathFibreProduct.ofPath_homotopy _ _ _ _ _ _)).trans ?_
  refine (congrArg ((β_ _ _).hom ≫ ·) (whiskerRight_fst_assoc _ _ _)).trans ?_
  refine Eq.trans ?_ (whiskerLeft_snd_assoc _ _ _).symm
  rw [sectionFibrePoint, pullback.lift_fst, ← Category.assoc]
  exact congrArg (fun m => m ≫ SSet.const s ≫ c.left) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- **Loops at a constant family are families of loops**, compatibly with evaluation and with the
constant loops. -/
theorem exists_loops_constantFamilyPoint :
    ∃ (Φ : pullback (mappingFibration N (pathFibreProduct g g)).hom (SSet.const (X := Δ[0]) s) ⟶
        hoPullback (constantFamilyPoint (N := N) g s) (constantFamilyPoint (N := N) g s))
      (Ψ : pullback (pathFibreProduct g g).hom (SSet.const (X := Δ[0]) s) ⟶
        hoPullback (sectionFibrePoint g s) (sectionFibrePoint g s)),
      IsIso Φ ∧ IsIso Ψ ∧
      Φ ≫ hoPullback.map (𝟙 _) (𝟙 _) (pullbackFibreMap (evalSection σ W).left (Over.w _) _)
          ((constantFamilyPoint_evalSection g σ s).trans (Category.id_comp _).symm)
          ((constantFamilyPoint_evalSection g σ s).trans (Category.id_comp _).symm) =
        pullbackFibreMap (evalSection σ (pathFibreProduct g g)).left (Over.w _) _ ≫ Ψ ∧
      sectionFibrePoint (reflLoopsSection g) s ≫ Ψ ≫ hoPullback.path _ _ =
        sectionFibrePoint g s ≫ pathSpace.const _ := by
  let c := SSet.const (X := Δ[0]) s
  have : IsIso (stdSimplex.isTerminalObj₀.from (pullback (Over.mk (𝟙 S)).hom c)) :=
    ⟨pullback.lift c (𝟙 _) (by rw [Category.id_comp]; exact Category.comp_id _),
      pullback.hom_ext (by
        rw [Category.assoc, pullback.lift_fst, Category.id_comp,
          ← Category.comp_id (pullback.fst (Over.mk (𝟙 S)).hom c)]
        exact ((congrArg (· ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
          pullback.condition.symm))
        (stdSimplex.isTerminalObj₀.hom_ext _ _),
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let t := stdSimplex.isTerminalObj₀.from (pullback (mappingFibration N (Over.mk (𝟙 S))).hom c)
  have ht : pullbackFibreMap (postcomp N g).left (Over.w _) c ≫ 𝟙 _ =
      t ≫ constantFamilyPoint g s := by
    rw [Category.comp_id, constantFamilyPoint, IsIso.hom_inv_id_assoc]
  have hg : pullbackFibreMap g.left (Over.w g) c ≫ 𝟙 _ =
      stdSimplex.isTerminalObj₀.from _ ≫ sectionFibrePoint g s := by
    rw [Category.comp_id, fibreMap_section]
  let Ψ := pathFibreProduct.toFibreHoPullback g g s ≫
    hoPullback.map _ _ (𝟙 _) hg hg
  let Φ := pullbackFibreMap (pathsIso N g g).hom.left (Over.w _) c ≫
    pathFibreProduct.toFibreHoPullback (postcomp N g) (postcomp N g) s ≫
      hoPullback.map t t (𝟙 _) ht ht
  have : IsIso (pullbackFibreMap (pathsIso N g g).hom.left (Over.w _) c) :=
    ⟨pullbackFibreMap (pathsIso N g g).inv.left (Over.w _) c,
      by rw [← pathFibreProduct.fibreMap_comp]
         refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
         rw [pullbackFibreMap_fst, Iso.hom_inv_id, Over.id_left, Category.comp_id]
         exact (Category.id_comp _).symm,
      by rw [← pathFibreProduct.fibreMap_comp]
         refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
         rw [pullbackFibreMap_fst, Iso.inv_hom_id, Over.id_left, Category.comp_id]
         exact (Category.id_comp _).symm⟩
  have := hoPullback.isIso_map t t (𝟙 _) ht ht
  have := hoPullback.isIso_map _ _ (𝟙 _) hg hg
  refine ⟨Φ, Ψ, inferInstance, inferInstance, ?_, ?_⟩
  · have e : pullbackFibreMap (evalSection σ (pathFibreProduct g g)).left (Over.w _) c =
        pullbackFibreMap (pathsIso N g g).hom.left (Over.w _) c ≫
          pullbackFibreMap (ofPaths N g g ≫ evalSection σ _).left (Over.w _) c := by
      rw [← pathFibreProduct.fibreMap_comp]
      congr 1
      rw [← Category.assoc]
      exact congrArg CommaMorphism.left ((congrArg (· ≫ evalSection σ _)
        (pathsIso N g g).hom_inv_id).trans (Category.id_comp _)).symm
    rw [e]
    simp only [Φ, Ψ, Category.assoc]
    rw [reassoc_of% pathFibreProduct.toFibreHoPullback_map (a := evalSection σ (Over.mk (𝟙 S)))
      (b := evalSection σ (Over.mk (𝟙 S))) (c := evalSection σ W)
      (ofPaths N g g ≫ evalSection σ _) (ofPaths_evalSection_fst N σ g g)
      (ofPaths_evalSection_snd N σ g g) (ofPaths_evalSection_homotopy N σ g g)
      (postcomp_comp_evalSection σ g) (postcomp_comp_evalSection σ g) s]
    congr 2
    refine hoPullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    simp
  · simp only [Ψ, Category.assoc, hoPullback.map_path, CategoryTheory.Functor.map_id,
      Category.comp_id]
    exact sectionFibrePoint_ofPath_path s _ _ g _ _ _

end SatakeTheory.RankOne.InfinityCat.mappingFibration

end
