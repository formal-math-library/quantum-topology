import Canon.Bridge.Proofs.HigherCat.Cells.Triangle
import Canon.CobordismLurie.HomotopyBicategory.Proofs.FibreToPinned
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.CoreFibre
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.InfinityCat.DiscreteFibres
import Canon.Lemmas.Supplements.PresentableMorita.Duals.FamilyDiagram
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ChainSpaces

/-!
# The simplices with given vertices, in the pinned space of the chains

The spaces of chains of a simplicial infinity-category are pinned at its objects.  The chains of the
simplices with given vertices map to the pinned space, strictly naturally in the labelled simplex,
and those of the arrows with given ends are the fibre over the marks of these ends.

## Main definitions and results

* `Supplements.toPinned`, `Supplements.classifyingDiagramMap_toPinned`: the natural map.
* `Supplements.IsSegalFamily.isWeakEquivalence_toMarkFibre`: the fibre.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat CobordismLurie
open AdditionalLemmas.InfinityTwo (homValue homValue_ext)
open SSet.modelCategoryQuillen

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}}

/-- The map to the constant point. -/
def toConstPoint (Z : SimplicialObject SSet.{u}) :
    Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Δ[0] where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A pair is a family indexed by the vertices of an edge. -/
def pairPower (A : SSet.{u}) : A ⊗ A ≅ (vertexPower.obj (op ⦋1⦌)).obj A where
  hom := vertexPower.lift (op ⦋1⦌) (![fst A A, snd A A] : Fin 2 → (A ⊗ A ⟶ A))
  inv := lift (vertexPower.π (op ⦋1⦌) A (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) A (1 : Fin 2))
  hom_inv_id := CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  inv_hom_id := vertexPower.hom_ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

section Labelled

variable (s : LabelledSimplex (Φ _⦋0⦌ _⦋0⦌))

/-- The vertices of chains of simplices with given vertices are constant. -/
theorem classifyingDiagramMap_vertexLeg :
    classifyingDiagramMap (simplicesWith Φ s.len s.vert).ι ≫
        (vertexLeg (chains Φ)).app (op ⦋s.len⦌) =
      toConstPoint _ ≫ marksPoint (chains Φ) (fun j => chainPoint (s.vert j)) ≫
        (markLeg (chains Φ)).app (op ⦋s.len⦌) :=
  NatTrans.ext (funext fun _ => vertexPower.hom_ext fun j => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (homValue_ext fun r f y =>
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (simplicesWith_ι_vertexOf (Φ := Φ) s.len s.vert j) r) (homValue x.1 f y)))

/-- The chains of simplices with given vertices, in the fibre over the marks. -/
def toMarkFibre :
    classifyingDiagram (simplicesWith Φ s.len s.vert : SSet.{u}) ⟶
      markFibre (chains Φ) (fun j => chainPoint (s.vert j)) :=
  hoPullbackFunctor.lift (classifyingDiagramMap_vertexLeg s)

/-- The chains of simplices with given vertices, in the pinned space of the chains. -/
def toPinned :
    classifyingDiagram (simplicesWith Φ s.len s.vert : SSet.{u}) ⟶
      (pinned (chains Φ)).obj (op ⦋s.len⦌) :=
  hoPullbackFunctor.lift (a := classifyingDiagramMap (simplicesWith Φ s.len s.vert).ι)
    (b := toConstPoint _ ≫ marksPoint (chains Φ) (fun j => chainPoint (s.vert j)))
    ((classifyingDiagramMap_vertexLeg s).trans (Category.assoc _ _ _).symm)

/-- The map to the pinned space goes through the fibre over the marks. -/
theorem toMarkFibre_ι : toMarkFibre s ≫ markFibreι (chains Φ) _ = toPinned s :=
  (hoPullbackFunctor.lift_comp_map (classifyingDiagramMap_vertexLeg s) _ _ _ _ _ (𝟙 _) _
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _).symm).trans
      (Category.id_comp _)

end Labelled

/-- The map to the pinned space is strictly natural in the labelled simplex. -/
theorem classifyingDiagramMap_toPinned {s t : LabelledSimplex (Φ _⦋0⦌ _⦋0⦌)} (f : s ⟶ t) :
    classifyingDiagramMap (simplicesWithMap f) ≫ toPinned s =
      toPinned t ≫ (pinned (chains Φ)).map f.1.op := by
  refine (hoPullbackFunctor.lift_comp_map _ _ _ _ ((vertexLeg (chains Φ)).naturality f.1.op).symm
    ((markLeg (chains Φ)).naturality f.1.op).symm _ _ ?_ ?_).symm
  · have h := congrArg AdditionalLemmas.SegalCompletion.classifyingFunctor.map (simplicesWithMap_ι f)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h.symm
  · have e : (fun j => chainPoint (t.vert j)) ∘ f.1.toOrderHom = fun j => chainPoint (s.vert j) :=
      funext fun j => congrArg chainPoint (f.2 j)
    exact (Category.assoc _ _ _).trans (congrArg (toConstPoint _ ≫ ·)
      ((marksPoint_map _ _ _).trans (congrArg _ e)))

namespace IsSegalFamily

variable (hΦ : IsSegalFamily Φ)
include hΦ

/-- Equivalences lift along the two ends of arrows. -/
theorem liftsEquivalences_ends : Checks.MoritaMapping.LiftsEquivalences (segalFamilyEnds Φ) :=
  fun x e he hi => by
    obtain ⟨x', e', ⟨J⟩, he'⟩ := hΦ.isIsofibration_ends.2.2.2 x _ (SSet.Edge.mk e he rfl)
      (hi.elim fun I => ⟨I.ofEq rfl⟩)
    exact ⟨e'.edge, e'.src_eq, he', ⟨J.ofEq rfl⟩⟩

/-- **The chains of arrows with given ends** are the fibre over the marks of these ends. -/
theorem isWeakEquivalence_toMarkFibre (a b : Φ _⦋0⦌ _⦋0⦌) (k : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((toMarkFibre (LabelledSimplex.pair a b)).app k) := by
  obtain ⟨_, _, _, -⟩ := id hΦ.isIsofibration_ends
  have := hΦ.quasicategory_obj (op ⦋0⦌)
  have hr := hΦ.liftsEquivalences_ends
  let D := SSet.stdSimplex.{u}.obj k.unop
  have hp : lift (coreMap ((ihom D).map (Φ.δ 1))) (coreMap ((ihom D).map (Φ.δ 0))) ≫
      (pairPower (core ((ihom D).obj (Φ _⦋0⦌)))).hom =
      ((vertexLeg (chains Φ)).app (op ⦋1⦌)).app k :=
    vertexPower.hom_ext (Fin.forall_fin_two.2
      ⟨congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => coreMap ((ihom D).map (Φ.map θ.op)))
        (by decide : SimplexCategory.δ 1 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0),
      congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => coreMap ((ihom D).map (Φ.map θ.op)))
        (by decide : SimplexCategory.δ 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)⟩)
  have := Checks.MoritaMapping.fibration_lift_coreMap_ihom_map (r₀ := Φ.δ 1) (r₁ := Φ.δ 0) hr D
  have hf : HomotopicalAlgebra.Fibration
      (lift (coreMap ((ihom D).map (Φ.δ 1))) (coreMap ((ihom D).map (Φ.δ 0))) ≫
        (pairPower (core ((ihom D).obj (Φ _⦋0⦌)))).hom) := inferInstance
  rw [hp] at hf
  -- the constant chains at the ends
  let c (x : Φ _⦋0⦌ _⦋0⦌) : Δ[0] ⟶ (core ((ihom D).obj (Φ _⦋0⦌)) : SSet.{u}) := SSet.const
    (((chains Φ _⦋0⦌).map (SimplexCategory.const k.unop ⦋0⦌ 0).op).app (op ⦋0⦌) (chainPoint x))
  have h := Checks.MoritaMapping.isPullback_coreMap_ihom_map (r₀ := Φ.δ 1) (r₁ := Φ.δ 0) hr
    (w := (arrowsBetween Φ a b).ι) (b₀ := SSet.const a) (b₁ := SSet.const b)
    (isPullback_fibre_const (segalFamilyEnds Φ) (a, b)) D (c₀ := c a) (c₁ := c b)
    (SSet.hom_ext fun _ => rfl) (SSet.hom_ext fun _ => rfl)
    (SSet.stdSimplex.isTerminalObj₀.from _)
  have hc : lift (c a) (c b) ≫ (pairPower (core ((ihom D).obj (Φ _⦋0⦌)))).hom =
      (marksPoint (chains Φ) (fun j => chainPoint (![a, b] j)) ≫
        (markLeg (chains Φ)).app (op ⦋1⦌)).app k :=
    vertexPower.hom_ext (Fin.forall_fin_two.2 ⟨SSet.hom_ext fun _ =>
      ConcreteCategory.hom_ext _ _ fun _ => by rfl, SSet.hom_ext fun _ =>
      ConcreteCategory.hom_ext _ _ fun _ => by rfl⟩)
  exact @isWeakEquivalence_hoPullback_lift_of_fibration_fst _ _ _ _ _ _ _ _ hf
    (.of_iso h (Iso.refl _) (Iso.refl _) (Iso.refl _) (pairPower _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (hp.trans (Category.id_comp _).symm)
      (hc.trans (Category.id_comp _).symm))

end IsSegalFamily

end Supplements

end
