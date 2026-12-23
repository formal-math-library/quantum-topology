import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.AdjointArrows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.DiagramEquivalence
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.EndsFibration
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyLimits
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.MiddleExact
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PowerAxis
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.WideFamilies

/-!
# Adjoints of bimodules of algebras with two multiplications

A bimodule between algebras with two multiplications whose corners are identities has a right
adjoint if its middle part, a bimodule between algebras with one multiplication, has one.

## Main results

* `Supplements.PointedMorita.hasRightAdjointArrow_of_middle`
* `Supplements.lineOver`, `Supplements.PointedMorita.middleOver_comp_symm`: the diagram of the
  middle part.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat Checks.MoritaMapping

noncomputable section

namespace Supplements

section Families

variable {Φ Ψ : SimplicialObject SSet.{u}}

/-- Maps of simplicial infinity-categories detect exactness for the underlying objects of the
target. -/
theorem IsExactMorphism.of_map (F : Φ ⟶ Ψ) {U : SSet.{u}} {ev : Ψ _⦋1⦌ ⟶ U} {ψ : Φ _⦋1⦌ _⦋1⦌}
    (h : IsExactMorphism ev ((F.app _).app _ ψ)) : IsExactMorphism (F.app (op ⦋1⦌) ≫ ev) ψ := by
  intro E h₂ h₀ he hi
  have hF (i : Fin 3) : (Ψ.δ i).app _ ((F.app (op ⦋2⦌)).app _ E) =
      (F.app (op ⦋1⦌)).app _ ((Φ.δ i).app _ E) := (app_map_comm F (SimplexCategory.δ i).op E).symm
  have h' := h ((F.app (op ⦋2⦌)).app _ E) (by rw [hF, h₂]) (by
    rw [← δ_naturality_apply, h₀, ← δ_naturality_apply]
    exact app_map_comm F (SimplexCategory.σ 1).op _) (by
    rw [hF, ← δ_naturality_apply]
    refine (app_map_comm F (SimplexCategory.δ 0).op _).symm.trans ((congrArg _ he).trans ?_)
    rw [σ_naturality_apply]
    exact congrArg _ (app_map_comm F (SimplexCategory.δ 0).op _)) (by
    rw [hF]
    exact hi)
  rw [hF] at h'
  exact h'

/-- Having a right adjoint passes back along invertible edges. -/
theorem HasRightAdjointArrow.of_isInvertibleEdge_symm [Quasicategory (Φ _⦋1⦌)]
    {f g : Φ _⦋1⦌ _⦋0⦌} (e : Edge f g) (he : IsInvertibleEdge e) (h : HasRightAdjointArrow g) :
    HasRightAdjointArrow f := by
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact .of_isInvertibleEdge I.inv ⟨e, e, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩ h

end Families

section Lines

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 2} (hP : PredStable p (DeltaAlg.IsComposite p))

/-- Equal shapes have the same diagrams. -/
theorem symm_shapeIso {S : SimplexCategory ⥤ (Fin 2 → SimplexCategory)}
    (hS : S = lastShape 1 ⋙ wideShape 1)
    (x : (predAlg p (DeltaAlg.IsComposite p) (S.obj ⦋1⦌) : SSet.{u}) _⦋0⦌)
    {y : (predAlg p (DeltaAlg.IsComposite p) ((wideShape 1).obj ((lastShape 1).obj ⦋1⦌)) :
      SSet.{u}) _⦋0⦌}
    (hy : y = ((shapeIso hS (restrAlgFunctor hP)).hom.app (op ⦋1⦌)).app (op ⦋0⦌) x) :
    (homVertexEquiv _ C).symm y.1 =
      overMap.{u} (eqToHom (congrArg (fun S => S.obj ⦋1⦌) hS).symm) ≫
        (homVertexEquiv _ C).symm x.1 := by
  subst hS
  obtain rfl : y = x := hy
  exact ((congrArg (· ≫ _) ((NDelta.overFunctor.{u} 2).map_id _)).trans (Category.id_comp _)).symm

/-- The line of shapes over `([1], [1])` at the identity of the first direction. -/
def lineOver : NDelta.over.{u} ((lastShape 1).obj ⦋1⦌) ⟶ NDelta.over.{u} ((lastShape 2).obj ⦋1⦌) :=
  middleOver.{u} _ ≫ overMap.{u} (eqToHom (congrArg (fun S => S.obj ⦋1⦌) lastShape_two).symm)

end Lines

namespace PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V}

/-- **The right adjoint of a bimodule of algebras with two multiplications.**  If the corners of `N`
are identities, it is enough that the bimodules between algebras with one multiplication with the
diagram of its middle part have right adjoints. -/
theorem hasRightAdjointArrow_of_middle (P : PointedMorita q w 2) (P₁ : PointedMorita q w 1)
    (h : IsPointing q w)
    (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)
    (N : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌)
    {N' : (wideFamily ((exists_predStable_deltaPower
      h.isSymmetricMonoidal one_le_two h.hasGoodRelativeTensorProducts).1 (1 : ℕ)) _⦋1⦌) _⦋0⦌}
    (e : Edge (((P.wideIso h one_le_two).hom.app _).app _ N) N') (he : IsInvertibleEdge e)
    (hN : ∀ v, ∃ a, ((restrictToEnd _ v).app _).app _ N' = ((endFamily _).σ 0).app _ a)
    {N₀ : (predAlg (deltaPower.proj q 2 (1 : ℕ)) (DeltaAlg.IsComposite _)
      ((wideShape 1).obj ((lastShape 1).obj ⦋1⦌)) : SSet.{u}) _⦋0⦌}
    (hN₀ : N₀ = ((P.wideIso h one_le_two).hom.app (op ⦋1⦌)).app _ N)
    {X : NDelta.over.{u} ((lastShape 1).obj ⦋1⦌) ⟶ V}
    (hX : AreNaturallyEquivalentOver q
      (middleOver.{u} _ ≫ (homVertexEquiv _ _).symm N₀.1 ≫ powerValue q 2) X)
    (h₁ : ∀ N₁ : lastFamily (P₁.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌,
      P₁.diagram h le_rfl N₁ = X → HasRightAdjointArrow N₁) : HasRightAdjointArrow N := by
  obtain ⟨hp, hg⟩ := hasGoodRelativeTensorProducts_deltaPower h.isSymmetricMonoidal
    h.hasGoodRelativeTensorProducts 2
  obtain ⟨hr, hgr⟩ := hasGoodRelativeTensorProducts_deltaPower h.isSymmetricMonoidal
    h.hasGoodRelativeTensorProducts 1
  let hP := (exists_predStable_deltaPower h.isSymmetricMonoidal one_le_two
    h.hasGoodRelativeTensorProducts).1 (1 : ℕ)
  let hR := (exists_predStable_deltaPower h.isSymmetricMonoidal le_rfl
    h.hasGoodRelativeTensorProducts (n := 1)).1 (1 : ℕ)
  obtain ⟨t, sq, ht⟩ := exists_isPullback_deltaPower_axis q (1 : Fin 2)
  rw [← middleBase_one] at sq
  let θ := P.wideIso h one_le_two
  let θ₁ : lastFamily (P₁.plain.obj (1 : ℕ)) ≅ baseFamily hR := P₁.familyIso h le_rfl
  have hΦ := P.isSegalFamily h one_le_two
  have hΨ : IsSegalFamily (wideFamily hP) := hΦ.of_iso θ
  have hΨ₁ : IsSegalFamily (baseFamily hR) := (P₁.isSegalFamily h le_rfl).of_iso θ₁
  have := hΦ.isIsofibration_ends.1
  have := hΨ₁.isIsofibration_ends.1
  have := quasicategory_underlyingObjects (n := 2) h
  have hθ (x : (wideFamily hP _⦋1⦌) _⦋1⦌) :
      (θ.hom.app (op ⦋1⦌)).app _ ((θ.inv.app (op ⦋1⦌)).app _ x) = x :=
    congrArg (fun φ => φ.app _ x) (θ.inv_hom_id_app (op ⦋1⦌))
  obtain ⟨M, T, -, hM, hψ⟩ := exists_isExactMorphism hP hR hp hg hr hgr sq hΨ hΨ₁
    (θ.inv.app (op ⦋1⦌) ≫ P.underlyingObjects h one_le_two) (fun x => by
      have h₂ := P.isInvertibleEdge_underlyingObjects_iff h one_le_two
        ((θ.inv.app (op ⦋1⦌)).app _ x)
      rw [hθ] at h₂
      exact h₂)
  obtain ⟨ψ, hψ₁, hψ₀, hψe⟩ := hψ N' hN
  -- the middle part of `N`
  let x₀ : (predAlg (deltaPower.proj q 1 (1 : ℕ)) (DeltaAlg.IsComposite _)
    ((lastShape 1).obj ⦋1⦌) : SSet.{u}) _⦋0⦌ := (M.app (op ⦋1⦌)).app _ N₀
  have hx₀ := hM ⦋1⦌ N₀ x₀ rfl
  have hX' : AreNaturallyEquivalentOver q ((homVertexEquiv _ _).symm x₀.1 ≫ powerValue q 1) X := by
    rw [← ht, ← Category.assoc, hx₀, Category.assoc]
    exact hX
  obtain ⟨y, e₁, he₁, hy⟩ := exists_edge_of_diagram
    h.isSymmetricMonoidal.isCoCartesianFibration hr x₀ hX'
  have hy' : HasRightAdjointArrow (Φ := baseFamily hR) y := by
    have hθ₁ : (θ₁.hom.app (op ⦋1⦌)).app _ ((θ₁.inv.app (op ⦋1⦌)).app _ y) = y :=
      congrArg (fun φ => φ.app _ y) (θ₁.inv_hom_id_app (op ⦋1⦌))
    have h₂ := (h₁ ((θ₁.inv.app (op ⦋1⦌)).app _ y) ((congrArg (fun z : (predAlg
      (deltaPower.proj q 1 (1 : ℕ)) (DeltaAlg.IsComposite _) ((lastShape 1).obj ⦋1⦌) :
        SSet.{u}) _⦋0⦌ => (homVertexEquiv _ _).symm z.1 ≫ powerValue q 1) hθ₁).trans hy)).map θ₁.hom
    exact hθ₁ ▸ h₂
  have hx : HasRightAdjointArrow (Φ := baseFamily hR)
      ((M.app (op ⦋1⦌)).app _ ((θ.hom.app (op ⦋1⦌)).app _ N)) :=
    hN₀ ▸ HasRightAdjointArrow.of_isInvertibleEdge_symm (Φ := baseFamily hR) e₁ he₁ hy'
  have hL := (HasRightAdjointArrow.of_isInvertibleEdge (Φ := baseFamily hR)
    (e.map (M.app (op ⦋1⦌))) (he.map _) hx).map (T ≫ θ.inv)
  -- descent
  have hex : IsExactMorphism (P.underlyingObjects h one_le_two)
      ((θ.inv.app (op ⦋1⦌)).app _ ψ) := by
    have h₂ := IsExactMorphism.of_map θ.hom (ψ := (θ.inv.app (op ⦋1⦌)).app _ ψ)
      ((hθ ψ).symm ▸ hψe)
    rwa [Iso.hom_inv_id_app_assoc] at h₂
  have h₂ := hex.hasRightAdjointArrow hΦ (P.hasRealisations h one_le_two hq)
    (P.isCartesianFibration_ends h one_le_two) (P.isConservative_underlyingObjects h one_le_two)
    (fun _ hψ => P.isInvertibleEdge_underlyingObjects h one_le_two hψ) (by
      rw [← δ_naturality_apply, hψ₁]
      exact hL)
  rw [← δ_naturality_apply, hψ₀] at h₂
  have h₃ := HasRightAdjointArrow.of_isInvertibleEdge_symm
    (e.map (θ.inv.app (op ⦋1⦌))) (he.map _) h₂
  have hθN : (θ.inv.app (op ⦋1⦌)).app _ ((θ.hom.app (op ⦋1⦌)).app _ N) = N :=
    congrArg (fun φ => φ.app _ N) (θ.hom_inv_id_app (op ⦋1⦌))
  exact (congrArg HasRightAdjointArrow hθN).mp h₃

/-- The diagram of the middle part of an arrow is the line of its diagram. -/
theorem middleOver_comp_symm (P : PointedMorita q w 2) (h : IsPointing q w)
    (N : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌)
    {N₀ : (predAlg (deltaPower.proj q 2 (1 : ℕ)) (DeltaAlg.IsComposite _)
      ((wideShape 1).obj ((lastShape 1).obj ⦋1⦌)) : SSet.{u}) _⦋0⦌}
    (hN₀ : N₀ = ((P.wideIso h one_le_two).hom.app (op ⦋1⦌)).app _ N) :
    middleOver.{u} _ ≫ (homVertexEquiv _ _).symm N₀.1 ≫ powerValue q 2 =
      lineOver.{u} ≫ P.diagram h one_le_two N := by
  have e := symm_shapeIso _ lastShape_two (((P.familyIso h one_le_two).hom.app (op ⦋1⦌)).app _ N)
    hN₀
  rw [e, lineOver, diagram, Category.assoc, Category.assoc]

end PointedMorita

end Supplements

end
