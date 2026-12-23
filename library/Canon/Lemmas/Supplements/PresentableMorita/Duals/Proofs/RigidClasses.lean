import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.CarriersOfCells
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.MoritaSpan
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SpanAdjoints

/-!
# Duals and adjoints among composite algebras with rigid carriers

In the Morita category of an infinity-category whose objects have infinity-categories of lifts, the
1-morphisms with rigid carriers contain the duals of objects and the adjoints of 1-morphisms.

## Main definitions and results

* `Supplements.rigidClasses`: the 1-morphisms with rigid carriers.
* `Supplements.isAdjointIn_rigidClasses`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge InfinityCat
open Canon (bindingShape)
open InfinityCat.Rectification (symmetricMonoidal)
open StandardForms.AnySize (IsAdjointIn)

noncomputable section

namespace Supplements

variable {X V W : SSet.{u}} {q : X ⟶ NFin.{u}} {f : X ⟶ V} {w : W ⟶ V}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3} {ι : A ⟶ gammaAmbient X 2}

variable (f w ι) in
/-- The components of the 1-morphisms with rigid carriers. -/
def rigidClasses : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op (bindingShape 1 0)))) :=
  {c | ∃ m, SSet.π₀.mk m = c ∧ HasRigidCarriers w
    (cellDiagram (((ι.app (1 : ℕ)).app (op (bindingShape 1 0))).app _ m) ≫ f)}

/-- Sets that contain the data of duals have an intersection that contains them. -/
theorem IsClosedUnderDuals.inter {S : Canon.SymmetricMonoidalQuasicategory.{u}}
    {hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2)}
    {P P' : Set (SSet.π₀ (moritaLevel S 1 1 0))} (h : IsClosedUnderDuals S hgood P)
    (h' : IsClosedUnderDuals S hgood P') : IsClosedUnderDuals S hgood (P ∩ P') where
  comp t h₂ h₀ := ⟨h.comp t h₂.1 h₀.1, h'.comp t h₂.2 h₀.2⟩
  tensor p z hz := ⟨h.tensor p z fun β => (hz β).1, h'.tensor p z fun β => (hz β).2⟩
  ends x i hx := ⟨h.ends x i hx.1, h'.ends x i hx.2⟩
  reverse σ hσ x hx := ⟨h.reverse σ hσ x hx.1, h'.reverse σ hσ x hx.2⟩
  cap x hx := ⟨h.cap x hx.1, h'.cap x hx.2⟩
  cup x hx := ⟨h.cup x hx.1, h'.cup x hx.2⟩

/-- The diagrams of cells in one component are naturally equivalent. -/
theorem areNaturallyEquivalent_cellDiagram [SSet.Quasicategory X] {K : Fin 3 → SimplexCategory}
    (kA : SSet.KanComplex ((A.obj (1 : ℕ)).obj (op K)))
    {m m' : ((A.obj (1 : ℕ)).obj (op K)) _⦋0⦌} (h : SSet.π₀.mk m = SSet.π₀.mk m') :
    AreNaturallyEquivalent (cellDiagram (((ι.app (1 : ℕ)).app (op K)).app _ m))
      (cellDiagram (((ι.app (1 : ℕ)).app (op K)).app _ m')) := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  exact FoundationalLemmas.PrL.areNaturallyEquivalent_of_isInvertibleEdge
    ((isInvertibleEdge_of_kanComplex e).map ((ι.app (1 : ℕ)).app (op K) ≫
      SSet.evalAt _ (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) ≫
        (ihom _).map (CartesianMonoidalCategory.fst _ _ ≫
          SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 _))))))

/-- A 1-morphism is in the set exactly if it has rigid carriers. -/
theorem mk_mem_rigidClasses_iff [SSet.Quasicategory X] [SSet.Quasicategory V]
    (hw : IsCoCartesianFibration w)
    (kA : SSet.KanComplex ((A.obj (1 : ℕ)).obj (op (bindingShape 1 0))))
    {m : ((A.obj (1 : ℕ)).obj (op (bindingShape 1 0))) _⦋0⦌} :
    SSet.π₀.mk m ∈ rigidClasses f w ι ↔ HasRigidCarriers w
      (cellDiagram (((ι.app (1 : ℕ)).app (op (bindingShape 1 0))).app _ m) ≫ f) :=
  ⟨fun ⟨_, e, h⟩ => (hasRigidCarriers_congr hw
    ((areNaturallyEquivalent_cellDiagram kA e).comp_right f)).1 h, fun h => ⟨m, rfl, h⟩⟩

section Span

variable [SSet.Quasicategory V] {W' : SSet.{u}} {w' : W' ⟶ V}
  (hq : InfinityCat.IsSymmetricMonoidal q) (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)
  (hι : IsAlgGammaEmbedding q ι) (h : HasGeneratedLifts q f w) (h' : HasGeneratedLifts q f w')

include hgood hι h h'

/-- The composite algebras are joined to the Morita diagram of the rectification, where the
1-morphisms with rigid carriers contain the data of duals. -/
theorem exists_rigidClasses_span :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3) (θ₁ : B ⟶ A)
      (θ₂ : B ⟶ moritaDiagram (symmetricMonoidal hq))
      (hS : Canon.HasGoodEnRelativeTensorProducts ((symmetricMonoidal hq).underlyingEn 2))
      (P : Set (SSet.π₀ (((moritaDiagram (symmetricMonoidal hq)).obj (1 : ℕ)).obj
        (op (bindingShape 1 0))))),
      (∀ m K, SSet.KanComplex ((B.obj m).obj K)) ∧ (∀ m K, SSet.KanComplex ((A.obj m).obj K)) ∧
      (∀ m K, SSet.KanComplex (((moritaDiagram (symmetricMonoidal hq)).obj m).obj K)) ∧
      (∀ m K, IsWeakEquivalence ((θ₁.app m).app K)) ∧
      (∀ m K, IsWeakEquivalence ((θ₂.app m).app K)) ∧
      IsClosedUnderDuals (symmetricMonoidal hq) hS P ∧
      ∀ a : ((B.obj (1 : ℕ)).obj (op (bindingShape 1 0))) _⦋0⦌,
        SSet.π₀.mk (((θ₁.app (1 : ℕ)).app (op (bindingShape 1 0))).app _ a) ∈
            rigidClasses f w ι ∩ rigidClasses f w' ι ↔
          SSet.π₀.mk (((θ₂.app (1 : ℕ)).app (op (bindingShape 1 0))).app _ a) ∈ P := by
  have := hq.isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{u} := inferInstanceAs (SSet.Quasicategory (nerve _))
  have : SSet.Quasicategory X := SSet.quasicategory_of_innerFibration q
  obtain ⟨B, θ₁, θ₂, kB, kA, kM, w₁, w₂, hd⟩ :=
    exists_moritaGamma_span_diagrams hq hgood one_le_two hι
  obtain ⟨g, H, hg⟩ := exists_hasGeneratedLifts_elements hq h
  obtain ⟨g', H', hg'⟩ := exists_hasGeneratedLifts_elements hq h'
  have hS := hasGoodEnRelativeTensorProducts_symmetricMonoidal hq hgood (n := 2)
  refine ⟨B, θ₁, θ₂, hS, _, kB, kA, kM, w₁, w₂,
    (isClosedUnderDuals_rigidArrows H hS).inter (isClosedUnderDuals_rigidArrows H' hS), fun a => ?_⟩
  obtain ⟨l, h₁, h₂⟩ := hd (bindingShape 1 0) a
  exact and_congr ((mk_mem_rigidClasses_iff h.isCoCartesianFibration (kA _ _)).trans
    (mk_mem_rigidArrows_iff_hasRigidCarriers hq hg H h₁ h₂).symm)
      ((mk_mem_rigidClasses_iff h'.isCoCartesianFibration (kA _ _)).trans
        (mk_mem_rigidArrows_iff_hasRigidCarriers hq hg' H' h₁ h₂).symm)

include hq

/-- The units have rigid carriers. -/
theorem unit_mem_rigidClasses (z : ((A.obj (0 : ℕ)).obj (op (bindingShape 1 0))) _⦋0⦌) :
    SSet.π₀.mk (((A.map (SegalGamma.foldMorphism 0)).app (op (bindingShape 1 0))).app _ z) ∈
      rigidClasses f w ι ∩ rigidClasses f w' ι := by
  obtain ⟨B, θ₁, θ₂, hS, P, -, -, -, w₁, -, hc, key⟩ :=
    exists_rigidClasses_span hq hgood hι h h'
  obtain ⟨b, hb⟩ := (w₁ (0 : ℕ) (op (bindingShape 1 0))).bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨b, rfl⟩ := b.mk_surjective
  have e₁ := congrArg (fun t => (t.app (op (bindingShape 1 0))).app (op ⦋0⦌) b)
    (θ₁.naturality (SegalGamma.foldMorphism 0))
  have e₂ := congrArg (fun t => (t.app (op (bindingShape 1 0))).app (op ⦋0⦌) b)
    (θ₂.naturality (SegalGamma.foldMorphism 0))
  refine (congrArg (· ∈ rigidClasses f w ι ∩ rigidClasses f w' ι) ((congrArg (SSet.mapπ₀ ((A.map
    (SegalGamma.foldMorphism 0)).app _)) hb).symm.trans (congrArg SSet.π₀.mk e₁.symm))).mpr
      ((key _).2 ((congrArg (fun t => SSet.π₀.mk t ∈ P) e₂).mpr (hc.unit_mem _)))

/-- **The duals of rigid algebras and the adjoints of rigid bimodules are rigid**, with their units
and counits; the carriers are rigid in two senses. -/
theorem isAdjointIn_rigidClasses {k : ℕ} (h₀ : 0 < k) (h₃ : k < 3) :
    ∀ c ∈ cellsWithin A (rigidClasses f w ι ∩ rigidClasses f w' ι) k,
      IsAdjointIn (cellsWithin A (rigidClasses f w ι ∩ rigidClasses f w' ι)) 1 2 2 3 c ∧
        IsAdjointIn (cellsWithin A (rigidClasses f w ι ∩ rigidClasses f w' ι)) 2 3 1 2 c := by
  obtain ⟨B, θ₁, θ₂, hS, P, kB, kA, kM, w₁, w₂, hc, key⟩ :=
    exists_rigidClasses_span hq hgood hι h h'
  have hP := fun c hc' => hc.isAdjointIn h₀ h₃ (c := c) hc'
  exact fun c hc' => ⟨isAdjointIn_cellsWithin_of_span θ₁ θ₂ kB kA kM w₁ w₂ key
      (fun c hc' => (hP c hc').1) c hc',
    isAdjointIn_cellsWithin_of_span θ₁ θ₂ kB kA kM w₁ w₂ key (fun c hc' => (hP c hc').2) c hc'⟩

end Span

end Supplements

end
