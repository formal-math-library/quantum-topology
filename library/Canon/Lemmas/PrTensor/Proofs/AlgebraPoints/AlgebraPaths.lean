/-
Paths of algebras from transformations of their diagrams.
-/
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.ConstantChains
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.CellSpaces
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.DiagramEdges

/-!
# Paths of algebras from transformations

A single algebra with `n` compatible multiplications in the rows of a bicategory has a diagram of
1-cells.  Two algebras, or bimodules with given ends, are homotopic if a transformation by
equivalences over identities joins their diagrams that is an identity over the sides.

## Main definitions and results

* `PrTensor.AlgebraPoints.shapeIso`: the shape of the diagrams at a multi-index.
* `PrTensor.AlgebraPoints.algebraDiagram`: the diagram of an algebra.
* `PrTensor.AlgebraPoints.π₀_mk_eq_of_trans`: the path of a transformation.
-/

universe u v w w'

noncomputable section

open CategoryTheory Simplicial MonoidalCategory Opposite Bicategory Published2.DuskinNerve
open CartesianMonoidalCategory (fst)
open InfinityCat HigherCat HigherCat.Bridge CobordismLow.DualLink
open ComparisonTheorems.TCPresentation hiding IsUnitCell exists_edge_of_diagram
open ComparisonTheorems.TCPresentation.Diagrams (restrictObj restrictMap)
open Supplements (HasInverse constTrans)

namespace PrTensor.AlgebraPoints

variable {n : ℕ} {K K' : Fin (n + 1 + 1) → SimplexCategory} {I : Fin n → SimplexCategory}
  {b : SimplexCategory}

/-- The entries of a multi-index in the directions of the algebras. -/
abbrev algebraIndex (K : Fin (n + 1 + 1) → SimplexCategory) : Fin n → SimplexCategory :=
  (initFunctor n).obj ((takeFunctor (n + 1) 1).obj K)

/-- The length of the chains of maps of algebras at a multi-index. -/
abbrev mapLength (K : Fin (n + 1 + 1) → SimplexCategory) : SimplexCategory :=
  (takeFunctor (n + 1) 1).obj K (Fin.last n)

/-- The map of shapes of a map of multi-indices. -/
abbrev shapeMap {I' I : Fin n → SimplexCategory} (f : I' ⟶ I) :
    NDelta.over.{u} I' ⟶ NDelta.over.{u} I :=
  (NDelta.overFunctor n).map f

/-- The shape of the diagrams at a multi-index whose entries have other names. -/
def shapeIso (γ : I ≅ algebraIndex K) (δ : b ≅ mapLength K) :
    NDelta.over.{u} I ⊗ SSet.stdSimplex.{u}.obj b ≅ chainDomain n 1 K :=
  (NDelta.overFunctor.{u} n).mapIso γ ⊗ᵢ SSet.stdSimplex.{u}.mapIso δ

/-- The projection of a map of shapes to the shapes of the algebras. -/
theorem chainDomainMap_comp_inv_comp_fst (γ : I ≅ algebraIndex K) (δ : b ≅ mapLength K)
    (w : K' ⟶ K) : (chainDomainMap.{u} w ≫ (shapeIso γ δ).inv) ≫ fst _ _ =
      fst _ _ ≫ shapeMap ((initFunctor n).map ((takeFunctor (n + 1) 1).map w) ≫ γ.inv) := by
  refine Eq.trans ?_ ((congrArg (fst _ _ ≫ ·) ((NDelta.overFunctor.{u} n).map_comp _ _)).trans
    (Category.assoc _ _ _).symm).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (CartesianMonoidalCategory.tensorHom_fst _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (CartesianMonoidalCategory.tensorHom_fst _ _))

/-- A side of a multi-index in a direction of the algebras is one of the entries in these
directions. -/
theorem IsSide.algebraIndex {i : Fin n} {w : K' ⟶ K} (hw : IsSide i.castSucc.castSucc w)
    (γ : I ≅ algebraIndex K) :
    IsSide i ((initFunctor n).map ((takeFunctor (n + 1) 1).map w) ≫ γ.inv) :=
  ⟨hw.1, fun i' hi' => IsIso.comp_isIso' (hw.2 i'.castSucc.castSucc fun h => hi' (by simpa using h))
    ((isIso_pi_iff γ.inv).1 inferInstance i')⟩

section Diagram

section Constant

variable {B : Type v} [Bicategory.{w, w'} B] {A A' : SSet.{u}} {W W' : Diagrams A B}

/-- The constant transformation of an identity is an identity. -/
theorem constTrans_id (l : SimplexCategory) (W : Diagrams A B) :
    constTrans l (𝟙 W) = 𝟙 (Chains.constObj l W) := by
  refine Diagrams.trans_ext (fun _ => rfl) fun {x y} e => NatTrans.ext (funext fun i => ?_)
  change W.as.map e ◁ 𝟙 _ ≫ (Diagrams.Trans.naturality (𝟙 W) e).hom =
    (Diagrams.Trans.naturality (𝟙 W) e).hom ≫ 𝟙 _ ▷ W.as.map e
  simp

/-- The constant transformation of a transformation that is an identity over a part of the shape is
one as well. -/
theorem exists_restrictMap_constTrans (l : SimplexCategory) {σ : W ⟶ W'} {g : A' ⟶ A}
    (h : ∃ h, restrictMap g σ = eqToHom h) :
    ∃ h, restrictMap g (constTrans l σ) = eqToHom h := by
  obtain ⟨h, hσ⟩ := h
  have key {V V' : Diagrams A' B} (h : V = V') :
      constTrans l (eqToHom h) = eqToHom (congrArg (Chains.constObj l) h) := by
    subst h
    exact constTrans_id l V
  exact ⟨congrArg (Chains.constObj l) h, (congrArg (constTrans l) hσ).trans (key h)⟩

end Constant

variable {B : Type v} [Bicategory.{w, w'} B] {X : NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)}
  (j : X ⟶ (rowsAmbient (rows B) n).obj (1 : ℕ)) (γ : I ≅ algebraIndex K) (δ : ⦋0⦌ ≅ mapLength K)
  (y : (X.obj (op K)) _⦋0⦌)

/-- The diagram of a single algebra. -/
def algebraDiagram : Diagrams (NDelta.over.{max v w w'} I) B where
  as := Chains.eval 0 ((pointDiagram j (shapeIso γ δ).hom y).comap
    (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm 0)))

/-- The diagram of a single algebra determines the diagram of chains. -/
theorem comap_fst_algebraDiagram (hK : chainLength K = ⦋0⦌) :
    (Chains.constDiagram (chainLength K) (algebraDiagram j γ δ y).as).comap (fst _ _) =
      pointDiagram j (shapeIso γ δ).hom y := by
  have key : ∀ (l : SimplexCategory) (_ : l = ⦋0⦌)
      (D : Diagram (NDelta.over.{max v w w'} I ⊗ (Δ[0] : SSet.{max v w w'})) (Chains B l)),
        (Chains.constDiagram l (Chains.eval 0 (D.comap
          (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm 0))))).comap (fst _ _) = D := by
    rintro _ rfl D
    exact Supplements.comap_fst_lowDiagram D
  exact key _ hK _

end Diagram

variable {B : Type v} [Bicategory.{w, w'} B]
  {P : Pseudofunctor B (LocallyDiscrete FinPtd.{max v w w'})}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal ((rowsProj P).app l))
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)} {ι : Y ⟶ rowsAmbient (rows B) n}
  (hι : IsAlgRowsEmbedding (rowsProj P) ι) {X : NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)}
  {j : X ⟶ Y.obj (1 : ℕ)} (hj : ∀ K, IsComponentInclusion (j.app K)) {H : SSet.{max v w w'}}
  {m : H ⟶ X.obj (op K)} (hm : IsCellInclusion X m) (γ : I ≅ algebraIndex K)

include hπ hι hj hm

omit hm in
/-- A transformation between the diagrams of two single algebras whose 1-cells are equivalences over
identities is an edge between the algebras, constant on the faces over which the transformation is
an identity. -/
theorem exists_edge_of_algebraTrans (δ : ⦋0⦌ ≅ mapLength K) (hK : chainLength K = ⦋0⦌)
    {y y' : (X.obj (op K)) _⦋0⦌} {A A' : Diagrams (NDelta.over.{max v w w'} I) B}
    (hA : algebraDiagram (j ≫ ι.app (1 : ℕ)) γ δ y = A)
    (hA' : algebraDiagram (j ≫ ι.app (1 : ℕ)) γ δ y' = A') {σ : A ⟶ A'}
    (hσ : ∀ s, IsUnitArrow P (σ.app s)) :
    ∃ E : SSet.Edge y y', ∀ {K' : Fin (n + 1 + 1) → SimplexCategory} (w : K' ⟶ K)
        [IsIso ((dropFunctor (n + 1) 1).map w)], (X.map w.op).app _ y = (X.map w.op).app _ y' →
          (∃ h, restrictMap (shapeMap
            ((initFunctor n).map ((takeFunctor (n + 1) 1).map w) ≫ γ.inv)) σ = eqToHom h) →
              SSet.yonedaEquiv.symm E.edge ≫ X.map w.op =
                SSet.const ((X.map w.op).app _ y) := by
  have hD := comap_fst_algebraDiagram (j ≫ ι.app (1 : ℕ)) γ δ y hK
  have hD' := comap_fst_algebraDiagram (j ≫ ι.app (1 : ℕ)) γ δ y' hK
  rw [hA] at hD
  rw [hA'] at hD'
  obtain ⟨E, hE⟩ := exists_edge_of_trans hπ hι hj (shapeIso γ δ) hD hD'
    (σ := restrictMap (fst _ _) (constTrans (chainLength K) σ)) fun s => (hσ s.1).const
  refine ⟨E, fun {K'} w _ hw h => hE w hw ?_⟩
  have key := exists_restrictMap_comp_eq (exists_restrictMap_constTrans (chainLength K) h)
    (fst _ (SSet.stdSimplex.obj (mapLength K')))
  rwa [← chainDomainMap_comp_inv_comp_fst γ δ w] at key

/-- Two cells that are single algebras are homotopic if a transformation by equivalences over
identities joins their diagrams that is an identity over the sides. -/
theorem π₀_mk_eq_of_trans (δ : ⦋0⦌ ≅ mapLength K) (hK : chainLength K = ⦋0⦌) {z z' : H _⦋0⦌}
    {A A' : Diagrams (NDelta.over.{max v w w'} I) B}
    (hA : algebraDiagram (j ≫ ι.app (1 : ℕ)) γ δ (m.app _ z) = A)
    (hA' : algebraDiagram (j ≫ ι.app (1 : ℕ)) γ δ (m.app _ z') = A') {σ : A ⟶ A'}
    (hσ : ∀ s, IsUnitArrow P (σ.app s))
    (hs : ∀ i, I i ≠ ⦋0⦌ → ∀ ⦃I' : Fin n → SimplexCategory⦄ (f : I' ⟶ I), IsSide i f →
      ∃ h, restrictMap (shapeMap f) σ = eqToHom h) :
    SSet.π₀.mk z = SSet.π₀.mk z' := by
  obtain ⟨E, hE⟩ := exists_edge_of_algebraTrans hπ hι hj γ δ hK hA hA' hσ
  refine hm.π₀_mk_eq E fun i hi K' w hw => ?_
  induction i using Fin.lastCases with
  | last => exact absurd hK hi
  | cast i =>
    induction i using Fin.lastCases with
    | last => exact absurd (SimplexCategory.skeletal ⟨δ⟩).symm hi
    | cast i =>
      have : IsIso ((dropFunctor (n + 1) 1).map w) := (isIso_pi_iff _).2 fun a =>
        hw.2 (Fin.natAdd (n + 1) a) fun h =>
          (i.castSucc.is_lt.trans_le (Nat.le_add_right (n + 1) a)).ne' (congrArg Fin.val h)
      exact ⟨_, hE w ((hm.hasConstantEnds _ hi).map_eq w hw.1 _ _) (hs i
        (fun h => hi ((SimplexCategory.skeletal ⟨Pi.isoApp γ i⟩).symm.trans h)) _
          (hw.algebraIndex γ))⟩

end PrTensor.AlgebraPoints
