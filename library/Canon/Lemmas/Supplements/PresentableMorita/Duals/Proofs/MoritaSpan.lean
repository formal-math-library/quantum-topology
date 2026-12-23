import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Existence
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.Rectified
import Canon.Lemmas.Supplements.MoritaObjects.Basic

/-!
# Composite algebras and the Morita diagram of the rectification, with their diagrams

The composite algebras of a symmetric monoidal infinity-category with good relative tensor products
are joined to the Morita diagram of its rectification by a span of weak equivalences.  Its two legs
come from one map to the slice sections, so the diagrams of corresponding algebras agree there.

## Main results

* `Supplements.exists_isAlgGammaEmbedding`
* `Supplements.exists_moritaGamma_span_diagrams`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat HigherCat HigherCat.Bridge
open Canon (MultiSimplex HasGoodEnRelativeTensorProducts)
open InfinityCat.Rectification
open scoped SSet.modelCategoryQuillen

namespace Supplements

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : InfinityCat.IsSymmetricMonoidal q)
  (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r) {n : ℕ} (hn : 1 ≤ n)

include hq hgood hn

/-- The composite algebras exist. -/
theorem exists_isAlgGammaEmbedding :
    ∃ (Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (ι : Y ⟶ gammaAmbient V n),
      IsAlgGammaEmbedding q ι := by
  obtain ⟨h, hmap⟩ := exists_predStable_deltaPower hq hn hgood
  exact ⟨_, isAlgGamma_predFamily q h hmap⟩

variable {Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {ι : Y ⟶ gammaAmbient V n}
  (hι : IsAlgGammaEmbedding q ι)

include hι

/-- **Composite algebras and the Morita diagram of the rectification** are joined by a span of
levelwise weak equivalences whose legs are, on diagrams, the two maps from the slice sections. -/
theorem exists_moritaGamma_span_diagrams :
    ∃ (A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (θ₁ : A ⟶ Y)
      (θ₂ : A ⟶ ofGammaSpace ((symmetricMonoidal hq).moritaGamma n)),
      (∀ m K, SSet.KanComplex ((A.obj m).obj K)) ∧
      (∀ m K, SSet.KanComplex ((Y.obj m).obj K)) ∧
      (∀ m K, SSet.KanComplex
        (((ofGammaSpace ((symmetricMonoidal hq).moritaGamma n)).obj m).obj K)) ∧
      (∀ m K, IsWeakEquivalence ((θ₁.app m).app K)) ∧
      (∀ m K, IsWeakEquivalence ((θ₂.app m).app K)) ∧
      ∀ (K : Fin (n + 1) → SimplexCategory) (a : ((A.obj (1 : ℕ)).obj (op K)) _⦋0⦌),
        ∃ l : (((algAmbient n).obj ((gammaSections q n).obj (1 : ℕ))).obj (op K)) _⦋0⦌,
          (((algAmbient n).map ((gammaToPower q n).app (1 : ℕ) ≫
              (deltaPower q n (1 : ℕ)).ι)).app (op K)).app _ l =
            ((ι.app (1 : ℕ)).app (op K)).app _ (((θ₁.app (1 : ℕ)).app (op K)).app _ a) ∧
          (((algAmbient n).map ((gammaToRelative q n).app (1 : ℕ) ≫
            Canon.RelativeNerve.mapNat ((HigherBord.gridDiagramIso hq n).hom.app
              (Canon.SegalGamma.mk 1)))).app (op K)).app _ l =
            (((moritaSpaceIncl ((symmetricMonoidal hq).gridDiagram n)).app
              (Canon.SegalGamma.mk 1)).app (op K)).app _
                (((θ₂.app (1 : ℕ)).app (op K)).app _ a) := by
  let S := symmetricMonoidal hq
  have hS := hasGoodEnRelativeTensorProducts_symmetricMonoidal hq hgood (n := n)
  let γ := diagramFamilyIso (HigherBord.gridDiagramIso hq n)
  let φ := Functor.whiskerLeft fromCanonGamma (gammaToPower q n)
  let ψ : fromCanonGamma ⋙ gammaSections q n ⟶ diagramFamily (S.gridDiagram n) :=
    Functor.whiskerLeft fromCanonGamma (gammaToRelative q n) ≫ γ.hom
  let π : ∀ m, (fromCanonGamma ⋙ deltaPowerFunctor q n).obj m ⟶ NDelta.{u} n :=
    fun m => deltaPower.proj q n (fromCanonGamma.obj m)
  have hπ : ∀ {m k : Canon.SegalGamma} (f : m ⟶ k),
      (fromCanonGamma ⋙ deltaPowerFunctor q n).map f ≫ π k = π m :=
    fun f => deltaPowerMap_proj q n _
  have hψb : ∀ m, ψ.app m ≫ diagramBase ((S.gridDiagram n).obj m) =
      gammaSections.proj q n (fromCanonGamma.obj m) := fun m =>
    (congrArg (· ≫ diagramBase ((S.gridDiagram n).obj m))
      (NatTrans.comp_app (Functor.whiskerLeft fromCanonGamma (gammaToRelative q n)) γ.hom m)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (diagramFamilyIso_hom_app_diagramBase (HigherBord.gridDiagramIso hq n) m)).trans
      (gammaToRelative_diagramBase q n (fromCanonGamma.obj m))))
  have : ∀ m, SSet.InnerFibration (π m) := fun m =>
    innerFibration_deltaPower_proj hq _
  have : ∀ m, SSet.InnerFibration (ψ.app m ≫ diagramBase ((S.gridDiagram n).obj m)) := fun m => by
    rw [hψb]
    exact innerFibration_gammaSections hq _
  have : ∀ m, SSet.Quasicategory ((gammaSections q n).obj (fromCanonGamma.obj m)) := fun m =>
    have := innerFibration_gammaSections hq (n := n) (fromCanonGamma.obj m)
    quasicategory_of_innerFibration_nDelta (gammaSections.proj q n (fromCanonGamma.obj m))
  have : ∀ m, SSet.Quasicategory ((diagramFamily (S.gridDiagram n)).obj m) := fun m =>
    Canon.RelativeNerve.quasicategory_relativeNerve ((S.gridDiagram n).obj m)
      fun _ => S.isQuasicategory _
  obtain ⟨h, hmap, A, θ₁, θ₂, l, hl₁, hl₂, kA, kX, kM, w₁, w₂⟩ :=
    exists_predFamily_moritaSpace_span (F := S.gridDiagram n)
      (fun _ _ => S.isQuasicategory _) (S.hasStableFamilies_gridDiagram_of_good hn hS)
      (S.isComposite_gridDiagram_iff_of_good hS hn) hπ φ ψ
      (fun m => (gammaToPower_proj q n (fromCanonGamma.obj m)).trans (hψb m).symm)
      (fun m => isCategoricalEquivalence_gammaToPower q n hq.isCoCartesianFibration _)
      (fun m => (isCategoricalEquivalence_gammaToRelative hq.isCoCartesianFibration n
        (fromCanonGamma.obj m)).comp
          (SSet.isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _ (γ.hom.app m))))
  have hmap' : ∀ {m k : HigherCat.SegalGamma} (f : m ⟶ k) I
      (M : NDelta.over.{u} I ⟶ (deltaPowerFunctor q n).obj m),
      M ≫ deltaPower.proj q n m = NDelta.overProj.{u} I →
        DeltaAlg.IsComposite (deltaPower.proj q n m) I M →
          DeltaAlg.IsComposite (deltaPower.proj q n k) I
            (M ≫ (deltaPowerFunctor q n).map f) := fun {m k} f I M hM hc => by
    rw [← fromCanonGamma_map_toCanonGamma f]
    exact hmap (toCanonGamma.map f) I M hM hc
  let P := predFamily (X := deltaPowerFunctor q n)
    (π := fun m => deltaPower.proj q n m) (fun f => deltaPowerMap_proj q n f)
    (fun m => h (toCanonGamma.obj m)) hmap'
  let ι₀ : P ⟶ gammaAmbient V n := predFamilyIncl _ _ _ ≫
    imageTrans (F₂ := MonoidalClosed.internalHom.flip.obj V) (algAmbient n)
      (fun j => (deltaPower q n j).ι) fun f => deltaPowerMap_ι q n f
  have hι₀ : IsAlgGammaEmbedding q ι₀ := fun m K =>
    mono_and_range_predUpleIncl_comp (deltaPower q n m).ι (h (toCanonGamma.obj m)) K
  obtain ⟨e, he⟩ := exists_natIso_of_range_eq ι ι₀ (fun m L => (hι m L.unop).1)
    (fun m L => (hι₀ m L.unop).1) fun m L => (hι m L.unop).2.trans (hι₀ m L.unop).2.symm
  let η : toCanonGamma ⋙ fromCanonGamma ≅ 𝟭 HigherCat.SegalGamma :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact fromCanonGamma_map_toCanonGamma f
  let χ := Functor.whiskerLeft toCanonGamma θ₁ ≫ Functor.whiskerRight η.hom P ≫ e.inv
  have kan : ∀ {X X' : SSet.{u}} (_ : X ≅ X') (_ : SSet.KanComplex X'), SSet.KanComplex X :=
    fun {X X'} i hX' =>
      have : HomotopicalAlgebra.IsFibrant X' := hX'
      HomotopicalAlgebra.isFibrant_of_fibration i.hom
  refine ⟨toCanonGamma ⋙ A, χ, Functor.whiskerLeft toCanonGamma θ₂,
    fun m K => kA (toCanonGamma.obj m) K,
    fun m K => kan ((e.app m).app K) (kX (toCanonGamma.obj m) K),
    fun m K => kM (toCanonGamma.obj m) K, fun m K => ?_,
    fun m K => w₂ (toCanonGamma.obj m) K, fun K a =>
      ⟨((l.app (Canon.SegalGamma.mk 1)).app (op K)).app _ a, ?_,
        app_eq_of_comp_eq hl₂ (Canon.SegalGamma.mk 1) (op K) a⟩⟩
  · exact (w₁ (toCanonGamma.obj m) K).comp ((isWeakEquivalence_of_isIso
      (((Functor.isoWhiskerRight η _).app m).app K).hom).comp
        (isWeakEquivalence_of_isIso ((e.symm.app m).app K).hom))
  · have h₁ := NatTrans.congr_app hl₁ (Canon.SegalGamma.mk 1)
    have h₂ : e.inv ≫ ι = ι₀ := (Iso.inv_comp_eq e).2 he.symm
    have h₃ : χ ≫ ι = Functor.whiskerLeft toCanonGamma θ₁ ≫ Functor.whiskerRight η.hom P ≫ ι₀ :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂)))
    have h₄ : (Functor.whiskerRight η.hom P ≫ ι₀).app (1 : ℕ) = ι₀.app (1 : ℕ) :=
      (congrArg (· ≫ ι₀.app (1 : ℕ)) (P.map_id (1 : ℕ))).trans (Category.id_comp _)
    have h₅ : ι₀.app (1 : ℕ) = predUpleIncl (h (toCanonGamma.obj (1 : ℕ))) ≫
        (algAmbient n).map (deltaPower q n (1 : ℕ)).ι := rfl
    have h₆ : χ.app (1 : ℕ) ≫ ι.app (1 : ℕ) = l.app (Canon.SegalGamma.mk 1) ≫
        (algAmbient n).map ((gammaToPower q n).app (1 : ℕ) ≫ (deltaPower q n (1 : ℕ)).ι) := by
      refine (NatTrans.congr_app h₃ (1 : ℕ)).trans ((congrArg (_ ≫ ·) (h₄.trans h₅)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)))
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((algAmbient n).map_comp _ _).symm)
    exact (congrArg (fun t => (t.app (op K)).app (op ⦋0⦌) a) h₆).symm

end Supplements
