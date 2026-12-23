import Canon.Lemmas.ComplementaryLemmas.EilenbergZilber.ShuffleEquivalence
import Canon.Lemmas.StatementNotions.ChainPairing.Components
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

/-!
# The homology of a product with an acyclic space

If a path-connected space `P` has no singular homology in positive degrees, then the projection
`P × Y → Y` is bijective on singular homology for every space `Y`.

By the theorem of Eilenberg and Zilber the chains on `P × Y` are the tensor product of the chains
on the factors, up to homotopy.  The augmented chains on `P` contract, and the projection is
homotopic to the augmentation of the first factor, as both are natural and agree on vertices.

## Main results

* `SingularHomology.isIso_homologyMap_snd`: the statement for simplicial sets.
* `SingularHomology.bijective_map_snd`: the statement for spaces.
-/

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open StatementNotions StatementNotions.ChainPairing ChainFactorization FieldTheoryResults.BlobAction
open ComplementaryLemmas.EilenbergZilber AlgebraicTopology

universe u

noncomputable section

namespace SingularHomology

variable (R : Type u) [CommRing R] {K L : SSet.{u}}

/-! ### Acyclic simplicial sets -/

/-- Maps out of the chains on a simplicial set lift along exact pairs of maps. -/
theorem exists_chain_lift {A B D : ModuleCat.{u} R} {n : ℕ} (a : A ⟶ B) (b : B ⟶ D)
    (hab : ∀ y : B, b y = 0 → ∃ x, a x = y) (f : (K.chainComplex (ModuleCat.of R R)).X n ⟶ B)
    (hf : f ≫ b = 0) : ∃ g : (K.chainComplex (ModuleCat.of R R)).X n ⟶ A, g ≫ a = f := by
  choose x hx using fun σ : K _⦋n⦌ =>
    hab (f (simplexChain R σ)) congr(ModuleCat.Hom.hom $hf (simplexChain R σ))
  exact ⟨ModuleCat.ofHom (chainLift R x), ModuleCat.hom_ext (chain_ext R fun σ =>
    (congrArg a.hom (chainLift_simplexChain R x σ)).trans (hx σ))⟩

/-- In a connected simplicial set a chain of vertices with sum zero is a boundary. -/
theorem exists_d_eq_of_vertexSum_eq_zero (v : K _⦋0⦌) (hK : ∀ x : K _⦋0⦌,
    SSet.π₀.mk x = SSet.π₀.mk v) (y : (K.chainComplex (ModuleCat.of R R)).X 0)
    (hy : (vertexSum R K).hom y = (0 : R)) :
    ∃ x, (K.chainComplex (ModuleCat.of R R)).d 1 0 x = y := by
  let d := ((K.chainComplex (ModuleCat.of R R)).d 1 0).hom
  have h : (LinearMap.range d).mkQ =
      (LinearMap.toSpanSingleton R _ ((LinearMap.range d).mkQ (simplexChain R v))).comp
        (vertexSum R K).hom := by
    refine chain_ext R fun σ => ?_
    refine Eq.trans ?_ ((congrArg (LinearMap.toSpanSingleton R _ _)
      (vertexSum_simplexChain R σ)).trans (one_smul R _)).symm
    exact (Submodule.Quotient.eq _).2 (SSet.exists_d_eq_simplexChain_sub R (hK σ))
  have h1 := congr($h y)
  rw [LinearMap.comp_apply, hy, map_zero] at h1
  exact (Submodule.Quotient.mk_eq_zero _).1 h1

/-- The augmented chains on a connected simplicial set without homology in positive degrees
contract. -/
theorem nonempty_homotopy_augmentation (v : K _⦋0⦌) (hK : ∀ x : K _⦋0⦌,
    SSet.π₀.mk x = SSet.π₀.mk v)
    (h : ∀ n, ∀ y, (K.chainComplex (ModuleCat.of R R)).d (n + 1) n y = 0 →
      ∃ x, (K.chainComplex (ModuleCat.of R R)).d (n + 2) (n + 1) x = y) :
    Nonempty (Homotopy (augmentation R K ≫ unitHom (simplexChain R v)) (𝟙 _)) := by
  have hl : HasLifts (K.chainComplex (ModuleCat.of R R)) (K.chainComplex (ModuleCat.of R R))
      (vertexSum R K) :=
    { lift_aug f := exists_chain_lift R (vertexSum R K) (0 : _ ⟶ ModuleCat.of R R) (fun y _ =>
        ⟨(y : R) • simplexChain R v, by
          refine (map_smul (vertexSum R K).hom _ _).trans ?_
          exact (congrArg _ (vertexSum_simplexChain R v)).trans (mul_one (y : R))⟩) f comp_zero
      lift_zero f hf := exists_chain_lift R _ _
        (fun y hy => exists_d_eq_of_vertexSum_eq_zero R v hK y hy) f hf
      lift_succ f hf := exists_chain_lift R _ _ (h _) f hf }
  refine hl.nonempty_homotopy _ _ ?_
  rw [augmentation_unitHom_f_zero, HomologicalComplex.id_f, Category.id_comp]
  refine ModuleCat.hom_ext (chain_ext R fun σ => ?_)
  refine (congrArg (fun r : R => (vertexSum R K).hom (r • simplexChain R v))
    (vertexSum_simplexChain R σ)).trans ?_
  rw [one_smul]
  exact (vertexSum_simplexChain R v).trans (vertexSum_simplexChain R σ).symm

/-! ### The projection of a product -/

/-- The chains on the second of two simplicial sets. -/
def sndChains : SSet.{u} × SSet.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  CategoryTheory.Prod.snd _ _ ⋙ chains R

/-- The projection of the chains on a product to those on the second factor. -/
def prodSnd : prodChains R ⟶ sndChains R where
  app T := SSet.chainComplexMap (snd T.1 T.2) (ModuleCat.of R R)
  naturality T T' φ := by
    refine ((chains R).map_comp _ _).symm.trans (Eq.trans ?_ ((chains R).map_comp _ _))
    exact congrArg (chains R).map (tensorHom_snd φ.1 φ.2)

/-- An augmentation of the first factor of a tensor product is natural. -/
theorem tensorHom_comp_leftUnitor {C : Type*} [Category C] [MonoidalCategory C] {X X' Y Y' : C}
    (a : X ⟶ X') (b : Y ⟶ Y') {ε : X ⟶ 𝟙_ C} {ε' : X' ⟶ 𝟙_ C} (h : a ≫ ε' = ε) :
    (a ⊗ₘ b) ≫ ε' ▷ Y' ≫ (λ_ Y').hom = (ε ▷ Y ≫ (λ_ Y).hom) ≫ b := by
  rw [tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc, h, whisker_exchange_assoc,
    leftUnitor_naturality, Category.assoc]

/-- The augmentation of the first factor of a tensor product of chains. -/
def tensorSnd : tensorChains R ⟶ sndChains R where
  app T := augmentation R T.1 ▷ _ ≫ (λ_ _).hom
  naturality _ _ φ := tensorHom_comp_leftUnitor _ _ (chainComplexMap_augmentation R φ.1)

/-- The shuffle map, followed by the projection, preserves the augmentations. -/
theorem shuffleMap_snd_augmentation :
    (shuffleMap R K L ≫ SSet.chainComplexMap (snd K L) (ModuleCat.of R R)) ≫ augmentation R L =
      (augmentation R K ▷ _ ≫ (λ_ _).hom) ≫ augmentation R L := by
  rw [Category.assoc, chainComplexMap_augmentation, shuffleMap_eq, ezHom_augmentation,
    tensorHom_def, Category.assoc, leftUnitor_naturality, Category.assoc]

/-- The shuffle map, followed by the projection, is homotopic to the augmentation of the first
factor. -/
theorem nonempty_homotopy_shuffleMap_snd : Nonempty (Homotopy
    (shuffleMap R K L ≫ SSet.chainComplexMap (snd K L) (ModuleCat.of R R))
    (augmentation R K ▷ _ ≫ (λ_ _).hom)) := by
  let ε : sndChains R ⟶ (Functor.const _).obj (𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ)) :=
    { app T := augmentation R T.2
      naturality _ _ φ := (chainComplexMap_augmentation R φ.2).trans (Category.comp_id _).symm }
  have hl := hasLifts_functorComplex (R := R) isFreeOnModels_tensorChains ε fun p q =>
    ⟨_, unitHom_augmentation R _, ⟨augmentationHomotopy R (simplexContraction q)⟩⟩
  obtain ⟨h⟩ := hl.nonempty_homotopy (functorComplexMap (shuffle R ≫ prodSnd R))
    (functorComplexMap (tensorSnd R)) (NatTrans.ext (funext fun T =>
      congrArg (HomologicalComplex.Hom.f · 0) (shuffleMap_snd_augmentation R)))
  exact ⟨((evaluation _ _).obj (K, L)).mapHomotopy h⟩

/-- The projection from the product with a connected simplicial set without homology in positive
degrees is bijective on homology. -/
theorem isIso_homologyMap_snd (v : K _⦋0⦌) (hK : ∀ x : K _⦋0⦌, SSet.π₀.mk x = SSet.π₀.mk v)
    (h : ∀ n, ∀ y, (K.chainComplex (ModuleCat.of R R)).d (n + 1) n y = 0 →
      ∃ x, (K.chainComplex (ModuleCat.of R R)).d (n + 2) (n + 1) x = y) (k : ℕ) :
    IsIso (SSet.homologyMap (snd K L) (ModuleCat.of R R) k) := by
  obtain ⟨H⟩ := nonempty_homotopy_augmentation R v hK h
  obtain ⟨e, he⟩ := exists_homotopyEquiv_shuffleMap (R := R) K L
  obtain ⟨s⟩ := nonempty_homotopy_shuffleMap_snd R (K := K) (L := L)
  let Y := L.chainComplex (ModuleCat.of R R)
  let w : HomotopyEquiv (K.chainComplex (ModuleCat.of R R) ⊗ Y) (𝟙_ _ ⊗ Y) :=
    { hom := augmentation R K ▷ Y
      inv := unitHom (simplexChain R v) ▷ Y
      homotopyHomInvId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
        ((whiskerRightHomotopy H Y).trans (Homotopy.ofEq (id_whiskerRight _ _)))
      homotopyInvHomId := Homotopy.ofEq (by
        rw [← comp_whiskerRight, unitHom_augmentation, id_whiskerRight]) }
  have h1 : IsIso (HomologicalComplex.homologyMap (shuffleMap R K L) k) := by
    rw [← he]
    exact (e.toHomologyIso k).isIso_hom
  have h2 : IsIso (HomologicalComplex.homologyMap (augmentation R K ▷ Y ≫ (λ_ _).hom) k) := by
    have : IsIso (HomologicalComplex.homologyMap (augmentation R K ▷ Y) k) :=
      (w.toHomologyIso k).isIso_hom
    rw [HomologicalComplex.homologyMap_comp]
    infer_instance
  rw [← s.homologyMap_eq, HomologicalComplex.homologyMap_comp] at h2
  exact IsIso.of_isIso_comp_left (HomologicalComplex.homologyMap (shuffleMap R K L) k) _

/-! ### Spaces -/

variable {M : ModuleCat.{u} R} (e : M ≅ ModuleCat.of R R)

include e in
/-- The projection from the product with an acyclic space is bijective on homology. -/
theorem bijective_map_snd (P Y : Type u) [TopologicalSpace P] [TopologicalSpace Y]
    [PathConnectedSpace P] (hP : ∀ k : ℕ, k ≠ 0 → IsZero (((singularHomologyFunctor
      (ModuleCat.{u} R) k).obj M).obj (TopCat.of P))) (k : ℕ) :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{u} R) k).obj M).map
      (TopCat.ofHom (ContinuousMap.snd : C(P × Y, Y)))) := by
  let K := TopCat.toSSet.obj (TopCat.of P)
  let L := TopCat.toSSet.obj (TopCat.of Y)
  let F := SSet.homologyFunctor (ModuleCat.of R R) k
  obtain ⟨v⟩ : Nonempty (K _⦋0⦌) := inferInstance
  have h1 := isIso_homologyMap_snd R (K := K) (L := L) v (fun x => Subsingleton.elim _ _)
    (fun n y hy => by
      have h := (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 ((hP (n + 1)
        n.succ_ne_zero).of_iso (((singularHomologyFunctor _ (n + 1)).mapIso e).app _).symm)
      rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)] at h
      exact (ShortComplex.moduleCat_exact_iff _).1 h y hy) k
  let m := Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of P) (TopCat.of Y)
  let p := TopCat.toSSet.map (snd (TopCat.of P) (TopCat.of Y))
  have h2 : F.map (snd K L) = F.map m ≫ F.map p := by
    rw [← Functor.map_comp, Functor.Monoidal.μ_snd]
  have h3 : IsIso (F.map m ≫ F.map p) := h2 ▸ h1
  have h4 : IsIso (((singularHomologyFunctor _ k).obj (ModuleCat.of R R)).map (TopCat.ofHom
    (ContinuousMap.snd : C(P × Y, Y)))) := IsIso.of_isIso_comp_left (F.map m) (F.map p)
  have h5 := (((singularHomologyFunctor (ModuleCat.{u} R) k).mapIso e).hom.naturality
    (TopCat.ofHom (ContinuousMap.snd : C(P × Y, Y))))
  have h6 : IsIso (((singularHomologyFunctor _ k).obj M).map (TopCat.ofHom
      (ContinuousMap.snd : C(P × Y, Y)))) := by
    have : IsIso (((singularHomologyFunctor _ k).obj M).map (TopCat.ofHom
        (ContinuousMap.snd : C(P × Y, Y))) ≫
          ((singularHomologyFunctor (ModuleCat.{u} R) k).mapIso e).hom.app (TopCat.of Y)) := by
      rw [h5]
      infer_instance
    exact IsIso.of_isIso_comp_right _
      (((singularHomologyFunctor (ModuleCat.{u} R) k).mapIso e).hom.app (TopCat.of Y))
  exact ConcreteCategory.bijective_of_isIso _

end SingularHomology
