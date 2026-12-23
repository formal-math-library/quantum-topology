import Canon.Other.Proofs.HigherCategory.SegalSpace.Completion
import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Exponential
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Core
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance

/-!
# Completions of symmetric monoidal n-fold Segal spaces

Restriction along the product of a completion with any diagram is a weak equivalence of mapping
spaces into complete n-fold Segal spaces, so products of completions are again universal. Hence
the completion of a symmetric monoidal n-fold Segal space is symmetric monoidal.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (lift fst snd)

universe u

namespace Canon

namespace MultiSimplicialSpace

variable {n : ℕ} {X X' X'' Y Y' : MultiSimplicialSpace.{u} n}

/-- A map along whose product with every diagram the mapping spaces into complete `n`-fold Segal
spaces are invariant. -/
def IsStablyLocal (g : X ⟶ Y) : Prop :=
  ∀ W Z : MultiSimplicialSpace.{u} n, Z.IsCompleteNFoldSegalSpace → IsInjectivelyFibrant Z →
    IsWeakEquivalence (mapSpace.precomp (W ◁ g) Z)

/-- Levelwise weak equivalences are stably local. -/
theorem isStablyLocal_of_levelwise {g : X ⟶ Y} (hg : IsLevelwiseWeakEquivalence g) :
    IsStablyLocal g := fun W _ _ hZ ↦
  mapSpace.isWeakEquivalence_precomp_of_levelwise (fun j ↦ (hg j).whiskerLeft (W.obj j)) hZ

/-- Isomorphisms are stably local. -/
theorem isStablyLocal_of_iso (e : X ≅ Y) : IsStablyLocal e.hom :=
  isStablyLocal_of_levelwise fun j ↦ IsWeakEquivalence.of_isIso (e.hom.app j)

/-- Composites of stably local maps are stably local. -/
theorem IsStablyLocal.comp {f : X ⟶ X'} {g : X' ⟶ X''} (hf : IsStablyLocal f)
    (hg : IsStablyLocal g) : IsStablyLocal (f ≫ g) := fun W Z hZ hZ' ↦ by
  rw [whiskerLeft_comp, mapSpace.precomp_comp]
  exact (hg W Z hZ hZ').comp (hf W Z hZ hZ')

/-- The product with a diagram of a stably local map is stably local. -/
theorem IsStablyLocal.whiskerLeft {g : X ⟶ Y} (hg : IsStablyLocal g)
    (V : MultiSimplicialSpace.{u} n) : IsStablyLocal (V ◁ g) := fun W Z hZ hZ' ↦ by
  have h : ∀ {P Q : MultiSimplicialSpace.{u} n} (e : P ≅ Q),
      IsWeakEquivalence (mapSpace.precomp e.hom Z) := fun e ↦
    mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun j ↦ IsWeakEquivalence.of_isIso (e.hom.app j)) hZ'
  have e : W ◁ (V ◁ g) = (α_ W V X).inv ≫ (W ⊗ V) ◁ g ≫ (α_ W V Y).hom := by simp
  rw [e, mapSpace.precomp_comp, mapSpace.precomp_comp]
  exact ((h (α_ W V Y)).comp (hg _ Z hZ hZ')).comp (h (α_ W V X).symm)

/-- The product of a stably local map with a diagram on the right is stably local. -/
theorem IsStablyLocal.whiskerRight {g : X ⟶ Y} (hg : IsStablyLocal g)
    (V : MultiSimplicialSpace.{u} n) : IsStablyLocal (g ▷ V) := by
  let σ : ∀ P Q : MultiSimplicialSpace.{u} n, P ⊗ Q ≅ Q ⊗ P := fun P Q ↦
    { hom := lift (snd _ _) (fst _ _)
      inv := lift (snd _ _) (fst _ _)
      hom_inv_id := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      inv_hom_id := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp) }
  have e : g ▷ V = (σ X V).hom ≫ V ◁ g ≫ (σ Y V).inv :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [σ]) (by simp [σ])
  rw [e]
  exact (isStablyLocal_of_iso (σ X V)).comp
    ((hg.whiskerLeft V).comp (isStablyLocal_of_iso (σ Y V).symm))

/-- Finite powers of a stably local map are stably local. -/
theorem IsStablyLocal.piMap {g : X ⟶ Y} (hg : IsStablyLocal g) :
    ∀ m : ℕ, IsStablyLocal (Limits.Pi.map fun _ : Fin m ↦ g)
  | 0 =>
    isStablyLocal_of_iso
      ⟨Limits.Pi.map fun _ : Fin 0 ↦ g, Pi.lift fun β ↦ β.elim0,
        Pi.hom_ext _ _ fun β ↦ β.elim0, Pi.hom_ext _ _ fun β ↦ β.elim0⟩
  | m + 1 => by
    let φ : ∀ P : MultiSimplicialSpace.{u} n,
        (∏ᶜ fun _ : Fin (m + 1) ↦ P) ≅ P ⊗ (∏ᶜ fun _ : Fin m ↦ P) := fun P ↦
      { hom := lift (Pi.π (fun _ : Fin (m + 1) ↦ P) 0)
          (Pi.lift fun β ↦ Pi.π (fun _ : Fin (m + 1) ↦ P) β.succ)
        inv := Pi.lift (Fin.cases (fst _ _) fun β ↦ snd _ _ ≫ Pi.π (fun _ : Fin m ↦ P) β)
        hom_inv_id := Pi.hom_ext _ _ fun β ↦ by cases β using Fin.cases <;> simp
        inv_hom_id := CartesianMonoidalCategory.hom_ext _ _ (by simp)
          (Pi.hom_ext _ _ fun β ↦ by simp) }
    have e : (Limits.Pi.map fun _ : Fin (m + 1) ↦ g) = (φ X).hom ≫
        (g ▷ _ ≫ Y ◁ Limits.Pi.map fun _ : Fin m ↦ g) ≫ (φ Y).inv := by
      refine Pi.hom_ext _ _ fun β ↦ ?_
      cases β using Fin.cases <;> simp [φ]
    rw [e]
    exact (isStablyLocal_of_iso (φ X)).comp
      (((hg.whiskerRight _).comp ((hg.piMap m).whiskerLeft _)).comp
        (isStablyLocal_of_iso (φ Y).symm))

end MultiSimplicialSpace

namespace MultiSimplicialSpace

variable {n : ℕ}

/-- Completions are stably local. -/
theorem IsCompletion.isStablyLocal {X Y : MultiSimplicialSpace.{u} n} {f : X ⟶ Y}
    (hf : IsCompletion f) : IsStablyLocal f := fun W Z hZ hZ' ↦
  (mapSpace.isWeakEquivalence_precomp_diagramExp_iff f W Z).1
    (isWeakEquivalence_precomp_of_nUple
      (fun i k ↦ hZ.isCompleteSegalSpace_direction_diagramExp hZ' W i k)
      (isInjectivelyFibrant_diagramExp W hZ')
      hf.isNFold hf.isComplete.toIsNFoldSegalSpace f hf.universal)

/-- Restriction along a stably local map is a weak equivalence of mapping spaces into complete
`n`-fold Segal spaces. -/
theorem IsStablyLocal.isWeakEquivalence_precomp {X Y : MultiSimplicialSpace.{u} n} {g : X ⟶ Y}
    (hg : IsStablyLocal g) {Z : MultiSimplicialSpace.{u} n} (hZ : Z.IsCompleteNFoldSegalSpace)
    (hZ' : IsInjectivelyFibrant Z) : IsWeakEquivalence (mapSpace.precomp g Z) := by
  have e : ∀ P : MultiSimplicialSpace.{u} n,
      IsWeakEquivalence (mapSpace.precomp (λ_ P).hom Z) := fun P ↦
    mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun j ↦ IsWeakEquivalence.of_isIso ((λ_ P).hom.app j)) hZ'
  refine (IsWeakEquivalence.comp_iff_left (e _)).1 ?_
  rw [← mapSpace.precomp_comp, ← leftUnitor_naturality, mapSpace.precomp_comp]
  exact (e _).comp (hg _ Z hZ hZ')

/-- A map from a complete `n`-fold Segal space to a product of complete ones along which the
mapping spaces into complete ones are invariant is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_pi_of_local {ι : Type} {B : MultiSimplicialSpace.{u} n}
    {P : ι → MultiSimplicialSpace.{u} n} (hB : B.IsCompleteNFoldSegalSpace)
    (hP : ∀ β, (P β).IsCompleteNFoldSegalSpace) (t : B ⟶ ∏ᶜ P)
    (ht : ∀ Z : MultiSimplicialSpace.{u} n, Z.IsCompleteNFoldSegalSpace → IsInjectivelyFibrant Z →
      IsWeakEquivalence (mapSpace.precomp t Z)) : IsLevelwiseWeakEquivalence t := by
  -- replace the spaces by injectively fibrant ones
  obtain ⟨R, η, hη, hR, hwη⟩ := InjectiveReplacement.exists_replacement hB.isKan
  choose R' η' _ hR' hwη' using fun β ↦ InjectiveReplacement.exists_replacement (hP β).isKan
  have hQ : IsLevelwiseWeakEquivalence (Limits.Pi.map η') :=
    isLevelwiseWeakEquivalence_piMap (fun β ↦ (hP β).isKan) (fun β ↦ (hR' β).kanComplex_obj) hwη'
  obtain ⟨t', ht'⟩ := isInjectivelyFibrant_pi hR' η hη hwη (t ≫ Limits.Pi.map η')
  have hloc : ∀ Z : MultiSimplicialSpace.{u} n, Z.IsCompleteNFoldSegalSpace →
      IsInjectivelyFibrant Z → IsWeakEquivalence (mapSpace.precomp t' Z) := fun Z hZ hZ' ↦ by
    refine (IsWeakEquivalence.comp_iff_left
      (mapSpace.isWeakEquivalence_precomp_of_levelwise hwη hZ')).1 ?_
    rw [← mapSpace.precomp_comp, ht', mapSpace.precomp_comp]
    exact (mapSpace.isWeakEquivalence_precomp_of_levelwise hQ hZ').comp (ht Z hZ hZ')
  have hw : IsLevelwiseWeakEquivalence t' :=
    mapSpace.isLevelwiseWeakEquivalence_of_precomp_pi t' hR hR'
      (hloc R (hB.of_levelwise hwη hR.kanComplex_obj) hR)
      fun β ↦ hloc (R' β) ((hP β).of_levelwise (hwη' β) (hR' β).kanComplex_obj) (hR' β)
  refine fun k ↦ (IsWeakEquivalence.comp_iff_left (hQ k)).1 ?_
  rw [← NatTrans.comp_app, ← ht']
  exact (hwη k).comp (hw k)

end MultiSimplicialSpace

namespace GammaSpace

variable {n : ℕ} {A B : GammaSpace.{u} n} {f : A ⟶ B}

/-- A completion of a symmetric monoidal `n`-fold Segal space is symmetric monoidal. -/
theorem IsCompletion.isSymmetricMonoidalCompleteNFoldSegalSpace (hf : IsCompletion f)
    (hA : A.IsSymmetricMonoidalNFoldSegalSpace) :
    B.IsSymmetricMonoidalCompleteNFoldSegalSpace := by
  have hB : ∀ m, (B.level m).IsCompleteNFoldSegalSpace := fun m ↦ (hf.level m).isComplete
  refine ⟨⟨fun m ↦ (hB m).toIsNFoldSegalSpace, fun m k ↦ ?_⟩, hB⟩
  let s : ∀ C : GammaSpace.{u} n, C.level m ⟶ ∏ᶜ fun _ : Fin m ↦ C.level 1 := fun C ↦
    Pi.lift fun β ↦ C.levelMap (SegalGamma.proj m β)
  have hs : ∀ (C : GammaSpace.{u} n) (j),
      C.segalMap m j = (s C).app j ≫ (piObjIso (fun _ : Fin m ↦ C.level 1) j).hom := fun C j ↦ by
    refine Pi.hom_ext _ _ fun β ↦ ?_
    rw [Category.assoc, piObjIso_hom_comp_π, ← NatTrans.comp_app, Pi.lift_π]
    exact Pi.lift_π _ _
  let F : ∀ l, A.level l ⟶ B.level l := fun l ↦
    (Functor.curry.map f).app (SegalGamma.mk l)
  have hF : ∀ l, MultiSimplicialSpace.IsCompletion (F l) := fun l ↦ hf.level l
  have hsA : IsLevelwiseWeakEquivalence (s A) := fun j ↦ by
    have := hA.segal m j
    rw [hs] at this
    exact (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso _)).1 this
  have sq : F m ≫ s B = s A ≫ Limits.Pi.map fun _ : Fin m ↦ F 1 := Pi.hom_ext _ _ fun β ↦ by
    simp only [s, Category.assoc, Pi.lift_π, Limits.Pi.map_π, Pi.lift_π_assoc]
    exact ((Functor.curry.map f).naturality (SegalGamma.proj m β)).symm
  have hlocal : ∀ Z : MultiSimplicialSpace.{u} n, Z.IsCompleteNFoldSegalSpace →
      IsInjectivelyFibrant Z → IsWeakEquivalence (mapSpace.precomp (s B) Z) := fun Z hZ hZ' ↦ by
    refine (IsWeakEquivalence.comp_iff_left ((hF m).universal _ hZ hZ')).1 ?_
    rw [← mapSpace.precomp_comp, sq, mapSpace.precomp_comp]
    exact (((hF 1).isStablyLocal.piMap m).isWeakEquivalence_precomp hZ hZ').comp
      (mapSpace.isWeakEquivalence_precomp_of_levelwise hsA hZ')
  rw [hs]
  exact (MultiSimplicialSpace.isLevelwiseWeakEquivalence_pi_of_local (hB m) (fun _ ↦ hB 1) (s B)
    hlocal k).comp (IsWeakEquivalence.of_isIso _)

end GammaSpace

end Canon
