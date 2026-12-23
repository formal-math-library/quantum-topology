/-
Trifunctors along maps of simplicial sets.
-/
import Canon.Lemmas.StatementNotions.Trifunctor.MonoidAction

/-!
# Trifunctors along maps of simplicial sets

A trifunctor out of a simplicial set `Y`, as a diagram of bicategories without morphisms, gives one
out of each simplicial set over `Y`.

## Main definitions

* `StatementNotions.levelMap f s`: a map `f` of simplicial sets on the simplices of one dimension.
* `StatementNotions.pull f E`: the trifunctor `E` along `f`.
-/

universe w v u u₀ t

noncomputable section

open CategoryTheory AlgebraicTricategory Opposite CobordismLurie Simplicial
open CategoryTheory.Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions

open Trifunctor Cocycle

variable {X Y : SSet.{t}} (f : X ⟶ Y) (s : LabelledSimplex PUnit.{1})

/-- A map of simplicial sets on the simplices of one dimension, as a pseudofunctor. -/
def levelMap : (diagram X).obj (op s) ⥤ᵖ (diagram Y).obj (op s) :=
  ofFun fun x : X _⦋s.len⦌ => (⟨⟨f.app _ x⟩⟩ : LocallyDiscrete (Discrete (Y _⦋s.len⦌)))

theorem levelMap_comp_ofFun {B : Type*} [Bicategory B] (h : Y _⦋s.len⦌ → B) :
    (levelMap f s).comp (ofFun h) = ofFun fun x : X _⦋s.len⦌ => h (f.app _ x) :=
  Pseudofunctor.ext_of_heq rfl (fun _ => heq_of_eq (Iso.ext (Category.id_comp _)))
    fun _ _ => heq_of_eq (Iso.ext (Category.id_comp _))

variable {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))

theorem levelMap_restrict (x : (diagram X).obj (op s)) :
    (levelMap f ⟨m, s.vert ∘ θ⟩).obj ((restrict (diagram X) s θ).obj x) =
      (restrict (diagram Y) s θ).obj ((levelMap f s).obj x) :=
  congrArg (fun y => (⟨⟨y⟩⟩ : LocallyDiscrete (Discrete (Y _⦋m⦌))))
    (NatTrans.naturality_apply f (Quiver.Hom.op (SimplexCategory.mkHom θ)) x.as.as)

theorem restrict_comp_levelMap :
    (restrict (diagram X) s θ).comp (levelMap f ⟨m, s.vert ∘ θ⟩) =
      (levelMap f s).comp (restrict (diagram Y) s θ) :=
  ext_of_isThin (C := Discrete (Y _⦋m⦌)) (levelMap_restrict f s θ)

/-- Components of a transformation at equal objects. -/
theorem app_congr {A : Type*} [Bicategory A] {B : Type*} [Bicategory B] {F G : A ⥤ᵖ B}
    (η : Pseudofunctor.StrongTrans F G) {x y : A} (h : x = y) : η.app x ≍ η.app y := by
  subst h
  rfl

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} (E : Trifunctor (diagram Y) 𝒯)

theorem restrict_comp_levelMap_comp {i j : Fin (m + 1)} (ij : i ≤ j) :
    (restrict (diagram X) s θ).comp
        ((levelMap f ⟨m, s.vert ∘ θ⟩).comp (E.hom ⟨m, s.vert ∘ θ⟩ ij)) =
      (levelMap f s).comp (E.hom s (θ.monotone ij)) := by
  rw [← Pseudofunctor.comp_assoc, restrict_comp_levelMap, Pseudofunctor.comp_assoc, E.hom_restrict]

/-- The comparison of composites along a map. -/
def pullComp {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) : Bicategory.Equivalence
    (tensor ((levelMap f s).comp (E.hom s ij)) ((levelMap f s).comp (E.hom s jk)))
    ((levelMap f s).comp (E.hom s (ij.trans jk))) :=
  equivalenceOfSet fun x => (E.χ s ij jk).appEquivalence ((levelMap f s).obj x)

/-- The comparison of identities along a map. -/
def pullId (i : Fin (s.len + 1)) : Bicategory.Equivalence (identity _ (E.obj (s.vert i)))
    ((levelMap f s).comp (E.hom s (le_refl i))) :=
  equivalenceOfSet fun x => (E.ι s i).appEquivalence ((levelMap f s).obj x)

theorem pullComp_restrict (s : LabelledSimplex PUnit.{1}) {m : ℕ}
    (θ : Fin (m + 1) →o Fin (s.len + 1)) {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    (pullComp f ⟨m, s.vert ∘ θ⟩ E ij jk).hom.preWhisker (restrict (diagram X) s θ) ≍
      (pullComp f s E (θ.monotone ij) (θ.monotone jk)).hom :=
  strongTrans_heq ((comp_tensor _ _ _).trans (congrArg₂ tensor
      (restrict_comp_levelMap_comp f s θ E ij) (restrict_comp_levelMap_comp f s θ E jk)))
    (restrict_comp_levelMap_comp f s θ E _) fun x =>
      (app_congr (E.χ ⟨m, s.vert ∘ θ⟩ ij jk).hom (levelMap_restrict f s θ x)).trans
        (app_heq (tensor_restrict E.hom_restrict s θ ij jk) (E.hom_restrict _ _ _)
          (E.χ_hom_restrict s θ ij jk) _)

theorem pullId_restrict (s : LabelledSimplex PUnit.{1}) {m : ℕ}
    (θ : Fin (m + 1) →o Fin (s.len + 1)) (i : Fin (m + 1)) :
    (pullId f ⟨m, s.vert ∘ θ⟩ E i).hom.preWhisker (restrict (diagram X) s θ) ≍
      (pullId f s E (θ i)).hom :=
  strongTrans_heq (comp_identity _) (restrict_comp_levelMap_comp f s θ E _)
    fun x => (app_congr (E.ι ⟨m, s.vert ∘ θ⟩ i).hom (levelMap_restrict f s θ x)).trans
      (app_heq (comp_identity _) (E.hom_restrict _ _ _) (E.ι_hom_restrict s θ i) _)

/-- The trifunctor along a map of simplicial sets. -/
def pull (hX : IsSegal (diagram X)) : Trifunctor (diagram X) 𝒯 where
  segal := hX
  obj := E.obj
  hom s _ _ ij := (levelMap f s).comp (E.hom s ij)
  hom_restrict s _ θ _ _ ij := restrict_comp_levelMap_comp f s θ E ij
  χ := composites (obj := E.obj) (hom := fun s _ _ ij => (levelMap f s).comp (E.hom s ij))
    (fun s _ θ _ _ ij => restrict_comp_levelMap_comp f s θ E ij) (fun s _ _ _ => pullComp f s E)
    (pullComp_restrict f E)
  χ_restrict := composites_restrict (obj := E.obj)
    (hom := fun s _ _ ij => (levelMap f s).comp (E.hom s ij)) _ (fun s _ _ _ => pullComp f s E) _
  ι := units (obj := E.obj) (hom := fun s _ _ ij => (levelMap f s).comp (E.hom s ij))
    (fun s _ θ _ _ ij => restrict_comp_levelMap_comp f s θ E ij) (fun s => pullId f s E)
    (pullId_restrict f E)
  ι_restrict := units_restrict (obj := E.obj)
    (hom := fun s _ _ ij => (levelMap f s).comp (E.hom s ij)) _ (fun s => pullId f s E) _
  ω s _ _ _ _ ij jk kl x := E.ω s ij jk kl ((levelMap f s).obj x)
  ω_naturality s _ _ _ _ ij jk kl _ _ g := assocCell_naturality (pullComp f s E ij jk).hom
    (pullComp f s E (ij.trans jk) kl).hom (pullComp f s E jk kl).hom
    (pullComp f s E ij (jk.trans kl)).hom (fun x => E.ω s ij jk kl ((levelMap f s).obj x)) g
  ω_restrict s m θ _ _ _ _ ij jk kl x :=
    (congr_arg_heq (E.ω ⟨m, s.vert ∘ θ⟩ ij jk kl) (levelMap_restrict f s θ x)).trans
      (E.ω_restrict s θ ij jk kl _)
  γ s _ _ ij x := E.γ s ij ((levelMap f s).obj x)
  γ_naturality s i _ ij _ _ g := leftCell_naturality (pullId f s E i).hom
    (pullComp f s E (le_refl i) ij).hom (fun x => E.γ s ij ((levelMap f s).obj x)) g
  γ_restrict s m θ _ _ ij x :=
    (congr_arg_heq (E.γ ⟨m, s.vert ∘ θ⟩ ij) (levelMap_restrict f s θ x)).trans
      (E.γ_restrict s θ ij _)
  δ s _ _ ij x := E.δ s ij ((levelMap f s).obj x)
  δ_naturality s _ j ij _ _ g := rightCell_naturality (pullId f s E j).hom
    (pullComp f s E ij (le_refl j)).hom (fun x => E.δ s ij ((levelMap f s).obj x)) g
  δ_restrict s m θ _ _ ij x :=
    (congr_arg_heq (E.δ ⟨m, s.vert ∘ θ⟩ ij) (levelMap_restrict f s θ x)).trans
      (E.δ_restrict s θ ij _)
  hta1 := hta1_iff_forall.2 fun s _ _ _ _ _ ij jk kl lm x =>
    hta1_iff_forall.1 E.hta1 s ij jk kl lm ((levelMap f s).obj x)
  hta2 := hta2_iff_forall.2 fun s _ _ _ ij jk x =>
    hta2_iff_forall.1 E.hta2 s ij jk ((levelMap f s).obj x)

end StatementNotions
