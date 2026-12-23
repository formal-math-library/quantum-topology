/-
Pseudofunctors as trifunctors.
-/
import Canon.Lemmas.StatementNotions.Tricategory.NerveImage
import Canon.Lemmas.StatementNotions.Tricategory.NerveSegal

/-!
# Pseudofunctors as trifunctors

* `StatementNotions.Trifunctor.ofPseudofunctor Φ`: a pseudofunctor `Φ : A ⥤ᵖ B` of bicategories as a
  trifunctor from `A`, in Segal form its nerve, to `B`.
-/

universe w v u w' v' u'

noncomputable section

open CategoryTheory Bicategory Opposite CobordismLurie
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions

variable {A : Type u} [Bicategory.{w, v} A] {B : Type u'} [Bicategory.{w', v'} B] (Φ : A ⥤ᵖ B)

namespace Trifunctor

namespace OfPseudofunctor

section Value

variable (s : LabelledSimplex A) {i j k : Fin (s.len + 1)}

/-- The values of the edge from `i` to `j`. -/
def value (ij : i ≤ j) : (bicategoryNerve A ⋙ locallyDiscrete).obj (op s) ⥤ᵖ
    (ofBicategory B).Hom (Φ.obj (s.vert i)) (Φ.obj (s.vert j)) :=
  (NerveSimplex.edge s.vert ij ⋙ Φ.mapFunctor _ _).toPseudofunctor

/-- The comparison of composites. -/
def valueComp (ij : i ≤ j) (jk : j ≤ k) :
    Bicategory.Equivalence (tensor (value Φ s ij) (value Φ s jk)) (value Φ s (ij.trans jk)) :=
  equivalenceOfNatural (fun x => x.as.valueComp Φ ij jk) fun f =>
    NerveSimplex.valueComp_naturality Φ f.as ij jk

/-- The comparison of identities. -/
def valueId (i : Fin (s.len + 1)) : Bicategory.Equivalence
    (identity (𝒯 := ofBicategory B) _ (Φ.obj (s.vert i))) (value Φ s (le_refl i)) :=
  equivalenceOfNatural (fun x => x.as.valueId Φ i) fun f =>
    NerveSimplex.valueId_naturality Φ f.as i

end Value

variable (s : LabelledSimplex A) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) {i j k : Fin (m + 1)}

theorem value_restrict (ij : i ≤ j) :
    (restrict _ s θ).comp (value Φ ⟨m, s.vert ∘ θ⟩ ij) = value Φ s (θ.monotone ij) :=
  ext_of_locallyDiscrete rfl HEq.rfl

theorem tensor_restrict (ij : i ≤ j) (jk : j ≤ k) :
    (restrict _ s θ).comp (tensor (value Φ ⟨m, s.vert ∘ θ⟩ ij) (value Φ ⟨m, s.vert ∘ θ⟩ jk)) =
      tensor (value Φ s (θ.monotone ij)) (value Φ s (θ.monotone jk)) :=
  ext_of_locallyDiscrete rfl HEq.rfl

theorem valueComp_restrict (ij : i ≤ j) (jk : j ≤ k) :
    restrictEquivalence (restrict _ s θ) (valueComp Φ ⟨m, s.vert ∘ θ⟩ ij jk) ≍
      valueComp Φ s (θ.monotone ij) (θ.monotone jk) :=
  equivalence_heq_of_app (tensor_restrict Φ s θ ij jk) (value_restrict Φ s θ _) HEq.rfl

theorem valueId_restrict (i : Fin (m + 1)) :
    restrictEquivalence (restrict _ s θ) (valueId Φ ⟨m, s.vert ∘ θ⟩ i) ≍ valueId Φ s (θ i) :=
  equivalence_heq_of_app (ext_of_locallyDiscrete rfl HEq.rfl) (value_restrict Φ s θ _) HEq.rfl

end OfPseudofunctor

open OfPseudofunctor

/-- A pseudofunctor as a trifunctor. -/
def ofPseudofunctor : Trifunctor (bicategoryNerve A ⋙ locallyDiscrete) (ofBicategory B) where
  segal := isSegal_locallyDiscrete NerveSimplex.isSegalDiagram_bicategoryNerve
  obj := Φ.obj
  hom := value Φ
  hom_restrict := value_restrict Φ
  χ := valueComp Φ
  χ_restrict := valueComp_restrict Φ
  ι := valueId Φ
  ι_restrict := valueId_restrict Φ
  ω _ _ _ _ _ ij jk kl x := eqToIso (congrArg Discrete.mk (x.as.valueComp_assoc Φ ij jk kl))
  ω_naturality _ _ _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  ω_restrict _ _ _ _ _ _ _ _ _ _ _ := HEq.rfl
  γ _ _ _ ij x := eqToIso (congrArg Discrete.mk (x.as.valueId_comp Φ ij))
  γ_naturality _ _ _ _ _ _ _ := Subsingleton.elim _ _
  γ_restrict _ _ _ _ _ _ _ := HEq.rfl
  δ _ _ _ ij x := eqToIso (congrArg Discrete.mk (x.as.comp_valueId Φ ij))
  δ_naturality _ _ _ _ _ _ _ := Subsingleton.elim _ _
  δ_restrict _ _ _ _ _ _ _ := HEq.rfl
  hta1 _ _ _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  hta2 _ _ _ _ _ _ _ := Subsingleton.elim _ _

end Trifunctor

end StatementNotions
