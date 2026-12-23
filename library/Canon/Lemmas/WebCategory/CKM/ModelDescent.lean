/-
The exterior algebra model descends to the spider of SL_n webs.
-/
import Canon.Lemmas.WebCategory.CKM.ModelIsotopy
import Canon.Lemmas.WebCategory.CKM.ModelRelations
import Canon.Lemmas.WebCategory.CKM.ModelSymmetry
import Canon.Lemmas.WebCategory.CKM.ModelTags

/-!
# The model descends to the spider

* `Skein.CKM.modelOp_eq_zero_of_mem_ideal`: combinations of webs that vanish in the spider act by
  zero on the states of their source.
* `Skein.CKM.modelHom`: the operator of a morphism of the spider.
-/

universe u

open Finset PresentedBicategory QuantumGroup QuantumGroup.ExteriorWebs

namespace Skein.CKM

open PlanarWebSignature

variable {n : ℕ} {K : Type u} [CommRing K]

/-- The operator of a combination of webs on the states of its lower word. -/
noncomputable def modelSpan (v : Kˣ) (x y : List (signature n).Colour) :
    webSpan K x y →ₗ[K]
      (Finsupp.supported K K ((model n v).states x) →ₗ[K] (List (Finset (Fin n)) →₀ K)) where
  toFun m := (modelOp v m.1).comp (Finsupp.supported K K ((model n v).states x)).subtype
  map_add' m m' := LinearMap.ext fun w => by simp
  map_smul' c m := LinearMap.ext fun w => by simp

variable (v : Kˣ) (hq : ∀ j : ℕ, IsSMulRegular K (qInt v ((j : ℤ) + 1)))
include hq

/-- The relations before their mirror images and arrow reversals act by zero. -/
theorem modelOp_baseRelation {x y : List (signature n).Colour} {m : (signature n).Diagram K}
    (h : baseRelation n v x y m) {s : List (Finset (Fin n))} (hs : s ∈ (model n v).states x) :
    modelOp v m (Finsupp.single s 1) = 0 := by
  have hs' : List.Forall₂ stateOk x s := hs
  cases h with
  | mergeAssoc a b c h => exact modelOp_mergeAssoc v h hs'
  | splitAssoc a b c h => exact modelOp_splitAssoc v h hs'
  | bigon a b h => exact modelOp_bigon v h hs'
  | bigon' k l h => exact modelOp_bigon' v l h hs'
  | squareRemoval a b r s ha hrs hb => exact modelOp_squareRemoval v hq ha hb hs'
  | squareSwitch a b r s a' b' ha hb ha' hb' h₁ h₂ =>
    exact modelOp_squareSwitch v hq ha hb h₁ h₂ hs'
  | switchTag k => exact modelOp_switchTag v k hs'
  | tagMigration k l h => exact modelOp_tagMigration v k l h hs'
  | tagMigration' k l h => exact modelOp_tagMigration' v k l h hs'

/-- A relation of the spider that joins two words acts by zero. -/
theorem modelOp_relation {x y : List (signature n).Colour} {m : (signature n).Diagram K}
    (h : m ∈ relations n v x y) (hm : m ∈ webSpan K x y)
    {s : List (Finset (Fin n))} (hs : s ∈ (model n v).states x) :
    modelOp v m (Finsupp.single s 1) = 0 :=
  modelOp_eq_zero_of_mem_relations v
    (fun _ _ _ hb _ _ ht => modelOp_baseRelation v hq hb ht) h hm hs

/-- Combinations of webs that vanish in the spider act by zero. -/
theorem modelOp_eq_zero_of_mem_ideal {x y : List (signature n).Colour}
    {m : (signature n).Diagram K}
    (hm : m ∈ ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod
      (PlanarWebCategory.allRelations (relations n v)) () x y)
    {w : List (Finset (Fin n)) →₀ K} (hw : w ∈ Finsupp.supported K K ((model n v).states x)) :
    modelOp v m w = 0 := by
  refine (model n v).stateOp_eq_zero ?_ hm hw
  rintro _ a b ρ (⟨d, d', h, rfl⟩ | h) hρ s hs
  · rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact modelOp_isotopyMove v h hs
  · exact modelOp_relation v hq h hρ hs

/-- The operator of a morphism of the spider, on the states of its source. -/
noncomputable def modelHom {X Y : Spider n v} :
    (X ⟶ Y) →ₗ[K]
      (Finsupp.supported K K ((model n v).states X.word) →ₗ[K] (List (Finset (Fin n)) →₀ K)) :=
  let f := Submodule.liftQ (R₂ := K) (τ₁₂ := RingHom.id K)
    (M₂ := Finsupp.supported K K ((model n v).states X.word) →ₗ[K]
      (List (Finset (Fin n)) →₀ K))
    ((ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod
      (PlanarWebCategory.allRelations (relations n v)) () X.word Y.word).comap
        (webSpan K X.word Y.word).subtype)
    (modelSpan v X.word Y.word) fun _ hm => LinearMap.ext fun w =>
      modelOp_eq_zero_of_mem_ideal v hq (Submodule.mem_comap.1 hm) w.2
  f

end Skein.CKM
