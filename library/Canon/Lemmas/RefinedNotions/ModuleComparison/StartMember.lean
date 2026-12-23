import Canon.Lemmas.InfinityCat.ClassifyingEdgeValue
import Canon.Lemmas.InfinityCat.CommutativeModules.CoCartesianFamily
import Canon.Lemmas.InfinityCat.CommutativeModules.CoCartesianProj
import Canon.Lemmas.RefinedNotions.ModuleComparison.Comparison

/-!
# CoCartesian edges of a family as edges of modules

Let the objects of a family be turned into modules in one member by a map `R`.  Over one object of
the base the inert coCartesian edges become coCartesian edges of modules, and all do if `R` keeps
them.

## Main results

* `RefinedNotions.IsModuleComparison.isCoCartesianEdge_app_of_isInertEdge`
* `RefinedNotions.IsModuleComparison.isCoCartesianEdge_app`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace RefinedNotions

/-- An edge of modules whose values are coCartesian is coCartesian. -/
theorem isCoCartesianEdge_of_values {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]
    (h : commutativeModules.HasTransports q) {e : (commutativeModules q) _⦋1⦌}
    (he : ∀ (α : ⦋1⦌ ⟶ ⦋1⦌) (y : (commutativeModules q) _⦋1⦌),
      (commutativeModules q).map α.op e = y →
        ∀ s hs, IsCoCartesianEdge q (commutativeModules.value y s hs)) :
    IsCoCartesianEdge (commutativeModules.proj q) e := by
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  exact commutativeModules.isCoCartesianEdge_of_isTransport h e
    (LabelledSemiInert.isTransport_of_isCoCartesianEdge fun z => he _ _ rfl _ _)

namespace IsModuleComparison

variable {X S C : SSet.{u}} [Quasicategory S] {p : X ⟶ S ⊗ NFin.{u}} {U : S ⊗ NFin.{u} ⟶ X}
  {q : C ⟶ NFin.{u}} {R : X ⟶ C} {Φ : S ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})}
  {Ψ : X ⟶ commutativeModules q}
  {Γ : (matchedPairs (p ≫ snd _ _) semiInertArrows.source : SSet.{u}) ⊗ Δ[1] ⟶ X}
  (hp : InnerFibration p) (h : IsModuleComparison p U q R Φ Ψ Γ) {s : S _⦋0⦌} {e : X _⦋1⦌}
  (hes : (p.app _ e).1 = S.σ 0 s) (he : IsCoCartesianEdge p e)
include hp h hes he

/-- The values at a coCartesian edge over one object of the base are the images under `R` of
coCartesian edges. -/
theorem exists_value_app (t : semiInertArrows.{u} _⦋1⦌) (ht) : ∃ b : X _⦋1⦌,
    commutativeModules.value (Ψ.app _ e) t ht = R.app _ b ∧ IsCoCartesianEdge p b ∧
      p.app _ b = (S.σ 0 s, semiInertArrows.target.app _ t) := by
  have := quasicategory_tensor_NFin S
  have hx : (e, t) ∈ (matchedPairs (p ≫ snd _ _) semiInertArrows.source).obj _ :=
    (congrArg (fun φ : X ⟶ NFin.{u} => φ.app (op ⦋1⦌) e) h.comp_toFinPointed).symm.trans ht
  refine ⟨(ι₁ ≫ Γ).app _ ⟨(e, t), hx⟩, ?_,
    isCoCartesianEdge_app_end hp Γ _ ?_ h.isCoCartesianEdge, ?_⟩
  · rw [h.value_eq _ _ t ht hx, ← Category.assoc]
    rfl
  · rw [h.start]
    exact he
  · refine (congrArg (fun φ => φ.app (op ⦋1⦌) ⟨(e, t), hx⟩)
      (((Category.assoc ι₁ Γ p).trans (congrArg (ι₁ ≫ ·) h.push_comp)).trans
        (ι₁_along _ _ arrowPath))).trans (congrArg₂ Prod.mk hes ?_)
    exact congrArg (fun φ => φ.app (op ⦋1⦌) t) ι₁_arrowPath

/-- **The comparison keeps inert coCartesian edges** over one object of the base. -/
theorem isCoCartesianEdge_app_of_isInertEdge [IsSymmetricMonoidal q]
    (hRi : ∀ (e : X _⦋1⦌) (s : S _⦋0⦌), (p.app _ e).1 = S.σ 0 s → NFin.IsInertEdge (p.app _ e).2 →
      IsCoCartesianEdge p e → IsCoCartesianEdge q (R.app _ e))
    (hei : NFin.IsInertEdge (p.app _ e).2) :
    IsCoCartesianEdge (commutativeModules.proj q) (Ψ.app _ e) := by
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  refine commutativeModules.isCoCartesianEdge_proj_of_inert _
    ((congrArg (fun φ => NFin.IsInertEdge (φ.app _ e)) h.comp_toFinPointed).mpr hei)
      fun t ht ⟨T, hT⟩ => ?_
  obtain ⟨b, hb, hbc, hbp⟩ := h.exists_value_app hp hes he t ht
  rw [hb]
  exact hRi b s (congrArg Prod.fst hbp)
    ((congrArg (fun z => NFin.IsInertEdge z.2) hbp).mpr (hT ▸ NFin.isInertEdge_σ T)) hbc

/-- The comparison keeps the coCartesian edges over one object of the base if `R` does. -/
theorem isCoCartesianEdge_app [IsSymmetricMonoidal q] (hq : commutativeModules.HasTransports q)
    (hR : ∀ e : X _⦋1⦌, (p.app _ e).1 = S.σ 0 s → IsCoCartesianEdge p e →
      IsCoCartesianEdge q (R.app _ e)) :
    IsCoCartesianEdge (commutativeModules.proj q) (Ψ.app _ e) := by
  have := quasicategory_tensor_NFin S
  refine isCoCartesianEdge_of_values hq fun α y hy t ht => ?_
  obtain rfl : Ψ.app _ (X.map α.op e) = y := (NatTrans.naturality_apply Ψ α.op e).trans hy
  have hα : IsCoCartesianEdge p (X.map α.op e) := by
    obtain rfl | ⟨j, rfl⟩ := classifyingSegalSpace.eq_id_or_const α
    · rwa [op_id, X.map_id_apply]
    · exact (congrArg (IsCoCartesianEdge p) (X.map_comp_apply
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op (SimplexCategory.σ 0).op e)).mpr
          (isCoCartesianEdge_σ hp _)
  have hαs : (p.app _ (X.map α.op e)).1 = S.σ 0 s := by
    rw [NatTrans.naturality_apply]
    refine (congrArg (S.map α.op) hes).trans ((S.map_comp_apply _ _ _).symm.trans ?_)
    exact congrArg (fun β : ⦋1⦌ ⟶ ⦋0⦌ => S.map β.op s) (Subsingleton.elim _ _)
  obtain ⟨b, hb, hbc, hbp⟩ := h.exists_value_app hp hαs hα t ht
  rw [hb]
  exact hR b (congrArg Prod.fst hbp) hbc

end IsModuleComparison

end RefinedNotions
