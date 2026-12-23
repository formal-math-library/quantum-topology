import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedParts

/-!
# Points off parts of prestacks after equivalences

## Main results

* `MainEquivalence.exists_finiteType_of_isPointEquivalence`: points from algebras of finite type.
* `MainEquivalence.map_mem_pointsOff_restrictPoints`: points off equivalent parts.
-/

universe u

open CategoryTheory DerivedGeometry SatakeTheory SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open LanglandsTheory.BunPicard (isIso_of_isHomLift_id)

namespace MainEquivalence

/-- Points over reduced algebras come from algebras of finite type if their images do. -/
theorem exists_finiteType_of_isPointEquivalence {k : Type u} [CommRing k]
    {P P' : ClassicalPrestack k} {e : P.toBasedCategory ⥤ᵇ P'.toBasedCategory}
    (he : IsPointEquivalence e) (h : ∀ x : P'.obj, IsReduced (P'.p.obj x) →
      ∃ w : P'.obj, Nonempty (w ⟶ x) ∧ Algebra.FiniteType k (P'.p.obj w)) (x : P.obj)
    (hx : IsReduced (P.p.obj x)) :
    ∃ w : P.obj, Nonempty (w ⟶ x) ∧ Algebra.FiniteType k (P.p.obj w) := by
  obtain ⟨w, ⟨f⟩, hw⟩ := h (e.obj x) ((e.w_obj x).symm ▸ hx)
  obtain ⟨v, μ, hμ⟩ := he.2 w
  obtain ⟨m, -⟩ := (he.1 v x).2 (μ ≫ f)
  have h₁ : P'.p.obj w = P.p.obj v :=
    (IsHomLift.domain_eq P'.p (𝟙 (P'.p.obj w)) μ).symm.trans (e.w_obj v)
  exact ⟨v, ⟨m⟩, h₁ ▸ hw⟩

variable {k : Type u} [Field k]

/-- **Points off a part** go to points off an equivalent part. -/
theorem map_mem_pointsOff_restrictPoints {P P' Z Z' : ClassicalPrestack k}
    {Φ : Z.toBasedCategory ⥤ᵇ P.toBasedCategory} {Φ' : Z'.toBasedCategory ⥤ᵇ P'.toBasedCategory}
    {e : P.toBasedCategory ⥤ᵇ P'.toBasedCategory} {e' : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory}
    (he : IsPointEquivalence e) (he' : IsPointEquivalence e') (γ : Φ.comp e ⟶ e'.comp Φ')
    {S : ObjectProperty Z'.obj} {hS : ∀ {x y : Z'.obj}, (x ⟶ y) → S x → S y} {x : P.obj}
    (hx : ∀ z, S (e'.obj z) → IsField (Z.p.obj z) → IsEmpty (x ⟶ Φ.obj z)) :
    e.obj x ∈ pointsOff ((restrictPointsι Z' S hS).comp Φ') := fun ⟨z, hz'⟩ hz => ⟨fun m => by
  obtain ⟨a, μ, hμ⟩ := he'.2 z
  have hi := isIso_of_isHomLift_id Z' μ (R := Z'.p.obj z)
  let t : e.obj (Φ.obj a) ⟶ Φ'.obj (e'.obj a) := γ.toNatTrans.app a
  have : IsIso t := isIso_transformation_app γ a
  let ν : z ⟶ e'.obj a := inv μ (I := hi)
  let n : e.obj x ⟶ e.obj (Φ.obj a) := m ≫ Φ'.map ν ≫ inv t
  have h : Z.p.obj a = Z'.p.obj z :=
    (e'.w_obj a).symm.trans (IsHomLift.domain_eq Z'.p (𝟙 (Z'.p.obj z)) μ)
  exact (hx a (hS ν hz') (h ▸ hz)).false ((he.1 x (Φ.obj a)).2 n).choose⟩

end MainEquivalence
