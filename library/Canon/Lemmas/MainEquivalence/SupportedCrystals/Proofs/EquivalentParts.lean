import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedParts
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.GraphPoints

/-!
# Equivalent parts of prestacks in groupoids

Embedded parts of prestacks in groupoids, and the points off them, can be read after equivalences of
the prestacks.

## Main results

* `MainEquivalence.IsEmbeddedPart.of_equivalence`: embedded parts.
* `MainEquivalence.map_mem_pointsOff`: the points off them.
* `MainEquivalence.IsSeenAtFields.of_isPointEquivalence`: prestacks whose crystals are seen at
  fields.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry SatakeTheory SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductFst)
open SatakeTheory.CoarseFunctor (invTransformation isIso_transformation_app)
open LanglandsTheory.BunPicard (isIso_of_isHomLift_id)

namespace MainEquivalence

variable {k : Type u} [Field k] {P P' Z Z' : ClassicalPrestack k}
  {Φ : Z.toBasedCategory ⥤ᵇ P.toBasedCategory} {Φ' : Z'.toBasedCategory ⥤ᵇ P'.toBasedCategory}
  {e : P.toBasedCategory ⥤ᵇ P'.toBasedCategory} {e' : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory}

/-- Points off a part go to points off an equivalent part. -/
theorem map_mem_pointsOff (he : IsPointEquivalence e) (he' : IsPointEquivalence e')
    (γ : Φ.comp e ⟶ e'.comp Φ') {x : P.obj} (hx : x ∈ pointsOff Φ) : e.obj x ∈ pointsOff Φ' :=
  fun z hz => ⟨fun m => by
    obtain ⟨a, μ, hμ⟩ := he'.2 z
    have := isIso_of_isHomLift_id Z' μ (R := Z'.p.obj z)
    let t : e.obj (Φ.obj a) ⟶ Φ'.obj (e'.obj a) := γ.toNatTrans.app a
    have : IsIso t := isIso_transformation_app γ a
    let n : e.obj x ⟶ e.obj (Φ.obj a) := m ≫ Φ'.map (inv μ) ≫ inv t
    obtain ⟨f, -⟩ := (he.1 x (Φ.obj a)).2 n
    have h : Z.p.obj a = Z'.p.obj z :=
      (e'.w_obj a).symm.trans (IsHomLift.domain_eq Z'.p (𝟙 (Z'.p.obj z)) μ)
    exact (hx a (h ▸ hz)).false f⟩

variable [CharZero k]

/-- **Parts that are equivalent to an embedded part** are embedded parts. -/
theorem IsEmbeddedPart.of_equivalence (h : IsEmbeddedPart Φ') (he : IsPointEquivalence e)
    (he' : IsPointEquivalence e') (γ : Φ.comp e ⟶ e'.comp Φ') : IsEmbeddedPart Φ where
  bijective_map a b hb := he.bijective_map_of_comp_hom γ
    ((h.1 _ _ ((e'.w_obj b).symm ▸ hb)).comp (he'.1 a b))
  isUniversallyLeftAdjointable := isUniversallyLeftAdjointable_of_isPointEquivalence (b := Φ')
    (c := e') (y := e) (θ := invTransformation γ)
    ((IsPointEquivalence.fiberProductFst Φ' he).of_comp_hom he' (𝟙 e')) h.2

/-- Prestacks equivalent to one whose crystals are seen at fields have this property. -/
theorem IsSeenAtFields.of_isPointEquivalence (h : IsSeenAtFields P') (he : IsPointEquivalence e) :
    IsSeenAtFields P :=
  h.of_bijective_map (fun a b _ => he.1 a b) (isEmbeddedPart_of_isPointEquivalence he).2

end MainEquivalence

end
