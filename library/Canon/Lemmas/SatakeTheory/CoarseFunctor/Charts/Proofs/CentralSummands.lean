import Canon.Lemmas.CategoryTheory.CentralSummand
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.CentralScalars
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.Crystals

/-!
# Summands of crystals with given central characters

Let elements of finite order of the centre of a prestack act by scalars on a crystal.  Then all
maps from this crystal factor through a summand of the target on which they act by the same scalars.
For half-twisted crystals on a gerbe the summand is half-twisted.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_retract_centreActsBy`: the summand.
* `SatakeTheory.CoarseFunctor.Joint.exists_halfTwisted_centreActsBy`: maps from half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement Opposite
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.MainEquivalence (onGerbe)
open scoped Simplicial

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {ι : Type*} [Finite ι]
  {M : ℕ} (hM : M ≠ 0)

include hM

/-- **The summand of a crystal with given central characters**: a map from a crystal with these
characters factors through it. -/
theorem exists_retract_centreActsBy {β : ι → X.baseCenter} (hβ : ∀ i, β i ^ M = 1) {e : ι → k}
    {Y F : StableHomotopy (isStableCategory_qcoh X.deRham)} (hY : ∀ i, CentreActsBy (β i) Y (e i))
    (f : Y ⟶ F) : ∃ (G : StableHomotopy (isStableCategory_qcoh X.deRham)) (s : Retract G F),
      (∀ i, CentreActsBy (β i) G (e i)) ∧ (f ≫ s.r) ≫ s.i = f := by
  have := (isStableCategory_qcoh X.deRham).quasicategory
  let z (i : ι) : CatCenter (StableHomotopy (isStableCategory_qcoh X.deRham)) := X.hoCentre (β i)
  have hz i : z i ^ M = 1 :=
    (map_pow X.hoCentre (β i) M).symm.trans ((congrArg X.hoCentre (hβ i)).trans (map_one _))
  exact CatCenter.exists_retract hM hz hY f

/-- **Maps from half-twisted crystals with given central characters** are seen on half-twisted
crystals with these characters. -/
theorem exists_halfTwisted_centreActsBy {L : StackLine X} {β : ι → (squareRootGerbe L).baseCenter}
    (hβ : ∀ i, β i ^ M = 1) {e : ι → k} {Y : HoHalfTwisted L}
    (hY : ∀ i, CentreActsBy (β i) ((onGerbe L).obj Y) (e i))
    {F : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)}
    (φ : (onGerbe L).obj Y ⟶ F) :
    ∃ (G : HoHalfTwisted L) (f : Y ⟶ G) (p : F ⟶ (onGerbe L).obj G),
      (∀ i, CentreActsBy (β i) ((onGerbe L).obj G) (e i)) ∧ φ ≫ p = (onGerbe L).map f ∧
        (f = 0 → φ = 0) := by
  have := (isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  have h (Z : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)) :
      CentreActsBy (gerbeCentre L) Z (-1 : k) ↔ Z.as.as ∈ (halfTwisted L).obj (op ⦋0⦌) :=
    let := InfinityCat.hoPreadditive (isStableCategory_qcoh (squareRootGerbe L).deRham)
    (Iff.of_eq (congrArg (_ = ·) (neg_one_smul k (𝟙 Z)))).trans
      (mem_halfTwisted_iff_involution L Z.as.as).symm
  let β' : Option ι → (squareRootGerbe L).baseCenter := fun i => i.elim (gerbeCentre L) β
  let e' : Option ι → k := fun i => i.elim (-1) e
  have hβ' i : β' i ^ (2 * M) = 1 := by
    cases i with
    | none => rw [pow_mul, sq, show β' none = gerbeCentre L from rfl, gerbeCentre_mul_self, one_pow]
    | some i => rw [mul_comm, pow_mul, show β' (some i) = β i from rfl, hβ, one_pow]
  have hY' i : CentreActsBy (β' i) ((onGerbe L).obj Y) (e' i) := by
    cases i with
    | none => exact (h _).2 Y.as.as.2
    | some i => exact hY i
  obtain ⟨G, s, hG, hs⟩ := exists_retract_centreActsBy (by positivity) hβ' hY' φ
  obtain ⟨_, _⟩ : (onGerbe L).Full ∧ (onGerbe L).Faithful :=
    OneLabel.full_faithful_fullSubcomplex_ι _
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_halfTwisted_ι L)
  let G' : HoHalfTwisted L := StableHomotopy.mk _ ⟨G.as.as, (h G).1 (hG none)⟩
  let f : Y ⟶ G' := (onGerbe L).preimage (φ ≫ s.r)
  have hf : (onGerbe L).map f = φ ≫ s.r := (onGerbe L).map_preimage _
  refine ⟨G', f, s.r, fun i => hG (some i), hf.symm, fun h0 => ?_⟩
  rw [← hs, ← hf, h0, Functor.map_zero]
  exact Limits.zero_comp

end SatakeTheory.CoarseFunctor.Joint

end
