import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroOver
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.OpenPush
import Canon.Lemmas.MainEquivalence.TStructure.StableTruncations
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusCrystals

/-!
# Maps out of a crystal on one stratum

Let two open parts of a prestack in groupoids be given, and a morphism that covers their difference.
If a crystal vanishes on the smaller part and has no maps to crystals that vanish on the larger one,
then maps out of it are those of the pullbacks to the source of the morphism.

## Main results

* `SatakeTheory.MainEquivalence.bijective_pullback_stratum`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsTheory
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (CutOut)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X E : ClassicalPrestack k}

/-- **Maps out of a crystal on one stratum** are seen on a cover of the stratum. -/
theorem bijective_pullback_stratum {Φ : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {U V : ObjectProperty X.obj} (hV : ∀ {a b : X.obj}, (a ⟶ b) → V a → V b)
    {S S' : Set X.obj} (hS : CutOut X S {a | U a}) (hS' : CutOut X S' {a | V a})
    (hΦ : CoversLocus Φ (S ∩ {a | V a})) (hΦ' : ∀ b, V (Φ.obj b))
    (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) → Function.Bijective (Φ.map : (a ⟶ b) → _))
    {M : StableHomotopy (isStableCategory_qcoh X.deRham)} (hM : ZeroOver {a | U a} M)
    (hM' : ∀ N : StableHomotopy (isStableCategory_qcoh X.deRham), ZeroOver {a | V a} N →
      ∀ f : M ⟶ N, f = 0)
    (N : StableHomotopy (isStableCategory_qcoh X.deRham)) :
    Function.Bijective ((StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
      (underlyingPullback (deRhamMap Φ))).map : (M ⟶ N) → _) := by
  let ι := restrictPointsι X V hV
  let Ψ : E.toBasedCategory ⥤ᵇ (restrictPoints X V hV).toBasedCategory := restrictPointsLift Φ hΦ'
  have := mono_dgPointsMap_restrictPointsι V hV
  obtain ⟨R, adj, _, _⟩ :=
    exists_rightAdjoint_of_cutOut ι hS' (range_dgPointsMap_restrictPointsι V hV)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh (restrictPoints X V hV).deRham)
    (F := underlyingPullback (deRhamMap ι))
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  have h₁ := bijective_map_of_leftOrthogonal adj (M := M) (fun K f hK => hM' K (by
    have h := zeroOver_pullback_iff (O := Set.univ).1 (isZero_iff_zeroOver_univ.1 hK)
    exact fun y hy n => h y ⟨trivial, ⟨_, hy⟩, rfl⟩ n) f) N
  have hcut : CutOut (restrictPoints X V hV) (ι.obj ⁻¹' S) (ι.obj ⁻¹' {a | U a}) :=
    fun a ha => (hS a.obj ha).imp fun t ht b φ hb => ht b.obj φ.hom hb
  have hcov : CoversLocus Ψ (ι.obj ⁻¹' S) :=
    { mem b hb := (hΦ.mem b hb).1
      exists_smooth a ha hred p := (hΦ.exists_smooth a.obj ⟨ha, a.property⟩ hred p).imp
        fun _ ⟨m, hm⟩ => ⟨V.homMk m, hm⟩ }
  have h₂ := hcov.bijective_hoPullback_map
    (fun a b hb => bijective_map_restrictPointsLift hff hΦ' a b hb) hcut
    (M := (hoPullback ι).obj M) (N := (hoPullback ι).obj N)
    (OneLabel.mem_zeroCrystals_iff.2 (zeroOver_pullback_iff.2 fun y hy => hM y hy.1))
  have h : StableHomotopy.map (isStableCategory_qcoh X.deRham) (isStableCategory_qcoh E.deRham)
      (underlyingPullback (deRhamMap Φ)) =
        StableHomotopy.map _ (isStableCategory_qcoh _) (underlyingPullback (deRhamMap ι)) ⋙
          StableHomotopy.map _ _ (underlyingPullback (deRhamMap Ψ)) :=
    (hoPullback_comp Ψ ι).symm
  rw [h]
  exact h₂.comp h₁

end SatakeTheory.MainEquivalence
