/-
The ribbon element of the small quantum group.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.MultipleWeight
import Canon.Lemmas.StatementNotions.SmallHopf.Ribbon
import Canon.Lemmas.StatementNotions.TwistedTrace.LoopReflection

/-!
# The ribbon element of the small quantum group

Let `u` be the Drinfeld element of the R-matrix of the small quantum group at a root of unity. Then
`K_(-2ρ) u` is a ribbon element, and its inverse acts on the objects of finite rank of `Rep_q(G)` as
their twist.

* `StatementNotions.SmallHopf.ribbonElement R`: the element.
* `StatementNotions.SmallHopf.isRibbonElement`: it is a ribbon element.
* `StatementNotions.SmallHopf.rep_inverse_ribbonElement`: the action of its inverse.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model FurtherTheory.CharacterVariety StatementNotions.TwistedTrace

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- The element `K_(-2ρ) u` for the Drinfeld element `u` of a two-tensor `R`. -/
def ribbonElement (R : SmallHopf G q ⊗[ℂ] SmallHopf G q) : SmallHopf G q :=
  K G q (-G.twoRhoCoweight) * Hopf.drinfeldElement ℂ R

variable {R : SmallHopf G q ⊗[ℂ] SmallHopf G q}
  (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
    (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W)
include hR

/-- The element undoes the twist of the objects of finite rank. -/
theorem rep_ribbonElement_comp (V : FreeLusztigRep G ℂ q) :
    rep V (ribbonElement R) ∘ₗ ((braidTwist D).hom.app V).hom.1 = LinearMap.id := by
  have h : rep V (Hopf.drinfeldElement ℂ R) ∘ₗ ((braidTwist D).hom.app V).hom.1 =
      rep V (K G q G.twoRhoCoweight) := by
    refine V.obj.linearMap_ext fun x w hw => ?_
    rw [LinearMap.comp_apply, rep_drinfeldElement hR, rep_K_apply V _ hw,
      ReductiveDatum.zpow_twoRhoCoweight D.qRoot_zpow D.form_root]
    exact drinfeldOperator_braidTwist D V hw
  have h1 := K_mul_K_neg (G := G) (q := q) (-G.twoRhoCoweight)
  rw [neg_neg] at h1
  rw [show ribbonElement R = _ * _ from rfl, map_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc,
    h, ← Module.End.mul_eq_comp, ← map_mul, h1, map_one]
  rfl

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The ribbon element** of the small quantum group. -/
theorem isRibbonElement : Hopf.IsRibbonElement ℂ R (ribbonElement R) := by
  have hu := isUniversalRMatrix hR
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  have : Module.Finite ℂ P.obj.V := P.property.1
  let κ := K G q (-G.twoRhoCoweight)
  let κ' := K G q G.twoRhoCoweight
  let v := ribbonElement R
  let θ (V : FreeLusztigRep G ℂ q) : Module.End ℂ V.obj.V := ((braidTwist D).hom.app V).hom.1
  have hκ : κ * κ' = 1 := by
    simpa using K_mul_K_neg (G := G) (q := q) (-G.twoRhoCoweight)
  have hθ (V : FreeLusztigRep G ℂ q) : rep V v * θ V = 1 := rep_ribbonElement_comp hR V
  refine hu.isRibbonElement_of_antipode_eq
    (IsUnit.mul ⟨⟨κ, κ', hκ, K_mul_K_neg _⟩, rfl⟩ hu.isUnit_drinfeldElement) (fun x => hP ?_) ?_
      (hP ?_)
  · have h : θ P * rep P x = rep P x * θ P := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ((braidTwist D).hom.app P).hom.2.1 a
    have h1 : θ P * rep P v = 1 := mul_eq_one_comm.1 (hθ P)
    rw [map_mul, map_mul]
    calc rep P v * rep P x = rep P v * (rep P x * θ P) * rep P v := by
          rw [mul_assoc, mul_assoc, h1, mul_one]
      _ = rep P x * rep P v := by rw [← h, ← mul_assoc, hθ, one_mul]
  · change Coalgebra.comul (κ * Hopf.drinfeldElement ℂ R) * _ = _
    rw [Bialgebra.comul_mul, mul_assoc, hu.comul_drinfeldElement_mul, comul_K,
      Algebra.TensorProduct.tmul_mul_tmul]
    rfl
  · have hD := Supplements.SmallHopf.bicharacter_nsmul_left_of_forall_map_eq hR
    have hθ' (φ : Module.Dual ℂ P.obj.V) : θ (dualObj P) φ = φ ∘ₗ θ P :=
      (congrArg (fun f => f.hom.1 φ) ((isRibbon_braidTwist hD).2 P)).symm.trans
        (LinearMap.ext fun v => FreeLusztigRep.rightAdjointMate_apply _ φ v)
    refine LinearMap.ext fun x => (Module.evalEquiv ℂ P.obj.V).injective (LinearMap.ext fun φ => ?_)
    have h1 : θ (dualObj P) (φ ∘ₗ rep P v) = φ := by
      rw [hθ', LinearMap.comp_assoc, ← Module.End.mul_eq_comp, hθ]
      exact LinearMap.comp_id φ
    have h2 : rep (dualObj P) v (θ (dualObj P) (φ ∘ₗ rep P v)) = φ ∘ₗ rep P v :=
      LinearMap.congr_fun (hθ (dualObj P)) _
    rw [h1, rep_dualObj_apply] at h2
    exact LinearMap.congr_fun h2 x

/-- The inverse of the ribbon element acts on the objects of finite rank as the twist. -/
theorem rep_inverse_ribbonElement (V : FreeLusztigRep G ℂ q) :
    rep V (Ring.inverse (ribbonElement R)) = ((braidTwist D).hom.app V).hom.1 := by
  have h := congrArg (rep V) (Ring.inverse_mul_cancel _ (isRibbonElement hR).isUnit_ribbon)
  rw [map_mul, map_one, Module.End.mul_eq_comp] at h
  rw [← LinearMap.comp_id (rep V _), ← rep_ribbonElement_comp hR V, ← LinearMap.comp_assoc, h]
  rfl

end StatementNotions.SmallHopf

end
