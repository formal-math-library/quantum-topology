/-
Restriction of coherent actions along maps of differential graded algebras.
-/
import Canon.Lemmas.FieldTheoryResults.BlobAction.Transfer
import Canon.StatementNotions.CoherentAction

/-!
# Restriction of coherent actions

An A∞ module over a differential graded algebra is one over every algebra that maps to it.

## Main definitions

* `ChainFactorization.AInfinityModule.restrictScalars φ m`: the restriction of `m` along `φ`.

## Main results

* `PLBlob.IsCoherentAction.restrictScalars`: coherent actions restrict.
-/

open CategoryTheory MonoidalCategory DirectSum FieldTheoryResults.BlobAction

universe u

noncomputable section

namespace ChainFactorization

variable {R : Type u} [CommRing R] {A A' : Mon (ChainComplex (ModuleCat.{u} R) ℕ)} (φ : A ⟶ A')
  {B : ChainComplex (ModuleCat.{u} R) ℕ}

/-- Products go to products. -/
theorem totalMap_totalMul (a b : totalModule A.X) :
    totalMap φ.hom (totalMul A a b) = totalMul A' (totalMap φ.hom a) (totalMap φ.hom b) := by
  suffices h : (totalMul A).compr₂ (totalMap φ.hom) =
      (totalMul A').compl₁₂ (totalMap φ.hom) (totalMap φ.hom) from congr($h a b)
  refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun x =>
    DirectSum.linearMap_ext R fun q => LinearMap.ext fun y => ?_
  simp only [LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    totalMul_eq_totalPairing, totalPairing_lof _ rfl, totalMap_lof]
  rw [← pairing_comp, IsMonHom.mul_hom, pairing_tensorHom]

namespace AInfinityModule

/-- The restriction of an A∞ module along a map of differential graded algebras. -/
def restrictScalars (m : AInfinityModule A' B) : AInfinityModule A B where
  op j := (m.op j).compLinearMap fun _ => totalMap φ.hom
  degree j p x b y := by
    have h := m.degree j p (fun i => φ.hom.f (p i) (x i)) b y
    simp only [← totalMap_lof] at h
    exact h
  op_zero := (congrArg (m.op 0) (Subsingleton.elim _ _)).trans m.op_zero
  relation j p a ha y := by
    refine Eq.trans ?_ (m.relation j p (fun i => totalMap φ.hom (a i)) (fun i => by
      obtain ⟨x, hx⟩ := ha i
      exact ⟨φ.hom.f (p i) x, by rw [← hx, totalMap_lof]⟩) y)
    congr 1
    · congr 1
      refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
      refine congrArg (m.op _ · y) (funext fun k => ?_)
      rw [totalD_totalMap]
      exact Function.apply_update (fun _ => totalMap φ.hom) a i _ k
    · refine Finset.sum_congr rfl fun i _ => congrArg _ (congrArg (m.op _ · y) ?_)
      exact Fin.comp_contractNth (totalMul A · ·) (totalMul A' · ·) (totalMap_totalMul φ)
        i.castSucc a

end AInfinityModule

end ChainFactorization

namespace PLBlob

variable {R : Type u} [CommRing R] {A A' : Mon (ChainComplex (ModuleCat.{u} R) ℕ)}
  {B : ChainComplex (ModuleCat.{u} R) ℕ} {e : A'.X ⊗ B ⟶ B}

/-- **Coherent actions restrict** along maps of differential graded algebras. -/
theorem IsCoherentAction.restrictScalars (φ : A ⟶ A') (he : IsCoherentAction e) :
    IsCoherentAction (A := A) (φ.hom ▷ B ≫ e) := by
  obtain ⟨m, hm⟩ := he
  refine ⟨m.restrictScalars φ, fun p q a b => ?_⟩
  rw [← tensorHom_id, pairing_tensorHom]
  refine Eq.trans ?_ (hm p q (φ.hom.f p a) b)
  refine congr(m.op 1 $(funext fun i => ?_) (lof R ℕ _ q b))
  fin_cases i
  exact totalMap_lof φ.hom a

end PLBlob

end
