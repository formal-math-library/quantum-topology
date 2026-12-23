import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.FormsComplex
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.TwoOfThree

/-!
# Cokernels of horizontal maps

The cokernel of a horizontal map of flat connections is a flat connection.  If the map is injective
and the complex of forms with values in the cokernel is exact, the map is a quasi-isomorphism on
forms.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Fibres.HorizontalCokernel`: the cokernel.
* `SatakeTheory.CoarseFunctor.Fibres.quasiIso_formsMap`: the quasi-isomorphism.
-/

universe u v w t

noncomputable section

open CategoryTheory ClassicalLanglands

namespace SatakeTheory.CoarseFunctor.Fibres

variable {A : Type u} [CommRing A] {Λ : Type t} [Ring Λ] {L : Type v} [LieRing L]
  {N N' : Type w} [AddCommGroup N] [Module A N] [LieRingModule L N] [Module Λ N]
  [AddCommGroup N'] [Module A N'] [LieRingModule L N'] [Module Λ N']

/-- The cokernel of a horizontal map. -/
def HorizontalCokernel {f : N →ₗ[A] N'} (_hf : IsHorizontal Λ L f) : Type w :=
  N' ⧸ LinearMap.range f

namespace HorizontalCokernel

variable {f : N →ₗ[A] N'} (hf : IsHorizontal Λ L f)

instance : AddCommGroup (HorizontalCokernel hf) :=
  inferInstanceAs (AddCommGroup (N' ⧸ LinearMap.range f))

instance : Module A (HorizontalCokernel hf) :=
  inferInstanceAs (Module A (N' ⧸ LinearMap.range f))

/-- The projection to the cokernel. -/
def mk : N' →ₗ[A] HorizontalCokernel hf :=
  (LinearMap.range f).mkQ

theorem mk_surjective : Function.Surjective (mk hf) :=
  (LinearMap.range f).mkQ_surjective

theorem exact_mk : Function.Exact f (mk hf) :=
  fun _ => (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl

/-- An additive map of the values that preserves the range, on the cokernel. -/
def map (g : N' →+ N') (hg : ∀ n, ∃ n', f n' = g (f n)) :
    HorizontalCokernel hf →+ HorizontalCokernel hf :=
  QuotientAddGroup.map (LinearMap.range f).toAddSubgroup (LinearMap.range f).toAddSubgroup g
    (by rintro _ ⟨n, rfl⟩; exact hg n)

instance : LieRingModule L (HorizontalCokernel hf) where
  bracket x := map hf (AddMonoidHom.mk' (fun n => ⁅x, n⁆) (lie_add x)) fun n =>
    ⟨⁅x, n⁆, hf.map_lie x n⟩
  add_lie x y n := by
    obtain ⟨n, rfl⟩ := mk_surjective hf n
    exact congrArg (mk hf) (add_lie x y n)
  lie_add x := map_add _
  leibniz_lie x y n := by
    obtain ⟨n, rfl⟩ := mk_surjective hf n
    exact congrArg (mk hf) (leibniz_lie x y n)

instance : Module Λ (HorizontalCokernel hf) where
  smul r := map hf (DistribSMul.toAddMonoidHom N' r) fun n => ⟨r • n, hf.map_smul r n⟩
  one_smul n := by
    obtain ⟨n, rfl⟩ := mk_surjective hf n
    exact congrArg (mk hf) (one_smul Λ n)
  mul_smul r s n := by
    obtain ⟨n, rfl⟩ := mk_surjective hf n
    exact congrArg (mk hf) (mul_smul r s n)
  smul_zero r := map_zero _
  smul_add r := map_add _
  add_smul r s n := by
    obtain ⟨n, rfl⟩ := mk_surjective hf n
    exact congrArg (mk hf) (add_smul r s n)
  zero_smul n := by
    obtain ⟨n, rfl⟩ := mk_surjective hf n
    exact congrArg (mk hf) (zero_smul Λ n)

theorem isHorizontal_mk : IsHorizontal Λ L (mk hf) where
  map_lie _ _ := rfl
  map_smul _ _ := rfl

instance [SMulCommClass A Λ N'] : SMulCommClass A Λ (HorizontalCokernel hf) where
  smul_comm a r n := by
    obtain ⟨n, rfl⟩ := mk_surjective hf n
    exact congrArg (mk hf) (smul_comm a r n)

instance [IsHorizontalSMul Λ L N'] : IsHorizontalSMul Λ L (HorizontalCokernel hf) where
  lie_smul_comm x r n := by
    obtain ⟨n, rfl⟩ := mk_surjective hf n
    exact congrArg (mk hf) (IsHorizontalSMul.lie_smul_comm x r n)

instance [Module A L] [LieRingModule L A] [LieRinehartRing A L] [IsFlatConnection A L N'] :
    IsFlatConnection A L (HorizontalCokernel hf) where
  smul_lie a x n := by
    obtain ⟨n, rfl⟩ := mk_surjective hf n
    exact congrArg (mk hf) (IsFlatConnection.smul_lie a x n)
  lie_smul x a n := by
    obtain ⟨n, rfl⟩ := mk_surjective hf n
    exact congrArg (mk hf) (IsFlatConnection.lie_smul x a n)

end HorizontalCokernel

/-- **An injective horizontal map is a quasi-isomorphism on forms** if the complex of forms with
values in its cokernel is exact. -/
theorem quasiIso_formsMap [Module A L] [LieRingModule L A] [LieRinehartRing A L]
    [IsFlatConnection A L N] [SMulCommClass A Λ N] [IsHorizontalSMul Λ L N]
    [IsFlatConnection A L N'] [SMulCommClass A Λ N'] [IsHorizontalSMul Λ L N'] [Module.Finite A L]
    [Module.Free A L] {f : N →ₗ[A] N'} (hf : IsHorizontal Λ L f) (hinj : Function.Injective f)
    (h : (formsComplex A Λ L (HorizontalCokernel hf)).Acyclic) : QuasiIso (formsMap hf) :=
  quasiIso_f (shortExact_forms hf (HorizontalCokernel.isHorizontal_mk hf)
    (HorizontalCokernel.exact_mk hf) hinj (HorizontalCokernel.mk_surjective hf)) h

end SatakeTheory.CoarseFunctor.Fibres
