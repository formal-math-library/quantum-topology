import Canon.Lemmas.RingTheory.BaseChangeMap
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Exterior powers of base changes of projective modules

Exterior powers of a finite projective module commute with change of rings: the map induced on
exterior powers by a base change map is a base change map.

## Main results

* `RingHom.IsBaseChangeMap.exteriorPower`.
-/

universe u

noncomputable section

open Module

namespace RingHom.IsBaseChangeMap

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S} {M N : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N] {u : M →+ N}

/-- An additive map of exterior powers induced by a base change map of a finite projective module
is a base change map. -/
theorem exteriorPower [Module.Finite R M] [Module.Projective R M] (hu : φ.IsBaseChangeMap u)
    {r : ℕ} {U : ⋀[R]^r M →+ ⋀[S]^r N} (hU : ∀ (a : R) x, U (a • x) = φ a • U x)
    (hUι : ∀ m : Fin r → M, U (_root_.exteriorPower.ιMulti R r m) =
      _root_.exteriorPower.ιMulti S r (u ∘ m)) :
    φ.IsBaseChangeMap U := by
  let := φ.toAlgebra
  obtain ⟨n, p, s, hp, -, hps⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let cR : (Fin n → R) →ₗ[R] (Fin n → S) := (Algebra.linearMap R S).compLeft (Fin n)
  have hcR : ∀ (a : R) x, cR (a • x) = φ a • cR x := fun a x =>
    (cR.map_smul a x).trans (algebraMap_smul S a (cR x)).symm
  let π : (Fin n → S) →ₗ[S] N :=
    Fintype.linearCombination S fun i => u (p (Pi.single i 1))
  have hπ : ∀ f, π (cR f) = u (p f) := fun f => by
    conv_rhs => rw [pi_eq_sum_univ' f]
    rw [map_sum p, map_sum u]
    refine (Fintype.linearCombination_apply S _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [_root_.map_smul, hu.map_smul]
    rfl
  obtain ⟨σ, hσ, -⟩ := hu.existsUnique (Fin n → S) (cR.toAddMonoidHom.comp s.toAddMonoidHom)
    fun a x => by
      change cR (s (a • x)) = φ a • cR (s x)
      rw [_root_.map_smul, hcR]
  have hπσ : π.comp σ = LinearMap.id := hu.hom_ext fun x => by
    change π (σ (u x)) = u x
    rw [hσ]
    change π (cR (s x)) = u x
    rw [hπ]
    exact congrArg u (LinearMap.congr_fun hps x)
  let b := (Pi.basisFun R (Fin n)).exteriorPower r
  let b' := (Pi.basisFun S (Fin n)).exteriorPower r
  have hcb : ∀ i, cR (Pi.basisFun R (Fin n) i) = Pi.basisFun S (Fin n) i := fun i => by
    funext j
    change algebraMap R S (Pi.basisFun R (Fin n) i j) = _
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  have hπb : ∀ t, _root_.exteriorPower.map r π (b' t) = U (_root_.exteriorPower.map r p (b t)) :=
    fun t => by
    simp only [b, b', _root_.exteriorPower.basis_apply, _root_.exteriorPower.ιMulti_family,
      _root_.exteriorPower.map_apply_ιMulti, hUι]
    congr 1
    funext j
    simp only [Function.comp_apply, ← hcb, hπ]
  refine ⟨hU, fun P _ _ v hv => ?_⟩
  let : Module R P := Module.compHom P φ
  have : IsScalarTower R S P := .of_algebraMap_smul fun _ _ => rfl
  let wF : ⋀[S]^r (Fin n → S) →ₗ[S] P :=
    b'.constr S fun t => v (_root_.exteriorPower.map r p (b t))
  let g : (Fin n → R) [⋀^Fin r]→ₗ[R] P :=
    { (((wF.compAlternatingMap (_root_.exteriorPower.ιMulti S r)).toMultilinearMap.restrictScalars
        R).compLinearMap fun _ => cR) with
      map_eq_zero_of_eq' := fun m i j h hij =>
        AlternatingMap.map_eq_zero_of_eq (wF.compAlternatingMap (_root_.exteriorPower.ιMulti S r))
          (fun l => cR (m l)) (congrArg cR h) hij }
  let vl : ⋀[R]^r M →ₗ[R] P := { v with map_smul' := hv }
  let g' : (Fin n → R) [⋀^Fin r]→ₗ[R] P :=
    (vl.comp (_root_.exteriorPower.map r p)).compAlternatingMap (_root_.exteriorPower.ιMulti R r)
  have hgg' : _root_.exteriorPower.alternatingMapLinearEquiv g =
      _root_.exteriorPower.alternatingMapLinearEquiv g' := b.ext fun t => by
    simp only [b, _root_.exteriorPower.basis_apply, _root_.exteriorPower.ιMulti_family,
      _root_.exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    have h₁ : wF (b' t) = v (_root_.exteriorPower.map r p (b t)) := b'.constr_basis S _ t
    simp only [b, b', _root_.exteriorPower.basis_apply, _root_.exteriorPower.ιMulti_family] at h₁
    refine Eq.trans ?_ h₁
    exact congrArg (fun m => wF (_root_.exteriorPower.ιMulti S r m)) (funext fun j => hcb _)
  refine ⟨wF.comp (_root_.exteriorPower.map r σ), fun x => ?_, fun w hw => ?_⟩
  · let Ul : ⋀[R]^r M →+ P := ((wF.comp (_root_.exteriorPower.map r σ)).toAddMonoidHom).comp U
    have hsmul : ∀ (a : R) x, Ul (a • x) = φ a • Ul x := fun a x => by
      change (wF.comp (_root_.exteriorPower.map r σ)) (U (a • x)) = _
      rw [hU, _root_.map_smul]
      rfl
    let Ul' : ⋀[R]^r M →ₗ[R] P := { Ul with map_smul' := hsmul }
    suffices h : Ul' = vl from LinearMap.congr_fun h x
    refine _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun m => ?_)
    change wF (_root_.exteriorPower.map r σ (U (_root_.exteriorPower.ιMulti R r m))) =
      vl (_root_.exteriorPower.ιMulti R r m)
    have h₁ := LinearMap.congr_fun hgg' (_root_.exteriorPower.ιMulti R r (s ∘ m))
    simp only [_root_.exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at h₁
    rw [hUι, _root_.exteriorPower.map_apply_ιMulti]
    refine Eq.trans (congrArg (fun m' => wF (_root_.exteriorPower.ιMulti S r m'))
      (funext fun j => hσ (m j))) (h₁.trans ?_)
    change vl (_root_.exteriorPower.map r p (_root_.exteriorPower.ιMulti R r (s ∘ m))) = _
    rw [_root_.exteriorPower.map_apply_ιMulti]
    exact congrArg (fun m' => vl (_root_.exteriorPower.ιMulti R r m'))
      (funext fun j => LinearMap.congr_fun hps (m j))
  · have hwF : w.comp (_root_.exteriorPower.map r π) = wF := b'.ext fun t => by
      rw [LinearMap.comp_apply, hπb, hw]
      exact (b'.constr_basis S (fun t => v (_root_.exteriorPower.map r p (b t))) t).symm
    rw [← hwF, LinearMap.comp_assoc, ← _root_.exteriorPower.map_comp, hπσ,
      _root_.exteriorPower.map_id, LinearMap.comp_id]

end RingHom.IsBaseChangeMap
