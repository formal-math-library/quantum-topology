/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.FibrePush

/-!
# Deformation retractions that depend regularly on a point

The differential of an equivariant factorization, without corrections, is an operator at every point
of a space.  This file is about deformation retractions of such families of operators, without
regard to any group.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.BorelSpace.IsRetraction`: a deformation retraction at every point.

## Main results

* `MatrixFactorization.BorelSpace.IsRetraction.trans`: deformation retractions compose.
* `MatrixFactorization.BorelSpace.IsRetraction.fibre`: a retraction on a product acts on the regular
  maps from the second factor.
-/

noncomputable section

namespace MatrixFactorization.BorelSpace

variable {Z Y H H' H'' : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup H'] [Module ℂ H']
  [AddCommGroup H''] [Module ℂ H''] {R : Subalgebra ℂ (Z → ℂ)} {R' : Subalgebra ℂ (Y → ℂ)}

/-- Operators that depend regularly on a point take regular maps to regular maps. -/
theorem pointwise_mem_regularMaps {L : Z → H →ₗ[ℂ] H'}
    (hL : ∀ v, (fun z => L z v) ∈ regularMaps R H') {f : Z → H} (hf : f ∈ regularMaps R H) :
    (fun z => L z (f z)) ∈ regularMaps R H' :=
  regularMaps_induction (P := fun f => (fun z => L z (f z)) ∈ regularMaps R H') hf
    (fun _ ha v => by simpa using smul_mem_regularMaps ha (hL v))
    fun _ _ hf hg => by simpa [Pi.add_def] using add_mem hf hg

/-- A deformation retraction of a space with the differential `D` onto one with the differential
`D'`, which depends regularly on a point: `p` is the projection, `j` the inclusion and `h` the
homotopy. -/
structure IsRetraction (R : Subalgebra ℂ (Z → ℂ)) (D : Z → Module.End ℂ H)
    (D' : Z → Module.End ℂ H') (p : Z → H →ₗ[ℂ] H') (j : Z → H' →ₗ[ℂ] H)
    (h : Z → Module.End ℂ H) : Prop where
  proj_mem : ∀ v, (fun z => p z v) ∈ regularMaps R H'
  incl_mem : ∀ w, (fun z => j z w) ∈ regularMaps R H
  homotopy_mem : ∀ v, (fun z => h z v) ∈ regularMaps R H
  proj_incl : ∀ z w, p z (j z w) = w
  proj_diff : ∀ z v, p z (D z v) = D' z (p z v)
  incl_diff : ∀ z w, j z (D' z w) = D z (j z w)
  contract : ∀ z v, v - j z (p z v) = D z (h z v) + h z (D z v)

namespace IsRetraction

variable {D : Z → Module.End ℂ H} {D' : Z → Module.End ℂ H'} {D'' : Z → Module.End ℂ H''}
  {p : Z → H →ₗ[ℂ] H'} {j : Z → H' →ₗ[ℂ] H} {h : Z → Module.End ℂ H} {p' : Z → H' →ₗ[ℂ] H''}
  {j' : Z → H'' →ₗ[ℂ] H'} {h' : Z → Module.End ℂ H'} (r : IsRetraction R D D' p j h)

include r

theorem trans (r' : IsRetraction R D' D'' p' j' h') :
    IsRetraction R D D'' (fun z => p' z ∘ₗ p z) (fun z => j z ∘ₗ j' z)
      fun z => h z + j z ∘ₗ h' z ∘ₗ p z where
  proj_mem v := pointwise_mem_regularMaps r'.proj_mem (r.proj_mem v)
  incl_mem w := pointwise_mem_regularMaps r.incl_mem (r'.incl_mem w)
  homotopy_mem v := add_mem (r.homotopy_mem v) (pointwise_mem_regularMaps r.incl_mem
    (pointwise_mem_regularMaps r'.homotopy_mem (r.proj_mem v)))
  proj_incl z w := (congrArg (p' z) (r.proj_incl z _)).trans (r'.proj_incl z w)
  proj_diff z v := (congrArg (p' z) (r.proj_diff z v)).trans (r'.proj_diff z _)
  incl_diff z w := (congrArg (j z) (r'.incl_diff z w)).trans (r.incl_diff z _)
  contract z v := by
    have h₁ := r.contract z v
    have h₂ := congrArg (j z) (r'.contract z (p z v))
    simp only [map_sub, map_add, r.incl_diff] at h₂
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, r.proj_diff]
    rw [← sub_add_sub_cancel v (j z (p z v)), h₁, h₂]
    abel

/-- The differential of the retract is regular. -/
theorem diff_mem (hD : ∀ v, (fun z => D z v) ∈ regularMaps R H) (w : H') :
    (fun z => D' z w) ∈ regularMaps R H' := by
  have e : (fun z => D' z w) = fun z => p z (D z (j z w)) :=
    funext fun z => ((r.proj_diff z _).trans (congrArg (D' z) (r.proj_incl z w))).symm
  exact e ▸ pointwise_mem_regularMaps r.proj_mem (pointwise_mem_regularMaps hD (r.incl_mem w))

/-- The differential of the retract has the same square. -/
theorem diff_diff {φ : Z → ℂ} (hD : ∀ z v, D z (D z v) = φ z • v) (z : Z) (w : H') :
    D' z (D' z w) = φ z • w := by
  have e := congrArg (p z) (hD z (j z w))
  rwa [r.proj_diff, r.proj_diff, map_smul, r.proj_incl] at e

end IsRetraction

/-! ### Products -/

/-- An operator on a product acts on the regular maps from the second factor. -/
def fibreOperator {L : Z × Y → H →ₗ[ℂ] H'}
    (hL : ∀ v, (fun q => L q v) ∈ regularMaps (prodRing R R') H') (z : Z) :
    regularMaps R' H →ₗ[ℂ] regularMaps R' H' :=
  (LinearMap.pi fun y => L (z, y) ∘ₗ LinearMap.proj y).restrict fun _ hu =>
    pointwise_mem_regularMaps (fun v => section_vec_mem_regularMaps (hL v) z) hu

theorem fibreOperator_mem {L : Z × Y → H →ₗ[ℂ] H'}
    (hL : ∀ v, (fun q => L q v) ∈ regularMaps (prodRing R R') H') (u : regularMaps R' H) :
    (fun z => fibreOperator hL z u) ∈ regularMaps R (regularMaps R' H') :=
  codRestrict_mem_regularMaps (f := fun z => (fibreOperator hL z u).1)
    (curry_vec_mem_regularMaps (f := fun q : Z × Y => L q (u.1 q.2)) (pointwise_mem_regularMaps hL
      (comp_mem_regularMaps Prod.snd (fun _ => snd_mem_prodRing) u.2))) _

/-- A retraction on a product acts on the regular maps from the second factor. -/
theorem IsRetraction.fibre {D : Z × Y → Module.End ℂ H} {D' : Z × Y → Module.End ℂ H'}
    {p : Z × Y → H →ₗ[ℂ] H'} {j : Z × Y → H' →ₗ[ℂ] H} {h : Z × Y → Module.End ℂ H}
    (r : IsRetraction (prodRing R R') D D' p j h)
    (hD : ∀ v, (fun q => D q v) ∈ regularMaps (prodRing R R') H)
    (hD' : ∀ w, (fun q => D' q w) ∈ regularMaps (prodRing R R') H') :
    IsRetraction R (fibreOperator hD) (fibreOperator hD') (fibreOperator r.proj_mem)
      (fibreOperator r.incl_mem) (fibreOperator r.homotopy_mem) where
  proj_mem := fibreOperator_mem r.proj_mem
  incl_mem := fibreOperator_mem r.incl_mem
  homotopy_mem := fibreOperator_mem r.homotopy_mem
  proj_incl z w := Subtype.ext (funext fun y => r.proj_incl (z, y) (w.1 y))
  proj_diff z v := Subtype.ext (funext fun y => r.proj_diff (z, y) (v.1 y))
  incl_diff z w := Subtype.ext (funext fun y => r.incl_diff (z, y) (w.1 y))
  contract z v := Subtype.ext (funext fun y => r.contract (z, y) (v.1 y))

end MatrixFactorization.BorelSpace
