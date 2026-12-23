/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FactorisationCech
import Canon.Lemmas.OblomkovRozansky.RootForms
import Canon.MatrixFactorization.Equivariant.Group

/-!
# The roots as derivations of the regular functions

The translations make the regular functions of a space a rational representation. The operators
of the roots on it are locally nilpotent derivations with the relations of the roots, they have
the weights of the roots, and they kill the functions fixed by the root subgroups.

## Main definitions

* `MatrixFactorization.BorelSpace.ringRep`: the translations of the regular functions.
* `MatrixFactorization.BorelSpace.rootDerivation`: the derivation of a root.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ : ℕ}

/-- The character by which the torus changes the operator of a root. -/
def rootScale (a : Root n ℓ) : ScaledTorus n ℓ →* ℂˣ where
  toFun s := s.1 a.copy a.col * (s.1 a.copy a.row)⁻¹
  map_one' := by simp
  map_mul' s s' := by
    simp only [Prod.fst_mul, Pi.mul_apply, mul_inv]
    exact mul_mul_mul_comm _ _ _ _

namespace BorelSpace

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} (S : BorelSpace G R₀ n ℓ)

/-- The regular functions form a ring; declared directly to shorten the search for it. -/
instance instCommRingRing : CommRing S.ring :=
  Subalgebra.toCommRing S.ring

/-- The additive group of the regular functions. -/
instance instAddCommGroupRing : AddCommGroup S.ring :=
  (Subalgebra.toCommRing S.ring).toRing.toAddCommGroup

/-- The translate of a regular function. -/
def translate (h : EquivGroup G n ℓ) (a : S.ring) : S.ring :=
  ⟨fun z => (a : S.Point → ℂ) (h⁻¹ • z),
    section_mem_of_mem_prodRing (S.regular_smul a.1 a.2) h⁻¹⟩

/-- The translations of the regular functions. -/
def ringRep : Representation ℂ (EquivGroup G n ℓ) S.ring where
  toFun h :=
    { toFun := S.translate h
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun a => Subtype.ext (funext fun z => by
    show (a : S.Point → ℂ) ((1 : EquivGroup G n ℓ)⁻¹ • z) = (a : S.Point → ℂ) z
    simp)
  map_mul' g h := LinearMap.ext fun a => Subtype.ext (funext fun z => by
    show (a : S.Point → ℂ) ((g * h)⁻¹ • z) = (a : S.Point → ℂ) (h⁻¹ • g⁻¹ • z)
    simp [SemigroupAction.mul_smul])

@[simp] theorem coe_ringRep (h : EquivGroup G n ℓ) (a : S.ring) (z : S.Point) :
    (S.ringRep h a : S.Point → ℂ) z = (a : S.Point → ℂ) (h⁻¹ • z) :=
  rfl

/-- Translations are multiplicative. -/
theorem ringRep_mul (h : EquivGroup G n ℓ) (a b : S.ring) :
    S.ringRep h (a * b) = S.ringRep h a * S.ringRep h b :=
  rfl

/-- The translations are a rational representation. -/
theorem isRationalRep_ringRep : IsRationalRep R₀ S.ringRep := fun a => by
  have h : (fun h z => (a : S.Point → ℂ) (h⁻¹ • z)) ∈
      regularMaps (equivGroupRing R₀ n ℓ) (S.Point → ℂ) :=
    comp_mem_regularMaps (fun h : EquivGroup G n ℓ => h⁻¹)
      (fun _ ha => inv_mem_equivGroupRing S.regular_inv ha)
      (curry_mem_regularMaps (S.regular_smul a.1 a.2))
  exact codRestrict_mem_regularMaps (U := Subalgebra.toSubmodule S.ring) h
    fun h => (S.ringRep h a).2

/-- The derivation of a root. -/
def rootDerivation (a : Root n ℓ) : Module.End ℂ S.ring :=
  rootOperator S.isRationalRep_ringRep a

/-- The derivation of a root is the infinitesimal action on functions. -/
theorem coe_rootDerivation (a : Root n ℓ) (f : S.ring) :
    (S.rootDerivation a f : S.Point → ℂ) =
      S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) a (f : S.Point → ℂ) :=
  ((curveDeriv_linearMap (Subalgebra.toSubmodule S.ring).subtype
    (rootCurve_mem S.isRationalRep_ringRep a f)).symm : _)

/-- The operators of the roots satisfy the Leibniz rule. -/
theorem rootDerivation_mul (a : Root n ℓ) (f g : S.ring) :
    S.rootDerivation a (f * g) = S.rootDerivation a f * g + f * S.rootDerivation a g := by
  refine Subtype.ext ?_
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, coe_rootDerivation]
  exact lie_bilinear (ρ'' := 1) isRationalRep_trivial isRationalRep_trivial (LinearMap.mul ℂ ℂ)
    (fun _ _ _ => rfl) a (regularMaps_complex.2 f.2) (regularMaps_complex.2 g.2)

/-- The derivations satisfy the relations of the roots. -/
theorem rootRelations_rootDerivation : RootRelations S.rootDerivation := fun a b => by
  refine LinearMap.ext fun f => Subtype.ext ?_
  have h := S.lie_lie_sub isRationalRep_trivial a b (regularMaps_complex.2 f.2)
  simp only [← coe_rootDerivation] at h
  simp only [compOperator, LinearMap.sub_apply, Module.End.mul_apply, Subalgebra.coe_sub, h]
  split_ifs <;> simp

/-- The derivation of a root has its weight for the torus. -/
theorem rootDerivation_torus (a : Root n ℓ) (s : ScaledTorus n ℓ) (f : S.ring) :
    S.rootDerivation a (S.ringRep (torusIncl G n ℓ s) f) =
      (rootScale a s : ℂ) • S.ringRep (torusIncl G n ℓ s) (S.rootDerivation a f) := by
  refine Subtype.ext (funext fun z => ?_)
  have h := congrFun (mapRep_lie (S := S) ((1 : G), s) (isRationalRep_trivial (R₀ := R₀)) a
    (regularMaps_complex.2 f.2)) z
  rw [Subalgebra.coe_smul, Pi.smul_apply, coe_ringRep, coe_rootDerivation, coe_rootDerivation,
    smul_eq_mul]
  rw [mapRep_apply, MonoidHom.one_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul] at h
  show _ = _ * S.lie _ a _ ((strongIncl G n ℓ ((1 : G), s))⁻¹ • z)
  rw [h, ← mul_assoc, ← Units.val_mul,
    show rootScale a s * (s.1 a.copy a.row * (s.1 a.copy a.col)⁻¹) = 1 by
      show s.1 a.copy a.col * (s.1 a.copy a.row)⁻¹ * (s.1 a.copy a.row * (s.1 a.copy a.col)⁻¹) = 1
      group,
    Units.val_one, one_mul]
  rfl

/-- The derivations kill the functions fixed by the root subgroups. -/
theorem rootDerivation_eq_zero (a : Root n ℓ) {f : S.ring}
    (hf : (f : S.Point → ℂ) ∈ S.rootInvariants) : S.rootDerivation a f = 0 := by
  refine Subtype.ext ?_
  rw [coe_rootDerivation]
  have e : (fun t => S.mapRep (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) (rootSubgroup a t)
      (f : S.Point → ℂ)) = fun _ => (f : S.Point → ℂ) := funext fun t => funext fun z => by
    show (f : S.Point → ℂ) ((rootSubgroup a t)⁻¹ • z) = _
    rw [rootSubgroup_inv]
    exact hf.2 a (-t) z
  rw [lie, e, curveDeriv_const]
  rfl

end BorelSpace

end MatrixFactorization
