/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.RationalWeights
import Canon.Lemmas.OblomkovRozansky.StrongTrivialisation
import Canon.Lemmas.MatrixFactorization.StrictMap
import Canon.OblomkovRozansky.ClosureInvariants
import Canon.OblomkovRozansky.FreeHilbertBundle
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Evaluation of the derived invariants at the unit of `B`

A tensor of invariant cochains on the space of the points `(b, ((X, Y, v), Y'))` with a vector of a
representation `U` of `B × T_sc` is determined by its values.  When `B` changes it by a character
`κ` it is the translate `(b, z) ↦ κ(b) (1 ⊗ b) g(z)` of its values `g` at `b = 1`, and the
differential of the tensor is then the total operator of the tensor product of the factorization
with the constant one of `U`, applied to `g`.

## Main definitions

* `OblomkovRozansky.sectionValue`: the values of a tensor of invariant cochains.
* `OblomkovRozansky.evaluateSection`: those at `b = 1`.
* `OblomkovRozansky.IsEquivariantSection`: the translates of their values at `b = 1`.

## Main results

* `OblomkovRozansky.exists_isEquivariantSection`: every cochain of the right weight is evaluated.
* `OblomkovRozansky.IsEquivariantSection.evaluateSection_differential`: the differentials agree.
-/

noncomputable section

open MatrixFactorization TensorProduct

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

/-! ### The element of the Borel subgroup of a point -/

/-- The point with `b = 1` over a restricted point. -/
def identityPoint (z : RestrictedPoint n) : (closureSpace n).Point :=
  ((1 : borelSubgroup n), z)

theorem comp_identityPoint_mem {a : ClosurePoint n → ℂ} (ha : a ∈ closureRing n) :
    (fun z => a (identityPoint z)) ∈ restrictedRing n := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨p, rfl⟩ | ⟨i, rfl⟩) | ⟨f, hf, rfl⟩
    · exact Subalgebra.algebraMap_mem _ (((1 : borelSubgroup n) : GL (Fin n) ℂ).val p.1 p.2)
    · exact Subalgebra.algebraMap_mem _ (((1 : borelSubgroup n) : GL (Fin n) ℂ).val i i)⁻¹
    · exact hf
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- Regular functions of the group are regular in the element of a point. -/
theorem comp_pointElement_mem {a : EquivGroup Unit n 1 → ℂ}
    (ha : a ∈ equivGroupRing unitFunctions n 1) :
    (fun z => a (pointElement z)) ∈ closureRing n := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨f, -, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
    · exact Subalgebra.algebraMap_mem _ (f ())
    · exact b_mem_closureRing p.2.1 p.2.2
    · exact bInv_mem_closureRing p.2
    · rcases hx with rfl | rfl | rfl | rfl <;> simp [pointElement, ← Pi.one_def]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem pointElement_smul (h : EquivGroup Unit n 1) (z : (closureSpace n).Point) :
    pointElement (h • z) = pointElement z * (((), h.2.1, 1) : EquivGroup Unit n 1)⁻¹ := by
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) (one_mul _).symm)
  obtain rfl : k = 0 := Subsingleton.elim _ _
  rfl

theorem moved_identityPoint (z : RestrictedPoint n) : moved (identityPoint z) = z.triple := by
  show pointElement (identityPoint z) • z.triple = z.triple
  rw [show pointElement (identityPoint z) = (1 : EquivGroup Unit n 1) from rfl, one_smul]

theorem comap_forgetElement_apply {W : Type*} [AddCommGroup W] [Module ℂ W]
    (g : Finset (Root n 1) → (restrictedSpace n).Point → W) (T : Finset (Root n 1))
    (z : (closureSpace n).Point) : (forgetElement n).comap g T z = g T z.point := by
  conv_lhs => rw [show T = T.map (Root.mapCopy (forgetElement n).copies) from by
    ext a
    simp only [Finset.mem_map]
    exact ⟨fun h => ⟨a, h, Root.ext rfl rfl rfl⟩, fun ⟨b, hb, e⟩ => by
      rwa [← e, show Root.mapCopy (forgetElement n).copies b = b from Root.ext rfl rfl rfl]⟩]
  rw [BorelSpace.Morphism.comap, Forms.comap_apply_map]
  rfl

/-! ### Coordinates -/

variable {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

variable (U) in
/-- A coordinate of a tensor with a vector of `U`. -/
def tensorCoord (W : Type*) [AddCommGroup W] [Module ℂ W] (i : Fin (Module.finrank ℂ U)) :
    W ⊗[ℂ] U →ₗ[ℂ] W :=
  Finsupp.lapply i ∘ₗ (equivFinsuppOfBasisRight (Module.finBasis ℂ U)).toLinearMap

theorem tensorCoord_tmul {W : Type*} [AddCommGroup W] [Module ℂ W]
    (i : Fin (Module.finrank ℂ U)) (w : W) (u : U) :
    tensorCoord U W i (w ⊗ₜ u) = (Module.finBasis ℂ U).coord i u • w :=
  equivFinsuppOfBasisRight_apply_tmul_apply _ w u i

theorem sum_tensorCoord_tmul {W : Type*} [AddCommGroup W] [Module ℂ W] (p : W ⊗[ℂ] U) :
    ∑ i, tensorCoord U W i p ⊗ₜ[ℂ] Module.finBasis ℂ U i = p := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul w u =>
    simp only [tensorCoord_tmul, smul_tmul, ← tmul_sum]
    exact congrArg (w ⊗ₜ[ℂ] ·) ((Module.finBasis ℂ U).sum_repr u)
  | add p q hp hq => simp only [map_add, add_tmul, Finset.sum_add_distrib, hp, hq]

theorem tensorCoord_map {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] (L : W →ₗ[ℂ] W') (i : Fin (Module.finrank ℂ U)) (p : W ⊗[ℂ] U) :
    tensorCoord U W' i (TensorProduct.map L LinearMap.id p) = L (tensorCoord U W i p) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul w u => simp [tensorCoord_tmul]
  | add p q hp hq => simp [hp, hq]

/-! ### Values -/

variable {θ : Representation ℂ (EquivGroup Unit n 1) U} (hθ : IsRationalRep unitFunctions θ)
  (P : MixedFactorization (restrictedSpace n) fun _ => 0)

omit [FiniteDimensional ℂ U] in
/-- The values of an invariant cochain, in the space of the factorization. -/
def sectionFun : invariantSections P →ₗ[ℂ]
    Finset (Root n 1) → (closureSpace n).Point → P.carrier :=
  (invariantSections P).subtype

theorem sectionFun_injective : Function.Injective (sectionFun P) :=
  (invariantSections P).injective_subtype

theorem sectionFun_regular (m : invariantSections P) (T : Finset (Root n 1)) :
    sectionFun P m T ∈ regularMaps (closureSpace n).ring P.carrier :=
  m.2.1 T

theorem sectionFun_smul (f : functions n) (m : invariantSections P) (T : Finset (Root n 1))
    (z : (closureSpace n).Point) :
    sectionFun P (f • m) T z = (f : FreeTriple n → ℂ) (moved z) • sectionFun P m T z :=
  rfl

theorem sectionFun_rep (h : EquivGroup Unit n 1) (m : invariantSections P)
    (T : Finset (Root n 1)) (z : (closureSpace n).Point) :
    sectionFun P (invariantSectionsRep P h m) T z =
      (monomialWeight Unit T (scalingStrong n h) : ℂ) •
        P.rep (scalingPart n h) (sectionFun P m T (actPoint (h, z))) :=
  rfl

theorem sectionFun_torus (t : Fin 1 → Fin n → ℂˣ) (m : invariantSections P)
    (T : Finset (Root n 1)) (z : (closureSpace n).Point) :
    (monomialWeight Unit T ((), t, 1) : ℂ) • P.rep (strongIncl Unit n 1 ((), t, 1))
        (sectionFun P m T ((strongIncl Unit n 1 ((), t, 1))⁻¹ • z)) = sectionFun P m T z :=
  congrFun (congrFun (m.2.2 t) T) z

theorem sectionFun_differential (m : invariantSections P) :
    sectionFun P ((invariantComplex P).differential m) =
      (closureSpace n).totalOp ((forgetElement n).pullRep P.rep) P.sign
        ((forgetElement n).comap P.diff) (sectionFun P m) :=
  rfl

theorem sectionFun_sign (m : invariantSections P) :
    sectionFun P ((invariantComplex P).sign m) = Forms.totalSign P.sign (sectionFun P m) :=
  rfl

variable (U) in
/-- The values of a tensor of invariant cochains with a vector. -/
def sectionValue : invariantSections P ⊗[ℂ] U →ₗ[ℂ]
    Finset (Root n 1) → (closureSpace n).Point → P.carrier ⊗[ℂ] U :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun m u T z => sectionFun P m T z ⊗ₜ u)
    (fun m m' u => funext fun _ => funext fun _ => by rw [map_add]; exact add_tmul _ _ _)
    (fun c m u => funext fun _ => funext fun _ => by rw [map_smul]; exact (smul_tmul' _ _ _).symm)
    (fun _ _ _ => funext fun _ => funext fun _ => tmul_add _ _ _)
    fun _ _ _ => funext fun _ => funext fun _ => tmul_smul _ _ _

omit [FiniteDimensional ℂ U] in
theorem sectionValue_tmul (m : invariantSections P) (u : U) (T : Finset (Root n 1))
    (z : (closureSpace n).Point) :
    sectionValue U P (m ⊗ₜ u) T z = sectionFun P m T z ⊗ₜ u :=
  rfl

theorem tensorCoord_sectionValue (i : Fin (Module.finrank ℂ U))
    (p : invariantSections P ⊗[ℂ] U) (T : Finset (Root n 1)) (z : (closureSpace n).Point) :
    tensorCoord U P.carrier i (sectionValue U P p T z) =
      sectionFun P (tensorCoord U (invariantSections P) i p) T z := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul m u => simp [sectionValue_tmul, tensorCoord_tmul]
  | add p q hp hq => simp [hp, hq]

theorem sectionValue_injective : Function.Injective (sectionValue U P) :=
  (injective_iff_map_eq_zero _).2 fun p hp => by
    have h : ∀ i, tensorCoord U (invariantSections P) i p = 0 := fun i =>
      sectionFun_injective P <| funext fun T => funext fun z => by
        rw [← tensorCoord_sectionValue, hp, map_zero]; simp
    rw [← sum_tensorCoord_tmul p]
    simp [h]

omit [FiniteDimensional ℂ U] in
theorem sectionValue_smul (f : functions n) (p : invariantSections P ⊗[ℂ] U)
    (T : Finset (Root n 1)) (z : (closureSpace n).Point) :
    sectionValue U P (f • p) T z = (f : FreeTriple n → ℂ) (moved z) • sectionValue U P p T z := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul m u =>
    rw [TensorProduct.smul_tmul', sectionValue_tmul, sectionValue_tmul, sectionFun_smul,
      TensorProduct.smul_tmul']
  | add p q hp hq =>
    rw [smul_add, map_add, map_add]
    exact (congrArg₂ (· + ·) hp hq).trans (smul_add _ _ _).symm

omit [FiniteDimensional ℂ U] in
theorem sectionValue_rep (h : EquivGroup Unit n 1) (p : invariantSections P ⊗[ℂ] U)
    (T : Finset (Root n 1)) (z : (closureSpace n).Point) :
    sectionValue U P ((invariantSectionsRep P).tprod θ h p) T z =
      (monomialWeight Unit T (scalingStrong n h) : ℂ) •
        TensorProduct.map (P.rep (scalingPart n h)) (θ h)
          (sectionValue U P p T (actPoint (h, z))) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul m u =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul, sectionValue_tmul, sectionValue_tmul,
      TensorProduct.map_tmul, TensorProduct.smul_tmul']
    rw [sectionFun_rep]
  | add p q hp hq => simp only [map_add, Pi.add_apply, smul_add, hp, hq]

omit [FiniteDimensional ℂ U] in
/-- The invariance under the diagonal torus. -/
theorem sectionValue_torus (t : Fin 1 → Fin n → ℂˣ) (p : invariantSections P ⊗[ℂ] U)
    (T : Finset (Root n 1)) (z : (closureSpace n).Point) :
    (monomialWeight Unit T ((), t, 1) : ℂ) •
        TensorProduct.map (P.rep (strongIncl Unit n 1 ((), t, 1))) LinearMap.id
          (sectionValue U P p T ((strongIncl Unit n 1 ((), t, 1))⁻¹ • z)) =
      sectionValue U P p T z := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul m u =>
    rw [sectionValue_tmul, sectionValue_tmul, TensorProduct.map_tmul, TensorProduct.smul_tmul']
    exact congrArg (· ⊗ₜ[ℂ] u) (sectionFun_torus P t m T z)
  | add p q hp hq => simp only [map_add, Pi.add_apply, smul_add, hp, hq]

/-- The values at `b = 1`. -/
def evaluateSection : invariantSections P ⊗[ℂ] U →ₗ[ℂ]
    Finset (Root n 1) → (restrictedSpace n).Point → P.carrier ⊗[ℂ] U where
  toFun p T z := sectionValue U P p T (identityPoint z)
  map_add' p q := by simp only [map_add]; rfl
  map_smul' c p := by simp only [map_smul]; rfl

omit [FiniteDimensional ℂ U] in
theorem evaluateSection_apply (p : invariantSections P ⊗[ℂ] U) (T : Finset (Root n 1))
    (z : (restrictedSpace n).Point) :
    evaluateSection P p T z = sectionValue U P p T (identityPoint z) :=
  rfl

omit [FiniteDimensional ℂ U] in
theorem evaluateSection_mem (p : invariantSections P ⊗[ℂ] U) :
    evaluateSection P p ∈ (restrictedSpace n).cochains (P.carrier ⊗[ℂ] U) := by
  induction p using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul m u =>
    exact fun T => linearMap_comp_mem_regularMaps ((TensorProduct.mk ℂ P.carrier U).flip u)
      (comp_mem_regularMaps (R' := restrictedRing n) identityPoint (fun _ => comp_identityPoint_mem)
        (sectionFun_regular P m T))
  | add p q hp hq => rw [map_add]; exact add_mem hp hq

omit [FiniteDimensional ℂ U] in
theorem evaluateSection_smul (f : functions n) (p : invariantSections P ⊗[ℂ] U) :
    evaluateSection P (f • p) = (restrictedSpace n).potentialMul
      (fun z => (f : FreeTriple n → ℂ) z.triple) (evaluateSection P p) := by
  funext T z
  rw [evaluateSection_apply, sectionValue_smul, moved_identityPoint]
  rfl

omit [FiniteDimensional ℂ U] in
/-- Evaluation commutes with the torus. -/
theorem evaluateSection_rep (s : ScaledTorus n 1) (p : invariantSections P ⊗[ℂ] U) :
    evaluateSection P ((invariantSectionsRep P).tprod θ (torusIncl Unit n 1 s) p) =
      formsAction (restrictedSpace n) (P.rep.tprod θ) s (evaluateSection P p) := by
  obtain ⟨t, l⟩ := s
  set h : EquivGroup Unit n 1 := torusIncl Unit n 1 (t, l) with hh
  funext T z
  set e : EquivGroup Unit n 1 := strongIncl Unit n 1 ((), t, 1) with he
  have hs : h = scalingPart n h * e :=
    Prod.ext rfl (Prod.ext (funext fun _ => (one_mul _).symm) (mul_one _).symm)
  have hpt : e⁻¹ • actPoint (h, identityPoint z) = identityPoint (h⁻¹ • z) := by
    refine ClosurePoint.ext ?_ ?_
    · show (borelDiag (t 0))⁻¹ * ((1 : borelSubgroup n) * ((1 : borelSubgroup n)⁻¹)⁻¹) *
        ((borelDiag (t 0))⁻¹)⁻¹ = 1
      simp
    · show e⁻¹ • (scalingPart n h)⁻¹ • z = h⁻¹ • z
      rw [← mul_smul, ← mul_inv_rev, ← hs]
  rw [evaluateSection_apply, sectionValue_rep, ← sectionValue_torus P t p T (actPoint _), ← he,
    map_smul, smul_smul, hpt, formsAction_apply]
  show _ = (monomialWeight Unit T _ : ℂ) • TensorProduct.map (P.rep h) (θ h)
    (evaluateSection P p T (h⁻¹ • z))
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, ← Units.val_mul,
    ← map_mul (monomialWeight Unit T), evaluateSection_apply]
  congr 3
  · exact Prod.ext rfl (Prod.ext (one_mul _) (mul_one _))
  · conv_rhs => rw [hs, map_mul]
    rfl

omit [FiniteDimensional ℂ U] in
theorem evaluateSection_sign (p : invariantSections P ⊗[ℂ] U) :
    evaluateSection P (((invariantComplex P).tensorRep θ hθ).sign p) =
      Forms.totalSign (TensorProduct.map P.sign LinearMap.id) (evaluateSection P p) := by
  induction p using TensorProduct.induction_on with
  | zero =>
    erw [map_zero]
    funext T z
    simp [Forms.totalSign]
  | tmul m u =>
    funext T z
    show sectionFun P ((invariantComplex P).sign m) T (identityPoint z) ⊗ₜ[ℂ] u = _
    rw [sectionFun_sign, Forms.totalSign, ← smul_tmul']
    rfl
  | add p q hp hq =>
    erw [map_add, map_add, map_add, hp, hq]
    exact (Forms.totalSign_add _ _ _).symm

/-! ### Equivariant sections -/

/-- A tensor of sections with the values `κ(b) (1 ⊗ b) g(z)`, `g` its values at `b = 1`. -/
def IsEquivariantSection (θ : Representation ℂ (EquivGroup Unit n 1) U)
    (κ : EquivGroup Unit n 1 →* ℂˣ) (p : invariantSections P ⊗[ℂ] U) : Prop :=
  ∀ T z, sectionValue U P p T z = (κ (pointElement z) : ℂ) •
    TensorProduct.map LinearMap.id (θ (pointElement z)) (evaluateSection P p T z.point)

variable {P} {κ : EquivGroup Unit n 1 →* ℂˣ}

/-- `B` changes an equivariant section by the inverse character. -/
theorem IsEquivariantSection.rep_borel {p : invariantSections P ⊗[ℂ] U}
    (hp : IsEquivariantSection P θ κ p) (b : borelSubgroup n) :
    (invariantSectionsRep P).tprod θ (((), fun _ => b, 1) : EquivGroup Unit n 1) p =
      ((κ (((), fun _ => b, 1) : EquivGroup Unit n 1))⁻¹ : ℂˣ).1 • p := by
  set h : EquivGroup Unit n 1 := ((), fun _ => b, 1)
  refine sectionValue_injective P (funext fun T => funext fun z => ?_)
  have hs : scalingPart n h = 1 := rfl
  have hpt : actPoint (h, z) = leftTranslate b⁻¹ z := by
    show leftTranslate b⁻¹ ((scalingPart n h)⁻¹ • z) = _
    rw [hs, inv_one, one_smul]
  have hpe : h⁻¹ * pointElement z = pointElement (leftTranslate b⁻¹ z) :=
    Prod.ext rfl (Prod.ext rfl (by simp [h, pointElement]))
  rw [sectionValue_rep, hpt, hs, show scalingStrong n h = 1 from rfl, map_one, Units.val_one,
    one_smul, hp T, map_smul, ← hpe, map_one, map_mul, map_mul, Units.val_mul, map_smul]
  simp only [Pi.smul_apply, hp T z, smul_smul, ← map_inv κ]
  congr 1
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ← Module.End.mul_eq_comp,
    ← Module.End.mul_eq_comp, one_mul, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  rfl

/-- A coordinate of the translates of the values at `b = 1`. -/
def translateCoord (θ : Representation ℂ (EquivGroup Unit n 1) U)
    (P : MixedFactorization (restrictedSpace n) fun _ => 0)
    (κ : EquivGroup Unit n 1 →* ℂˣ) (i : Fin (Module.finrank ℂ U))
    (z : (closureSpace n).Point) : P.carrier ⊗[ℂ] U →ₗ[ℂ] P.carrier :=
  (κ (pointElement z) : ℂ) •
    (tensorCoord U P.carrier i ∘ₗ TensorProduct.map LinearMap.id (θ (pointElement z)))

theorem translateCoord_apply (i : Fin (Module.finrank ℂ U)) (z : (closureSpace n).Point)
    (w : P.carrier ⊗[ℂ] U) :
    translateCoord θ P κ i z w = (κ (pointElement z) : ℂ) •
      tensorCoord U P.carrier i (TensorProduct.map LinearMap.id (θ (pointElement z)) w) :=
  rfl

include hθ in
theorem translateCoord_regular
    (hκ : (fun h => (κ h : ℂ)) ∈ equivGroupRing unitFunctions n 1)
    (i : Fin (Module.finrank ℂ U)) (w : P.carrier ⊗[ℂ] U) :
    (fun z => translateCoord θ P κ i z w) ∈ regularMaps (closureSpace n).ring P.carrier := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | tmul w u =>
    exact smul_mem_regularMaps (comp_pointElement_mem hκ) (linearMap_comp_mem_regularMaps
      (tensorCoord U P.carrier i ∘ₗ TensorProduct.mk ℂ P.carrier U w)
      (comp_mem_regularMaps (R' := closureRing n) pointElement (fun _ => comp_pointElement_mem)
        (hθ u)))
  | add v w hv hw => simp only [map_add]; exact add_mem hv hw

/-- The coordinates commute with the root subgroups. -/
theorem translateCoord_root (hroot : ∀ (a : Root n 1) t, κ (rootSubgroup a t) = 1)
    (i : Fin (Module.finrank ℂ U)) (a : Root n 1) (t : ℂ) (z : (closureSpace n).Point)
    (w : P.carrier ⊗[ℂ] U) :
    translateCoord θ P κ i (rootSubgroup (G := Unit) a t • z)
        (P.rep.tprod θ (rootSubgroup a t) w) =
      P.rep (rootSubgroup a t) (translateCoord θ P κ i z w) := by
  rw [translateCoord_apply, translateCoord_apply, pointElement_smul,
    show (((), (rootSubgroup (G := Unit) a t).2.1, 1) : EquivGroup Unit n 1) = rootSubgroup a t
      from rfl, map_mul, map_mul, map_inv κ, hroot, inv_one, mul_one, map_smul]
  congr 1
  rw [← tensorCoord_map, Representation.tprod_apply]
  refine congrArg _ (LinearMap.congr_fun
    (f := TensorProduct.map LinearMap.id (θ (pointElement z) * θ (rootSubgroup a t)⁻¹) ∘ₗ
      TensorProduct.map (P.rep (rootSubgroup a t)) (θ (rootSubgroup a t)))
    (g := TensorProduct.map (P.rep (rootSubgroup a t)) LinearMap.id ∘ₗ
      TensorProduct.map LinearMap.id (θ (pointElement z)))
    (TensorProduct.ext' fun v u => ?_) w)
  simp

include hθ in
/-- **Every cochain of the inverse weight is the evaluation of an equivariant section.** -/
theorem exists_isEquivariantSection
    (hκ : (fun h => (κ h : ℂ)) ∈ equivGroupRing unitFunctions n 1)
    {g : Finset (Root n 1) → (restrictedSpace n).Point → P.carrier ⊗[ℂ] U}
    (hg : g ∈ (restrictedSpace n).cochains (P.carrier ⊗[ℂ] U))
    (hgt : ∀ t, formsAction (restrictedSpace n) (P.rep.tprod θ) (t, 1) g =
      ((κ (strongIncl Unit n 1 ((), t, 1)))⁻¹ : ℂˣ).1 • g) :
    ∃ p, IsEquivariantSection P θ κ p ∧ evaluateSection P p = g := by
  let v : Finset (Root n 1) → (closureSpace n).Point → P.carrier ⊗[ℂ] U := fun T z =>
    (κ (pointElement z) : ℂ) •
      TensorProduct.map LinearMap.id (θ (pointElement z)) (g T z.point)
  let m : Fin (Module.finrank ℂ U) → invariantSections P := fun i =>
    ⟨fun T z => tensorCoord U P.carrier i (v T z), fun T => by
      simp only [v, map_smul]
      exact BorelSpace.apply_mem_regularMaps (L := translateCoord θ P κ i)
        (translateCoord_regular hθ hκ i)
        (comp_mem_regularMaps (R' := closureRing n) ClosurePoint.point
          (fun _ => point_mem_closureRing) (hg T)),
    fun t => funext fun T => funext fun z => by
      set e : EquivGroup Unit n 1 := strongIncl Unit n 1 ((), t, 1)
      show (monomialWeight Unit T ((), t, 1) : ℂ) •
          P.rep e (tensorCoord U P.carrier i (v T (e⁻¹ • z))) = tensorCoord U P.carrier i (v T z)
      rw [← tensorCoord_map, ← map_smul]
      congr 1
      have hge := congrFun (congrFun (hgt t) T) z.point
      rw [formsAction_apply] at hge
      change (monomialWeight Unit T ((), t, 1) : ℂ) •
          TensorProduct.map (P.rep e) (θ e) (g T (e⁻¹ • z.point)) =
        ((κ e)⁻¹ : ℂˣ).1 • g T z.point at hge
      have hpe : pointElement (e⁻¹ • z) = pointElement z * e := by
        rw [pointElement_smul]
        exact congrArg _ (Prod.ext rfl (Prod.ext (funext fun k => by simp [e])
          (by simp [e, strongIncl])))
      simp only [v, hpe]
      calc _ = ((κ (pointElement z) : ℂ) * κ e) •
            TensorProduct.map LinearMap.id (θ (pointElement z))
              ((monomialWeight Unit T ((), t, 1) : ℂ) •
                TensorProduct.map (P.rep e) (θ e) (g T (e⁻¹ • z.point))) := by
            rw [show (e⁻¹ • z).point = e⁻¹ • z.point from rfl, map_smul, map_smul, map_mul,
              Units.val_mul, smul_smul, smul_smul, mul_comm]
            congr 1
            rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ← LinearMap.comp_apply,
              ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.id_comp, LinearMap.comp_id,
              map_mul]
            rfl
        _ = _ := by
            rw [hge, map_smul, smul_smul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
              mul_one]⟩
  have hval : sectionValue U P (∑ i, m i ⊗ₜ[ℂ] Module.finBasis ℂ U i) = v := by
    funext T z
    rw [map_sum, Finset.sum_apply, Finset.sum_apply]
    exact sum_tensorCoord_tmul _
  have hev : evaluateSection P (∑ i, m i ⊗ₜ[ℂ] Module.finBasis ℂ U i) = g := funext fun T =>
    funext fun z => by
      rw [evaluateSection_apply, hval]
      show (κ (pointElement (identityPoint z)) : ℂ) • _ = _
      rw [show pointElement (identityPoint z) = (1 : EquivGroup Unit n 1) from rfl, map_one,
        Units.val_one, one_smul, map_one]
      exact LinearMap.congr_fun TensorProduct.map_id _
  exact ⟨_, fun T z => by rw [hval, hev], hev⟩

theorem translateCoord_map (i : Fin (Module.finrank ℂ U)) (z : (closureSpace n).Point)
    (L : P.carrier →ₗ[ℂ] P.carrier) (w : P.carrier ⊗[ℂ] U) :
    translateCoord θ P κ i z (TensorProduct.map L LinearMap.id w) =
      L (translateCoord θ P κ i z w) := by
  rw [translateCoord_apply, translateCoord_apply, map_smul, ← tensorCoord_map]
  exact congrArg _ (congrArg _ (LinearMap.congr_fun
    (f := TensorProduct.map LinearMap.id (θ (pointElement z)) ∘ₗ TensorProduct.map L LinearMap.id)
    (g := TensorProduct.map L LinearMap.id ∘ₗ TensorProduct.map LinearMap.id (θ (pointElement z)))
    (TensorProduct.ext' fun _ _ => rfl) w))

include hθ in
/-- The coordinates commute with the total operators. -/
theorem total_applyMap_translateCoord
    (hroot : ∀ (a : Root n 1) t, κ (rootSubgroup a t) = 1) (i : Fin (Module.finrank ℂ U))
    {g : Finset (Root n 1) → (restrictedSpace n).Point → P.carrier ⊗[ℂ] U}
    (hg : g ∈ (restrictedSpace n).cochains (P.carrier ⊗[ℂ] U)) :
    (closureSpace n).totalOp ((forgetElement n).pullRep P.rep) P.sign
        ((forgetElement n).comap P.diff)
        (Forms.applyMap (translateCoord θ P κ i) ((forgetElement n).comap g)) =
      Forms.applyMap (translateCoord θ P κ i) ((forgetElement n).comap
        ((restrictedSpace n).totalOp (P.rep.tprod θ) (TensorProduct.map P.sign LinearMap.id)
          ((restrictedSpace n).leftField U P.diff) g)) := by
  set σ : P.carrier ⊗[ℂ] U →ₗ[ℂ] P.carrier ⊗[ℂ] U := TensorProduct.map P.sign LinearMap.id with hσ
  set d := (restrictedSpace n).leftField U P.diff with hd
  set C := translateCoord θ P κ i with hC
  have hρ := BorelSpace.isRationalRep_tprod P.rational hθ
  have hcp : ∀ (k : ℕ) T z w, C z ((conjParity σ σ ^ k) (d T z.point) w) =
      (conjParity P.sign P.sign ^ k) (P.diff T z.point) (C z w) := by
    intro k T z
    induction k with
    | zero => intro w; exact translateCoord_map i z (P.diff T z.point) w
    | succ k ih =>
      intro w
      simp only [pow_succ', Module.End.mul_apply]
      show C z (σ ((conjParity σ σ ^ k) (d T z.point) (σ w))) =
        P.sign ((conjParity P.sign P.sign ^ k) (P.diff T z.point) (P.sign (C z w)))
      rw [hσ, hC, translateCoord_map, ← hC, ← hσ, ih, hC, hσ, translateCoord_map]
  rw [← (forgetElement n).comap_totalOp hρ σ d hg]
  funext T z
  show (closureSpace n).ceOn _ Finset.univ _ T z + (closureSpace n).act _ _ _ _ T z =
    C z ((closureSpace n).ceOn _ Finset.univ _ T z + (closureSpace n).act _ _ _ _ T z)
  rw [map_add]
  congr 1
  · exact congrFun (congrFun (BorelSpace.ceOn_applyMap
      (ρ := (forgetElement n).pullRep (P.rep.tprod θ)) (ρ' := (forgetElement n).pullRep P.rep)
      ((forgetElement n).isRationalRep_pullRep hρ) (L := C)
      (fun a t z w => translateCoord_root hroot i a t z w) Finset.univ
      ((forgetElement n).comap_mem_cochains hg)) T) z
  · simp only [BorelSpace.act, Forms.mul, map_sum, map_smul, Forms.applyMap, LinearMap.id_coe,
      id_eq, comap_forgetElement_apply, hcp]

/-- **The differential of an equivariant section is the total operator of its values.** -/
theorem IsEquivariantSection.evaluateSection_differential {p : invariantSections P ⊗[ℂ] U}
    (hp : IsEquivariantSection P θ κ p)
    (hroot : ∀ (a : Root n 1) t, κ (rootSubgroup a t) = 1) :
    evaluateSection P (((invariantComplex P).tensorRep θ hθ).differential p) =
      (restrictedSpace n).totalOp (P.rep.tprod θ) (TensorProduct.map P.sign LinearMap.id)
        ((restrictedSpace n).leftField U P.diff) (evaluateSection P p) := by
  set g := evaluateSection P p with hgdef
  have hm : ∀ i, sectionFun P (tensorCoord U (invariantSections P) i p) =
      Forms.applyMap (translateCoord θ P κ i) ((forgetElement n).comap g) := fun i =>
    funext fun T => funext fun z => by
      rw [← tensorCoord_sectionValue, hp, map_smul, Forms.applyMap, comap_forgetElement_apply]
      rfl
  funext T z
  conv_lhs => rw [← sum_tensorCoord_tmul p]
  refine (congrFun (congrFun (congrArg (evaluateSection P)
    (map_sum ((invariantComplex P).tensorRep θ hθ).differential _ _)) T) z).trans ?_
  erw [map_sum]
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_tensorCoord_tmul _)
  show sectionFun P ((invariantComplex P).differential (tensorCoord U (invariantSections P) i p))
      T (identityPoint z) ⊗ₜ[ℂ] Module.finBasis ℂ U i = _
  rw [sectionFun_differential, hm, total_applyMap_translateCoord hθ hroot i (evaluateSection_mem P p),
    ← hgdef,
    Forms.applyMap, comap_forgetElement_apply]
  congr 1
  show (κ (pointElement (identityPoint z)) : ℂ) • tensorCoord U P.carrier i
    (TensorProduct.map LinearMap.id (θ (pointElement (identityPoint z))) _) = _
  rw [show pointElement (identityPoint z) = (1 : EquivGroup Unit n 1) from rfl, map_one, map_one,
    Units.val_one, one_smul]
  exact congrArg _ (LinearMap.congr_fun TensorProduct.map_id _)

omit [FiniteDimensional ℂ U] in
/-- The total operator of the tensor product with a constant factorization. -/
theorem tensorObj_constantObj_total
    (g : Finset (Root n 1) → (restrictedSpace n).Point → P.carrier ⊗[ℂ] U) :
    (EquivariantFactorization.tensorObj P
        (EquivariantFactorization.constantObj _ θ hθ)).total g =
      (restrictedSpace n).totalOp (P.rep.tprod θ) (TensorProduct.map P.sign LinearMap.id)
        ((restrictedSpace n).leftField U P.diff) g := by
  have h : (EquivariantFactorization.tensorDiff P
      (EquivariantFactorization.constantObj (restrictedSpace n) θ hθ) :
        (restrictedSpace n).Field (P.carrier ⊗[ℂ] U) (P.carrier ⊗[ℂ] U)) =
      (restrictedSpace n).leftField U P.diff := by
    funext T z
    refine TensorProduct.ext' fun w (u : U) => ?_
    show P.diff T z w ⊗ₜ[ℂ] u + TensorProduct.map (P.sign ^ ((1 : ℤ) + T.card).natAbs)
      (0 : U →ₗ[ℂ] U) (w ⊗ₜ[ℂ] u) = P.diff T z w ⊗ₜ[ℂ] u
    simp
  rw [← h]
  rfl

end OblomkovRozansky
