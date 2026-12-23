/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FactorisationBridge
import Canon.Lemmas.OblomkovRozansky.PushInvariants

/-!
# The invariant cochains of a pushed factorisation as a free module

An isomorphism with a factorisation on whose representation `G` acts trivially (a section of the
strongly acting group gives one, `StrongSection.trivialiseIso`) identifies the cochains that `G`
fixes with a free module over the invariant forms, compatibly with the torus, the parity and the
total operators. For a factorisation pushed along a projection, this is
the part of the cochains upstairs that `G` and the torus of the forgotten copy fix; when `G` acts
trivially upstairs, it is the part of the free module upstairs that this torus fixes, so
equivariant chain maps out of the latter restrict to chain maps out of the former.

## Main definitions

* `MatrixFactorization.EquivariantFactorization.freeCochains`: the free module of an isomorphic
  factorisation inside the cochains.
* `MatrixFactorization.BorelSpace.Morphism.invariantComap`: the pull back of invariant forms.
* `MatrixFactorization.BorelSpace.Projection.pushCochains`,
  `MatrixFactorization.BorelSpace.Projection.pushFree`.

## Main results

* `MatrixFactorization.EquivariantFactorization.mem_range_freeCochains_iff`.
* `MatrixFactorization.BorelSpace.Projection.mem_range_pushCochains_iff`.
* `MatrixFactorization.BorelSpace.Projection.isFixedPart_pushFree`, `pushFree_freeTotal`.
-/

noncomputable section

open TensorProduct

namespace MatrixFactorization

variable {n ℓ ℓ' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace EquivariantFactorization

open BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} {X Y : MixedFactorization S F}

/-- An isomorphism and its inverse act inversely on forms. -/
theorem act_inv_act_hom (e : X ≅ Y) (m : Finset (Root n ℓ) → S.Point → X.carrier) :
    S.act Y.sign X.sign e.inv.field (S.act X.sign Y.sign e.hom.field m) = m := by
  rw [← act_compField Y.sign_sign, ← comp_field, e.hom_inv_id, id_field, act_idField X.sign_sign]

variable (e : Y ≅ X)

/-- The free module of an isomorphic factorisation, as cochains. -/
def freeCochains : S.InvariantForms ⊗[ℂ] Y.carrier →ₗ[ℂ] formsIn (Root n ℓ) S.ring X.carrier where
  toFun x := ⟨S.act Y.sign X.sign e.hom.field (Y.toForms x),
    act_mem_cochains e.hom.homogeneous.regular (Y.toForms_mem_cochains x)⟩
  map_add' x y := Subtype.ext <| by
    simp only [map_add, Submodule.coe_add]
    exact act_add _ _ _
  map_smul' c x := Subtype.ext <| by
    simp only [map_smul, SetLike.val_smul, RingHom.id_apply]
    exact act_smul _ _ _

/-- The coefficients of an element of the free module. -/
theorem coe_freeCochains (x : S.InvariantForms ⊗[ℂ] Y.carrier) :
    (freeCochains e x : Finset (Root n ℓ) → S.Point → X.carrier) =
      S.act Y.sign X.sign e.hom.field (Y.toForms x) :=
  rfl

/-- The inclusion of the free module is injective. -/
theorem freeCochains_injective : Function.Injective (freeCochains e) := fun x y h =>
  tensorToForms_injective <| by
    have h' : S.act Y.sign X.sign e.hom.field (Y.toForms x) =
        S.act Y.sign X.sign e.hom.field (Y.toForms y) := congrArg Subtype.val h
    have := congrArg (S.act X.sign Y.sign e.inv.field) h'
    rwa [act_inv_act_hom, act_inv_act_hom] at this

/-- The inclusion of the free module is linear over the invariant forms. -/
theorem coe_freeCochains_smul (ω : S.InvariantForms) (x : S.InvariantForms ⊗[ℂ] Y.carrier) :
    (freeCochains e (ω • x) : Finset (Root n ℓ) → S.Point → X.carrier) =
      Forms.scalarMul ω.coeff (freeCochains e x).1 := by
  rw [coe_freeCochains, coe_freeCochains, toForms_smul,
    act_scalarMul Y.sign_sign e.hom.homogeneous.parity, Forms.parityTwist_zero]

/-- The inclusion of the free module commutes with the torus and the parity. -/
theorem freeCochains_freeAction (p : ScaledTorus n ℓ × ℤˣ)
    (x : S.InvariantForms ⊗[ℂ] Y.carrier) :
    freeCochains e (Y.freeAction p x) =
      S.signedFormsAction X.rep X.sign_sign X.sign_rep p (freeCochains e x) := by
  obtain ⟨s, u⟩ := p
  have h := Y.intertwinesUpTo_toCochains (s, u) x
  rw [MonoidHom.one_apply, Units.val_one, one_smul] at h
  have hs := fun m => act_formRep ((1 : G), s) Y.sign_sign e.hom.homogeneous m
  simp only [zpow_zero, one_smul] at hs
  refine Subtype.ext ?_
  rw [coe_freeCochains]
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [coe_signedFormsAction_one, coe_freeCochains, formsAction_eq_formRep, ← hs]
    refine congrArg _ ?_
    rw [signedAction_one_right] at h
    exact (congrArg Subtype.val h).symm
  · rw [coe_signedFormsAction_neg_one, coe_freeCochains,
      totalSign_act Y.sign_sign e.hom.homogeneous.parity, zpow_zero, one_smul,
      formsAction_eq_formRep, ← hs]
    refine congrArg _ ?_
    rw [signedAction_neg_one] at h
    exact (congrArg Subtype.val h).symm

variable (hY : Y.LeftTrivial)
include hY

/-- The free module is the part of the cochains that `G` fixes. -/
theorem mem_range_freeCochains_iff (m : formsIn (Root n ℓ) S.ring X.carrier) :
    m ∈ LinearMap.range (freeCochains e) ↔ ∀ g : G, S.formRep X.rep (g, 1, 1) m.1 = m.1 := by
  constructor
  · rintro ⟨x, rfl⟩ g
    have h := act_formRep ((g, 1, 1) : StrongGroup G n ℓ) Y.sign_sign e.hom.homogeneous
      (Y.toForms x)
    rw [((mem_invariantCochains_iff_formRep hY).1 (Y.toForms_mem x)).2 g, zpow_zero,
      one_smul] at h
    exact h.symm
  · intro hm
    have hmem : S.act X.sign Y.sign e.inv.field m.1 ∈ S.invariantCochains Y.carrier := by
      refine (mem_invariantCochains_iff_formRep hY).2
        ⟨act_mem_cochains e.inv.homogeneous.regular m.2, fun g => ?_⟩
      have h := act_formRep ((g, 1, 1) : StrongGroup G n ℓ) X.sign_sign e.inv.homogeneous m.1
      rw [hm g, zpow_zero, one_smul] at h
      exact h.symm
    obtain ⟨x, hx⟩ : S.act X.sign Y.sign e.inv.field m.1 ∈
        LinearMap.range (tensorToForms (Root n ℓ) S.leftInvariants Y.carrier) := by
      rwa [range_tensorToForms]
    exact ⟨x, Subtype.ext ((congrArg (S.act Y.sign X.sign e.hom.field) hx).trans
      (act_inv_act_hom e.symm m.1))⟩

/-- The inclusion of the free module commutes with the total operators. -/
theorem coe_freeCochains_freeTotal (x : S.InvariantForms ⊗[ℂ] Y.carrier) :
    (freeCochains e (freeTotal hY x) : Finset (Root n ℓ) → S.Point → X.carrier) =
      X.total (freeCochains e x).1 := by
  rw [coe_freeCochains, coe_freeCochains, toForms_freeTotal]
  exact e.hom.comm _ (Y.toForms_mem_cochains x)

end EquivariantFactorization

namespace BorelSpace

namespace Morphism

variable {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ} (φ : Morphism S' S)

/-- Invariant functions pull back to invariant functions. -/
theorem comp_mem_leftInvariants {a : S.Point → ℂ} (ha : a ∈ S.leftInvariants) :
    (fun z => a (φ.toFun z)) ∈ S'.leftInvariants := by
  refine ⟨φ.regular a ha.1, fun g z => ?_⟩
  show a (φ.toFun _) = a (φ.toFun z)
  rw [φ.map_smul]
  exact ha.2 g _

/-- The pull back of invariant forms, as a map of algebras. -/
def invariantComap : S.InvariantForms →ₐ[ℂ] S'.InvariantForms :=
  AlgHom.ofLinearMap
    { toFun := fun x => ScalarForms.mk (φ.comap x.coeff) <| Submodule.sum_mem _ fun U _ =>
        single_mem_formsIn _ (comp_mem_regularMaps φ.toFun
          (fun _ ha => φ.comp_mem_leftInvariants ha) (x.coeff_mem U))
      map_add' := fun x y => ScalarForms.ext <| by
        simp only [map_add, ScalarForms.coeff_mk]
        exact Forms.comap_add φ.toFun _ _
      map_smul' := fun c x => ScalarForms.ext <| by
        simp only [RingHom.id_apply]
        exact φ.comap_smul c _ }
    (ScalarForms.ext <| φ.comap_single_empty (1 : ℂ))
    fun x y => ScalarForms.ext <|
      Forms.comap_mul φ.toFun (Root.mapCopy_strictMono φ.copies) _ _ x.coeff y.coeff

/-- The coefficients of a pulled back invariant form. -/
@[simp]
theorem coeff_invariantComap (x : S.InvariantForms) :
    (φ.invariantComap x).coeff = φ.comap x.coeff :=
  rfl

/-- Pulling back invariant forms commutes with the parity. -/
theorem invariantComap_parity (x : S.InvariantForms) :
    φ.invariantComap (ScalarForms.parity x) = ScalarForms.parity (φ.invariantComap x) :=
  ScalarForms.ext <| φ.comap_totalSign LinearMap.id x.coeff

/-- Pulling back invariant forms commutes with the differential. -/
theorem invariantComap_invariantCe (x : S.InvariantForms) :
    φ.invariantComap (S.invariantCe x) = S'.invariantCe (φ.invariantComap x) := by
  refine ScalarForms.ext (Eq.symm ?_)
  have h := φ.ce_comap (isRationalRep_trivial (R₀ := R₀))
    (mem_cochains_of_mem_invariantCochains x.coeff_mem)
  rw [show φ.pullRep (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) = 1 from
    MonoidHom.one_comp _] at h
  exact h

/-- The potential pulls back to the potential. -/
theorem invariantComap_invariantPotential {F : S.Point → ℂ} (hF : F ∈ S.leftInvariants) :
    φ.invariantComap (EquivariantFactorization.invariantPotential hF) =
      EquivariantFactorization.invariantPotential (φ.comp_mem_leftInvariants hF) :=
  ScalarForms.ext <| by
    simp only [EquivariantFactorization.invariantPotential, coeff_invariantComap,
      ScalarForms.coeff_mk, comap, Forms.comap_single, Finset.map_empty]

end Morphism

namespace Projection

variable {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (P : Projection S' S)

/-- Pull back of invariant forms commutes with the actions. -/
theorem invariantComap_invariantAction (p : ScaledTorus n ℓ × ℤˣ) (x : S.InvariantForms) :
    P.toMorphism.invariantComap (S.invariantAction p x) =
      S'.invariantAction ((extendTorus n P.copy).prodMap (MonoidHom.id ℤˣ) p)
        (P.toMorphism.invariantComap x) := by
  obtain ⟨s, u⟩ := p
  refine ScalarForms.ext ?_
  rcases Int.units_eq_one_or u with rfl | rfl
  · refine Eq.trans ?_
      (congrArg _ (invariantAction_one_right (extendTorus n P.copy s) _)).symm
    simp only [Morphism.coeff_invariantComap, invariantAction_one_right,
      coeff_invariantTorusAction, formsAction_extendTorus_comap]
  · refine Eq.trans ?_
      (congrArg _ (invariantAction_neg_one (extendTorus n P.copy s) _)).symm
    simp only [Morphism.coeff_invariantComap, invariantAction_neg_one, coeff_invariantTorusAction,
      ← Morphism.invariantComap_parity, formsAction_extendTorus_comap]

/-- The torus of the forgotten copy fixes pulled back invariant forms. -/
theorem invariantAction_copyTorusHom_invariantComap (c : Fin n → ℂˣ) (x : S.InvariantForms) :
    S'.invariantAction ((MonoidHom.inl _ ℤˣ).comp (copyTorusHom n P.copy) c)
        (P.toMorphism.invariantComap x) = P.toMorphism.invariantComap x :=
  ScalarForms.ext <| (congrArg _ (invariantAction_one_right (copyTorusHom n P.copy c) _)).trans
    (P.formsAction_copyTorusHom_comap c x.coeff)

variable {F : S.Point → ℂ} {X : MixedFactorization S' fun z => F (P.toMorphism.toFun z)}
  {Y : MixedFactorization S F} (e : Y ≅ P.pushObj X)

/-- The free module of a pushed factorisation, as cochains upstairs. -/
def pushCochains : S.InvariantForms ⊗[ℂ] Y.carrier →ₗ[ℂ]
    formsIn (Root n (ℓ + 1)) S'.ring X.carrier :=
  P.flattenCochains X.rep ∘ₗ EquivariantFactorization.freeCochains e

/-- The coefficients upstairs of an element of the free module. -/
theorem coe_pushCochains (x : S.InvariantForms ⊗[ℂ] Y.carrier) :
    (P.pushCochains e x : Finset (Root n (ℓ + 1)) → S'.Point → X.carrier) =
      P.flattenFibre X.rep (EquivariantFactorization.freeCochains e x).1 :=
  rfl

/-- The inclusion upstairs is injective. -/
theorem pushCochains_injective : Function.Injective (P.pushCochains e) :=
  (P.isFixedPart_flattenCochains X.sign_sign X.sign_rep).injective.comp
    (EquivariantFactorization.freeCochains_injective e)

/-- The free module of a pushed factorisation is the part of the cochains upstairs that `G` and
the torus of the forgotten copy fix. -/
theorem mem_range_pushCochains_iff (hY : Y.LeftTrivial)
    (m : formsIn (Root n (ℓ + 1)) S'.ring X.carrier) :
    m ∈ LinearMap.range (P.pushCochains e) ↔
      (∀ g : G, S'.formRep X.rep (g, 1, 1) m.1 = m.1) ∧ P.IsFibreInvariant X.rep m.1 := by
  have hg : ∀ g : G,
      extendStrong G n P.copy ((g, 1, 1) : StrongGroup G n ℓ) = (g, 1, 1) := fun g =>
    Prod.ext rfl (Prod.ext (funext fun j => by
      cases j using Fin.succAboveCases P.copy <;> simp [extendStrong]) rfl)
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun g => ?_, P.isFibreInvariant_flatten X.rep _⟩
    show S'.formRep X.rep (g, 1, 1) (P.flattenFibre X.rep _) = P.flattenFibre X.rep _
    rw [← hg g]
    exact (P.formRep_flattenFibre X.rep (g, 1, 1) _).trans (congrArg _
      ((EquivariantFactorization.mem_range_freeCochains_iff e hY _).1 ⟨x, rfl⟩ g))
  · rintro ⟨hm, hi⟩
    let m' : formsIn (Root n ℓ) S.ring (P.pushObj X).carrier :=
      ⟨fun U z => ⟨P.unflatten m.1 U z, P.unflatten_mem X.rep m.2 hi U z⟩,
        P.unflatten_regular X.rep m.2 hi⟩
    have hm' : P.flattenFibre X.rep m'.1 = m.1 := P.flatten_unflatten m.1
    obtain ⟨x, hx⟩ : m' ∈ LinearMap.range (EquivariantFactorization.freeCochains e) := by
      refine (EquivariantFactorization.mem_range_freeCochains_iff e hY m').2 fun g => ?_
      refine P.flattenFibre_injective X.rep
        ((P.formRep_flattenFibre X.rep (g, 1, 1) m'.1).symm.trans ?_)
      rw [hg g, hm', hm g]
    exact ⟨x, Subtype.ext ((congrArg (fun y : formsIn (Root n ℓ) S.ring (P.fibreModule X.rep) =>
      P.flattenFibre X.rep y.1) hx).trans hm')⟩

/-- The inclusion upstairs is semilinear along the pull back of forms. -/
theorem coe_pushCochains_smul (ω : S.InvariantForms)
    (x : S.InvariantForms ⊗[ℂ] Y.carrier) :
    (P.pushCochains e (ω • x) : Finset (Root n (ℓ + 1)) → S'.Point → X.carrier) =
      Forms.scalarMul (P.toMorphism.comap ω.coeff) (P.pushCochains e x).1 := by
  exact (congrArg (P.flattenFibre X.rep)
    (EquivariantFactorization.coe_freeCochains_smul e ω x)).trans
    (P.flattenFibre_scalarMul X.rep _ _)

/-- The inclusion upstairs commutes with the torus and the parity. -/
theorem pushCochains_freeAction (p : ScaledTorus n ℓ × ℤˣ)
    (x : S.InvariantForms ⊗[ℂ] Y.carrier) :
    P.pushCochains e (Y.freeAction p x) =
      S'.signedFormsAction X.rep X.sign_sign X.sign_rep
        ((extendTorus n P.copy).prodMap (MonoidHom.id ℤˣ) p) (P.pushCochains e x) := by
  exact (congrArg (P.flattenCochains X.rep)
      (EquivariantFactorization.freeCochains_freeAction e p x)).trans
    ((P.isFixedPart_flattenCochains X.sign_sign X.sign_rep).map_action p _)

variable (hY : Y.LeftTrivial)
include hY

/-- The inclusion upstairs commutes with the total operators. -/
theorem coe_pushCochains_freeTotal
    (x : S.InvariantForms ⊗[ℂ] Y.carrier) :
    (P.pushCochains e
        (EquivariantFactorization.freeTotal hY x) :
        Finset (Root n (ℓ + 1)) → S'.Point → X.carrier) =
      X.total (P.pushCochains e x).1 := by
  exact (congrArg (P.flattenFibre X.rep)
      (EquivariantFactorization.coe_freeCochains_freeTotal e hY x)).trans
    (P.flatten_total X (EquivariantFactorization.freeCochains e x).2)

variable (hX : X.LeftTrivial)

/-- The free module of a pushed factorisation inside the free module upstairs, when `G` acts
trivially there. -/
def pushFree : S.InvariantForms ⊗[ℂ] Y.carrier →ₗ[ℂ]
    S'.InvariantForms ⊗[ℂ] X.carrier :=
  (formsInEquiv (Root n (ℓ + 1)) S'.leftInvariants X.carrier).symm.toLinearMap ∘ₗ
    ((formsIn (Root n (ℓ + 1)) S'.ring X.carrier).subtype ∘ₗ P.pushCochains e).codRestrict
      (S'.invariantCochains X.carrier) fun x =>
        (mem_invariantCochains_iff_formRep hX).2 ⟨(P.pushCochains e x).2,
          ((P.mem_range_pushCochains_iff e hY _).1 ⟨x, rfl⟩).1⟩

/-- The coefficients of the image in the free module upstairs. -/
theorem toForms_pushFree (x : S.InvariantForms ⊗[ℂ] Y.carrier) :
    X.toForms (P.pushFree e hY hX x) = (P.pushCochains e x).1 :=
  congrArg Subtype.val ((formsInEquiv _ _ _).apply_symm_apply _)

/-- The inclusion in the free module upstairs commutes with the total operators. -/
theorem pushFree_freeTotal (x : S.InvariantForms ⊗[ℂ] Y.carrier) :
    P.pushFree e hY hX
        (EquivariantFactorization.freeTotal hY x) =
      EquivariantFactorization.freeTotal hX (P.pushFree e hY hX x) :=
  tensorToForms_injective <| by
    show X.toForms _ = X.toForms _
    rw [EquivariantFactorization.toForms_freeTotal, toForms_pushFree, toForms_pushFree]
    exact P.coe_pushCochains_freeTotal e hY x

/-- **The free module of a pushed factorisation is the part of the free module upstairs that the
torus of the forgotten copy fixes.** -/
theorem isFixedPart_pushFree :
    OblomkovRozansky.IsFixedPart P.toMorphism.invariantComap
      ((extendTorus n P.copy).prodMap (MonoidHom.id ℤˣ))
      ((MonoidHom.inl (ScaledTorus n (ℓ + 1)) ℤˣ).comp (copyTorusHom n P.copy))
      Y.freeAction X.freeAction (P.pushFree e hY hX) where
  injective x y h := P.pushCochains_injective e <| Subtype.ext <| by
    rw [← P.toForms_pushFree e hY hX, ← P.toForms_pushFree e hY hX, h]
  range_eq := by
    ext y
    have key : y ∈ weightVectors
        (X.freeAction.comp ((MonoidHom.inl (ScaledTorus n (ℓ + 1)) ℤˣ).comp
          (copyTorusHom n P.copy))) 1 ↔ P.IsFibreInvariant X.rep (X.toForms y) := by
      refine forall_congr' fun c => ?_
      have h := X.intertwinesUpTo_toCochains (copyTorusHom n P.copy c, 1) y
      rw [MonoidHom.one_apply, Units.val_one, one_smul, signedAction_one_right] at h
      rw [MonoidHom.one_apply, one_smul]
      refine ⟨fun e => ?_, fun e => tensorToForms_injective ?_⟩
      · exact (congrArg Subtype.val h).trans (congrArg X.toForms e)
      · exact (congrArg Subtype.val h).symm.trans e
    rw [key]
    constructor
    · rintro ⟨x, rfl⟩
      rw [toForms_pushFree]
      exact ((P.mem_range_pushCochains_iff e hY _).1 ⟨x, rfl⟩).2
    · intro hi
      obtain ⟨x, hx⟩ := (P.mem_range_pushCochains_iff e hY
        ⟨X.toForms y, X.toForms_mem_cochains y⟩).2
          ⟨((mem_invariantCochains_iff_formRep hX).1 (X.toForms_mem y)).2, hi⟩
      exact ⟨x, tensorToForms_injective ((P.toForms_pushFree e hY hX x).trans
        (congrArg Subtype.val hx))⟩
  map_scalar ω x := tensorToForms_injective <| by
    show X.toForms _ = X.toForms _
    rw [toForms_pushFree, EquivariantFactorization.toForms_smul, toForms_pushFree,
      Morphism.coeff_invariantComap]
    exact P.coe_pushCochains_smul e ω x
  map_action p x := tensorToForms_injective <| by
    show X.toForms _ = X.toForms _
    rw [toForms_pushFree, pushCochains_freeAction]
    have h := X.intertwinesUpTo_toCochains
      ((extendTorus n P.copy).prodMap (MonoidHom.id ℤˣ) p) (P.pushFree e hY hX x)
    rw [MonoidHom.one_apply, Units.val_one, one_smul] at h
    refine Eq.trans ?_ (congrArg Subtype.val h)
    exact congrArg Subtype.val (congrArg _ (Subtype.ext (P.toForms_pushFree e hY hX x).symm))

end Projection

end BorelSpace

end MatrixFactorization
