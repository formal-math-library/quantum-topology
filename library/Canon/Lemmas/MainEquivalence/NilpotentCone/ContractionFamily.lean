import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.AffinePoints
import Canon.Lemmas.MainEquivalence.NilpotentCone.FamilyMap
import Canon.Lemmas.SatakeTheory.Parabolic.Inner

/-!
# The contraction of an attractor as a family of homomorphisms

The affine line acts on the attractor of a one-parameter group `l` of automorphisms of an affine
group by endomorphisms, so each function `t` on an affine scheme gives a family of homomorphisms of
the attractor to the group.  For conjugation by a torus it is conjugation by `l(t)` where `t` is
invertible.

## Main definitions

* `LanglandsSpectral.contractionFamily`: the family.
* `LanglandsSpectral.cocharacterValue`: the point `l(t)`.

## Main results

* `LanglandsSpectral.isHomFamily_contractionFamily`
* `LanglandsSpectral.contractionFamily_eq_conj`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  PositiveGradedBialgebra SatakeTheory.Parabolic WithConv
open AlgebraicGeometry.SchemeTorsor (IsHomFamily)
open scoped TensorProduct MonObj

namespace LanglandsSpectral

variable {k H X₀ D : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X₀]
  [CommRing D] [Algebra k D]

section Family

variable (T : CharacterAction k H X₀) (l : X₀ →+ ℤ) (t : D)

/-- The contraction of the attractor with parameter `t`, on functions. -/
def contractionFamilyHom : H →ₐ[k] D ⊗[k] (H ⧸ attractorIdeal T l) :=
  (Polynomial.eval₂AlgHom Algebra.TensorProduct.includeRight (t ⊗ₜ 1) fun _ => Commute.all _ _).comp
    (universalOrbit T l)

/-- The contraction of the attractor with parameter `t`, as a family of homomorphisms. -/
def contractionFamily : (Spec (.of D)).asOver (Spec (.of k)) ⊗
    (Spec (.of (H ⧸ attractorIdeal T l))).asOver (Spec (.of k)) ⟶
      (Spec (.of H)).asOver (Spec (.of k)) :=
  (specTensorIso D (H ⧸ attractorIdeal T l)).inv ≫ algHomEquivSpec (contractionFamilyHom T l t)

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The family on affine points. -/
theorem lift_contractionFamily (δ : D →ₐ[k] R) (g : Points k (H ⧸ attractorIdeal T l) R) :
    lift (algHomEquivSpec δ) (algHomEquivSpec (pointHom g)) ≫ contractionFamily T l t =
      algHomEquivSpec (pointHom (subgroupPoints (attractorIdeal T l) (contract T l (δ t) g))) := by
  rw [contractionFamily, ← algHomEquivSpec_lift_comp_specTensorIso, Category.assoc,
    Iso.hom_inv_id_assoc, ← algHomEquivSpec_comp]
  congr 1
  refine AlgHom.ext fun a => ?_
  change _ = Polynomial.eval₂ _ _ (universalOrbit T l a)
  refine (Polynomial.hom_eval₂ _ _ (Algebra.TensorProduct.lift δ (pointHom g) fun _ _ =>
    Commute.all _ _).toRingHom _).trans ?_
  congr 1
  · exact RingHom.ext fun b => by simp
  · simp

/-- **The contractions are a family of homomorphisms.** -/
theorem isHomFamily_contractionFamily : IsHomFamily (contractionFamily T l t) := by
  intro V y g h
  refine hom_ext_affinePoints fun R _ _ w => ?_
  rw [comp_lift_assoc, MonObj.comp_mul, MonObj.comp_mul, comp_lift_assoc, comp_lift_assoc]
  obtain ⟨δ, hδ⟩ := algHomEquivSpec.surjective (w ≫ y)
  obtain ⟨a, ha⟩ := algHomEquivSpec.surjective (w ≫ g)
  obtain ⟨b, hb⟩ := algHomEquivSpec.surjective (w ≫ h)
  let a' := Points.ofAlgHom k (H ⧸ attractorIdeal T l) a
  let b' := Points.ofAlgHom k (H ⧸ attractorIdeal T l) b
  have hab : algHomEquivSpec a * algHomEquivSpec b = algHomEquivSpec (pointHom (a' * b')) :=
    (algHomEquivSpec_mul (toConv a) (toConv b)).symm
  rw [← hδ, ← ha, ← hb, hab, lift_contractionFamily, contract_mul, map_mul]
  refine (algHomEquivSpec_mul _ _).trans ?_
  exact congrArg₂ (· * ·) (lift_contractionFamily T l t δ a').symm
    (lift_contractionFamily T l t δ b').symm

end Family

section Conjugation

variable (φ : H →ₐc[k] AddMonoidAlgebra k X₀) (l : X₀ →+ ℤ)

/-- The character `x ↦ u ^ l x` of a cocharacter at an invertible function. -/
def cocharacterAt {R : Type u} [CommRing R] (u : Rˣ) : Multiplicative X₀ →* R where
  toFun x := ((u ^ l x.toAdd : Rˣ) : R)
  map_one' := by simp
  map_mul' x y := by rw [toAdd_mul, map_add, zpow_add, Units.val_mul]

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The contraction with an invertible parameter is conjugation. -/
theorem subgroupPoints_contract (u : Rˣ) (g : Points k (H ⧸ attractorIdeal (innerAction φ) l) R) :
    subgroupPoints (attractorIdeal (innerAction φ) l) (contract (innerAction φ) l (u : R) g) =
      (innerAction φ).act (cocharacterAt l u)
        (subgroupPoints (attractorIdeal (innerAction φ) l) g) := by
  refine Units.ext (WithConv.ext (AlgHom.ext fun a => LinearMap.congr_fun
    (linearMap_ext_grading (innerAction φ) (f := (pointHom (subgroupPoints _
      (contract (innerAction φ) l (u : R) g))).toLinearMap) (g := (pointHom
        ((innerAction φ).act (cocharacterAt l u) (subgroupPoints _ g))).toLinearMap)
      fun x b hb => ?_) a))
  change pointHom (contract (innerAction φ) l (u : R) g) (Ideal.Quotient.mk _ b) =
    pointHom ((innerAction φ).act (cocharacterAt l u)
      (subgroupPoints (attractorIdeal (innerAction φ) l) g)) b
  rw [CharacterAction.pointHom_act_apply, (innerAction φ).mem_grading.1 hb,
    AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  change _ = pointHom g (Ideal.Quotient.mk _ b) * ((u ^ l x : Rˣ) : R)
  rcases lt_or_ge (l x) 0 with hx | hx
  · rw [mk_eq_zero_of_neg _ l hb hx, map_zero, map_zero, zero_mul]
  · rw [pointHom_contract_of_mem _ l _ _ hb hx, mul_comm]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hx
    rw [hn]
    simp

variable (R) in
/-- The point `l(u)` of the group at an invertible function `u`. -/
def cocharacterValue (u : Rˣ) :
    (Spec (.of R)).asOver (Spec (.of k)) ⟶ (Spec (.of H)).asOver (Spec (.of k)) :=
  algHomEquivSpec (pointHom (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X₀) (cocharacterAt l u)))

variable {φ l} in
/-- The point `l(u)` is natural in the algebra. -/
theorem algHomEquivSpec_comp_cocharacterValue {R' : Type u} [CommRing R'] [Algebra k R']
    (f : R →ₐ[k] R') (u : Rˣ) :
    algHomEquivSpec f ≫ cocharacterValue φ l R u =
      cocharacterValue φ l R' (Units.map (f : R →* R') u) := by
  have h : (f : R →* R').comp (cocharacterAt l u) = cocharacterAt l (Units.map (f : R →* R') u) :=
    MonoidHom.ext fun x => congrArg Units.val (map_zpow (Units.map (f : R →* R')) u (l x.toAdd))
  rw [cocharacterValue, cocharacterValue, ← algHomEquivSpec_comp, ← h, ← pointsMap_torusPoint]
  rfl

variable (k H R) in
/-- The points of the group, as maps of schemes. -/
def pointsHom : Points k H R →* ((Spec (.of R)).asOver (Spec (.of k)) ⟶
    (Spec (.of H)).asOver (Spec (.of k))) :=
  (Spec.mapMulEquiv (R := k) (S := H) (T := R)).toMonoidHom.comp (Units.coeHom _)

/-- The map of schemes of a point. -/
theorem pointsHom_apply (g : Points k H R) : pointsHom k H R g = algHomEquivSpec (pointHom g) :=
  rfl

/-- **Where the parameter is invertible the family is conjugation by the cocharacter.** -/
theorem contractionFamily_eq_conj {t : D} {e : D →ₐ[k] R} {u : Rˣ} (hu : e t = u)
    {V : Over (Spec (CommRingCat.of k))} (y : V ⟶ (Spec (.of R)).asOver (Spec (.of k)))
    (p : V ⟶ (Spec (.of (H ⧸ attractorIdeal (innerAction φ) l))).asOver (Spec (.of k))) :
    lift (y ≫ algHomEquivSpec e) p ≫ contractionFamily (innerAction φ) l t =
      (y ≫ cocharacterValue φ l R u) * (p ≫ algHomEquivSpec
        (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l))) *
          (y ≫ cocharacterValue φ l R u)⁻¹ := by
  refine hom_ext_affinePoints fun R' _ _ w => ?_
  obtain ⟨δ, hδ⟩ := algHomEquivSpec.surjective (w ≫ y)
  obtain ⟨a, ha⟩ := algHomEquivSpec.surjective (w ≫ p)
  let a' := Points.ofAlgHom k (H ⧸ attractorIdeal (innerAction φ) l) a
  let u' : R'ˣ := Units.map (δ : R →* R') u
  have h₁ := lift_contractionFamily (innerAction φ) l t (δ.comp e) a'
  have h₂ : w ≫ y ≫ cocharacterValue φ l R u = pointsHom k H R'
      (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X₀) (cocharacterAt l u')) := by
    rw [← Category.assoc, ← hδ, algHomEquivSpec_comp_cocharacterValue, pointsHom_apply]
    rfl
  have h₃ : w ≫ p ≫ algHomEquivSpec (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l)) =
      pointsHom k H R' (subgroupPoints _ a') := by
    rw [← Category.assoc, ← ha, ← algHomEquivSpec_comp]
    rfl
  have h₄ : w ≫ lift (y ≫ algHomEquivSpec e) p =
      lift (algHomEquivSpec (δ.comp e)) (algHomEquivSpec a) := by
    rw [comp_lift, reassoc_of% hδ.symm, ← ha, ← algHomEquivSpec_comp]
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, reassoc_of% h₄, h₂, h₃, ← map_inv,
    ← map_mul, ← map_mul]
  have h₅ : (δ.comp e) t = u' := congrArg δ hu
  rw [h₅, subgroupPoints_contract, ← pointsHom_apply] at h₁
  exact h₁

end Conjugation

end LanglandsSpectral

end
