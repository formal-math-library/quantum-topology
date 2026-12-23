import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.Hopf.PointTranslation
import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeDegrees
import Canon.Lemmas.MainEquivalence.ParabolicComodules.LocalSections
import Canon.MainEquivalence.ParabolicComodules

/-!
# Sections over the cone of a cell function

Let `d` be a function on a group `G` that cuts out the open cell `N P` of a parabolic subgroup `P`
and restricts to a character `g` of `P`.  The functions on `G × 𝔾ₘ` that the pairs `(p, g p⁻¹)` keep
are the functions on a cone.  One of them is `d`, in degree one.  Where a left translate of `d` is
not zero, the map from `G × 𝔾ₘ` to the cone has a section.

## Main results

* `MainEquivalence.tmul_mem_rightInvariants_graphHom`: functions of degree one on the cone.
* `MainEquivalence.IsCellFunction.lTensor_comul`: the attractor multiplies `d` by its character.
* `MainEquivalence.IsCellFunction.exists_section_leftShift`: the sections.
-/

noncomputable section

universe u

open DerivedGeometry HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {d : H}
  {g : GroupLike k (ParabolicFunctions φ l)}

/-- The value of a character at a product. -/
theorem pointHom_mul_groupLike {A : Type u} [CommRing A] [HopfAlgebra k A] (g : GroupLike k A)
    {R : Type u} [CommRing R] [Algebra k R] (p q : Points k A R) :
    pointHom (p * q) (g : A) = pointHom p g * pointHom q g := by
  rw [pointHom_mul, g.isGroupLikeElem_val.comul_eq_tmul_self]
  simp

/-- A cell function does not vanish at the unit. -/
theorem IsCellFunction.counit_eq (hd : IsCellFunction φ l d g) : Coalgebra.counit (R := k) d = 1 :=
  (congrArg (Coalgebra.counit (R := k)) hd.mk_eq).trans g.isGroupLikeElem_val.counit_eq_one

theorem IsCellFunction.ne_zero (hd : IsCellFunction φ l d g) : d ≠ 0 := by
  rintro rfl
  exact zero_ne_one ((map_zero _).symm.trans hd.counit_eq)

/-- The attractor multiplies a cell function by its character. -/
theorem IsCellFunction.lTensor_comul [IsDomain H] (hd : IsCellFunction φ l d g) :
    (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l)).toLinearMap.lTensor H
      (Coalgebra.comul d) = d ⊗ₜ[k] (g : ParabolicFunctions φ l) := by
  set I := attractorIdeal (innerAction φ) l
  let x : Points k H (H ⊗[k] (H ⧸ I)) := Points.ofAlgHom k H Algebra.TensorProduct.includeLeft
  let p : Points k (H ⧸ I) (H ⊗[k] (H ⧸ I)) :=
    Points.ofAlgHom k (H ⧸ I) Algebra.TensorProduct.includeRight
  have h : d ⊗ₜ[k] (g : ParabolicFunctions φ l) = pointHom x d * pointHom p g := by
    change _ = (d ⊗ₜ[k] (1 : H ⧸ I)) * ((1 : H) ⊗ₜ[k] (g : H ⧸ I))
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  let L := Localization.Away (pointHom x d)
  let ι : H ⊗[k] (H ⧸ I) →ₐ[k] L := IsScalarTower.toAlgHom k _ L
  have hι : Function.Injective ι := IsLocalization.injective L (M := .powers (pointHom x d))
    (Submonoid.powers_le.2 (tmul_one_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hd.ne_zero)))
  obtain ⟨u, q, hu, hq, huq⟩ := hd.exists_mul_eq (p := pointsMap k H ι x)
    (IsLocalization.Away.algebraMap_isUnit (pointHom x d))
  obtain ⟨q, rfl⟩ := exists_subgroupPoints_eq I hq
  have hval (p : Points k (H ⧸ I) L) : pointHom (u * subgroupPoints I p) d = pointHom p g :=
    (hd.pointHom_mul hu).trans (congrArg (pointHom p) hd.mk_eq)
  refine hι ((congrArg (fun y => ι (pointHom y d))
    (ofAlgHom_comul (Bialgebra.Quotient.mkBialgHom (R := k) I))).trans ?_)
  change pointHom (pointsMap k H ι (x * subgroupPoints I p)) d = _
  rw [h, map_mul, map_mul, ← huq, pointsMap_subgroupPoints, mul_assoc, ← map_mul, hval,
    pointHom_mul_groupLike]
  refine congrArg (· * _) ((hval q).symm.trans ?_)
  rw [huq]
  rfl

section Cone

variable {A : Type u} [CommRing A] [HopfAlgebra k A] {S : Type u} [CommRing S] [Algebra k S]

/-- The group component of a point of the product with the multiplicative group. -/
abbrev groupComponent (x : Points k (H ⊗[k] AddMonoidAlgebra k ℤ) S) : Points k H S :=
  pointsPrecomp (FDComod.includeLeftBialgHom k H (AddMonoidAlgebra k ℤ)) (.of k S) x

/-- The values of a point on homogeneous functions. -/
theorem pointHom_tmul (x : Points k (H ⊗[k] AddMonoidAlgebra k ℤ) S) (f : H)
    (t : AddMonoidAlgebra k ℤ) :
    pointHom x (f ⊗ₜ t) = pointHom (groupComponent x) f * pointHom x (1 ⊗ₜ t) := by
  refine Eq.trans ?_ (map_mul (pointHom x) (f ⊗ₜ 1) (1 ⊗ₜ t))
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

variable (k H) in
/-- The coordinate of the multiplicative group is invertible. -/
theorem isUnit_one_tmul (n : ℤ) :
    IsUnit ((1 : H) ⊗ₜ[k] AddMonoidAlgebra.single n (1 : k)) := by
  refine IsUnit.of_mul_eq_one (1 ⊗ₜ AddMonoidAlgebra.single (-n) 1) ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, AddMonoidAlgebra.single_mul_single, mul_one,
    add_neg_cancel]
  rfl

/-- The group component of a point of the graph of a character. -/
theorem groupComponent_graphHom (π : H →ₐc[k] A) (g : GroupLike k A) (p : Points k A S) :
    groupComponent (pointsPrecomp (graphHom π g) (.of k S) p) = pointsPrecomp π (.of k S) p := by
  refine Units.ext (WithConv.ext (AlgHom.ext fun f => ?_))
  change pointHom p (π f * groupLikeHom g⁻¹ 1) = pointHom p (π f)
  rw [map_one, mul_one]

/-- The homogeneous functions of degree one on the cone of a character. -/
theorem tmul_mem_rightInvariants_graphHom {π : H →ₐc[k] A} {g : GroupLike k A} {f : H} :
    f ⊗ₜ AddMonoidAlgebra.single 1 1 ∈ rightInvariants (graphHom π g) ↔
      (π : H →ₐ[k] A).toLinearMap.lTensor H (Coalgebra.comul f) = f ⊗ₜ (g : A) := by
  have h (n : ℤ) : FDComod.monoidAlgebraCoeffs (k := k) H (f ⊗ₜ AddMonoidAlgebra.single 1 1) n =
      if n = 1 then f else 0 := by
    rw [FDComod.monoidAlgebraCoeffs_tmul_single, Finsupp.single_apply]
    simp only [eq_comm]
  rw [mem_rightInvariants_graphHom]
  refine ⟨fun h₁ => ?_, fun h₁ n => ?_⟩
  · have h₂ := h₁ 1
    rwa [h, if_pos rfl, zpow_one] at h₂
  · rw [h]
    split_ifs with hn
    · rw [hn, zpow_one, h₁]
    · rw [map_zero, map_zero, TensorProduct.zero_tmul]

end Cone

/-- The values of a translated function. -/
theorem pointHom_leftShift (γ : H →ₐ[k] k) {S : Type u} [CommRing S] [Algebra k S]
    (x : Points k H S) (f : H) : pointHom x (leftShift γ f) =
      pointHom (Points.ofAlgHom k H ((Algebra.ofId k S).comp γ) * x) f := by
  rw [pointHom_mul]
  change pointHom x (Algebra.TensorProduct.lid k H (Algebra.TensorProduct.map γ (AlgHom.id k H)
    (Coalgebra.comul (R := k) f))) = _
  induction Coalgebra.comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lid_tmul, map_smul, Algebra.smul_def]
    rfl

section Translate

variable [IsDomain H] (hd : IsCellFunction φ l d g) (γ : H →ₐ[k] k)

include hd

/-- The translates of a cell function have the same character. -/
theorem IsCellFunction.lTensor_comul_leftShift :
    (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l)).toLinearMap.lTensor H
      (Coalgebra.comul (leftShift γ d)) = leftShift γ d ⊗ₜ[k] (g : ParabolicFunctions φ l) := by
  set π : H →ₐc[k] ParabolicFunctions φ l := Bialgebra.Quotient.mkBialgHom (R := k) _
  refine (lTensor_comul_eq_tmul_iff (π := π)).2 fun {S _ _} x p => ?_
  have h := (lTensor_comul_eq_tmul_iff (π := π)).1 hd.lTensor_comul (S := S)
  rw [pointHom_leftShift, pointHom_leftShift, ← mul_assoc, h]

omit [IsDomain H] in
/-- A translate of a cell function is not zero. -/
theorem IsCellFunction.leftShift_ne_zero : leftShift γ d ≠ 0 := fun h => by
  have h₁ := pointHom_leftShift γ (Points.ofAlgHom k H γ)⁻¹ d
  have h₂ : Points.ofAlgHom k H ((Algebra.ofId k k).comp γ) = Points.ofAlgHom k H γ := rfl
  rw [h, map_zero, h₂, mul_inv_cancel] at h₁
  exact zero_ne_one (h₁.trans ((congrArg (algebraMap k k) hd.counit_eq).trans (map_one _)))

/-- Where a translate of a cell function is not zero, the cone has a section, and the fibres of the
map to the cone are orbits. -/
theorem IsCellFunction.exists_section_leftShift :
    let π := graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction φ) l)) g
    ∃ r : rightInvariants π, (r : H ⊗[k] AddMonoidAlgebra k ℤ) =
        leftShift γ d ⊗ₜ AddMonoidAlgebra.single 1 1 ∧
      (∃ s : H ⊗[k] AddMonoidAlgebra k ℤ →ₐ[k] Localization.Away r,
        s.comp (rightInvariants π).val = IsScalarTower.toAlgHom k _ _) ∧
      ∀ {S : Type u} [CommRing S] [Algebra k S]
        {x y : Points k (H ⊗[k] AddMonoidAlgebra k ℤ) S},
        (∀ b ∈ rightInvariants π, pointHom x b = pointHom y b) → IsUnit (pointHom x r) →
          ∃ p, x = y * pointsPrecomp π (.of k S) p := by
  intro π
  let r : rightInvariants π :=
    ⟨_, tmul_mem_rightInvariants_graphHom.2 (hd.lTensor_comul_leftShift γ)⟩
  have hr : (r : H ⊗[k] AddMonoidAlgebra k ℤ) ∈ nonZeroDivisors (H ⊗[k] AddMonoidAlgebra k ℤ) := by
    have h := mul_mem (tmul_one_mem_nonZeroDivisors (B := AddMonoidAlgebra k ℤ)
      (mem_nonZeroDivisors_of_ne_zero (hd.leftShift_ne_zero γ)))
      (isUnit_one_tmul k H 1).mem_nonZeroDivisors
    rwa [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h
  let N {S : Type u} [CommRing S] [Algebra k S] (x : Points k (H ⊗[k] AddMonoidAlgebra k ℤ) S) :
      Prop := ∀ a ∈ unipotentIdeal (innerAction φ) (-l),
        pointHom (Points.ofAlgHom k H ((Algebra.ofId k S).comp γ) * groupComponent x) a = 0
  have hN {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S'] (f : S →ₐ[k] S')
      {n : Points k (H ⊗[k] AddMonoidAlgebra k ℤ) S} (hn : N n) : N (pointsMap k _ f n) := by
    have h : pointsMap k H f (Points.ofAlgHom k H ((Algebra.ofId k S).comp γ) * groupComponent n) =
        Points.ofAlgHom k H ((Algebra.ofId k S').comp γ) * groupComponent (pointsMap k _ f n) := by
      rw [map_mul]
      exact congrArg (· * _) (Units.ext (WithConv.ext (AlgHom.ext fun b => f.commutes (γ b))))
    exact fun a ha => h ▸ (congrArg f (hn a ha)).trans (map_zero f)
  have hE {S : Type u} [CommRing S] [Algebra k S]
      {x : Points k (H ⊗[k] AddMonoidAlgebra k ℤ) S} (hx : IsUnit (pointHom x r)) :
      ∃ (n : Points k (H ⊗[k] AddMonoidAlgebra k ℤ) S) (p : Points k (ParabolicFunctions φ l) S),
        N n ∧ n * pointsPrecomp π (.of k S) p = x := by
    rw [pointHom_tmul, pointHom_leftShift] at hx
    obtain ⟨u, q, hu, hq, huq⟩ := hd.exists_mul_eq (isUnit_of_mul_isUnit_left hx)
    obtain ⟨q, rfl⟩ := exists_subgroupPoints_eq _ hq
    refine ⟨x * (pointsPrecomp π (.of k S) q)⁻¹, q, ?_, inv_mul_cancel_right _ _⟩
    change ∀ a ∈ unipotentIdeal (innerAction φ) (-l), pointHom (_ * pointsPrecomp _ _ _) a = 0
    rw [map_mul, map_inv, ← groupComponent, ← groupComponent, groupComponent_graphHom, ← mul_assoc,
      ← huq]
    exact fun a ha =>
      (congrArg (pointHom · a) (mul_inv_cancel_right u (subgroupPoints _ q))).trans (hu a ha)
  have hU {S : Type u} [CommRing S] [Algebra k S]
      {n n' : Points k (H ⊗[k] AddMonoidAlgebra k ℤ) S} {p p' : Points k (ParabolicFunctions φ l) S}
      (hn : N n) (hn' : N n')
      (h : n * pointsPrecomp π (.of k S) p = n' * pointsPrecomp π (.of k S) p') : n = n' := by
    obtain ⟨v, hv⟩ := exists_subgroupPoints_eq _ hn
    obtain ⟨v', hv'⟩ := exists_subgroupPoints_eq _ hn'
    have h₁ := congrArg (Points.ofAlgHom k H ((Algebra.ofId k S).comp γ) * groupComponent ·) h
    simp only [groupComponent, map_mul] at h₁
    rw [← groupComponent, ← groupComponent, ← groupComponent, ← groupComponent,
      groupComponent_graphHom, groupComponent_graphHom, ← mul_assoc, ← mul_assoc, ← hv, ← hv'] at h₁
    have h₂ : subgroupPoints _ (v'⁻¹ * v) = subgroupPoints _ (p' * p⁻¹) := by
      rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc,
        eq_mul_inv_iff_mul_eq]
      exact h₁
    have h₃ := eq_one_of_attractor_of_unipotent (innerAction φ) l (g := subgroupPoints _ (p' * p⁻¹))
      (fun _ => subgroupPoints_vanish _ _) (h₂ ▸ fun _ => subgroupPoints_vanish _ _)
    obtain rfl : p' = p :=
      mul_inv_eq_one.1 ((map_eq_one_iff _ (subgroupPoints_injective _)).1 h₃)
    exact mul_right_cancel h
  exact ⟨r, rfl, exists_localSection hr N hN hE hU, fun hxy hx =>
    exists_eq_mul_pointsPrecomp hr N hN hE hU hxy hx⟩

end Translate

end MainEquivalence
