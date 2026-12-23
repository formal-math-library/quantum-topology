import Canon.Lemmas.SatakeTheory.VacuumChart.CentralDeterminant
import Canon.Lemmas.SatakeTheory.VacuumChart.CentralPoints

/-!
# The centre of the group acts on square roots of the determinant line

## Main results

* `SatakeTheory.CoarseFunctor.ActsOnRootsByPoint.unique`,
  `SatakeTheory.CoarseFunctor.ActsOnRootsByPoint.mul`: this action is unique and multiplicative.
* `SatakeTheory.CoarseFunctor.exists_centreHom`: the characters of the weights modulo roots, and the
  signs, act on the square roots of the determinant line.
-/

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement WithConv
open ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry
open ClassicalLanglands.BunG.TwoChartTorsor (central_comp)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  (P : AffineTorsor k H B) {z z' z'' : H →ₐ[k] B}

/-- The unit acts by the identity. -/
theorem centralAut_one (hz) (h : toConv z = 1) (a : P.A) :
    (P.centralAut (z := z) hz).toAlgHom a = a := by
  have h1 : toConv ((IsScalarTower.toAlgHom k B P.A).comp z) = 1 := by
    rw [show z = (1 : WithConv (H →ₐ[k] B)).ofConv from congrArg ofConv h]
    exact congrArg toConv (AlgHom.ext fun x ↦ by simp [← IsScalarTower.algebraMap_apply k B P.A])
  exact DFunLike.congr_fun ((congrArg (P.isAlgebraCoaction.act _) h1).trans
    (P.isAlgebraCoaction.act_one _)) a

/-- The automorphism by a product is the composition. -/
theorem centralAut_mul (hz) (hz') (hz'') (h : toConv z'' = toConv z * toConv z') (a : P.A) :
    (P.centralAut (z := z'') hz'').toAlgHom a =
      (P.centralAut (z := z) hz).toAlgHom ((P.centralAut (z := z') hz').toAlgHom a) := by
  have h1 := P.isAlgebraCoaction.comp_act (P.centralAut hz).toAlgHom (AlgHom.id k P.A)
    (toConv ((IsScalarTower.toAlgHom k B P.A).comp z'))
  have h2 : (P.centralAut hz).toAlgHom.comp ((IsScalarTower.toAlgHom k B P.A).comp z') =
      (IsScalarTower.toAlgHom k B P.A).comp z' :=
    AlgHom.ext fun a ↦ (P.centralAut hz).map_algebraMap _
  rw [toConv_ofConv, h2, AlgHom.comp_id] at h1
  refine DFunLike.congr_fun (Eq.trans ?_ h1.symm) a
  refine Eq.trans ?_ (P.isAlgebraCoaction.act_act _ _ _).symm
  refine congrArg (P.isAlgebraCoaction.act _) ?_
  rw [show z'' = (toConv z * toConv z').ofConv from congrArg ofConv h]
  exact congrArg toConv (AlgHom.comp_convMul_distrib _ _ _)

end HopfAlgebra.AffineTorsor

/-- Maps of algebras take products of points to products. -/
theorem HopfAlgebra.toConv_comp_eq_mul {k H B B' : Type*} [CommRing k] [CommRing H]
    [HopfAlgebra k H] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B')
    {z z' z'' : H →ₐ[k] B}
    (e : toConv z'' = toConv z * toConv z') :
    toConv (f.comp z'') = toConv (f.comp z) * toConv (f.comp z') := by
  rw [show z'' = (toConv z * toConv z').ofConv from congrArg ofConv e]
  exact congrArg toConv (AlgHom.comp_convMul_distrib _ _ _)

/-- Maps of algebras take the unit to the unit. -/
theorem HopfAlgebra.toConv_comp_eq_one {k H B B' : Type*} [CommRing k] [CommRing H]
    [HopfAlgebra k H] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B')
    {z : H →ₐ[k] B}
    (e : toConv z = 1) : toConv (f.comp z) = 1 := by
  rw [show z = (1 : WithConv (H →ₐ[k] B)).ofConv from congrArg ofConv e]
  exact congrArg toConv (AlgHom.ext fun x ↦ by simp)

/-- The automorphism of a family by the unit is the identity. -/
theorem ClassicalLanglands.BunG.TwoChartTorsor.id_agrees_centralAut {k H R : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R] {C : TwoChartCurve k}
    (T : TwoChartTorsor H C R) {z : H →ₐ[k] R} (hz) (e : toConv z = 1) :
    (TwoChartTorsor.Hom.id T).Agrees (T.centralAut (z := z) hz) :=
  ⟨rfl,
    AlgHom.ext fun a ↦ (T.P₀.centralAut_one (central_comp hz _) (toConv_comp_eq_one _ e) a).symm,
    AlgHom.ext fun a ↦ (T.P₁.centralAut_one (central_comp hz _) (toConv_comp_eq_one _ e) a).symm,
    AlgHom.ext fun a ↦ (T.P.centralAut_one (central_comp hz _) (toConv_comp_eq_one _ e) a).symm⟩

/-- The automorphism of a family by a product is the composition. -/
theorem ClassicalLanglands.BunG.TwoChartTorsor.comp_centralAut {k H R : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R] {C : TwoChartCurve k}
    (T : TwoChartTorsor H C R) {z z' z'' : H →ₐ[k] R} (hz) (hz') (hz'')
    (e : toConv z'' = toConv z * toConv z') :
    ((T.centralAut (z := z) hz).comp (T.centralAut (z := z') hz')).Agrees
      (T.centralAut (z := z'') hz'') :=
  ⟨AlgHom.ext fun _ ↦ rfl,
    AlgHom.ext fun a ↦ (T.P₀.centralAut_mul (central_comp hz _) (central_comp hz' _)
      (central_comp hz'' _) (toConv_comp_eq_mul _ e) a).symm,
    AlgHom.ext fun a ↦ (T.P₁.centralAut_mul (central_comp hz _) (central_comp hz' _)
      (central_comp hz'' _) (toConv_comp_eq_mul _ e) a).symm,
    AlgHom.ext fun a ↦ (T.P.centralAut_mul (central_comp hz _) (central_comp hz' _)
      (central_comp hz'' _) (toConv_comp_eq_mul _ e) a).symm⟩

namespace SatakeTheory.CoarseFunctor

section Torus

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)

/-- The trivial character gives the unit. -/
theorem toConv_torusElement_one : toConv (torusElement P 1) = 1 := by
  have h : AddMonoidAlgebra.lift k k Λ 1 = Bialgebra.counitAlgHom k (AddMonoidAlgebra k Λ) :=
    AddMonoidAlgebra.algHom_ext' (MonoidHom.ext fun y ↦ by simp) (by ext)
  exact congrArg toConv (AlgHom.ext fun a ↦ by simp [torusElement, h])

/-- Products of characters give products of points. -/
theorem toConv_torusElement_mul (t t' : Multiplicative Λ →* k) :
    toConv (torusElement P (t * t')) = toConv (torusElement P t) * toConv (torusElement P t') := by
  have h : toConv (AddMonoidAlgebra.lift k k Λ t) * toConv (AddMonoidAlgebra.lift k k Λ t') =
      toConv (AddMonoidAlgebra.lift k k Λ (t * t')) :=
    WithConv.ext (AddMonoidAlgebra.algHom_ext' (MonoidHom.ext fun y ↦ by
      simp [AlgHom.convMul_apply]) (by ext))
  have := AlgHom.convMul_comp_bialgHom_distrib (toConv (AddMonoidAlgebra.lift k k Λ t))
    (toConv (AddMonoidAlgebra.lift k k Λ t')) P.torus
  rw [h] at this
  exact congrArg toConv this

end Torus

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {D : TwoChartCover X.hom} {z z' z'' : H →ₐ[k] k}
  {hz : IsCentralPoint z} {hz' : IsCentralPoint z'} {hz'' : IsCentralPoint z''}

/-- The action of a central point on bundles is unique. -/
theorem ActsByPoint.unique {β β'} (h : ActsByPoint D hz β) (h' : ActsByPoint D hz β') : β = β' :=
  Subtype.ext (NatTrans.ext (funext fun b ↦ (restriction D b).eq_of_agrees (restriction D b)
    ((h b _).trans (h' b _).symm)))

/-- The unit acts by the identity. -/
theorem ActsByPoint.one (e : toConv z = 1) : ActsByPoint D hz 1 := by
  have key {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {B : Restriction D b} :
      (B.hom B (𝟙 b)).Agrees
        (B.family.centralAut (central_comp hz (Algebra.ofId k b.algebra))) := by
    rw [B.hom_id]
    exact B.family.id_agrees_centralAut _ (toConv_comp_eq_one _ e)
  exact fun b B ↦ key

/-- Products of central points act by the composition. -/
theorem ActsByPoint.mul {β β'} (h : ActsByPoint D hz β) (h' : ActsByPoint D hz' β')
    (e : toConv z'' = toConv z * toConv z') : ActsByPoint D hz'' (β * β') := by
  have key {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {B : Restriction D b}
      {φ φ' : b ⟶ b}
      (hφ : (B.hom B φ).Agrees (B.family.centralAut (central_comp hz (Algebra.ofId k b.algebra))))
      (hφ' : (B.hom B φ').Agrees
        (B.family.centralAut (central_comp hz' (Algebra.ofId k b.algebra)))) :
      (B.hom B (φ' ≫ φ)).Agrees
        (B.family.centralAut (central_comp hz'' (Algebra.ofId k b.algebra))) := by
    rw [B.hom_comp B]
    exact (hφ.comp_right _).trans ((hφ'.comp_left _).trans
      (B.family.comp_centralAut (central_comp hz _) (central_comp hz' _) (central_comp hz'' _)
        (toConv_comp_eq_mul _ e)))
  exact fun b B ↦ key (h b B) (h' b B)

variable {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {s s' : ℤˣ}

/-- The action of a central point and a sign on square roots is unique. -/
theorem ActsOnRootsByPoint.unique {β β' : (squareRootGerbe L).baseCenter}
    (h : ActsOnRootsByPoint D hz s β) (h' : ActsOnRootsByPoint D hz s β') : β = β' := by
  obtain ⟨β₀, h₀, h⟩ := h
  obtain ⟨β₁, h₁, h'⟩ := h'
  obtain rfl := h₀.unique h₁
  exact Subtype.ext (NatTrans.ext (funext fun Q ↦ SquareRootPoint.Hom.ext
    ((h Q).1.trans (h' Q).1.symm) (AddMonoidHom.ext fun x ↦ ((h Q).2 x).trans ((h' Q).2 x).symm)))

/-- Products of central points and signs act by the composition. -/
theorem ActsOnRootsByPoint.mul {β β' : (squareRootGerbe L).baseCenter}
    (h : ActsOnRootsByPoint D hz s β) (h' : ActsOnRootsByPoint D hz' s' β')
    (e : toConv z'' = toConv z * toConv z') : ActsOnRootsByPoint D hz'' (s * s') (β * β') := by
  obtain ⟨β₀, h₀, h⟩ := h
  obtain ⟨β₁, h₁, h'⟩ := h'
  refine ⟨β₀ * β₁, h₀.mul h₁ e, fun Q ↦ ⟨congrArg₂ (· ≫ ·) (h' Q).1 (h Q).1, fun x ↦ ?_⟩⟩
  exact ((h Q).2 _).trans ((congrArg (s • ·) ((h' Q).2 x)).trans (smul_smul s s' x))

/-- **The centre acts on the square roots of the determinant line.** -/
theorem exists_actsOnRootsByPoint (D : TwoChartCover X.hom) (hz : IsCentralPoint z)
    (hL : IsDetLine L) (s : ℤˣ) :
    ∃ β : (squareRootGerbe L).baseCenter, ActsOnRootsByPoint D hz s β := by
  obtain ⟨β, hβ⟩ := exists_actsByPoint D hz
  obtain ⟨β', h⟩ := exists_baseCenter_squareRootGerbe L β (fun a x ↦
    map_eq_self_of_centralAut D hz hL (restriction D a) (hβ a _) x) s
  exact ⟨β', β, hβ, h⟩

/-- **The characters of the weights modulo roots, and the signs, act on the square roots of the
determinant line.** -/
theorem exists_centreHom {Λ : Type u} [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hG : IsReductive k H) (P : BorelTorus k H Λ) (D : TwoChartCover X.hom) (hL : IsDetLine L) :
    ∃ κ : (Multiplicative (Λ ⧸ AddSubgroup.closure P.positiveRoots) →* kˣ) × ℤˣ →*
        (squareRootGerbe L).baseCenter,
      ∀ ζ s, ∃ hz : IsCentralPoint (torusElement P ((Units.coeHom k).comp
        (ζ.comp (QuotientAddGroup.mk' _).toMultiplicative))),
          ActsOnRootsByPoint D hz s (κ (ζ, s)) := by
  let τ (ζ : Multiplicative (Λ ⧸ AddSubgroup.closure P.positiveRoots) →* kˣ) :
      Multiplicative Λ →* k :=
    (Units.coeHom k).comp (ζ.comp (QuotientAddGroup.mk' _).toMultiplicative)
  have hz (ζ) : IsCentralPoint (torusElement P (τ ζ)) := P.rTensor_comul_torusPoint hG fun α hα ↦ by
    have : (QuotientAddGroup.mk' (AddSubgroup.closure P.positiveRoots)) α = 0 :=
      (QuotientAddGroup.eq_zero_iff α).2 (AddSubgroup.subset_closure hα)
    change ((ζ (.ofAdd ((QuotientAddGroup.mk' _) α)) : kˣ) : k) = 1
    rw [this, ofAdd_zero, map_one, Units.val_one]
  choose κ hκ using fun (ζ) (s : ℤˣ) ↦ exists_actsOnRootsByPoint D (hz ζ) hL s
  have h₁ : toConv (torusElement P (τ 1)) = 1 := by
    rw [show τ 1 = 1 from MonoidHom.ext fun _ ↦ Units.val_one, toConv_torusElement_one]
  have h₂ (ζ ζ') : toConv (torusElement P (τ (ζ * ζ'))) =
      toConv (torusElement P (τ ζ)) * toConv (torusElement P (τ ζ')) := by
    rw [← toConv_torusElement_mul, ← show τ (ζ * ζ') = τ ζ * τ ζ' from MonoidHom.ext fun _ ↦
      Units.val_mul _ _]
  have hone : κ 1 1 = 1 := (hκ 1 1).unique
    ⟨1, ActsByPoint.one h₁, fun Q ↦ ⟨rfl, fun x ↦ (one_smul ℤˣ x).symm⟩⟩
  have hmul (ζ ζ' s s') : κ (ζ * ζ') (s * s') = κ ζ s * κ ζ' s' :=
    (hκ _ _).unique ((hκ ζ s).mul (hκ ζ' s') (h₂ ζ ζ'))
  exact ⟨⟨⟨fun p ↦ κ p.1 p.2, hone⟩, fun p q ↦ hmul _ _ _ _⟩, fun ζ s ↦ ⟨hz ζ, hκ ζ s⟩⟩

end SatakeTheory.CoarseFunctor
