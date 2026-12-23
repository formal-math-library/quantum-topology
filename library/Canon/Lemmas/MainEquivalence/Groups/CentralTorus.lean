import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.AffineGroup.Torsor.Descent
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusGroup
import Canon.Lemmas.MainEquivalence.Groups.IsogenyKernel
import Canon.Lemmas.MainEquivalence.Groups.ProductRoots

/-!
# The kernel of a covering of a product with a torus over the first factor

Let `G ⟶ A × T` be an isogeny of pinned groups, `T` a torus.  The kernel of `G ⟶ A` is the subgroup
of the torus of `G` on which the characters from `A` are trivial.  It is central, `G ⟶ A` is a
torsor under it, and it maps to `T` by an isogeny.

## Main results

* `MainEquivalence.isTorsor_leftFactor`: the torsor.
* `MainEquivalence.commute_kernelHom`: the points where the roots are trivial are central.
* `MainEquivalence.IsIsogeny.exists_centralTorus`: the kernel.
-/

noncomputable section

open CategoryTheory Set HopfAlgebra WithConv TensorProduct PositiveGradedBialgebra
  SatakeTheory.Parabolic SatakeTheory.CoarseFunctor DerivedGeometry RightComodule.IsAlgebraCoaction

universe u

namespace MainEquivalence

section Factor

variable {k : Type u} [Field k] {H A Y M : Type u} [CommRing H] [HopfAlgebra k H] [CommRing A]
  [HopfAlgebra k A] [AddCommGroup Y] [AddCommGroup M] {φ : A ⊗[k] AddMonoidAlgebra k Y →ₐc[k] H}
  {i : H →ₐc[k] AddMonoidAlgebra k M} {g : Y →+ M}
  (hg : ∀ a y, i (φ (a ⊗ₜ AddMonoidAlgebra.single y 1)) =
    AddMonoidAlgebra.single (g y) (Coalgebra.counit (R := k) a))

include hg

/-- A diagonalisable subgroup translates the functions on a product with a torus by characters. -/
theorem coact_tmul (a : A) (y : Y) :
    (subgroupCoaction i).coact (φ (a ⊗ₜ AddMonoidAlgebra.single y 1)) =
      φ (a ⊗ₜ AddMonoidAlgebra.single y 1) ⊗ₜ AddMonoidAlgebra.single (g y) 1 := by
  let p : H →ₗ[k] AddMonoidAlgebra k M := i.toCoalgHom.toLinearMap
  let l : A ⊗[k] AddMonoidAlgebra k Y →ₗ[k] H := φ.toCoalgHom.toLinearMap
  change p.lTensor H (Coalgebra.comul (φ _)) = _
  have hφ (c) : Coalgebra.comul (R := k) (φ c) = TensorProduct.map l l (Coalgebra.comul c) :=
    (CoalgHomClass.map_comp_comul_apply φ c).symm
  let s : AddMonoidAlgebra k Y := AddMonoidAlgebra.single y 1
  have key (t : A ⊗[k] A) : p.lTensor H (TensorProduct.map l l
      (AlgebraTensorModule.tensorTensorTensorComm k k k k A A _ _ (t ⊗ₜ (s ⊗ₜ s)))) =
        φ (TensorProduct.rid k A ((Coalgebra.counit (R := k)).lTensor A t) ⊗ₜ s) ⊗ₜ
          AddMonoidAlgebra.single (g y) 1 := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | tmul b c =>
      have hc : p (l (c ⊗ₜ s)) =
          Coalgebra.counit (R := k) c • AddMonoidAlgebra.single (g y) 1 := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        exact hg c y
      rw [AlgebraTensorModule.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
        LinearMap.lTensor_tmul, hc, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        ← TensorProduct.smul_tmul' (Coalgebra.counit (R := k) c) b, map_smul]
      rfl
  rw [hφ, TensorProduct.comul_tmul, AddMonoidAlgebra.comul_single, CommSemiring.comul_apply,
    TensorProduct.map_tmul]
  refine (key _).trans ?_
  rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

/-- **A covering of a product with a torus is a torsor over the first factor.** -/
theorem isTorsor_leftFactor (hi : Function.Surjective i) (hg' : Function.Injective g)
    (hφ : ∀ b ∈ (subgroupCoaction i).invariants, b ∈ range φ) {ψ : A →ₐc[k] H}
    (hψ : ∀ a, ψ a = φ (a ⊗ₜ 1)) :
    (isAlgebraCoaction_subgroupCoaction i).IsTorsor (ψ : A →ₐ[k] H).range := by
  let μ := zeroCoefficient k M
  have hμ : RightComodule.IsNormalizedIntegral μ := isNormalizedIntegral_zeroCoefficient k _
  have key : (isAlgebraCoaction_subgroupCoaction i).invariantSubalgebra =
      (ψ : A →ₐ[k] H).range := by
    refine le_antisymm (fun b hb ↦ ?_) ?_
    · obtain ⟨c, rfl⟩ := hφ b hb
      rw [← (subgroupCoaction i).reynolds_of_mem hμ hb]
      clear hb
      induction c using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, map_add]
        exact add_mem hx hy
      | tmul a c =>
        induction c using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy =>
          rw [TensorProduct.tmul_add, map_add, map_add]
          exact add_mem hx hy
        | single y r =>
          have hr : a ⊗ₜ[k] AddMonoidAlgebra.single y r =
              (r • a) ⊗ₜ AddMonoidAlgebra.single y 1 := by
            rw [TensorProduct.smul_tmul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hr, RightComodule.reynolds_apply, coact_tmul hg, LinearMap.lTensor_tmul,
            TensorProduct.rid_tmul]
          by_cases hy : y = 0
          · subst hy
            rw [map_zero, zeroCoefficient_single_zero, one_smul]
            exact ⟨r • a, hψ _⟩
          · rw [zeroCoefficient_single k fun h ↦ hy (hg' (h.trans (map_zero g).symm)), zero_smul]
            exact zero_mem _
    · rintro _ ⟨a, rfl⟩
      change (subgroupCoaction i).coact (ψ a) = ψ a ⊗ₜ 1
      rw [hψ, AddMonoidAlgebra.one_def, coact_tmul hg, map_zero, AddMonoidAlgebra.one_def]
  rw [← key]
  exact isTorsor_invariantSubalgebra _ hμ (surjective_shear_subgroupCoaction _ hi)

end Factor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H X : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X]

/-- **The points of the torus at which the roots are trivial are central.** -/
theorem commute_kernelHom {X' : Type u} [AddCommGroup X'] (hH : IsReductive k H) {P : Pinning k H X}
    {f : X' →+ X} (hf : P.simpleRoots ⊆ range f) (R : CommAlgCat.{u} k)
    (z : HopfAlgebra.Points k (AddMonoidAlgebra k (X ⧸ f.range)) R) (g : HopfAlgebra.Points k H R) :
    Commute (pointsPrecomp (IsIsogeny.kernelHom P f) R z) g := by
  let s : AddMonoidAlgebra k (X ⧸ f.range) →ₐ[k] R := z.val.ofConv
  let t : Multiplicative X →* R := (s : _ →* R).comp ((AddMonoidAlgebra.of k (X ⧸ f.range)).comp
    (QuotientAddGroup.mk' f.range).toMultiplicative)
  have hz : torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t =
      pointsPrecomp (IsIsogeny.kernelHom P f) R z := by
    have hs : AddMonoidAlgebra.lift k R X t = s.comp (AddMonoidAlgebra.mapDomainBialgHom k
        (QuotientAddGroup.mk' f.range) : AddMonoidAlgebra k X →ₐ[k] _) :=
      algHom_ext_single fun x ↦ by simp [t]
    refine Units.ext ((Points.val_ofAlgHom _).trans (congrArg toConv ?_))
    rw [hs]
    exact AlgHom.ext fun a ↦ rfl
  have hG : (innerAction P.torus).act t g = g := by
    refine Units.ext (WithConv.ext (AlgHom.ext fun a ↦ ?_))
    refine ((innerAction P.torus).pointHom_act_apply t g a).trans ?_
    refine Eq.trans (Finsupp.sum_congr fun x _ ↦ ?_) ((map_finsuppSum (pointHom g) _ _).symm.trans
      (congrArg (pointHom g) ((innerAction P.torus).sum_coaction a)))
    by_cases hx : x ∈ f.range
    · have : t (Multiplicative.ofAdd x) = 1 := by
        change s (AddMonoidAlgebra.single (x : X ⧸ f.range) 1) = 1
        rw [(QuotientAddGroup.eq_zero_iff x).2 hx]
        exact map_one s
      rw [this, mul_one]
    · rw [eq_zero_of_mem_grading hH P (L := f.range) hf hx
        ((innerAction P.torus).coeff_coaction_mem a x), map_zero, zero_mul]
  rw [← hz]
  exact mul_inv_eq_iff_eq_mul.1 hG

variable {A Z Y W : Type u} [CommRing A] [HopfAlgebra k A] [AddCommGroup Z] [Module.Free ℤ Z]
  [Module.Finite ℤ Z] [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y] [AddCommGroup W]
  [Module.Free ℤ W] [Module.Finite ℤ W] {P : Pinning k H X} {P₁ : Pinning k A Z}
  {T : Pinning k (AddMonoidAlgebra k Y) Y} {Q : Pinning k (A ⊗[k] AddMonoidAlgebra k Y) W}
  {j₁ : Z →+ W} {j₂ : Y →+ W} {φ : A ⊗[k] AddMonoidAlgebra k Y →ₐc[k] H} {f : W →+ X}
  [ConnectedSpace (PrimeSpectrum (A ⊗[k] AddMonoidAlgebra k Y))] [Algebra.FiniteType k A]

/-- **The kernel of the projection of a covering of a product with a torus** to the first factor is
a central torus that covers the second factor. -/
theorem IsIsogeny.exists_centralTorus (hH : IsReductive k H)
    (hA : IsReductive k (A ⊗[k] AddMonoidAlgebra k Y)) (hQ : IsProduct P₁ T Q j₁ j₂)
    (hT : Function.Injective T.torus) (h : IsIsogeny P Q φ f) {ψ : A →ₐc[k] H}
    (hψ : ∀ a, ψ a = φ (a ⊗ₜ 1)) {ψ' : AddMonoidAlgebra k Y →ₐc[k] H}
    (hψ' : ∀ b, ψ' b = φ (1 ⊗ₜ b)) :
    ∃ (i : H →ₐc[k] AddMonoidAlgebra k (X ⧸ (f.comp j₁).range)) (g : Y →+ X ⧸ (f.comp j₁).range),
      Function.Surjective i ∧ Function.Injective ψ ∧
      (isAlgebraCoaction_subgroupCoaction i).IsTorsor (ψ : A →ₐ[k] H).range ∧
      (∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k _ R) (g : HopfAlgebra.Points k H R),
        Commute (pointsPrecomp i R z) g) ∧
      Function.Injective g ∧ Finite (_ ⧸ g.range) ∧
      i.comp ψ' = AddMonoidAlgebra.mapDomainBialgHom k g := by
  let i := kernelHom P (f.comp j₁)
  let τ : Y →+ Y := AddMonoidAlgebra.mapDomainOfBialgHom T.torus
  have hτ (y : Y) : T.torus (AddMonoidAlgebra.single y 1) = AddMonoidAlgebra.single (τ y) 1 :=
    (AddMonoidAlgebra.single_mapDomainOfBialgHom ..).symm
  have hτ' : Function.Surjective τ := fun y ↦ by
    let e := BialgEquiv.ofBijective T.torus ⟨hT, T.torus_surjective⟩
    refine ⟨AddMonoidAlgebra.mapDomainOfBialgHom (e.symm : AddMonoidAlgebra k Y →ₐc[k] _) y,
      AddMonoidAlgebra.single_left_injective (one_ne_zero (α := k)) ?_⟩
    dsimp only
    rw [← hτ, AddMonoidAlgebra.single_mapDomainOfBialgHom]
    exact e.apply_symm_apply _
  let g : Y →+ X ⧸ (f.comp j₁).range := (QuotientAddGroup.mk' _).comp (f.comp (j₂.comp τ))
  have hg (a : A) (y : Y) : i (φ (a ⊗ₜ AddMonoidAlgebra.single y 1)) =
      AddMonoidAlgebra.single (g y) (Coalgebra.counit (R := k) a) := by
    have h₁ (b : AddMonoidAlgebra k Z) : AddMonoidAlgebra.mapDomainBialgHom k
        (QuotientAddGroup.mk' (f.comp j₁).range) (AddMonoidAlgebra.mapDomainBialgHom k f
          (AddMonoidAlgebra.mapDomainBialgHom k j₁ b)) =
            algebraMap k _ (Coalgebra.counit (R := k) b) := by
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | single x r =>
        have hx : ((f (j₁ x) : X) : X ⧸ (f.comp j₁).range) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩
        simp [hx, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def]
    change AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' _) (P.torus (φ _)) = _
    rw [h.torus_apply, hQ.torus_tmul, hτ, map_mul, map_mul, h₁, CoalgHomClass.counit_comp_apply]
    simp [g]
  have hg' : Function.Injective g := (injective_iff_map_eq_zero g).2 fun y hy ↦ by
    obtain ⟨z, hz⟩ := (QuotientAddGroup.eq_zero_iff _).1 hy
    have h₁ : (z, (0 : Y)) = (0, τ y) := hQ.bijective.1 (by simpa using h.injective hz)
    have h₂ : τ y = 0 := (Prod.ext_iff.1 h₁).2.symm
    replace h₂ : T.torus (AddMonoidAlgebra.single y 1) = T.torus (AddMonoidAlgebra.single 0 1) := by
      rw [hτ, hτ, map_zero, h₂]
    exact AddMonoidAlgebra.single_left_injective one_ne_zero (hT h₂)
  have hi : Function.Surjective i :=
    (mapDomainBialgHom_surjective (QuotientAddGroup.mk'_surjective _)).comp P.torus_surjective
  refine ⟨i, g, hi, fun a b hab ↦ ?_, isTorsor_leftFactor hg hi hg' (fun b hb ↦ ?_) hψ,
    commute_kernelHom hH ?_, hg', ?_, BialgHom.ext fun b ↦ ?_⟩
  · rw [hψ, hψ] at hab
    have hab' := congrArg (leftFactor k A (AddMonoidAlgebra k Y)) (h.injective_hom hH hA hab)
    rwa [leftFactor_tmul, leftFactor_tmul, Bialgebra.counit_one, one_smul, one_smul] at hab'
  · let m : X ⧸ (f.comp j₁).range →+ X ⧸ f.range := QuotientAddGroup.map _ _ (.id X) (by
      rintro _ ⟨z, rfl⟩
      exact ⟨j₁ z, rfl⟩)
    have hm : kernelHom P f = (AddMonoidAlgebra.mapDomainBialgHom k m).comp i :=
      BialgHom.ext fun a ↦ (AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom m
        (QuotientAddGroup.mk' _) (P.torus a)).symm
    obtain ⟨⟨_, c, rfl⟩, hc⟩ := (h.isTorsor hH hA).mem_range_algebraMap (a := b) (by
      change (kernelHom P f).toCoalgHom.toLinearMap.lTensor H (Coalgebra.comul b) = b ⊗ₜ 1
      rw [hm]
      have hb' : i.toCoalgHom.toLinearMap.lTensor H (Coalgebra.comul b) = b ⊗ₜ 1 := hb
      refine (LinearMap.lTensor_comp_apply H
        (AddMonoidAlgebra.mapDomainBialgHom k m).toCoalgHom.toLinearMap
          i.toCoalgHom.toLinearMap _).trans ?_
      rw [hb', LinearMap.lTensor_tmul]
      exact congrArg (b ⊗ₜ ·) (map_one (AddMonoidAlgebra.mapDomainBialgHom k m)))
    exact ⟨c, hc⟩
  · have : AddMonoid.FG Y := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›)
    have : Algebra.FiniteType k (AddMonoidAlgebra k Y) := AddMonoidAlgebra.finiteType_of_fg k Y
    rw [← h.image_simpleRoots hH, hQ.simpleRoots_eq]
    rintro _ ⟨_, ⟨z, -, rfl⟩ | ⟨y, hy, rfl⟩, rfl⟩
    · exact ⟨z, rfl⟩
    · have hy' := T.positiveRoots_subset (T.simpleRoots_subset hy)
      rw [BorelTorus.roots_eq_empty_of_injective hT] at hy'
      exact absurd hy' (notMem_empty y)
  · have := h.finite_quotient
    let q : X ⧸ f.range →+ (X ⧸ (f.comp j₁).range) ⧸ g.range := QuotientAddGroup.lift _
      ((QuotientAddGroup.mk' _).comp (QuotientAddGroup.mk' _)) (by
        rintro _ ⟨w, rfl⟩
        obtain ⟨⟨z, y⟩, rfl⟩ := hQ.bijective.2 w
        obtain ⟨y, rfl⟩ := hτ' y
        refine (QuotientAddGroup.eq_zero_iff _).2 ⟨y, ?_⟩
        refine QuotientAddGroup.eq_iff_sub_mem.2 ⟨-z, ?_⟩
        simp)
    refine Finite.of_surjective q fun x ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨x, rfl⟩
  · induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single y r =>
      have hr : (1 : A) ⊗ₜ[k] AddMonoidAlgebra.single y r =
          (r • 1) ⊗ₜ AddMonoidAlgebra.single y 1 := by
        rw [TensorProduct.smul_tmul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      change i (ψ' _) = _
      rw [hψ', hr, hg]
      simp

end MainEquivalence
