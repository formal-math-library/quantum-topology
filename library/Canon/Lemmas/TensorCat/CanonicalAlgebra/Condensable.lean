/-
The canonical algebra of two embeddings is connected étale.
-/
import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebra
import Canon.Lemmas.TensorCat.FPGauss.Deligne
import Canon.Lemmas.TensorCat.RankBound
import Canon.Lemmas.TensorCat.StrongFrobenius.Core

/-!
# The canonical algebra in a Deligne product is connected étale

Let `B`, `N` and `N'` be braided fusion categories over an algebraically closed field of
characteristic zero, `ι : B ⥤ N` a braided functor, `ι' : B ⥤ N'` a fully faithful one, and
`T` a product of `N`, with the reversed braiding, and `N'`.

* `TensorCat.CanonicalAlgebra.exists_isCondensable_FPdim_eq`: the sum of the `T (ι x*, ι' x)`
  over the simple objects `x` of `B` is a connected étale algebra of Frobenius–Perron
  dimension `FPdim B`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal CategoryTheory.Semisimple
open scoped TensorProduct

universe w v₁ v u₁ u₂ u₃ u₄

namespace TensorCat

namespace CanonicalAlgebra

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion k B]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalCategory N]
  [BraidedCategory N] [IsFusion k N]
  {N' : Type u₃} [Category.{v} N'] [Preadditive N'] [Linear k N'] [MonoidalCategory N']
  [BraidedCategory N'] [IsFusion k N']
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [IsFusion k P]

/-- **The canonical algebra of two embeddings.** For braided linear functors `ι : B ⥤ N` and
`ι' : B ⥤ N'`, the second fully faithful, and a braided Deligne product `T` of `N` with the
reversed braiding and `N'`, there is a connected étale algebra of dimension `FPdim B` which is
centralized by everything that centralizes all `T (ι a, ι' b)`. -/
theorem exists_isCondensable_FPdim_eq (ι : B ⥤ N) [ι.Braided] [ι.Additive] [ι.Linear k]
    (ι' : B ⥤ N') [ι'.Braided] [ι'.Additive] [ι'.Linear k] [ι'.Full] [ι'.Faithful]
    (T : RevBraided N × N' ⥤ P) [T.Monoidal] (hT : IsDeligneProduct k T)
    (hb : IsProdBraided T) :
    ∃ (A : P) (_ : MonObj A), IsCondensable k A ∧ FPdim A = FPdimCat k B ∧
      ∀ Z : P, (∀ a b : B, Centralize Z ((pairFunctor ι ι' T).obj (a, b))) → Centralize Z A := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := B)
  have := IsMultitensor.monoidalLinear (k := k) (C := B)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := P)
  have := IsMultitensor.monoidalLinear (k := k) (C := P)
  have := hT.hasFiniteBiproducts
  have hBiso : IsFusion k (RevBraided N) := inferInstance
  let _ : RightRigidCategory B := (IsMultitensor.rigidCategory k B).toRightRigidCategory
  have : Finite (SimpleClass B) := SimpleClass.finite_of_isFiniteAbelian k B
  let _ : Fintype (SimpleClass B) := Fintype.ofFinite _
  let X : SimpleClass B → B := fun c => c.out
  let X' : SimpleClass B → B := fun c => (c.out)ᘁ
  have hE := isBilinear_pairFunctor ι ι' hT
  have hss := isSplitSemisimple_out k (C := B) inferInstance
  let L : P := coendObj (pairFunctor ι ι' T) X X'
  let _ : MonObj L := monObj (pairFunctor ι ι' T) X' hE hss
  have hcomm : IsCommMonObj L := isCommMonObj X' hE hss
    fun a a' b b' => μ_pairFunctor_comp_emap_braiding ι ι' hb a a' b b'
  have hunitB : Function.Bijective (algebraMap k (End (𝟙_ B))) := IsTensor.unit_end
  have hsimple : Simple (𝟙_ B) := IsFusion.simple_unit k B
  have hsep : IsSeparableAlgebra L := by
    let ψ : ∀ a : SimpleClass B, a.out ≅ ((a.outᘁ : B)ᘁ : B) := fun a =>
      (nonempty_iso_rightDual_rightDual k a.out).some
    refine isSeparableAlgebra X' hE hss
      ⟨SimpleClass.mk (𝟙_ B), SimpleClass.nonempty_out_mk_iso (𝟙_ B)⟩
      (fun i => SimpleClass.id_out_ne_zero i)
      (fun i => endScalar k (η_ (X i) (X' i) ≫ (β_ (X' i) (X i)).inv ≫ ε_ (X i) (X' i)))
      (fun i => endScalar k (η_ (X i) (X' i) ≫ (β_ (X i) (X' i)).hom ≫ ε_ (X i) (X' i)))
      (fun i => (endScalar_smul_id_eq hunitB _).symm)
      (fun i => (endScalar_smul_id_eq hunitB _).symm) ?_
    have key := sum_endScalar_quantumTrace_mul_ne_zero k ψ
    intro h0
    apply key
    rw [← h0]
    refine Finset.sum_congr rfl fun a _ => ?_
    let _ : ExactPairing (X' a) (X a) := BraidedCategory.exactPairing_swap (X a) (X' a)
    rw [endScalar_quantumTrace_mul_eq_trace_mul k (Iso.refl a.out) (ψ a) (Y₂ := X' a), mul_comm]
    congr 2
    · rw [leftTrace, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      exact Category.assoc _ _ _
    · rw [rightTrace, id_whiskerRight, Category.id_comp]
      rfl
  -- the morphisms from the unit object
  have hdual : ∀ c : SimpleClass B, Simple (X' c) := fun c =>
    IsMultitensor.simple_of_exactPairing k (X c) (X' c)
  have h0 : ∀ c, c ≠ SimpleClass.unit k B →
      Module.finrank k (𝟙_ N' ⟶ ι'.obj (X c)) = 0 := by
    intro c hc
    let l : (𝟙_ B ⟶ X c) →ₗ[k] (ι'.obj (𝟙_ B) ⟶ ι'.obj (X c)) := ι'.mapLinearMap k
    have hl : Function.Bijective l := ⟨fun f g h => ι'.map_injective h, ι'.map_surjective⟩
    rw [(Linear.homCongr k (Functor.Monoidal.εIso ι') (Iso.refl (ι'.obj (X c)))).finrank_eq,
      ← (LinearEquiv.ofBijective l hl).finrank_eq]
    have : IsEmpty (𝟙_ B ≅ X c) := ⟨fun e => hc (SimpleClass.eq_of_nonempty_out_iso
      ⟨e.symm ≪≫ (SimpleClass.nonempty_unit_out_iso k (C := B)).some.symm⟩)⟩
    have : Subsingleton (𝟙_ B ⟶ X c) := ⟨fun f g => by
      by_contra hfg
      have := IsLocallyFinite.hasKernels k B
      have := isIso_of_hom_simple (sub_ne_zero.2 hfg)
      exact IsEmpty.false (asIso (f - g))⟩
    exact Module.finrank_zero_of_subsingleton
  obtain ⟨u⟩ := SimpleClass.nonempty_unit_out_iso k (C := B)
  have hend : ∀ (D : Type u₂) [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
      [IsFusion k D], Module.finrank k (𝟙_ D ⟶ 𝟙_ D) = 1 := fun D _ _ _ _ _ => by
    have := IsLocallyFinite.hasKernels k D
    have := fun X Y : D => IsLocallyFinite.finite_hom (k := k) X Y
    have : Simple (𝟙_ D) := IsFusion.simple_unit k D
    exact finrank_endomorphism_simple_eq_one k (𝟙_ D)
  have hterm : ∀ c, Module.finrank k (𝟙_ P ⟶ summand (pairFunctor ι ι' T) X X' c) =
      Module.finrank k (𝟙_ (RevBraided N) ⟶ (RevBraided.toRev ι).obj (X' c)) *
        Module.finrank k (𝟙_ N' ⟶ ι'.obj (X c)) := by
    intro c
    obtain ⟨e, -⟩ := hT.exists_homEquiv (𝟙_ (RevBraided N)) ((RevBraided.toRev ι).obj (X' c))
      (𝟙_ N') (ι'.obj (X c))
    rw [(Linear.homCongr k (Functor.Monoidal.εIso T)
      (Iso.refl ((pairFunctor ι ι' T).obj (X' c, X c)))).finrank_eq]
    exact e.finrank_eq.symm.trans Module.finrank_tensorProduct
  have hconn : Module.finrank k (𝟙_ P ⟶ L) = 1 := by
    have := fun X Y : P => IsLocallyFinite.finite_hom (k := k) X Y
    let l : (𝟙_ P ⟶ L) ≃ₗ[k] ∀ c, (𝟙_ P ⟶ summand (pairFunctor ι ι' T) X X' c) :=
      { toFun := fun f c => f ≫ biproduct.π _ c
        map_add' := fun f g => funext fun c => Preadditive.add_comp _ _ _ _ _ _
        map_smul' := fun r f => funext fun c => Linear.smul_comp _ _ _ _ _ _
        invFun := fun g => biproduct.lift g
        left_inv := fun f => biproduct.hom_ext _ _ fun c => biproduct.lift_π _ _
        right_inv := fun g => funext fun c => biproduct.lift_π _ _ }
    rw [l.finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_eq_single (SimpleClass.unit k B) (fun c _ hc => by rw [hterm, h0 c hc, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), hterm]
    let u' : X' (SimpleClass.unit k B) ≅ 𝟙_ B :=
      rightDualIso inferInstance (exactPairingCongrLeft (X' := 𝟙_ B) u)
    rw [(Linear.homCongr k (Iso.refl (𝟙_ (RevBraided N))) ((RevBraided.toRev ι).mapIso u' ≪≫
        (Functor.Monoidal.εIso (RevBraided.toRev ι)).symm)).finrank_eq,
      (Linear.homCongr k (Iso.refl (𝟙_ N')) (ι'.mapIso u ≪≫
        (Functor.Monoidal.εIso ι').symm)).finrank_eq, hend (RevBraided N)]
    have := IsLocallyFinite.hasKernels k N'
    have := fun X Y : N' => IsLocallyFinite.finite_hom (k := k) X Y
    have : Simple (𝟙_ N') := IsFusion.simple_unit k N'
    rw [finrank_endomorphism_simple_eq_one k (𝟙_ N'), mul_one]
  refine ⟨L, inferInstance, ⟨hcomm, hsep, hconn⟩, ?_, fun Z hZ => ?_⟩
  · let e := Fintype.equivFin (SimpleClass B)
    let S : Fin (Fintype.card (SimpleClass B)) → P := fun i =>
      summand (pairFunctor ι ι' T) X X' (e.symm i)
    let φ : ⨁ S ≅ L :=
      biproduct.whiskerEquiv e.symm fun i => Iso.refl (summand (pairFunctor ι ι' T) X X' (e.symm i))
    rw [← FrobeniusPerron.FPdim_eq_of_iso φ]
    refine (FPdim_bicone k (biproduct.bicone S) (biproduct.isBilimit S)).trans ?_
    rw [FPdimCat, finsum_eq_sum_of_fintype, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    let _ := IsLocallyFinite.toAbelian k B
    let _ := IsLocallyFinite.toAbelian k (RevBraided N)
    let _ := IsLocallyFinite.toAbelian k N'
    have := preservesFiniteLimits_of_isSemisimple k (RevBraided.toRev ι)
    have := preservesFiniteColimits_of_isSemisimple k (RevBraided.toRev ι)
    have := preservesFiniteLimits_of_isSemisimple k ι'
    have := preservesFiniteColimits_of_isSemisimple k ι'
    change FPdim (T.obj ((RevBraided.toRev ι).obj (X' (e.symm i)), ι'.obj (X (e.symm i)))) = _
    rw [hT.FPdim_map_prod, FrobeniusPerron.FPdim_map_obj k k (RevBraided.toRev ι),
      FrobeniusPerron.FPdim_map_obj k k ι',
      show FPdim (X' (e.symm i)) = FPdim (X (e.symm i)) from
        GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion k (X (e.symm i))
          (X' (e.symm i)), sq]
  · exact Centralize.symm (Centralize.of_isBilimit (biproduct.isBilimit _)
      fun c => (hZ (X' c) (X c)).symm)

end CanonicalAlgebra

end TensorCat
