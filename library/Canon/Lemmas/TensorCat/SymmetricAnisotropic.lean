/-
Completely anisotropic symmetric fusion categories.
-/
import Canon.Lemmas.BraidRep.ShiftCentral
import Canon.Lemmas.CategoryTheory.TensorBraided
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.DrinfeldCenter.PointedBoson
import Canon.Lemmas.TensorCat.CanonicalAlgebra.Condensable
import Canon.Lemmas.TensorCat.CyclicAlgebraComm
import Canon.Lemmas.TensorCat.CyclicAlgebraSeparable
import Canon.Lemmas.TensorCat.PointedBraided.SelfBraiding
import Canon.Lemmas.TensorCat.CentralMod.Cancellation
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.GroupTheoretical.CentralAlgebra
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.WittGroup.AnisotropicCentralizing

/-!
# Completely anisotropic symmetric fusion categories

Let `S` be a symmetric fusion category over an algebraically closed field of characteristic zero
in which every connected étale algebra is the unit object.

* `TensorCat.hom_eq_zero_of_symmetric_of_anisotropic`: a commutative separable algebra of `S`
  receives no morphism from a simple object other than the unit object.
* `TensorCat.isInvertible_of_symmetric_of_anisotropic`: every simple object is invertible.
* `TensorCat.nonempty_iso_of_symmetric_of_anisotropic`: there is at most one simple object
  other than the unit object, as in `Vec` and `sVec`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal CategoryTheory.Semisimple
open scoped CategoryTheory.Obj

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {S : Type u} [Category.{v} S] [Preadditive S] [Linear k S] [MonoidalCategory S]
  [BraidedCategory S] [IsFusion k S]

include k in
/-- In a completely anisotropic symmetric fusion category a commutative separable algebra
receives no morphism from a simple object other than the unit object. -/
theorem hom_eq_zero_of_symmetric_of_anisotropic (hsym : ∀ X Y : S, Centralize X Y)
    (hA : ∀ (E : S) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ S))
    (A : S) [MonObj A] [IsCommMonObj A] (hsep : IsSeparableAlgebra A) (x : S) [Simple x]
    (hx : ¬ Nonempty (x ≅ 𝟙_ S)) (f : x ⟶ A) : f = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have := IsMultitensor.monoidalLinear (k := k) (C := S)
  have := IsLocallyFinite.hasKernels k S
  have := DrinfeldCenter.additive_ofBraided (C := S)
  have := DrinfeldCenter.linear_ofBraided (C := S) k
  let L : DrinfeldCenter S := (DrinfeldCenter.ofBraided S).obj A
  have hL : IsCommMonObj L := inferInstance
  have hG : ∀ y, Centralize ((DrinfeldCenter.ofBraided S).obj y) L := fun y =>
    (hsym y A).map _
  have hM : IsMultifusion k (ProjMod ((DrinfeldCenter.forget S).obj L)) :=
    CentralMod.isMultifusion L k
      (CentralMod.forget_isSeparableAlgebra L (GroupTheoretical.isSeparableAlgebra_obj _ A hsep))
  obtain ⟨n, c, -, hsum, -⟩ :=
    exists_fin_unitComponent k (C := ProjMod ((DrinfeldCenter.forget S).obj L))
  let g : (CentralMod.free L).obj x ⟶ 𝟙_ (ProjMod ((DrinfeldCenter.forget S).obj L)) :=
    (CentralMod.freeHomEquiv L k x).symm f
  suffices hg : ∀ j, g ≫ (c j).idem = 0 by
    have h0 : g = 0 := by
      rw [← Category.comp_id g, ← hsum, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j _ => hg j
    exact (CentralMod.freeHomEquiv L k x).symm.map_eq_zero_iff.1 h0
  intro j
  let R : Retract (c j).obj (𝟙_ (ProjMod ((DrinfeldCenter.forget S).obj L))) := (c j).retract
  have hfus := isFusion_component k R ((c j).simple_obj k)
  have := IsMultitensor.monoidalPreadditiveB (k := k)
    (C := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
  let Φ : S ⥤ DrinfeldCenter (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
    CentralMod.central (DrinfeldCenter.ofBraided S) hG ⋙ componentCenter R
  let F : S ⥤ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
    Φ ⋙ DrinfeldCenter.forget _
  have : F.Full := full_central_of_anisotropic k Φ hA
  let q : F.obj x ⟶ F.obj (𝟙_ S) := ObjectProperty.homMk (g ▷ (c j).obj)
  obtain ⟨r, hr⟩ := F.map_surjective q
  have hr0 : r = 0 := by
    by_contra hr0
    have : Simple (𝟙_ S) := IsFusion.simple_unit k S
    have : IsIso r := isIso_of_hom_simple hr0
    exact hx ⟨asIso r⟩
  have hq : g ▷ (c j).obj = 0 := by
    rw [hr0, F.map_zero] at hr
    exact (congrArg InducedCategory.Hom.hom hr).symm
  have key : g ≫ ComponentCenter.act R (𝟙_ _) = 0 := by
    rw [← ComponentCenter.proj_incl, ← Category.assoc, ComponentCenter.proj_naturality, hq,
      comp_zero, zero_comp]
  rw [ComponentCenter.act_unit] at key
  rw [← (c j).π_comp_ι]
  exact key

include k in
/-- In a completely anisotropic symmetric fusion category the simple objects are invertible: the
sum of the `X* ⊗ X` over the simple objects `X` is a commutative separable algebra, so each
`X* ⊗ X` is a multiple of the unit object. -/
theorem isInvertible_of_symmetric_of_anisotropic (hsym : ∀ X Y : S, Centralize X Y)
    (hA : ∀ (E : S) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ S))
    (x : S) [Simple x] : IsInvertible x := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have := IsMultitensor.monoidalLinear (k := k) (C := S)
  have := IsLocallyFinite.hasFiniteBiproducts k S
  have := IsLocallyFinite.hasKernels k S
  have := fun X Y : S => IsLocallyFinite.finite_hom (k := k) X Y
  let _ : RightRigidCategory S := (IsMultitensor.rigidCategory k S).toRightRigidCategory
  let _ : SymmetricCategory S := { symmetry := hsym }
  have : Finite (SimpleClass S) := SimpleClass.finite_of_isFiniteAbelian k S
  let _ : Fintype (SimpleClass S) := Fintype.ofFinite _
  let X : SimpleClass S → S := fun c => c.out
  let X' : SimpleClass S → S := fun c => (c.out)ᘁ
  have hE : CanonicalAlgebra.IsBilinear (tensor S) k :=
    { map_add_left := fun a a' b => by simp [tensor, MonoidalPreadditive.add_tensor]
      map_add_right := fun a b b' => by simp [tensor, MonoidalPreadditive.tensor_add]
      map_smul_left := fun c a b => by simp [tensor, MonoidalLinear.smul_whiskerRight, MonoidalCategory.tensorHom_def]
      map_smul_right := fun c a b => by
        simp [tensor, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.tensorHom_def] }
  have hss := isSplitSemisimple_out k (C := S) inferInstance
  let L : S := CanonicalAlgebra.coendObj (tensor S) X X'
  let _ : MonObj L := CanonicalAlgebra.monObj (tensor S) X' hE hss
  have hcomm : IsCommMonObj L := CanonicalAlgebra.isCommMonObj X' hE hss fun a a' b b' => by
    have hinv : (β_ a' a).inv = (β_ a a').hom :=
      (Iso.hom_comp_eq_id _).1 (SymmetricCategory.symmetry a' a) |>.symm
    simp only [CanonicalAlgebra.emap, tensor_μ, hinv]
    exact tensorμ_braiding a b a' b'
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ S))) := IsTensor.unit_end
  have hsimple : Simple (𝟙_ S) := IsFusion.simple_unit k S
  have hsep : IsSeparableAlgebra L := by
    let ψ : ∀ a : SimpleClass S, a.out ≅ ((a.outᘁ : S)ᘁ : S) := fun a =>
      (nonempty_iso_rightDual_rightDual k a.out).some
    refine CanonicalAlgebra.isSeparableAlgebra X' hE hss
      ⟨SimpleClass.mk (𝟙_ S), SimpleClass.nonempty_out_mk_iso (𝟙_ S)⟩
      (fun i => SimpleClass.id_out_ne_zero i)
      (fun i => endScalar k (η_ (X i) (X' i) ≫ (β_ (X' i) (X i)).inv ≫ ε_ (X i) (X' i)))
      (fun i => endScalar k (η_ (X i) (X' i) ≫ (β_ (X i) (X' i)).hom ≫ ε_ (X i) (X' i)))
      (fun i => (endScalar_smul_id_eq hunit _).symm)
      (fun i => (endScalar_smul_id_eq hunit _).symm) ?_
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
  let c : SimpleClass S := SimpleClass.mk x
  have hzero : ∀ a, a ≠ SimpleClass.unit k S → Module.finrank k (a.out ⟶ X' c ⊗ X c) = 0 := by
    intro a ha
    have hna : ¬ Nonempty (a.out ≅ 𝟙_ S) := fun ⟨e⟩ => ha (SimpleClass.eq_of_nonempty_out_iso
      ⟨e ≪≫ (SimpleClass.nonempty_unit_out_iso k (C := S)).some.symm⟩)
    have : Subsingleton (a.out ⟶ X' c ⊗ X c) := ⟨fun f g => by
      refine (cancel_mono (CanonicalAlgebra.inj (tensor S) X X' c)).1 ?_
      exact (hom_eq_zero_of_symmetric_of_anisotropic k hsym hA L hsep a.out hna _).trans
        (hom_eq_zero_of_symmetric_of_anisotropic k hsym hA L hsep a.out hna _).symm⟩
    exact Module.finrank_zero_of_subsingleton
  let _ : ExactPairing (X' c) (X c) := BraidedCategory.exactPairing_swap (X c) (X' c)
  have : Simple (X' c) := IsMultitensor.simple_of_exactPairing k (X c) (X' c)
  obtain ⟨u⟩ := SimpleClass.nonempty_unit_out_iso k (C := S)
  have h1 : Module.finrank k ((SimpleClass.unit k S).out ⟶ X' c ⊗ X c) = 1 :=
    (Linear.homCongr k u (Iso.refl _)).finrank_eq.trans
      (finrank_unit_hom_tensor_of_simple (X' c) (X c))
  have hsq : FPdim (X c) * FPdim (X c) = 1 := by
    have h := FrobeniusPerron.FPdim_eq_sum_finrank_mul k (X' c ⊗ X c)
    rw [Finset.sum_eq_single (SimpleClass.unit k S) (fun a _ ha => by rw [hzero a ha]; simp)
      (fun h => absurd (Finset.mem_univ _) h), h1, FrobeniusPerron.FPdim_eq_of_iso u,
      FrobeniusPerron.FPdim_unit k, FrobeniusPerron.FPdim_tensor k,
      show FPdim (X' c) = FPdim (X c) from
        GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion k (X c) (X' c)] at h
    simpa using h
  refine (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k x).2 ?_
  rw [← FrobeniusPerron.FPdim_eq_of_iso (SimpleClass.nonempty_out_mk_iso x).some]
  nlinarith [FrobeniusPerron.FPdim_nonneg (X c)]

include k in
/-- In a completely anisotropic symmetric fusion category an invertible object that braids
trivially with itself is the unit object: otherwise its powers make a commutative separable
algebra. -/
theorem nonempty_iso_unit_of_braiding_eq_id (hsym : ∀ X Y : S, Centralize X Y)
    (hA : ∀ (E : S) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ S))
    {z : S} (hz : IsInvertible z) (hβ : (β_ z z).hom = 𝟙 (z ⊗ z)) :
    Nonempty (z ≅ 𝟙_ S) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have := IsMultitensor.monoidalLinear (k := k) (C := S)
  have := IsLocallyFinite.hasFiniteBiproducts k S
  have := hz.simple k
  obtain ⟨n, hn, ⟨e⟩⟩ := hz.exists_tensorPow_iso_unit k
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain _ | m := m
  · exact ⟨(ρ_ z).symm ≪≫ e⟩
  by_contra hne
  have hφ := BraidRep.whiskerRight_comp_leftUnitor_hom_of_braiding_eq_id z hβ (m + 1 + 1) e.hom
  let _ := CyclicAlgebra.monObj z (m + 1) e.hom hφ
  have hcomm := CyclicAlgebra.isCommMonObj z (m + 1) e.hom hβ hφ
  have h0 := @hom_eq_zero_of_symmetric_of_anisotropic k _ _ _ S _ _ _ _ _ _ hsym hA
    (CyclicAlgebra.obj z (m + 1)) (CyclicAlgebra.monObj z (m + 1) e.hom hφ) hcomm
    (CyclicAlgebra.isSeparableAlgebra z (m + 1) e.hom k hφ (Nat.cast_ne_zero.2 (by omega)))
    z _ hne ((ρ_ z).inv ≫ CyclicAlgebra.incl z (m + 1) 1)
  have h1 : CyclicAlgebra.incl z (m + 1) 1 = 0 :=
    (cancel_epi (ρ_ z).inv).1 (h0.trans comp_zero.symm)
  have h2 : 𝟙 (z ⊗ 𝟙_ S) = 0 :=
    (CyclicAlgebra.incl_proj_self z (m + 1) 1).symm.trans (by rw [h1, zero_comp]; rfl)
  refine id_nonzero z ?_
  rw [← (ρ_ z).inv_hom_id, ← Category.id_comp (ρ_ z).hom, h2, zero_comp, comp_zero]

include k in
/-- **A completely anisotropic symmetric fusion category is `Vec` or `sVec`**: any two simple
objects other than the unit object are isomorphic. -/
theorem nonempty_iso_of_symmetric_of_anisotropic (hsym : ∀ X Y : S, Centralize X Y)
    (hA : ∀ (E : S) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ S))
    (x y : S) [Simple x] [Simple y] (hx : ¬ Nonempty (x ≅ 𝟙_ S))
    (hy : ¬ Nonempty (y ≅ 𝟙_ S)) : Nonempty (x ≅ y) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have := IsMultitensor.monoidalLinear (k := k) (C := S)
  have hinv : ∀ (z : S) [Simple z], IsInvertible z := fun z _ =>
    isInvertible_of_symmetric_of_anisotropic k hsym hA z
  -- a simple object other than the unit object is a fermion
  have hferm : ∀ (z : S) [Simple z], ¬ Nonempty (z ≅ 𝟙_ S) →
      (β_ z z).hom = (-1 : k) • 𝟙 (z ⊗ z) := by
    intro z _ hz
    have := (hinv z).simple_tensor_left k z
    obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k (z ⊗ z) inferInstance (β_ z z).hom
    have hcc : c * c = 1 := by
      have h : (c * c - 1) • 𝟙 (z ⊗ z) = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]
        refine Eq.trans ?_ (hsym z z)
        rw [hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right (id_nonzero _))
    obtain rfl | rfl := mul_self_eq_one_iff.1 hcc
    · exact absurd (nonempty_iso_unit_of_braiding_eq_id k hsym hA (hinv z)
        (by rw [hc, one_smul])) hz
    · exact hc
  have hpair : ∀ (p q : S) [Simple p] [Simple q], ¬ Nonempty (p ≅ 𝟙_ S) →
      ¬ Nonempty (q ≅ 𝟙_ S) → Nonempty (p ⊗ q ≅ 𝟙_ S) := by
    intro p q _ _ hp hq
    refine nonempty_iso_unit_of_braiding_eq_id k hsym hA ((hinv p).tensor (hinv q)) ?_
    rw [braiding_tensor_self_of_smul (hferm p hp) (hferm q hq) (m := 1)
      (by rw [one_smul]; exact hsym q p)]
    simp
  obtain ⟨exy⟩ := hpair x y hx hy
  obtain ⟨eyy⟩ := hpair y y hy hy
  exact ⟨(ρ_ x).symm ≪≫ whiskerLeftIso x eyy.symm ≪≫ (α_ x y y).symm ≪≫
    whiskerRightIso exy y ≪≫ λ_ y⟩

end TensorCat
