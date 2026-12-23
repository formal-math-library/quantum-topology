import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.AffineGroup.TorsorLifting.Frame
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility
import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.RingTheory.HopfSubalgebraRestrict
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ReductiveTorsors.TorusInvariants
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# The quotient of a reductive group by its central torus

The centre of the Lie algebra of a connected reductive group is the Lie algebra of a central torus.
The functions invariant under this torus form a Hopf subalgebra, over which the group is a torsor
under the torus. They are the functions on a quotient group, which is semisimple.

## Main definitions

* `SatakeTheory.CoarseFunctor.centralInvariants`: the functions invariant under the central torus.

## Main results

* `SatakeTheory.CoarseFunctor.exists_quotient`: the quotient group.
* `SatakeTheory.CoarseFunctor.isKilling_quotient`: it is semisimple.
* `SatakeTheory.CoarseFunctor.exists_comp_val_eq`: its points lift.
* `SatakeTheory.CoarseFunctor.exists_mul_eq_of_comp_val_eq`: lifts differ by a point of the torus.
-/

noncomputable section

open HopfAlgebra TensorProduct WithConv Module RightComodule Coalgebra DerivedGeometry

universe u

namespace SatakeTheory.CoarseFunctor

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CharZero k] [IsAlgClosed k] in
/-- Central elements of the Lie algebra commute with the distributions that it generates. -/
theorem convMul_comm_of_mem_center {ξ : PointDerivation k H}
    (hξ : ξ ∈ LieAlgebra.center k (PointDerivation k H)) {φ : WithConv (H →ₗ[k] k)}
    (hφ : φ ∈ generatedDistributions (⊤ : Submodule k (PointDerivation k H))) :
    toConv (PointDerivation.toForm k H ξ) * φ = φ * toConv (PointDerivation.toForm k H ξ) := by
  induction hφ using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨η, -, rfl⟩ := hx
    refine ofConv_injective (LinearMap.ext fun a => sub_eq_zero.1 ?_)
    refine (PointDerivation.toForm_lie ξ η a).symm.trans ?_
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k _ _ ξ).1 hξ η]
    simp
  | algebraMap r => exact (Algebra.commutes r _).symm
  | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
  | mul x y _ _ hx hy => rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]

/-- The derivation of a central element is invariant on both sides. -/
theorem lid_rTensor_comul_of_mem_center {ξ : PointDerivation k H}
    (hξ : ξ ∈ LieAlgebra.center k (PointDerivation k H)) (f : H) :
    TensorProduct.lid k H ((PointDerivation.toForm k H ξ).rTensor H (comul f)) =
      invariantDerivation k H ξ f := by
  rw [← sub_eq_zero, ← Ideal.mem_bot, ← generatedIdeal_top (k := k) (H := H)]
  refine (mem_generatedIdeal _).2 fun φ hφ => ?_
  have h : φ.ofConv (TensorProduct.lid k H ((PointDerivation.toForm k H ξ).rTensor H (comul f))) =
      (toConv (PointDerivation.toForm k H ξ) * φ).ofConv f := by
    rw [LinearMap.convMul_apply]
    induction comul (R := k) f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  rw [map_sub, h, invariantDerivation_apply, apply_formTranslate, convMul_comm_of_mem_center hξ hφ,
    sub_self]

/-- Central elements of the Lie algebra commute with all linear forms on the functions. -/
theorem convMul_comm {ξ : PointDerivation k H}
    (hξ : ξ ∈ LieAlgebra.center k (PointDerivation k H)) (φ : WithConv (H →ₗ[k] k)) :
    toConv (PointDerivation.toForm k H ξ) * φ = φ * toConv (PointDerivation.toForm k H ξ) := by
  refine ofConv_injective (LinearMap.ext fun f => ?_)
  rw [← apply_formTranslate φ, ← invariantDerivation_apply, ← lid_rTensor_comul_of_mem_center hξ,
    LinearMap.convMul_apply]
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

variable (hH : IsReductive k H)

include hH in
/-- The centre of the Lie algebra of a connected reductive group is toral. -/
theorem isToral_center :
    PointDerivation.IsToral (LieAlgebra.center k (PointDerivation k H)).toSubmodule where
  lie_eq_zero ξ hξ η _ := by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k _ _ ξ).1 hξ η, neg_zero]
  semisimplePart_eq _ hξ := hH.semisimplePart_eq_self hξ

/-- The functions that are invariant under the central torus. -/
def centralInvariants : Subalgebra k H :=
  (isAlgebraCoaction_subgroupCoaction (toralTorusMap (isToral_center hH))).invariantSubalgebra

/-- The invariant functions are those killed by the central derivations. -/
theorem mem_centralInvariants {f : H} : f ∈ centralInvariants hH ↔
    ∀ ξ ∈ LieAlgebra.center k (PointDerivation k H), invariantDerivation k H ξ f = 0 := by
  refine (mem_invariants_subgroupCoaction (isToral_center hH)).trans
    (mem_functionWeightSpace.trans ⟨fun h ξ hξ => ?_, fun h ξ => ?_⟩)
  · exact (h ⟨ξ, hξ⟩).trans (zero_smul k f)
  · exact (h ξ ξ.2).trans (zero_smul k f).symm

/-- The translates of invariant functions are invariant. -/
theorem formTranslate_mem_centralInvariants {f : H} (hf : f ∈ centralInvariants hH)
    (φ : WithConv (H →ₗ[k] k)) : formTranslate k H φ f ∈ centralInvariants hH := by
  refine (mem_centralInvariants hH).2 fun ξ hξ => ?_
  rw [invariantDerivation_apply, ← Module.End.mul_apply, ← map_mul, convMul_comm hξ, map_mul,
    Module.End.mul_apply, ← invariantDerivation_apply, (mem_centralInvariants hH).1 hf ξ hξ,
    map_zero]

/-- The invariant functions are those of a quotient group. -/
theorem isHopfSubalgebra_centralInvariants : IsHopfSubalgebra (centralInvariants hH) where
  comul_mem x hx := by
    classical
    let ht := isToral_center hH
    let W := functionWeightSpace (LieAlgebra.center k (PointDerivation k H)).toSubmodule 0
    have hW {f : H} : f ∈ W ↔ f ∈ centralInvariants hH := (mem_invariants_subgroupCoaction ht).symm
    obtain ⟨z, hz⟩ := comul_mem_functionWeightSpace (hW.2 hx)
    let b := Module.Basis.ofVectorSpace k W
    have hb (i) : TensorProduct.equivFinsuppOfBasisRight b z i ∈ centralInvariants hH := by
      obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.coord i)
      convert formTranslate_mem_centralInvariants hH hx (toConv g) using 1
      refine (TensorProduct.equivFinsuppOfBasisRight_apply b z i).trans ?_
      refine Eq.trans ?_ (congrArg (fun y => TensorProduct.rid k H (g.lTensor H y)) hz)
      rw [← hg, LinearMap.lTensor_comp_apply]
    rw [← hz, ← (TensorProduct.equivFinsuppOfBasisRight b).symm_apply_apply z,
      TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum, map_sum]
    refine sum_mem fun i _ => ⟨⟨_, hb i⟩ ⊗ₜ ⟨b i, hW.1 (b i).2⟩, ?_⟩
    simp
  antipode_mem x hx := by
    refine (mem_centralInvariants hH).2 fun ξ hξ => ?_
    have h (z : H ⊗[k] H) : TensorProduct.rid k H ((PointDerivation.toForm k H ξ).lTensor H
        (TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k H H z))) =
          -antipode k (TensorProduct.lid k H ((PointDerivation.toForm k H ξ).rTensor H z)) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv, neg_add]
      | tmul u v => simp [PointDerivation.toForm_antipode]
    have h1 := h (comul x)
    rw [← Hopf.comul_antipode, lid_rTensor_comul_of_mem_center hξ,
      (mem_centralInvariants hH).1 hx ξ hξ, map_zero, neg_zero] at h1
    exact h1

/-- A connected reductive group is a torsor under its central torus over the quotient. -/
theorem isTorsor_centralInvariants :
    (isAlgebraCoaction_subgroupCoaction (toralTorusMap (isToral_center hH))).IsTorsor
      (centralInvariants hH) :=
  IsAlgebraCoaction.isTorsor_invariantSubalgebra _ (isNormalizedIntegral_zeroCoefficient k _)
    (surjective_shear_subgroupCoaction _ (toralTorusMap_surjective _))

/-- Points of the quotient group over an algebraically closed field lift. -/
theorem exists_comp_val_eq {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (p : centralInvariants hH →ₐ[k] Ω) :
    ∃ q : H →ₐ[k] Ω, q.comp (centralInvariants hH).val = p := by
  let := p.toRingHom.toAlgebra
  have : IsScalarTower k (centralInvariants hH) Ω := .of_algebraMap_eq fun r => (p.commutes r).symm
  have := (isTorsor_centralInvariants hH).faithfullyFlat
  have : Algebra.FiniteType (centralInvariants hH) H :=
    .of_restrictScalars_finiteType k (centralInvariants hH) H
  have : Nontrivial (Ω ⊗[centralInvariants hH] H) :=
    Module.FaithfullyFlat.rTensor_nontrivial (centralInvariants hH) H Ω
  obtain ⟨z⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := Ω)
    (B := Ω ⊗[centralInvariants hH] H)
  let q : H →ₐ[centralInvariants hH] Ω :=
    (z.restrictScalars (centralInvariants hH)).comp Algebra.TensorProduct.includeRight
  exact ⟨q.restrictScalars k, AlgHom.ext q.commutes⟩

/-- Points with the same image in the quotient group differ by a point of the central torus. -/
theorem exists_mul_eq_of_comp_val_eq {R : Type u} [CommRing R] [Algebra k R]
    {p q : WithConv (H →ₐ[k] R)}
    (h : p.ofConv.comp (centralInvariants hH).val = q.ofConv.comp (centralInvariants hH).val) :
    ∃ t : AddMonoidAlgebra k (toralCharacters (isToral_center hH)) →ₐ[k] R,
      p * toConv (t.comp (toralTorusMap (isToral_center hH) : H →ₐ[k] _)) = q := by
  have hT := isTorsor_centralInvariants hH
  have hpq (r : centralInvariants hH) :
      p.ofConv (algebraMap _ H r) = q.ofConv (algebraMap _ H r) := DFunLike.congr_fun h r
  refine ⟨(hT.translation p.ofConv q.ofConv hpq).ofConv, ofConv_injective ?_⟩
  refine Eq.trans ?_ (hT.act_translation p.ofConv q.ofConv hpq)
  exact (act_subgroupCoaction_toConv (toralTorusMap (isToral_center hH)) p.ofConv
    (hT.translation p.ofConv q.ofConv hpq).ofConv).symm

/-- An element of the Lie algebra that kills the invariant functions is central. -/
theorem mem_center_of_forall_centralInvariants {ξ : PointDerivation k H}
    (hξ : ∀ f ∈ centralInvariants hH, PointDerivation.toForm k H ξ f = 0) :
    ξ ∈ LieAlgebra.center k (PointDerivation k H) := by
  have ht := isToral_center hH
  refine (LieModule.mem_maxTrivSubmodule k _ _ ξ).2 fun η => PointDerivation.ext fun f => ?_
  rw [map_zero, LinearMap.zero_apply]
  refine LinearMap.congr_fun (ext_functionWeightSpace ht (a := PointDerivation.toForm k H ⁅η, ξ⁆)
    (b := 0) fun χ h hh => ?_) f
  by_cases hχ : χ ∈ toralWeightMonoid (LieAlgebra.center k (PointDerivation k H)).toSubmodule
  swap
  · rw [functionWeightSpace_eq_bot hχ, Submodule.mem_bot] at hh
    rw [hh, map_zero, map_zero]
  obtain ⟨h', hh', h0⟩ := neg_mem_toralWeightMonoid ht hχ
  -- on the functions of this weight the element is a multiple of the value at the unit
  let c := -PointDerivation.toForm k H ξ h' / counit (R := k) h'
  have hc {a : H} (ha : a ∈ functionWeightSpace _ χ) :
      PointDerivation.toForm k H ξ a = c * counit (R := k) a := by
    have h1 := hξ (a * h') ((mem_invariants_subgroupCoaction ht).2 (by
      have h2 := mul_mem_functionWeightSpace ha hh'
      rwa [add_neg_cancel] at h2))
    rw [PointDerivation.toForm_mul] at h1
    rw [div_mul_eq_mul_div, eq_div_iff h0]
    linear_combination h1
  have hcomm : invariantDerivation k H η h ∈ functionWeightSpace _ χ := by
    rw [mem_functionWeightSpace] at hh ⊢
    intro ζ
    rw [invariantDerivation_apply, invariantDerivation_apply, ← Module.End.mul_apply, ← map_mul,
      convMul_comm ζ.2, map_mul, Module.End.mul_apply, ← invariantDerivation_apply ζ.1, hh,
      map_smul]
  have hr : invariantDerivation k H ξ h = c • h := by
    obtain ⟨z, hz⟩ := comul_mem_functionWeightSpace hh
    have h1 : PointDerivation.toForm k H ξ ∘ₗ (functionWeightSpace _ χ).subtype =
        (c • counit (R := k) (A := H)) ∘ₗ (functionWeightSpace _ χ).subtype :=
      LinearMap.ext fun a => hc a.2
    change TensorProduct.rid k H ((PointDerivation.toForm k H ξ).lTensor H (comul h)) = _
    rw [← hz, ← LinearMap.lTensor_comp_apply, h1, LinearMap.lTensor_comp_apply, hz,
      LinearMap.lTensor_smul, LinearMap.smul_apply, Coalgebra.lTensor_counit_comul]
    simp
  rw [PointDerivation.toForm_lie, LinearMap.zero_apply, sub_eq_zero]
  refine (apply_formTranslate _ _ h).symm.trans (Eq.trans ?_ (apply_formTranslate _ _ h))
  rw [← invariantDerivation_apply, ← invariantDerivation_apply, hr]
  refine (map_smul _ c h).trans (Eq.trans ?_ (hc hcomm).symm)
  rw [invariantDerivation_apply, counit_formTranslate]
  rfl

/-- Tangent vectors at the unit of the quotient group lift. -/
theorem exists_toForm_eq {δ : centralInvariants hH →ₗ[k] k}
    (hδ : ∀ a b, δ (a * b) = counit (R := k) (a : H) * δ b + δ a * counit (R := k) (b : H)) :
    ∃ ξ : PointDerivation k H,
      ∀ a : centralInvariants hH, PointDerivation.toForm k H ξ a = δ a := by
  have hT := isTorsor_centralInvariants hH
  have : Algebra.FiniteType k (AddMonoidAlgebra k (toralCharacters (isToral_center hH))) :=
    .of_surjective (toralTorusMap (isToral_center hH) : H →ₐ[k] _) (toralTorusMap_surjective _)
  have : Algebra.Smooth k (AddMonoidAlgebra k (toralCharacters (isToral_center hH))) :=
    smooth_of_charZero
  have := hT.smooth
  let K := centralInvariants hH
  let ε : K →ₐ[k] k := (Bialgebra.counitAlgHom k H).comp K.val
  have hδ1 : δ 1 = 0 := by simpa using hδ 1 1
  let g : K →ₐ[k] DualNumber k :=
    { toFun := fun a => ⟨ε a, δ a⟩
      map_one' := TrivSqZeroExt.ext (map_one ε) hδ1
      map_mul' := fun a b => TrivSqZeroExt.ext (map_mul ε a b) (by
        refine (hδ a b).trans ?_
        change _ = ε a • δ b + MulOpposite.op (ε b) • δ a
        rfl)
      map_zero' := TrivSqZeroExt.ext (map_zero ε) (map_zero δ)
      map_add' := fun a b => TrivSqZeroExt.ext (map_add ε a b) (map_add δ a b)
      commutes' := fun r => TrivSqZeroExt.ext (ε.commutes r) (by
        change δ (algebraMap k K r) = 0
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hδ1, smul_zero]) }
  let := ε.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  let π : DualNumber k →ₐ[K] k :=
    { (TrivSqZeroExt.fstHom k k k).toRingHom with commutes' := fun a => rfl }
  let c : H →ₐ[K] k :=
    { (Bialgebra.counitAlgHom k H).toRingHom with commutes' := fun a => rfl }
  have hπ : Function.Surjective π := fun a => ⟨algebraMap k _ a, rfl⟩
  have hker : IsNilpotent (RingHom.ker (π : DualNumber k →+* k)) :=
    ⟨2, TrivSqZeroExt.kerIdeal_sq k k⟩
  let l := Algebra.FormallySmooth.liftOfSurjective c π hπ hker
  have hl (h : H) : (l h).fst = counit (R := k) h :=
    Algebra.FormallySmooth.liftOfSurjective_apply c π hπ hker h
  have hlk (r : k) : l (algebraMap k H r) = algebraMap k _ r :=
    (l.commutes (algebraMap k K r)).trans (g.commutes r)
  refine ⟨PointDerivation.mk
    { toFun := fun h => (l h).snd
      map_add' := fun a b => congrArg TrivSqZeroExt.snd (map_add l a b)
      map_smul' := fun r a => by
        rw [Algebra.smul_def, map_mul, hlk, TrivSqZeroExt.snd_mul]
        simp [TrivSqZeroExt.algebraMap_eq_inl] }
    fun a b => ?_, fun a => congrArg TrivSqZeroExt.snd (l.commutes a)⟩
  change (l (a * b)).snd = counit (R := k) a * (l b).snd + (l a).snd * counit (R := k) b
  rw [map_mul, TrivSqZeroExt.snd_mul, hl, hl]
  simp [mul_comm]

/-- The quotient of a connected reductive group by its central torus. -/
theorem exists_quotient : ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra k A) (f : A →ₐc[k] H),
    Function.Injective f ∧ ∀ h, h ∈ centralInvariants hH ↔ ∃ a, f a = h := by
  obtain ⟨i, f, hf⟩ := (isHopfSubalgebra_centralInvariants hH).exists_hopfAlgebra_bialgHom
  exact ⟨centralInvariants hH, inferInstance, i, f,
    fun a b h => Subtype.ext ((hf a).1.symm.trans (h.trans (hf b).1)),
    fun h => ⟨fun hh => ⟨⟨h, hh⟩, (hf _).1⟩, fun ⟨a, ha⟩ => ha ▸ (hf a).1 ▸ a.2⟩⟩

variable {A : Type u} [CommRing A] [HopfAlgebra k A] {f : A →ₐc[k] H} (hf : Function.Injective f)
  (hA : ∀ h, h ∈ centralInvariants hH ↔ ∃ a, f a = h)

include hH hf hA in
/-- **The quotient by the central torus is semisimple.** -/
theorem isKilling_quotient : LieAlgebra.IsKilling k (PointDerivation k A) := by
  let d := LieAlgebra.derivedSeries k (PointDerivation k H) 1
  have : LieAlgebra.HasTrivialRadical k d :=
    LieAlgebra.hasTrivialRadical_derivedSeries_of_radical_eq_center hH.radical_eq_center
  have hcompl := LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center hH.radical_eq_center
  let r : PointDerivation k H →ₗ⁅k⁆ PointDerivation k A := PointDerivation.map f
  have hr {ξ : PointDerivation k H} :
      r ξ = 0 ↔ ξ ∈ LieAlgebra.center k (PointDerivation k H) := by
    refine ⟨fun h => mem_center_of_forall_centralInvariants hH fun h' hh' => ?_, fun h => ?_⟩
    · obtain ⟨a, rfl⟩ := (hA h').1 hh'
      rw [← PointDerivation.toForm_map, show PointDerivation.map f ξ = 0 from h, map_zero,
        LinearMap.zero_apply]
    · refine PointDerivation.ext fun a => ?_
      have h1 := (mem_centralInvariants hH).1 ((hA _).2 ⟨a, rfl⟩) ξ h
      rw [map_zero, LinearMap.zero_apply]
      refine (counit_formTranslate _ (f a)).symm.trans ?_
      exact (congrArg counit h1).trans (map_zero _)
  let F : A →ₐ[k] centralInvariants hH := (f : A →ₐ[k] H).codRestrict _ fun a => (hA _).2 ⟨a, rfl⟩
  let e : A ≃ₐ[k] centralInvariants hH := AlgEquiv.ofBijective F
    ⟨fun a b h => hf (congrArg Subtype.val h), fun h => ((hA h).1 h.2).imp fun _ => Subtype.ext⟩
  have he (a : centralInvariants hH) : f (e.symm a) = a :=
    congrArg Subtype.val (e.apply_symm_apply a)
  have hε (a : centralInvariants hH) : counit (R := k) (e.symm a) = counit (R := k) (a : H) :=
    (CoalgHomClass.counit_comp_apply f _).symm.trans (congrArg counit (he a))
  let E : d →ₗ⁅k⁆ PointDerivation k A := r.comp d.incl
  have hE : Function.Bijective E := by
    refine ⟨(injective_iff_map_eq_zero E).2 fun x hx => ?_, fun δ => ?_⟩
    · have h : (x : PointDerivation k H) ∈ LieAlgebra.center k (PointDerivation k H) ⊓ d :=
        (LieSubmodule.mem_inf _ _ _).2 ⟨hr.1 hx, x.2⟩
      rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at h
      exact Subtype.ext h
    · obtain ⟨ξ, hξ⟩ := exists_toForm_eq hH
        (δ := PointDerivation.toForm k A δ ∘ₗ e.symm.toLinearMap) fun a b => by
          change PointDerivation.toForm k A δ (e.symm (a * b)) = _ * PointDerivation.toForm k A δ
            (e.symm b) + PointDerivation.toForm k A δ (e.symm a) * _
          rw [map_mul, PointDerivation.toForm_mul, hε, hε]
      obtain ⟨c, hc, x, hx, rfl⟩ := (LieSubmodule.mem_sup _ _ ξ).1
        (hcompl.sup_eq_top ▸ LieSubmodule.mem_top ξ)
      refine ⟨⟨x, hx⟩, PointDerivation.ext fun a => ?_⟩
      have h1 : r x = r (c + x) := by rw [map_add, hr.2 hc, zero_add]
      refine (congrArg (fun η => PointDerivation.toForm k A η a) h1).trans ((hξ (e a)).trans ?_)
      exact congrArg _ (e.symm_apply_apply a)
  exact LieAlgebra.isKilling_of_equiv (LieEquiv.ofBijective E hE)

end SatakeTheory.CoarseFunctor
