/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Decomposition
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.DominantWeight
import Canon.Lemmas.Comodule.Biproduct
import Canon.Lemmas.SatakeTheory.PinningPart2.DistributionsPrimitive

/-!
# Points commuting with the principal nilpotent and the sum of the positive coroots

A point of a pinned group with values in an algebra that commutes with `2ρ^∨` and the principal
nilpotent acts on every irreducible representation by an element, which depends only on the class
of the highest weight modulo the root lattice: the point fixes the torus, as it keeps the lines of
singular vectors, and then the root vectors of the simple roots and their negatives.

## Main results

* `SatakeTheory.commute_torusLie`, `SatakeTheory.commute_frame`: the point is fixed by the frame.
* `SatakeTheory.TopValue.congr`: the element depends only on the class modulo roots.
* `SatakeTheory.exists_forall_actsBy`: one element for each class.
-/

noncomputable section

open HopfAlgebra RootPairing Set Module WithConv CategoryTheory
open scoped TensorProduct

universe u w v

namespace SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] LieAlgebra.toModule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] {ι : Type w} [Fintype ι] {Y : Type u} [AddCommGroup Y]
  {R : RootDatum ι X Y} [R.IsReduced] {b : R.Base} {φ : H →ₐc[k] AddMonoidAlgebra k X}
  (F₀ : RootDecomposition φ R) (F : TriangularFrame φ b) {A : Type v} [CommRing A] [Algebra k A]
  (u : WithConv (H →ₐ[k] A))

variable (k H A) in
/-- The vectors among the maps with values in `A`. -/
def lieConv : PointDerivation k H →ₗ⁅k⁆ WithConv (H →ₗ[k] A) :=
  (AlgHom.toLieHom (baseConv k H A)).comp (PointDerivation.toConvLieHom k H)

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The conjugate of a vector by a point is the image of a derivation at the unit. -/
theorem isDerivationAt_conj {u u' : WithConv (H →ₐ[k] A)}
    (hu : pointConv u * pointConv u' = 1) (ξ : PointDerivation k H) :
    IsDerivationAt 1 (pointConv u * lieConv k H A ξ * pointConv u') := by
  have h := (isDerivationAt_baseConv (R := A) ξ).convMul_left u
  rw [mul_one] at h
  exact h.convMul_inv hu

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- A vector of weight `a` for a fixed torus vector stays so after conjugation. -/
theorem lie_toPointDerivation_conj {u u' : WithConv (H →ₐ[k] A)}
    (hu : pointConv u * pointConv u' = 1) (hu' : pointConv u' * pointConv u = 1)
    {t ξ : PointDerivation k H} (ht : Commute (lieConv k H A t) (pointConv u)) {a : k}
    (hξ : ⁅t, ξ⁆ = a • ξ) (η : A →ₗ[k] k) :
    ⁅t, (isDerivationAt_conj hu ξ).toPointDerivation η⁆ =
      a • (isDerivationAt_conj hu ξ).toPointDerivation η := by
  have hinj : Function.Injective (PointDerivation.toConvLieHom k H) := Subtype.val_injective
  have ht' : Commute (lieConv k H A t) (pointConv u') := by
    have : pointConv u' * (lieConv k H A t * pointConv u) * pointConv u' =
        pointConv u' * (pointConv u * lieConv k H A t) * pointConv u' := by rw [ht.eq]
    rw [← mul_assoc (pointConv u') (pointConv u), hu', one_mul, mul_assoc, mul_assoc, hu,
      mul_one] at this
    exact this.symm
  refine hinj ?_
  rw [LieHom.map_lie, map_smul, IsDerivationAt.toConvLieHom_toPointDerivation, Ring.lie_def,
    ← compForm_baseConv_mul, ← compForm_mul_baseConv, ← map_sub, ← map_smul]
  refine congrArg (compForm η) ?_
  show lieConv k H A t * (pointConv u * lieConv k H A ξ * pointConv u') -
    pointConv u * lieConv k H A ξ * pointConv u' * lieConv k H A t = _
  rw [← smul_mul_assoc, ← mul_smul_comm, ← map_smul, ← hξ, LieHom.map_lie, Ring.lie_def, mul_sub,
    sub_mul, ← mul_assoc, ← mul_assoc, ht.eq, mul_assoc (pointConv u * lieConv k H A ξ),
    ← ht'.eq]
  simp only [mul_assoc]

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- A map that commutes with a point is fixed by conjugation, and conversely. -/
theorem commute_of_conj_eq {p p' G : WithConv (H →ₗ[k] A)} (h : p' * p = 1)
    (hG : p * G * p' = G) : Commute G p := by
  have := congrArg (· * p) hG
  simp only [mul_assoc, h, mul_one] at this
  exact this.symm

variable {u}

include F₀ F in
/-- **The point fixes the torus.** -/
theorem commute_torusLie (hh : Commute (lieConv k H A (torusLie φ (twoRhoCheckMap k b)))
    (pointConv u)) (l : X →+ k) : Commute (lieConv k H A (torusLie φ l)) (pointConv u) := by
  obtain ⟨u', hu, hu'⟩ := exists_pointConv_inverse u
  refine commute_of_conj_eq hu' (ext_compForm fun η => ?_)
  set ξ := (isDerivationAt_conj hu (torusLie φ l)).toPointDerivation η with hξdef
  have hdeg : ⁅torusLie φ (twoRhoCheckMap k b), ξ⁆ = (0 : k) • ξ :=
    lie_toPointDerivation_conj hu hu' hh (by rw [lie_torusLie_torusLie, zero_smul]) η
  obtain ⟨m, c, hmc⟩ := F₀.exists_eq_add_sum ξ
  have hc : c = 0 := by
    rw [zero_smul, hmc, lie_add, lie_torusLie_torusLie, zero_add, lie_sum] at hdeg
    obtain ⟨-, h0⟩ := F₀.eq_zero_of_torusLie_add_sum_eq_zero (l := (0 : X →+ k))
      (c := fun i => c i * twoRhoCheckMap k b (R.root i)) (by
        rw [← torusLieHom_apply, map_zero, zero_add, ← hdeg]
        exact Finset.sum_congr rfl fun i _ => by rw [lie_smul, F₀.lie_torus, smul_smul])
    funext i
    refine (mul_eq_zero.1 (congrFun h0 i)).resolve_right ?_
    rw [twoRhoCheckMap_root]
    exact Int.cast_ne_zero.2 (mul_ne_zero two_ne_zero (b.height_ne_zero i))
  rw [hc, Finset.sum_eq_zero fun i _ => by simp, add_zero] at hmc
  have htop : ∀ s, F.IsHighest s → m s = η 1 * l s := by
    rintro s ⟨M, v, hv, hv0⟩
    obtain ⟨r, hr⟩ := exists_actsBy_of_isSingular hv hv0 hh
    obtain ⟨r', hr'⟩ := exists_actsBy_of_isSingular hv hv0 (G := pointConv u') (by
      have h := congrArg (fun G => pointConv u' * G * pointConv u') hh.eq
      simp only [← mul_assoc, hu', one_mul] at h
      rw [mul_assoc, hu, mul_one] at h
      exact h.symm)
    have ht : ActsBy (lieConv k H A (torusLie φ l)) M v (algebraMap k A (l s)) :=
      actsBy_iff.2 fun θ => by
        show FDComod.act (compForm θ (baseConv k H A _)).ofConv M v = _
        rw [compForm_baseConv, ofConv_smul, ← FDComod.convAction_toRightComodule, toConv_smul,
          map_smul, LinearMap.smul_apply, toConv_ofConv]
        show θ 1 • M.lieAction (torusLie φ l) v = _
        rw [M.lieAction_torusLie_of_mem hv.mem, smul_smul, Algebra.algebraMap_eq_smul_one,
          map_smul, smul_eq_mul, mul_comm]
    have hone : r * r' = 1 :=
      (hr.mul hr').unique (hu ▸ actsBy_one) hv0
    have h := ((hr.mul ht).mul hr').act_eq η
    rw [mul_right_comm, hone, one_mul] at h
    have h' : M.lieAction (torusLie φ m) v = η (algebraMap k A (l s)) • v := by
      rw [← hmc, ← h]
      rfl
    rw [M.lieAction_torusLie_of_mem hv.mem, Algebra.algebraMap_eq_smul_one, map_smul,
      smul_eq_mul] at h'
    rw [smul_left_injective k hv0 h', mul_comm]
  have hm : m = η 1 • l := AddMonoidHom.ext fun x => by
    obtain ⟨s, t, hs, ht, hst⟩ := TriangularFrame.exists_isHighest_add_eq (F := F) x
    have h := htop t ht
    rw [← hst, map_add, map_add, htop s hs, mul_add] at h
    simpa using add_right_cancel h
  show compForm η (pointConv u * lieConv k H A (torusLie φ l) * pointConv u') = _
  rw [← IsDerivationAt.toConvLieHom_toPointDerivation (isDerivationAt_conj hu _), ← hξdef, hmc,
    hm, ← torusLieHom_apply, map_smul, map_smul, torusLieHom_apply]
  exact (compForm_baseConv η _).symm

omit [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [R.IsReduced] in
include F₀ in
/-- **The point fixes the vectors of the frame.** -/
theorem commute_frame
    (ht : ∀ l : X →+ k, Commute (lieConv k H A (torusLie φ l)) (pointConv u))
    (he : Commute (lieConv k H A (∑ i, F.e i)) (pointConv u)) (i : b.support) :
    Commute (lieConv k H A (F.e i)) (pointConv u) ∧
      Commute (lieConv k H A (F.f i)) (pointConv u) := by
  classical
  obtain ⟨u', hu, hu'⟩ := exists_pointConv_inverse u
  have hinj : Function.Injective (PointDerivation.toConvLieHom k H) := Subtype.val_injective
  have hcoroot : ∀ j : b.support, torusLie φ (corootMap k R j) ≠ 0 := fun j h0 => by
    have := congrArg (fun ξ => ⁅ξ, F₀.rootVec j⁆) h0
    rw [F₀.lie_corootMap_self, zero_lie, smul_eq_zero] at this
    exact F₀.rootVec_ne_zero _ (this.resolve_left two_ne_zero)
  have he0 : ∀ j, F.e j ≠ 0 ∧ F.f j ≠ 0 := fun j => by
    constructor <;> intro h0 <;> refine hcoroot j ?_
    · rw [← if_pos rfl (t := torusLie φ (corootMap k R j)) (e := 0), ← F.lie_e_f, h0, zero_lie]
    · rw [← if_pos rfl (t := torusLie φ (corootMap k R j)) (e := 0), ← F.lie_e_f, h0, lie_zero]
  have hline : ∀ (p : ι) (v ξ : PointDerivation k H), v ≠ 0 →
      (∀ l : X →+ k, ⁅torusLie φ l, v⁆ = l (R.root p) • v) →
      (∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = l (R.root p) • ξ) → ∃ t : k, ξ = t • v := by
    intro p v ξ hv0 hv hξ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (F₀.mem_span_rootVec hv)
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 (F₀.mem_span_rootVec hξ)
    exact ⟨t * a⁻¹, by rw [smul_smul, inv_mul_cancel_right₀ (left_ne_zero_of_smul hv0)]⟩
  have hconj : ∀ {ξ : PointDerivation k H} {a : (X →+ k) → k},
      (∀ l, ⁅torusLie φ l, ξ⁆ = a l • ξ) → ∀ η : A →ₗ[k] k, ∀ l,
      ⁅torusLie φ l, (isDerivationAt_conj hu ξ).toPointDerivation η⁆ =
        a l • (isDerivationAt_conj hu ξ).toPointDerivation η :=
    fun hξ η l => lie_toPointDerivation_conj hu hu' (ht l) (hξ l) η
  have hefix : ∀ j, Commute (lieConv k H A (F.e j)) (pointConv u) := fun j => by
    refine commute_of_conj_eq hu' (ext_compForm fun η => ?_)
    choose t htv using fun a : b.support => hline a (F.e a)
      ((isDerivationAt_conj hu (F.e a)).toPointDerivation η) (he0 a).1 (F.lie_torus_e · a)
      (hconj (F.lie_torus_e · a) η)
    have hsum : ∑ a, t a • F.e a = ∑ a, η 1 • F.e a := by
      refine hinj ?_
      rw [← Finset.sum_congr rfl fun a _ => htv a, ← Finset.smul_sum, map_sum, map_smul,
        ← compForm_baseConv]
      simp only [IsDerivationAt.toConvLieHom_toPointDerivation, ← map_sum, ← Finset.mul_sum,
        ← Finset.sum_mul]
      refine congrArg (compForm η) ?_
      rw [← he.eq, mul_assoc, hu, mul_one]
      rfl
    have hb := congrArg (fun ξ => ⁅ξ, F.f j⁆) hsum
    simp only [sum_lie, smul_lie, F.lie_e_f, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at hb
    show compForm η (pointConv u * lieConv k H A (F.e j) * pointConv u') = _
    rw [← IsDerivationAt.toConvLieHom_toPointDerivation (isDerivationAt_conj hu _), htv,
      smul_left_injective k (hcoroot j) hb, map_smul]
    exact (compForm_baseConv η _).symm
  refine ⟨hefix i, commute_of_conj_eq hu' (ext_compForm fun η => ?_)⟩
  obtain ⟨s, hs⟩ := hline (R.reflectionPerm i i) (F.f i)
    ((isDerivationAt_conj hu (F.f i)).toPointDerivation η) (he0 i).2
    (fun l => by
      rw [F.lie_torus_f, root_reflectionPerm, RootPairing.reflection_apply_self, map_neg])
    (hconj (fun l => by
      rw [F.lie_torus_f, root_reflectionPerm, RootPairing.reflection_apply_self, map_neg]) η)
  have hb : s • torusLie φ (corootMap k R i) = η 1 • torusLie φ (corootMap k R i) := by
    have hcor := F.lie_e_f i i
    rw [if_pos rfl] at hcor
    refine Eq.trans (by rw [← hcor, ← lie_smul, ← hs] : _ =
      ⁅F.e i, (isDerivationAt_conj hu (F.f i)).toPointDerivation η⁆) (hinj ?_)
    rw [LieHom.map_lie, map_smul, IsDerivationAt.toConvLieHom_toPointDerivation, Ring.lie_def,
      ← compForm_baseConv_mul, ← compForm_mul_baseConv, ← map_sub, ← compForm_baseConv]
    refine congrArg (compForm η) ?_
    show lieConv k H A (F.e i) * (pointConv u * lieConv k H A (F.f i) * pointConv u') -
      pointConv u * lieConv k H A (F.f i) * pointConv u' * lieConv k H A (F.e i) =
        lieConv k H A (torusLie φ (corootMap k R i))
    have he' : Commute (lieConv k H A (F.e i)) (pointConv u') := by
      have h := congrArg (fun G => pointConv u' * G * pointConv u') (hefix i).eq
      simp only [← mul_assoc, hu', one_mul] at h
      rw [mul_assoc, hu, mul_one] at h
      exact h.symm
    rw [← mul_assoc, ← mul_assoc, (hefix i).eq,
      mul_assoc (pointConv u * lieConv k H A (F.f i)), ← he'.eq, mul_assoc (pointConv u),
      ← mul_assoc (pointConv u * lieConv k H A (F.f i)), ← sub_mul,
      mul_assoc (pointConv u) (lieConv k H A (F.f i)), ← mul_sub, ← Ring.lie_def, ← LieHom.map_lie,
      hcor, ← (ht _).eq, mul_assoc, hu, mul_one]
  show compForm η (pointConv u * lieConv k H A (F.f i) * pointConv u') = _
  rw [← IsDerivationAt.toConvLieHom_toPointDerivation (isDerivationAt_conj hu _), hs,
    smul_left_injective k (hcoroot i) hb, map_smul]
  exact (compForm_baseConv η _).symm

variable (u) in
/-- The point acts on some singular vector of weight `s` by `r`. -/
def TopValue (s : X) (r : A) : Prop :=
  ∃ (M : FDComod k H) (v : M),
    (F.weightRep M).IsSingular s v ∧ v ≠ 0 ∧ ActsBy (pointConv u) M v r

variable {F}

omit [Fintype ι] [R.IsReduced] in
/-- Maps of representations keep singular vectors. -/
theorem isSingular_map {M N : FDComod k H} (g : M ⟶ N) {s : X} {v : M}
    (hv : (F.weightRep M).IsSingular s v) :
    (F.weightRep N).IsSingular s (FDComod.Hom.toLinearMap g v) := by
  obtain ⟨hw, he, -⟩ := (TriangularFrame.mem_homSubmodule_iff (F := F)).1 g.2
  exact ⟨hw s v hv.mem, fun i => (he i v).symm.trans (by rw [hv.e_eq_zero i, map_zero])⟩

/-- The element of a weight is determined. -/
theorem TopValue.unique
    (hh : Commute (lieConv k H A (torusLie φ (twoRhoCheckMap k b))) (pointConv u)) {s : X}
    {r r' : A} (h : TopValue F u s r) (h' : TopValue F u s r') : r = r' := by
  obtain ⟨M, v, hv, hv0, hr⟩ := h
  obtain ⟨N, v', hv', hv0', hr'⟩ := h'
  let w : FDComod.prod M N := (v, v')
  have hw : (F.weightRep (FDComod.prod M N)).IsSingular s w := by
    have h1 := isSingular_map (FDComod.prodInl M N) hv
    have h2 := isSingular_map (FDComod.prodInr M N) hv'
    have he : w = FDComod.Hom.toLinearMap (FDComod.prodInl M N) v +
        FDComod.Hom.toLinearMap (FDComod.prodInr M N) v' :=
      Prod.ext (add_zero v).symm (zero_add v').symm
    rw [he]
    exact ⟨Submodule.add_mem _ h1.mem h2.mem,
      fun i => by rw [map_add, h1.e_eq_zero, h2.e_eq_zero, add_zero]⟩
  obtain ⟨t, ht⟩ := exists_actsBy_of_isSingular hw
    (fun h0 => hv0 (congrArg Prod.fst h0)) hh
  exact (hr.unique (ht.map _ (FDComod.prodFst M N).2) hv0).trans
    ((ht.map _ (FDComod.prodSnd M N).2).unique hr' hv0')

omit [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Fintype ι]
  [R.IsReduced] in
/-- The element of a sum of weights is the product. -/
theorem TopValue.add {s t : X} {r r' : A} (h : TopValue F u s r) (h' : TopValue F u t r') :
    TopValue F u (s + t) (r * r') := by
  obtain ⟨M, v, hv, hv0, hr⟩ := h
  obtain ⟨N, w, hw, hw0, hr'⟩ := h'
  refine ⟨M.tensorObj N, v ⊗ₜ[k] w, ⟨?_, fun i => ?_⟩, ?_, hr.tmul hr'⟩
  · refine (M.tensorObj N).mem_weightSpace_of_forall_torusLie fun l => ?_
    rw [FDComod.lieAction_tensorObj, LinearMap.add_apply]
    refine (congrArg₂ (· + ·) (LinearMap.rTensor_tmul ..) (LinearMap.lTensor_tmul ..)).trans ?_
    rw [M.lieAction_torusLie_of_mem hv.mem, N.lieAction_torusLie_of_mem hw.mem, map_add, add_smul,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rfl
  · change (M.tensorObj N).lieAction (F.e i) (v ⊗ₜ[k] w) = 0
    rw [FDComod.lieAction_tensorObj, LinearMap.add_apply]
    refine (congrArg₂ (· + ·) (LinearMap.rTensor_tmul ..) (LinearMap.lTensor_tmul ..)).trans ?_
    rw [show M.lieAction (F.e i) v = 0 from hv.e_eq_zero i,
      show N.lieAction (F.e i) w = 0 from hw.e_eq_zero i]
    simp
  · intro h
    obtain ⟨c, hc⟩ := Module.Projective.exists_dual_ne_zero k hv0
    obtain ⟨d, hd⟩ := Module.Projective.exists_dual_ne_zero k hw0
    exact mul_ne_zero hc hd (by
      simpa using congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map c d) h)

variable (F) in
omit [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Fintype ι]
  [R.IsReduced] in
/-- The vectors on which the point acts by an element are stable under the lowering operators. -/
theorem actsBy_f (hf : ∀ i, Commute (lieConv k H A (F.f i)) (pointConv u)) {M : FDComod k H}
    {v : M} {r : A} (hv : ActsBy (pointConv u) M v r) (i : b.support) :
    ActsBy (pointConv u) M ((F.weightRep M).f i v) r :=
  actsBy_iff.2 fun η => by
    have h := congrArg (fun T => T v)
      (congrArg M.toRightComodule.convAction (commute_compForm (hf i) η).eq)
    simp only [map_mul, Module.End.mul_apply] at h
    refine h.symm.trans ?_
    show M.lieAction (F.f i) (FDComod.act (compForm η (pointConv u)).ofConv M v) = _
    rw [hv.act_eq, map_smul]
    rfl

variable (F) in
omit [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Fintype ι]
  [R.IsReduced] in
/-- A simple root does not change the element. -/
theorem TopValue.add_sub_root (hf : ∀ i, Commute (lieConv k H A (F.f i)) (pointConv u)) {s : X}
    {r : A} (hs : TopValue F u s r) {i : b.support} (hi : R.coroot' i s ≠ 0) :
    TopValue F u (s + s - R.root i) (r * r) := by
  classical
  obtain ⟨M, v, hv, hv0, hr⟩ := hs
  set w : M := (F.weightRep M).f i v with hw
  have hwmem := (F.weightRep M).f_mem i s v hv.mem
  have hrw : ActsBy (pointConv u) M w r := actsBy_f F hf hr i
  have hew : ∀ j, M.lieAction (F.e j) w =
      if j = i then ((R.coroot' j s : ℤ) : k) • v else 0 := fun j => by
    have h := (F.weightRep M).comm j i s v hv.mem
    rwa [hv.e_eq_zero, map_zero, sub_zero] at h
  have hw0 : w ≠ 0 := fun h => by
    have h' := hew i
    rw [h, map_zero, if_pos rfl, eq_comm, smul_eq_zero, Int.cast_eq_zero] at h'
    exact h'.elim hi hv0
  let z : (M.tensorObj M).carrier := w ⊗ₜ[k] v - v ⊗ₜ[k] w
  refine ⟨M.tensorObj M, z, ⟨?_, fun j => ?_⟩, fun h => ?_, ?_⟩
  · refine (M.tensorObj M).mem_weightSpace_of_forall_torusLie fun l => ?_
    refine (map_sub ((M.tensorObj M).lieAction (torusLie φ l)) _ _).trans ?_
    rw [TriangularFrame.lieAction_tensorObj_self, TriangularFrame.lieAction_tensorObj_self,
      show M.lieAction (torusLie φ l) w = _ from M.lieAction_torusLie_of_mem hwmem l,
      M.lieAction_torusLie_of_mem hv.mem]
    show _ = l (s + s - R.root i) • (w ⊗ₜ[k] v - v ⊗ₜ[k] w)
    simp only [map_sub, map_add, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', hw]
    module
  · show (M.tensorObj M).lieAction (F.e j) _ = 0
    refine (map_sub ((M.tensorObj M).lieAction (F.e j)) _ _).trans ?_
    rw [TriangularFrame.lieAction_tensorObj_self, TriangularFrame.lieAction_tensorObj_self,
      show M.lieAction (F.e j) v = 0 from hv.e_eq_zero j, hew j]
    split_ifs <;> simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  · have hne : w ∉ Submodule.span k {v} := fun hmem => by
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hmem
      have := hew i
      rw [← ht, map_smul, show M.lieAction (F.e i) v = 0 from hv.e_eq_zero i, smul_zero,
        if_pos rfl, eq_comm, smul_eq_zero, Int.cast_eq_zero] at this
      exact this.elim hi hv0
    obtain ⟨ξ, hξw, hξ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
    obtain ⟨θ, hθ⟩ := Module.Projective.exists_dual_ne_zero k hv0
    have hξv : ξ v = 0 := by
      rw [← Submodule.mem_bot k, ← hξ]
      exact ⟨v, Submodule.mem_span_singleton_self v, rfl⟩
    exact mul_ne_zero hξw hθ (by
      simpa [z, hξv] using congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ θ) h)
  · exact mem_actsBySubmodule.1 (Submodule.sub_mem _ (mem_actsBySubmodule.2 (hrw.tmul hr))
      (mem_actsBySubmodule.2 (hr.tmul hrw)))

/-- Weights of singular vectors have elements. -/
theorem exists_topValue
    (hh : Commute (lieConv k H A (torusLie φ (twoRhoCheckMap k b))) (pointConv u)) {s : X}
    (hs : F.IsHighest s) : ∃ r, TopValue F u s r ∧ IsUnit r := by
  obtain ⟨M, v, hv, hv0⟩ := hs
  obtain ⟨u', hu, hu'⟩ := exists_pointConv_inverse u
  obtain ⟨r, hr⟩ := exists_actsBy_of_isSingular hv hv0 hh
  obtain ⟨r', hr'⟩ := exists_actsBy_of_isSingular hv hv0 (G := pointConv u') (by
    have h := congrArg (fun G => pointConv u' * G * pointConv u') hh.eq
    simp only [← mul_assoc, hu', one_mul] at h
    rw [mul_assoc, hu, mul_one] at h
    exact h.symm)
  exact ⟨r, ⟨M, v, hv, hv0, hr⟩,
    IsUnit.of_mul_eq_one _ ((hr.mul hr').unique (hu ▸ actsBy_one) hv0)⟩

/-- **The element depends only on the class of the weight modulo the root lattice.** -/
theorem TopValue.congr
    (hh : Commute (lieConv k H A (torusLie φ (twoRhoCheckMap k b))) (pointConv u))
    (hf : ∀ i, Commute (lieConv k H A (F.f i)) (pointConv u)) {s t : X} {r r' : A}
    (hs : TopValue F u s r) (ht : TopValue F u t r')
    (hst : s - t ∈ AddSubgroup.closure (R.root '' b.support)) : r = r' := by
  let D : AddSubgroup X :=
    AddSubgroup.ofSub {x | ∃ p q c, TopValue F u p c ∧ IsUnit c ∧ TopValue F u q c ∧ x + p = q}
      (by
        obtain ⟨p, -, hp, -⟩ := TriangularFrame.exists_isHighest_add_eq (F := F) (0 : X)
        obtain ⟨c, hc, hcu⟩ := exists_topValue hh hp
        exact ⟨0, p, p, c, hc, hcu, hc, zero_add p⟩)
      (by
        rintro x ⟨p, q, c, hp, hc, hq, rfl⟩ y ⟨p', q', c', hp', hc', hq', rfl⟩
        exact ⟨p + (y + p'), x + p + p', c * c', hp.add hq', hc.mul hc', hq.add hp', by abel⟩)
  have hroot : R.root '' b.support ⊆ (D : Set X) := by
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨p, hp, hpi⟩ := TriangularFrame.exists_isHighest_coroot'_ne_zero (F := F) ⟨i, hi⟩
    obtain ⟨c, hc, hcu⟩ := exists_topValue hh hp
    exact ⟨_, _, _, hc.add_sub_root F hf (i := ⟨i, hi⟩) hpi, hcu.mul hcu, hc.add hc, by abel⟩
  obtain ⟨p, q, c, hp, hc, hq, hpq⟩ := (AddSubgroup.closure_le D).2 hroot hst
  have h1 : TopValue F u (t + q) (r * c) := by
    have h : t + q = s + p := by rw [← hpq]; abel
    rw [h]
    exact hs.add hp
  exact (hc.mul_left_inj).1 ((h1.unique hh (ht.add hq)))

omit [Fintype ι] [R.IsReduced] in
/-- The weights of an irreducible representation are congruent to the singular one. -/
theorem sub_mem_closure_of_weightSpace_ne_bot {M : FDComod k H} [Simple M] {s χ : X} {v : M}
    (hv : (F.weightRep M).IsSingular s v) (hv0 : v ≠ 0)
    (hχ : FDComod.weightSpace φ M χ ≠ ⊥) :
    s - χ ∈ AddSubgroup.closure (R.root '' b.support) := by
  by_contra hmem
  refine hχ (eq_bot_iff.2 ?_)
  have hsum : ∀ w, b.rootSum w ∈ AddSubgroup.closure (R.root '' b.support) := fun w => by
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [Base.rootSum_cons]
      exact add_mem (AddSubgroup.subset_closure ⟨i, i.2, rfl⟩) ih
  have hle : (F.weightRep M).lowerSpan v ≤
      ⨆ (μ : X) (_ : μ ≠ χ), FDComod.weightSpace φ M μ := Submodule.span_le.2 (by
    rintro _ ⟨w, rfl⟩
    exact Submodule.mem_iSup_of_mem (s - b.rootSum w) (Submodule.mem_iSup_of_mem
      (fun e => hmem (by rw [← e, sub_sub_cancel]; exact hsum w))
      ((F.weightRep M).lowerVec_mem hv.mem w)))
  rw [(TriangularFrame.simple_iff_isSimple.1 ‹Simple M›).lowerSpan_eq_top hv hv0] at hle
  exact fun x hx => Submodule.disjoint_def.1 (FDComod.iSupIndep_weightSpace φ M χ) x hx
    (hle Submodule.mem_top)

/-- **One element for the irreducible representations of each class modulo the root lattice.** -/
theorem exists_forall_actsBy
    (hh : Commute (lieConv k H A (torusLie φ (twoRhoCheckMap k b))) (pointConv u))
    (hf : ∀ i, Commute (lieConv k H A (F.f i)) (pointConv u)) (x₀ : X) :
    ∃ r : A, ∀ (M : FDComod k H) [Simple M] (χ : X), FDComod.weightSpace φ M χ ≠ ⊥ →
      χ - x₀ ∈ AddSubgroup.closure (R.root '' b.support) →
      ∀ x : M, ActsBy (pointConv u) M x r := by
  have key : ∀ (M : FDComod k H) [Simple M] (χ : X), FDComod.weightSpace φ M χ ≠ ⊥ →
      χ - x₀ ∈ AddSubgroup.closure (R.root '' b.support) → ∃ s r, TopValue F u s r ∧
        s - x₀ ∈ AddSubgroup.closure (R.root '' b.support) ∧
          ∀ x : M, ActsBy (pointConv u) M x r := by
    intro M _ χ hχ hx₀
    have hs := (TriangularFrame.simple_iff_isSimple (F := F)).1 ‹Simple M›
    have := hs.nontrivial
    obtain ⟨s, v, hv, -, hv0⟩ :=
      Base.WeightRep.exists_singular (F.weightRep M).isStable_top top_ne_bot
    obtain ⟨r, hr⟩ := exists_actsBy_of_isSingular hv hv0 hh
    refine ⟨s, r, ⟨M, v, hv, hv0, hr⟩, ?_, fun x => mem_actsBySubmodule.1 ?_⟩
    · rw [← sub_add_sub_cancel s χ x₀]
      exact add_mem (sub_mem_closure_of_weightSpace_ne_bot hv hv0 hχ) hx₀
    · have hle : (F.weightRep M).lowerSpan v ≤ actsBySubmodule (pointConv u) M r :=
        Submodule.span_le.2 (by
          rintro _ ⟨w, rfl⟩
          induction w with
          | nil => exact mem_actsBySubmodule.2 hr
          | cons i w ih => exact actsBy_f F hf ih i)
      exact hle (hs.lowerSpan_eq_top hv hv0 ▸ Submodule.mem_top)
  by_cases hex : ∃ s r, TopValue F u s r ∧ s - x₀ ∈ AddSubgroup.closure (R.root '' b.support)
  · obtain ⟨s₀, r₀, hr₀, hs₀⟩ := hex
    refine ⟨r₀, fun M _ χ hχ hx₀ x => ?_⟩
    obtain ⟨s, r, hr, hs, hall⟩ := key M χ hχ hx₀
    rw [hr₀.congr hh hf hr (by simpa using sub_mem hs₀ hs)]
    exact hall x
  · refine ⟨0, fun M _ χ hχ hx₀ x => ?_⟩
    obtain ⟨s, r, hr, hs, -⟩ := key M χ hχ hx₀
    exact absurd ⟨s, r, hr, hs⟩ hex

end SatakeTheory
