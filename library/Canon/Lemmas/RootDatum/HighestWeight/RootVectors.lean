import Canon.Lemmas.RootDatum.HighestWeight.Semisimple
import Canon.Lemmas.RootDatum.HighestWeight.Singular

/-!
# Root vectors act freely on a regular highest weight vector

In a finite-dimensional weighted representation with a singular vector `v` of regular weight, an
operator of the generated Lie algebra that lowers the weights by a non-zero sum of simple roots
and kills `v` is zero: otherwise it raises, by induction, to a singular vector of the adjoint
representation of weight outside the dominant cone. As the roots of the adjoint representation
are stable under the Weyl group, every positive root has a bracket of lowering operators that
does not kill `v`.

## Main results

* `RootPairing.Base.WeightRep.IsSingular.eq_zero_of_apply_eq_zero`: the free action.
* `RootPairing.Base.WeightRep.IsSingular.exists_raiseBracket_apply_ne_zero`: the root vectors.
-/

noncomputable section

open Function

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} (b : P.Base)
  [Fintype ι] [P.IsReduced]

omit [P.IsReduced] in
/-- A positive root is the sum of a non-empty list of simple roots. -/
theorem exists_rootSum_eq_root {j : ι} (hj : b.IsPos j) :
    ∃ i w, b.rootSum (i :: w) = P.root j := by
  refine IsPos.induction_on_add (p := fun j => ∃ i w, b.rootSum (i :: w) = P.root j) hj
    (fun i hi => ⟨⟨i, hi⟩, [], by simp⟩) fun i j m hm hi hj => ?_
  obtain ⟨a, w, hw⟩ := hi
  exact ⟨⟨j, hj⟩, a :: w, by rw [rootSum_cons, hw, hm, add_comm]⟩

namespace WeightRep

variable {b} {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : WeightRep k b V}

/-- A non-zero operator of the triangular span that lowers the height shifts by minus a sum of
simple roots. -/
theorem exists_rootSum_eq_neg {φ : Module.End k V}
    (hφ : φ ∈ ρ.triangular) {d : X} (hd : φ ∈ ρ.shift d) (h0 : φ ≠ 0) (hh : height b d < 0) :
    ∃ i u, d = -b.rootSum (i :: u) := by
  by_contra hno
  push Not at hno
  have hle : ρ.triangular ≤ ⨆ c, ⨆ (_ : c ≠ d), ρ.shift c := by
    refine sup_le (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
      (Submodule.span_le.2 ?_)
    · rintro _ ⟨⟨a, u⟩, rfl⟩
      refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (fun h => ?_)
        (ρ.raiseBracket_mem_shift a u))
      rw [← h, height, b.rootSum_height] at hh
      omega
    · rintro _ ⟨a, rfl⟩
      refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (fun h => ?_)
        (ρ.coweightOp_mem_shift a))
      simp [← h, height] at hh
    · rintro _ ⟨⟨a, u⟩, rfl⟩
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (fun h => hno a u h.symm)
        ((ρ.shift_opposite _).le (ρ.opposite.raiseBracket_mem_shift a u)))
  exact h0 (Submodule.disjoint_def.1 (ρ.iSupIndep_shift d) _ hd (hle hφ))

variable [CharZero k] [FiniteDimensional k V] {l : X} {v : V}

/-- **Lowering operators act freely on a regular singular vector.** -/
theorem IsSingular.eq_zero_of_apply_eq_zero (hv : ρ.IsSingular l v) (h0 : v ≠ 0)
    (hl : ∀ i ∈ b.support, 0 < P.coroot' i l) {w : List b.support} (hw : w ≠ [])
    {φ : Module.End k V} (hφ : φ ∈ ρ.triangular) (hd : φ ∈ ρ.shift (-b.rootSum w))
    (hφv : φ v = 0) : φ = 0 := by
  induction h : w.length using Nat.strong_induction_on generalizing w φ with
  | _ n ih =>
    subst h
    by_cases hone : w.length = 1
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hone
      have hspan := ρ.opposite.mem_span_raiseBracket_of_mem_shift hw
        (ρ.triangular_opposite.symm ▸ hφ) ((ρ.shift_opposite _).symm ▸ hd)
      have hle : Submodule.span k {t | ∃ i u, t = ρ.opposite.raiseBracket i u ∧
          b.rootSum (i :: u) = b.rootSum [a]} ≤ k ∙ ρ.f a := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨i, u, rfl, hiu⟩
        have hlen := congrArg (height b) hiu
        simp only [height, b.rootSum_height, List.length_cons, List.length_nil] at hlen
        obtain rfl : u = [] := List.length_eq_zero_iff.1 (by omega)
        obtain rfl : i = a := Subtype.ext (P.root.injective (by simpa using hiu))
        exact Submodule.mem_span_singleton_self _
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hle hspan)
      have h1 := congrArg (ρ.e a) hφv
      rw [LinearMap.smul_apply, map_smul, ρ.e_f_apply a hv.mem, hv.e_eq_zero, map_zero,
        zero_add, smul_smul, map_zero, smul_eq_zero, or_iff_left h0, mul_eq_zero,
        Int.cast_eq_zero, or_iff_left (hl a a.2).ne'] at h1
      rw [h1, zero_smul]
    by_contra hne
    set A := ρ.adjoint ρ.triangular_le_iSup_shift (fun i _ h => ρ.lie_e_mem_triangular i h)
      (fun i _ h => ρ.lie_f_mem_triangular i h)
    obtain ⟨i, hi⟩ := b.exists_pos_coroot'_rootSum hw
    have hns : ∃ j : b.support, ⁅ρ.e j, φ⁆ ≠ 0 := by
      by_contra! hall
      have hsing : A.IsSingular (-b.rootSum w) ⟨φ, hφ⟩ := ⟨hd, fun j => Subtype.ext (hall j)⟩
      have := hsing.coroot'_nonneg (fun h => hne (congrArg Subtype.val h)) i.2
      rw [map_neg] at this
      omega
    obtain ⟨j, hj⟩ := hns
    have hψd := ρ.lie_mem_shift (ρ.e_mem_shift j) hd
    have hwlen := List.length_pos_of_ne_nil hw
    have hh : height b (P.root j + -b.rootSum w) < 0 := by
      simp only [height, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
        b.rootSum_height, b.toLinearMap_root_twoRho_flip j.2]
      omega
    obtain ⟨a, u, hau⟩ := exists_rootSum_eq_neg (ρ.lie_e_mem_triangular j hφ) hψd hj hh
    refine hj (ih _ ?_ (List.cons_ne_nil a u) (ρ.lie_e_mem_triangular j hφ) (hau ▸ hψd) ?_ rfl)
    · have := congrArg (height b) hau
      simp only [height, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
        b.rootSum_height, b.toLinearMap_root_twoRho_flip j.2, List.length_cons] at this
      simp only [List.length_cons]
      omega
    · rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hφv,
        map_zero, hv.e_eq_zero, map_zero, sub_zero]

/-- **Root vectors**: every positive root has a bracket of lowering operators that does not kill
a regular singular vector. -/
theorem IsSingular.exists_raiseBracket_apply_ne_zero (hv : ρ.IsSingular l v)
    (h0 : v ≠ 0) (hl : ∀ i ∈ b.support, 0 < P.coroot' i l) {j : ι} (hj : b.IsPos j) :
    ∃ i u, b.rootSum (i :: u) = P.root j ∧ ρ.opposite.raiseBracket i u v ≠ 0 := by
  set A := ρ.adjoint ρ.triangular_le_iSup_shift (fun i _ h => ρ.lie_e_mem_triangular i h)
    (fun i _ h => ρ.lie_f_mem_triangular i h)
  have hne : A.wt (-P.root j) ≠ ⊥ := by
    refine IsPos.induction_on_reflect (p := fun j => A.wt (-P.root j) ≠ ⊥) hj
      (fun i hi => ?_) fun i a hp ha => ?_
    · have hT : ρ.f ⟨i, hi⟩ ∈ ρ.triangular :=
        Submodule.mem_sup_right (Submodule.subset_span ⟨(⟨i, hi⟩, []), rfl⟩)
      refine (Submodule.ne_bot_iff _).2 ⟨⟨_, hT⟩, ρ.f_mem_shift ⟨i, hi⟩, fun h => ?_⟩
      have h1 := ρ.e_f_apply ⟨i, hi⟩ hv.mem
      rw [show ρ.f ⟨i, hi⟩ = 0 from congrArg Subtype.val h, LinearMap.zero_apply, map_zero,
        hv.e_eq_zero, LinearMap.zero_apply, zero_add, eq_comm, smul_eq_zero, or_iff_left h0,
        Int.cast_eq_zero] at h1
      exact (hl i hi).ne' h1
    · rw [P.root_reflectionPerm, ← map_neg]
      exact A.wt_reflection_ne_bot ⟨a, ha⟩ (A.exists_e_pow_eq_zero ⟨a, ha⟩)
        (A.opposite.exists_e_pow_eq_zero ⟨a, ha⟩) hp
  obtain ⟨φ, hφd, hφ0⟩ := (Submodule.ne_bot_iff _).1 hne
  obtain ⟨a, w, hw⟩ := b.exists_rootSum_eq_root hj
  have hφd' : (φ : Module.End k V) ∈ ρ.shift (-b.rootSum (a :: w)) := hw.symm ▸ hφd
  by_contra! hno
  refine hφ0 (Subtype.ext (hv.eq_zero_of_apply_eq_zero h0 hl (List.cons_ne_nil a w) φ.2 hφd' ?_))
  have hspan := ρ.opposite.mem_span_raiseBracket_of_mem_shift (List.cons_ne_nil a w)
    (ρ.triangular_opposite.symm ▸ φ.2) ((ρ.shift_opposite _).symm ▸ hφd')
  refine (Submodule.span_le (p := LinearMap.ker (LinearMap.applyₗ v))).2 ?_ hspan
  rintro _ ⟨i, u, rfl, hiu⟩
  exact hno i u (hiu.trans hw)

end WeightRep

end RootPairing.Base
