import Canon.Lemmas.RootDatum.HighestWeight.Operators
import Canon.Lemmas.RootDatum.HighestWeight.Restriction
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Lie.Solvable

/-!
# Semisimplicity of the Lie algebra of a representation

In a finite-dimensional weighted representation of a reduced based root datum the generated Lie
algebra has trivial radical. Its radical is graded and stable under the reflections; so it
either contains some nonzero `e i`, hence a copy of `sl₂`, or it consists of central operators in
the span of the `hᵢ`, which are traceless on each of their eigenspaces and hence zero.

## Main results

* `RootPairing.Base.WeightRep.exists_e_pow_eq_zero`: the raising operators are nilpotent.
* `RootPairing.Base.WeightRep.hasTrivialRadical_lieAlgebra`: the Lie algebra is semisimple.
-/

noncomputable section

open Function

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RootPairing.Base.WeightRep

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type*} [Field k] [CharZero k] {b : P.Base} {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : WeightRep k b V)

omit [CharZero k] in
/-- In finite dimension a raising operator kills every weight vector after finitely many steps. -/
theorem exists_e_pow_eq_zero_of_mem [FiniteDimensional k V] (i : b.support) {μ : X} {x : V}
    (hx : x ∈ ρ.wt μ) : ∃ p : ℕ, (ρ.e i ^ p) x = 0 := by
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  by_contra! h
  have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep ρ.iSupIndep_wt
  have hinj : Injective fun p : ℕ => μ + p • P.root i := fun p q hpq => by
    have h' : (p : ℤ) • P.root i = (q : ℤ) • P.root i := by simpa using add_left_cancel hpq
    exact_mod_cast smul_left_injective ℤ (P.ne_zero i) h'
  exact Set.infinite_range_of_injective hinj (hfin.subset (by
    rintro _ ⟨p, rfl⟩
    exact (Submodule.ne_bot_iff _).2 ⟨_, ρ.e_pow_mem i hx p, h p⟩))

omit [CharZero k] in
/-- In finite dimension the raising operators are locally nilpotent. -/
theorem exists_e_pow_eq_zero [FiniteDimensional k V] (i : b.support) (x : V) :
    ∃ p : ℕ, (ρ.e i ^ p) x = 0 := by
  have hx : x ∈ ⨆ μ, ρ.wt μ := ρ.iSup_wt ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem μ y hy => exact ρ.exists_e_pow_eq_zero_of_mem i hy
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨p, hp⟩ := hy
    obtain ⟨q, hq⟩ := hz
    refine ⟨p + q, ?_⟩
    rw [map_add]
    conv_lhs =>
      arg 1
      rw [add_comm p, pow_add, Module.End.mul_apply, hp, map_zero]
    rw [zero_add, pow_add, Module.End.mul_apply, hq, map_zero]

omit [CharZero k] in
/-- The triangular span is spanned by its members of pure shift. -/
theorem triangular_le_iSup_shift : ρ.triangular ≤ ⨆ d, ρ.triangular ⊓ ρ.shift d := by
  refine sup_le (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
    (Submodule.span_le.2 ?_)
  · rintro _ ⟨⟨i, w⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem _ ⟨Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.subset_span ⟨(i, w), rfl⟩)), ρ.raiseBracket_mem_shift i w⟩
  · rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem 0 ⟨Submodule.mem_sup_left (Submodule.mem_sup_right
      (Submodule.subset_span ⟨i, rfl⟩)), ρ.coweightOp_mem_shift i⟩
  · rintro _ ⟨⟨i, w⟩, rfl⟩
    have h := ρ.opposite.raiseBracket_mem_shift i w
    rw [ρ.shift_opposite] at h
    exact Submodule.mem_iSup_of_mem _ ⟨Submodule.mem_sup_right
      (Submodule.subset_span ⟨(i, w), rfl⟩), h⟩

omit [CharZero k] in
/-- An element of pure shift of a span of pure shifts is in the span of those of that shift. -/
theorem mem_span_of_mem_shift {T : Set (Module.End k V)} {d : X} {φ : Module.End k V}
    (hT : ∀ t ∈ T, ∃ c, t ∈ ρ.shift c) (hφ : φ ∈ Submodule.span k T) (hd : φ ∈ ρ.shift d) :
    φ ∈ Submodule.span k {t ∈ T | t ∈ ρ.shift d} := by
  have hle : Submodule.span k T ≤
      Submodule.span k {t ∈ T | t ∈ ρ.shift d} ⊔ ⨆ c, ⨆ (_ : c ≠ d), ρ.shift c := by
    refine Submodule.span_le.2 fun t ht => ?_
    obtain ⟨c, hc⟩ := hT t ht
    by_cases h : c = d
    · subst h; exact Submodule.mem_sup_left (Submodule.subset_span ⟨ht, hc⟩)
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem h hc))
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 (hle hφ)
  have ha' : a ∈ ρ.shift d := Submodule.span_le.2 (fun t ht => ht.2) ha
  have hc0 : c = 0 := Submodule.disjoint_def.1 (ρ.iSupIndep_shift d) c
    (by simpa using sub_mem hd ha') hc
  rwa [hc0, add_zero]

variable [Fintype ι] [P.IsReduced]

omit [CharZero k] in
/-- An element of the triangular span of positive shift is in the span of the brackets of the
`e i`. -/
theorem mem_span_raiseBracket_of_mem_shift {w : List b.support} (hw : w ≠ [])
    {φ : Module.End k V} (hφ : φ ∈ ρ.triangular) (hd : φ ∈ ρ.shift (b.rootSum w)) :
    φ ∈ Submodule.span k {t | ∃ i u, t = ρ.raiseBracket i u ∧
      b.rootSum (i :: u) = b.rootSum w} := by
  have hT : φ ∈ Submodule.span k (Set.range (fun p : b.support × List b.support =>
      ρ.raiseBracket p.1 p.2) ∪ Set.range ρ.coweightOp ∪
        Set.range (fun p : b.support × List b.support => ρ.opposite.raiseBracket p.1 p.2)) := by
    rwa [Submodule.span_union, Submodule.span_union]
  refine (Submodule.span_le.2 ?_) (ρ.mem_span_of_mem_shift (fun t ht => ?_) hT hd)
  · intro t ht
    by_cases h0 : t = 0
    · rw [h0]; exact zero_mem _
    have huniq : ∀ c, t ∈ ρ.shift c → c = b.rootSum w := by
      intro c hc
      by_contra hne
      exact h0 (Submodule.disjoint_def.1 (ρ.iSupIndep_shift (b.rootSum w)) t ht.2
        (Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hne hc)))
    have hlen := List.length_pos_of_ne_nil hw
    rcases ht.1 with (⟨⟨i, u⟩, rfl⟩ | ⟨i, rfl⟩) | ⟨⟨i, u⟩, rfl⟩
    · exact Submodule.subset_span ⟨i, u, rfl, huniq _ (ρ.raiseBracket_mem_shift i u)⟩
    · have := congrArg (fun x => P.toLinearMap x b.flip.twoRho)
        (huniq 0 (ρ.coweightOp_mem_shift i))
      simp only [map_zero, LinearMap.zero_apply, rootSum_height] at this
      omega
    · have h := ρ.opposite.raiseBracket_mem_shift i u
      rw [ρ.shift_opposite] at h
      have := congrArg (fun x => P.toLinearMap x b.flip.twoRho) (huniq _ h)
      simp only [map_neg, LinearMap.neg_apply, rootSum_height] at this
      omega
  · rcases ht with (⟨⟨i, u⟩, rfl⟩ | ⟨i, rfl⟩) | ⟨⟨i, u⟩, rfl⟩
    · exact ⟨_, ρ.raiseBracket_mem_shift i u⟩
    · exact ⟨0, ρ.coweightOp_mem_shift i⟩
    · exact ⟨_, (ρ.shift_opposite _).le (ρ.opposite.raiseBracket_mem_shift i u)⟩

omit [CharZero k] [Fintype ι] [P.IsReduced] in
/-- The adjoint representation on a graded space of operators stable under the brackets with
the generators. -/
def adjoint {R : Submodule k (Module.End k V)} (hgr : R ≤ ⨆ d, R ⊓ ρ.shift d)
    (he : ∀ i, ∀ φ ∈ R, ⁅ρ.e i, φ⁆ ∈ R) (hf : ∀ i, ∀ φ ∈ R, ⁅ρ.f i, φ⁆ ∈ R) :
    WeightRep k b R where
  wt d := (ρ.shift d).comap R.subtype
  e i := (LieModule.toEnd k (Module.End k V) (Module.End k V) (ρ.e i)).restrict (he i)
  f i := (LieModule.toEnd k (Module.End k V) (Module.End k V) (ρ.f i)).restrict (hf i)
  iSupIndep_wt d := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    refine Subtype.ext ((Submodule.disjoint_def.1 (ρ.iSupIndep_shift d)) _ hx ?_)
    have hle : (⨆ c, ⨆ (_ : c ≠ d), (ρ.shift c).comap R.subtype) ≤
        (⨆ c, ⨆ (_ : c ≠ d), ρ.shift c).comap R.subtype :=
      iSup₂_le fun c hc => Submodule.comap_mono (le_iSup₂_of_le c hc le_rfl)
    exact hle hx'
  iSup_wt := by
    refine Submodule.map_injective_of_injective R.subtype_injective ?_
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    refine le_antisymm (iSup_le fun d => ?_) (hgr.trans (iSup_mono fun d => ?_))
    · rw [Submodule.map_comap_eq, Submodule.range_subtype]; exact inf_le_left
    · rw [Submodule.map_comap_eq, Submodule.range_subtype]
  e_mem i d φ hφ := by
    show ⁅ρ.e i, (φ : Module.End k V)⁆ ∈ ρ.shift (d + P.root i)
    rw [add_comm]
    exact ρ.lie_mem_shift (ρ.e_mem_shift i) hφ
  f_mem i d φ hφ := by
    show ⁅ρ.f i, (φ : Module.End k V)⁆ ∈ ρ.shift (d - P.root i)
    rw [sub_eq_neg_add]
    exact ρ.lie_mem_shift (ρ.f_mem_shift i) hφ
  comm i j d φ hφ := by
    refine Subtype.ext ?_
    show ⁅ρ.e i, ⁅ρ.f j, (φ : Module.End k V)⁆⁆ - ⁅ρ.f j, ⁅ρ.e i, (φ : Module.End k V)⁆⁆ = _
    classical
    rw [← lie_lie, ρ.lie_e_f]
    split_ifs with h
    · exact ρ.lie_coweightOp i hφ
    · rw [zero_lie]; rfl

/-- A graded space of operators in the triangular span, stable under the brackets with the
generators, that contains a nonzero element of positive shift contains a nonzero `e i`. -/
theorem exists_e_mem_of_mem_shift_rootSum [FiniteDimensional k V]
    {R : Submodule k (Module.End k V)} (htri : R ≤ ρ.triangular)
    (hgr : R ≤ ⨆ d, R ⊓ ρ.shift d) (he : ∀ i, ∀ φ ∈ R, ⁅ρ.e i, φ⁆ ∈ R)
    (hf : ∀ i, ∀ φ ∈ R, ⁅ρ.f i, φ⁆ ∈ R) :
    ∀ (w : List b.support), w ≠ [] → ∀ φ ∈ R, φ ∈ ρ.shift (b.rootSum w) → φ ≠ 0 →
      ∃ i, ρ.e i ≠ 0 ∧ ρ.e i ∈ R := by
  intro w
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst h
    intro hw φ hφR hφd hφ0
    classical
    obtain ⟨i, hi⟩ := b.exists_pos_coroot'_rootSum hw
    have hfd : FiniteDimensional k R := inferInstance
    have hne : (ρ.adjoint hgr he hf).wt (b.rootSum w) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).2 ⟨⟨φ, hφR⟩, hφd, fun h => hφ0 (congrArg Subtype.val h)⟩
    obtain ⟨ψ, hψ, hψ0⟩ := (Submodule.ne_bot_iff _).1 ((ρ.adjoint hgr he hf).wt_reflection_ne_bot i
      ((ρ.adjoint hgr he hf).exists_e_pow_eq_zero i)
      ((ρ.adjoint hgr he hf).opposite.exists_e_pow_eq_zero i) hne)
    have hψ' : (ψ : Module.End k V) ∈ ρ.shift (P.reflection i (b.rootSum w)) := hψ
    have hψ0' : (ψ : Module.End k V) ≠ 0 := fun h => hψ0 (Subtype.ext h)
    have hψT := htri ψ.2
    have hcase : (∃ v : List b.support, v ≠ [] ∧ b.rootSum v = P.reflection i (b.rootSum w)) ∨
        ∃ v : List b.support, P.reflection i (b.rootSum w) = -b.rootSum v := by
      by_contra hno
      push Not at hno
      refine hψ0' ?_
      have hle : ρ.triangular ≤ ⨆ c, ⨆ (_ : c ≠ P.reflection i (b.rootSum w)), ρ.shift c := by
        refine sup_le (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
          (Submodule.span_le.2 ?_)
        · rintro _ ⟨⟨a, u⟩, rfl⟩
          exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
            (hno.1 (a :: u) (List.cons_ne_nil a u)) (ρ.raiseBracket_mem_shift a u))
        · rintro _ ⟨a, rfl⟩
          exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem
            (fun h => hno.2 [] (by rw [← h]; simp)) (ρ.coweightOp_mem_shift a))
        · rintro _ ⟨⟨a, u⟩, rfl⟩
          exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
            (fun h => hno.2 (a :: u) h.symm)
            ((ρ.shift_opposite _).le (ρ.opposite.raiseBracket_mem_shift a u)))
      exact Submodule.disjoint_def.1 (ρ.iSupIndep_shift _) _ hψ' (hle hψT)
    rcases hcase with ⟨v, hv, hvs⟩ | ⟨v, hvs⟩
    · refine ih v.length ?_ v rfl hv ψ ψ.2 (hvs ▸ hψ') hψ0'
      have h3 := congrArg (fun x => P.toLinearMap x b.flip.twoRho) hvs
      simp only [reflection_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        rootSum_height, b.toLinearMap_root_twoRho_flip i.2, smul_eq_mul] at h3
      change 0 < P.coroot' (i : ι) (b.rootSum w) at hi
      omega
    · have hall := b.forall_mem_eq_of_reflection_rootSum hvs
      have hspan := ρ.mem_span_raiseBracket_of_mem_shift hw (htri hφR) hφd
      have hle : Submodule.span k {t | ∃ a u, t = ρ.raiseBracket a u ∧
          b.rootSum (a :: u) = b.rootSum w} ≤ k ∙ ρ.e i := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨a, u, rfl, hau⟩
        have hmem : ∀ j ∈ a :: u, j = i := fun j hj => hall j (List.count_pos_iff.1
          (b.count_eq_of_rootSum_eq hau j ▸ List.count_pos_iff.2 hj))
        obtain rfl := hmem a List.mem_cons_self
        by_cases hu : u = []
        · subst hu; exact Submodule.mem_span_singleton_self _
        · rw [ρ.raiseBracket_eq_zero_of_forall_eq hu
            (fun j hj => hmem j (List.mem_cons_of_mem _ hj))]
          exact zero_mem _
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle hspan)
      have hc0 : c ≠ 0 := by rintro rfl; exact hφ0 (by rw [← hc, zero_smul])
      refine ⟨i, fun h => hφ0 (by rw [← hc, h, smul_zero]), ?_⟩
      rw [← inv_smul_smul₀ hc0 (ρ.e i), hc]
      exact R.smul_mem _ hφR

omit [Fintype ι] [P.IsReduced] in
/-- A combination of the `hᵢ` that commutes with all generators is zero. -/
theorem eq_zero_of_mem_span_coweightOp [FiniteDimensional k V] {φ : Module.End k V}
    (hφ : φ ∈ Submodule.span k (Set.range ρ.coweightOp))
    (he : ∀ i, ⁅ρ.e i, φ⁆ = 0) (hf : ∀ i, ⁅ρ.f i, φ⁆ = 0) : φ = 0 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hφ
  have heig : ∀ μ, ∀ x ∈ ρ.wt μ, φ x = (∑ i, c i * ((P.coroot' i μ : ℤ) : k)) • x := by
    intro μ x hx
    rw [← hc, LinearMap.sum_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [LinearMap.smul_apply, ρ.coweightOp_apply i hx, smul_smul]
  refine ρ.hom_ext fun μ x hx => ?_
  set a := ∑ i, c i * ((P.coroot' i μ : ℤ) : k) with ha
  set U := Module.End.eigenspace φ a with hU
  rw [LinearMap.zero_apply, heig μ x hx, ← ha]
  by_cases hx0 : x = 0
  · rw [hx0, smul_zero]
  have hxU : x ∈ U := Module.End.mem_eigenspace_iff.2 (heig μ x hx)
  have hst : ∀ g : Module.End k V, ⁅g, φ⁆ = 0 → ∀ y ∈ U, g y ∈ U := fun g hg y hy => by
    rw [hU, Module.End.mem_eigenspace_iff] at hy ⊢
    have h := LinearMap.congr_fun hg y
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      LinearMap.zero_apply, sub_eq_zero] at h
    rw [← h, hy, map_smul]
  have hsum : (a • LinearMap.id : Module.End k U) = ∑ i, c i •
      ((ρ.e i).restrict (hst _ (he i)) * (ρ.f i).restrict (hst _ (hf i)) -
        (ρ.f i).restrict (hst _ (hf i)) * (ρ.e i).restrict (hst _ (he i))) := by
    refine LinearMap.ext fun y => Subtype.ext ?_
    have hy : φ (y : V) = a • (y : V) := Module.End.mem_eigenspace_iff.1 y.2
    rw [LinearMap.smul_apply, LinearMap.id_apply, SetLike.val_smul, ← hy, ← hc,
      LinearMap.sum_apply, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  have ht := congrArg (LinearMap.trace k U) hsum
  have h0 : ∀ g g' : Module.End k U, LinearMap.trace k U (g * g' - g' * g) = 0 := fun g g' => by
    rw [map_sub, LinearMap.trace_mul_comm, sub_self]
  simp only [map_sum, map_smul, h0, LinearMap.trace_id, smul_eq_mul, mul_zero,
    Finset.sum_const_zero, mul_eq_zero, Nat.cast_eq_zero] at ht
  rcases ht with h | h
  · rw [h, zero_smul]
  · have hbot := Submodule.finrank_eq_zero.1 h
    exact absurd ((Submodule.mem_bot k).1 (hbot ▸ hxU)) hx0

omit [P.IsReduced] in
/-- A subspace of the triangular span stable under the brackets with the `hᵢ` is graded. -/
theorem le_iSup_inf_shift_of_lie_coweightOp_mem
    {R : Submodule k (Module.End k V)} (htri : R ≤ ρ.triangular)
    (hh : ∀ i, ∀ φ ∈ R, ⁅ρ.coweightOp i, φ⁆ ∈ R) : R ≤ ⨆ d, R ⊓ ρ.shift d := by
  classical
  let Q : Submodule ℤ X := Submodule.span ℤ (P.root '' b.support)
  have hsum : ∀ w : List b.support, b.rootSum w ∈ Q := fun w => by
    induction w with
    | nil => simp [zero_mem]
    | cons a w ih =>
      rw [rootSum_cons]
      exact add_mem (Submodule.subset_span ⟨a, a.2, rfl⟩) ih
  have htri' : ρ.triangular ≤ ⨆ d : Q, ρ.shift d := by
    refine sup_le (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
      (Submodule.span_le.2 ?_)
    · rintro _ ⟨⟨i, w⟩, rfl⟩
      exact Submodule.mem_iSup_of_mem ⟨_, hsum (i :: w)⟩ (ρ.raiseBracket_mem_shift i w)
    · rintro _ ⟨i, rfl⟩
      exact Submodule.mem_iSup_of_mem 0 (ρ.coweightOp_mem_shift i)
    · rintro _ ⟨⟨i, w⟩, rfl⟩
      exact Submodule.mem_iSup_of_mem ⟨_, neg_mem (hsum (i :: w))⟩
        ((ρ.shift_opposite _).le (ρ.opposite.raiseBracket_mem_shift i w))
  have hsep : ∀ c d : Q, (∀ i : b.support, P.coroot' i c = P.coroot' i d) → c = d := by
    intro c d h
    refine Subtype.ext (sub_eq_zero.1 ?_)
    have hmem : (c : X) - d ∈ P.rootSpan ℤ :=
      Submodule.span_mono (Set.image_subset_range _ _) (sub_mem c.2 d.2)
    refine P.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero hmem ?_
    have hall : ∀ j, P.coroot' j ((c : X) - d) = 0 := by
      intro j
      have hj := b.coroot_mem_span_int j
      have hle : Submodule.span ℤ (P.coroot '' b.support) ≤
          LinearMap.ker (P.toLinearMap ((c : X) - d)) := Submodule.span_le.2 (by
        rintro _ ⟨i, hi, rfl⟩
        show P.coroot' i ((c : X) - d) = 0
        rw [map_sub, h ⟨i, hi⟩, sub_self])
      exact hle hj
    simp only [rootForm_apply_apply, hall, mul_zero, Finset.sum_const_zero]
  intro φ hφ
  obtain ⟨g, hg, hsum'⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (htri' (htri hφ))
  have hstep : ∀ (s : Finset Q) (g : Q → Module.End k V), (∀ d : Q, g d ∈ ρ.shift d) →
      (∑ d ∈ s, g d) ∈ R → ∀ d ∈ s, g d ∈ R := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro g _ _ d hd; exact absurd hd (Finset.notMem_empty d)
    | insert a s has ih =>
      intro g hg hR
      have hs : ∀ d ∈ s, g d ∈ R := by
        intro d hd
        obtain ⟨i, hi⟩ : ∃ i : b.support, P.coroot' i d ≠ P.coroot' i a := by
          by_contra! h
          exact has (hsep d a h ▸ hd)
        set g' : Q → Module.End k V := fun e =>
          (((P.coroot' i e : ℤ) : k) - ((P.coroot' i a : ℤ) : k)) • g e with hg'
        have hR' : (∑ e ∈ s, g' e) ∈ R := by
          have h1 := sub_mem (hh i _ hR) (R.smul_mem ((P.coroot' i a : ℤ) : k) hR)
          convert h1 using 1
          rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert has,
            ρ.lie_coweightOp i (hg a), sub_self, zero_add]
          exact Finset.sum_congr rfl fun e _ => by
            simp only [g', ρ.lie_coweightOp i (hg e), sub_smul]
        have h2 := ih g' (fun e => Submodule.smul_mem _ _ (hg e)) hR' d hd
        have hne : ((P.coroot' i d : ℤ) : k) - ((P.coroot' i a : ℤ) : k) ≠ 0 :=
          sub_ne_zero.2 (Int.cast_injective.ne hi)
        rw [← inv_smul_smul₀ hne (g d)]
        exact R.smul_mem _ h2
      intro d hd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · rw [Finset.sum_insert has] at hR
        simpa using sub_mem hR (R.sum_mem hs)
      · exact hs d hd
  rw [← hsum']
  refine Submodule.sum_mem _ fun d hd => Submodule.mem_iSup_of_mem (d : X) ⟨?_, hg d⟩
  exact hstep g.support g hg (by rw [← hsum'] at hφ; exact hφ) d hd

/-- A stable subspace of the triangular span that contains no nonzero generator is zero. -/
theorem eq_bot_of_forall_generator_notMem [FiniteDimensional k V]
    {R : Submodule k (Module.End k V)} (htri : R ≤ ρ.triangular)
    (he : ∀ i, ∀ φ ∈ R, ⁅ρ.e i, φ⁆ ∈ R) (hf : ∀ i, ∀ φ ∈ R, ⁅ρ.f i, φ⁆ ∈ R)
    (hgen : ∀ i, (ρ.e i ∈ R → ρ.e i = 0) ∧ (ρ.f i ∈ R → ρ.f i = 0)) : R = ⊥ := by
  have hgr : R ≤ ⨆ d, R ⊓ ρ.shift d := by
    refine ρ.le_iSup_inf_shift_of_lie_coweightOp_mem htri fun i φ hφ => ?_
    rw [coweightOp, lie_lie]
    exact sub_mem (he i _ (hf i _ hφ)) (hf i _ (he i _ hφ))
  have hgr' : R ≤ ⨆ d, R ⊓ ρ.opposite.shift d := by
    refine hgr.trans (iSup_le fun d => ?_)
    refine le_iSup_of_le (-d) ?_
    rw [ρ.shift_opposite, neg_neg]
  have hnot : ∀ d, d ≠ 0 → R ⊓ ρ.shift d = ⊥ := by
    intro d hd
    refine (Submodule.eq_bot_iff _).2 fun φ ⟨hφR, hφd⟩ => ?_
    by_contra hφ0
    have hcase : (∃ v : List b.support, b.rootSum v = d) ∨
        ∃ v : List b.support, -b.rootSum v = d := by
      by_contra hno
      push Not at hno
      refine hφ0 ?_
      have hle : ρ.triangular ≤ ⨆ c, ⨆ (_ : c ≠ d), ρ.shift c := by
        refine sup_le (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
          (Submodule.span_le.2 ?_)
        · rintro _ ⟨⟨a, u⟩, rfl⟩
          exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
            (hno.1 (a :: u)) (ρ.raiseBracket_mem_shift a u))
        · rintro _ ⟨a, rfl⟩
          exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem hd.symm
            (ρ.coweightOp_mem_shift a))
        · rintro _ ⟨⟨a, u⟩, rfl⟩
          exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (hno.2 (a :: u))
            ((ρ.shift_opposite _).le (ρ.opposite.raiseBracket_mem_shift a u)))
      exact Submodule.disjoint_def.1 (ρ.iSupIndep_shift _) _ hφd (hle (htri hφR))
    rcases hcase with ⟨v, hv⟩ | ⟨v, hv⟩
    · have hv0 : v ≠ [] := by rintro rfl; exact hd (by simp [← hv])
      obtain ⟨i, hi0, hi⟩ :=
        ρ.exists_e_mem_of_mem_shift_rootSum htri hgr he hf v hv0 φ hφR (hv ▸ hφd) hφ0
      exact hi0 ((hgen i).1 hi)
    · have hv0 : v ≠ [] := by rintro rfl; exact hd (by simp [← hv])
      obtain ⟨i, hi0, hi⟩ := ρ.opposite.exists_e_mem_of_mem_shift_rootSum
        (htri.trans ρ.triangular_opposite.ge) hgr' hf he v hv0 φ hφR
        (by rw [ρ.shift_opposite, hv]; exact hφd) hφ0
      exact hi0 ((hgen i).2 hi)
  have h0 : R ≤ ρ.shift 0 := hgr.trans (iSup_le fun d => by
    by_cases h : d = 0
    · rw [h]; exact inf_le_right
    · rw [hnot d h]; exact bot_le)
  refine (Submodule.eq_bot_iff _).2 fun φ hφ => ?_
  have hH : φ ∈ Submodule.span k (Set.range ρ.coweightOp) := by
    have hT : φ ∈ Submodule.span k (Set.range (fun p : b.support × List b.support =>
        ρ.raiseBracket p.1 p.2) ∪ Set.range ρ.coweightOp ∪
          Set.range (fun p : b.support × List b.support => ρ.opposite.raiseBracket p.1 p.2)) := by
      rw [Submodule.span_union, Submodule.span_union]
      exact htri hφ
    refine (Submodule.span_le.2 ?_) (ρ.mem_span_of_mem_shift (fun t ht => ?_) hT (h0 hφ))
    · intro t ht
      by_cases ht0 : t = 0
      · rw [ht0]; exact zero_mem _
      have huniq : ∀ c, t ∈ ρ.shift c → c = 0 := by
        intro c hc
        by_contra hne
        exact ht0 (Submodule.disjoint_def.1 (ρ.iSupIndep_shift 0) t ht.2
          (Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hne hc)))
      rcases ht.1 with (⟨⟨i, u⟩, rfl⟩ | ⟨i, rfl⟩) | ⟨⟨i, u⟩, rfl⟩
      · have := congrArg (fun x => P.toLinearMap x b.flip.twoRho)
          (huniq _ (ρ.raiseBracket_mem_shift i u))
        simp only [map_zero, LinearMap.zero_apply, rootSum_height, List.length_cons] at this
        omega
      · exact Submodule.subset_span ⟨i, rfl⟩
      · have := congrArg (fun x => P.toLinearMap x b.flip.twoRho)
          (huniq _ ((ρ.shift_opposite _).le (ρ.opposite.raiseBracket_mem_shift i u)))
        simp only [map_zero, map_neg, LinearMap.neg_apply, LinearMap.zero_apply, rootSum_height,
          List.length_cons] at this
        omega
    · rcases ht with (⟨⟨i, u⟩, rfl⟩ | ⟨i, rfl⟩) | ⟨⟨i, u⟩, rfl⟩
      · exact ⟨_, ρ.raiseBracket_mem_shift i u⟩
      · exact ⟨0, ρ.coweightOp_mem_shift i⟩
      · exact ⟨_, (ρ.shift_opposite _).le (ρ.opposite.raiseBracket_mem_shift i u)⟩
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  refine ρ.eq_zero_of_mem_span_coweightOp hH (fun i => ?_) fun i => ?_
  · have h := hnot _ (P.ne_zero i)
    refine (Submodule.eq_bot_iff _).1 h _ ⟨he i φ hφ, ?_⟩
    simpa using ρ.lie_mem_shift (ρ.e_mem_shift i) (h0 hφ)
  · have h := hnot _ (neg_ne_zero.2 (P.ne_zero i))
    refine (Submodule.eq_bot_iff _).1 h _ ⟨hf i φ hφ, ?_⟩
    simpa using ρ.lie_mem_shift (ρ.f_mem_shift i) (h0 hφ)

/-- **The Lie algebra generated by the operators of a finite-dimensional representation has
trivial radical.** -/
theorem hasTrivialRadical_lieAlgebra [FiniteDimensional k V] :
    LieAlgebra.HasTrivialRadical k ρ.lieAlgebra := by
  set L := ρ.lieAlgebra
  have : Module.Finite k L := inferInstanceAs (Module.Finite k L.toSubmodule)
  obtain ⟨n, hn⟩ : ∃ n, LieAlgebra.derivedSeriesOfIdeal k L n (LieAlgebra.radical k L) = ⊥ := by
    obtain ⟨n, hn⟩ := LieAlgebra.IsSolvable.solvable k (LieAlgebra.radical k L)
    exact ⟨n, ((LieAlgebra.radical k L).derivedSeries_eq_bot_iff n).1 hn⟩
  set R : Submodule k (Module.End k V) :=
    (LieAlgebra.radical k L).toSubmodule.map L.toSubmodule.subtype with hR
  have hmem : ∀ x : L, (x : Module.End k V) ∈ R ↔ x ∈ LieAlgebra.radical k L := fun x => by
    refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
    rintro ⟨y, hy, hyx⟩
    obtain rfl : y = x := Subtype.ext hyx
    exact hy
  have hsl : ∀ (h e f : L), ⁅e, f⁆ = h → ⁅h, e⁆ = (2 : k) • e → ⁅f, h⁆ = (2 : k) • f →
      e ∈ LieAlgebra.radical k L → e = 0 := by
    intro h e f hef hhe hfh he
    have hh : h ∈ LieAlgebra.radical k L :=
      hef ▸ lie_mem_left k L _ e f he
    have hf : f ∈ LieAlgebra.radical k L := by
      rw [← inv_smul_smul₀ (two_ne_zero (α := k)) f, ← hfh]
      exact (LieAlgebra.radical k L).smul_mem _ (lie_mem_right k L _ f h hh)
    suffices ∀ m, e ∈ LieAlgebra.derivedSeriesOfIdeal k L m (LieAlgebra.radical k L) ∧
        h ∈ LieAlgebra.derivedSeriesOfIdeal k L m (LieAlgebra.radical k L) ∧
        f ∈ LieAlgebra.derivedSeriesOfIdeal k L m (LieAlgebra.radical k L) by
      have := (this n).1
      rw [hn] at this
      exact (LieSubmodule.mem_bot e).1 this
    intro m
    induction m with
    | zero => exact ⟨he, hh, hf⟩
    | succ m ih =>
      rw [LieAlgebra.derivedSeriesOfIdeal_succ]
      refine ⟨?_, hef ▸ LieSubmodule.lie_mem_lie ih.1 ih.2.2, ?_⟩
      · rw [← inv_smul_smul₀ (two_ne_zero (α := k)) e, ← hhe]
        exact SMulMemClass.smul_mem _ (LieSubmodule.lie_mem_lie ih.2.1 ih.1)
      · rw [← inv_smul_smul₀ (two_ne_zero (α := k)) f, ← hfh]
        exact SMulMemClass.smul_mem _ (LieSubmodule.lie_mem_lie ih.2.2 ih.2.1)
  have h2e : ∀ (i : b.support), ⁅ρ.coweightOp i, ρ.e i⁆ = (2 : k) • ρ.e i := fun i => by
    rw [ρ.lie_coweightOp i (ρ.e_mem_shift i), P.root_coroot'_eq_pairing, P.pairing_same]
    norm_num
  have h2f : ∀ (i : b.support), ⁅ρ.f i, ρ.coweightOp i⁆ = (2 : k) • ρ.f i := fun i => by
    rw [← lie_skew, ρ.lie_coweightOp i (ρ.f_mem_shift i), map_neg, P.root_coroot'_eq_pairing,
      P.pairing_same]
    simp
  have hbot : R = ⊥ := by
    refine ρ.eq_bot_of_forall_generator_notMem ?_ (fun i φ hφ => ?_) (fun i φ hφ => ?_)
      fun i => ⟨fun hi => ?_, fun hi => ?_⟩
    · rintro _ ⟨x, _, rfl⟩; exact ρ.lieSpan_le_triangular x.2
    · obtain ⟨x, hx, rfl⟩ := hφ
      exact ⟨⁅(⟨ρ.e i, ρ.e_mem_lieAlgebra i⟩ : L), x⁆, lie_mem_right k L _ _ x hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hφ
      exact ⟨⁅(⟨ρ.f i, ρ.f_mem_lieAlgebra i⟩ : L), x⁆, lie_mem_right k L _ _ x hx, rfl⟩
    · exact congrArg Subtype.val (hsl
        ⟨ρ.coweightOp i, L.lie_mem (ρ.e_mem_lieAlgebra i) (ρ.f_mem_lieAlgebra i)⟩
        ⟨ρ.e i, ρ.e_mem_lieAlgebra i⟩ ⟨ρ.f i, ρ.f_mem_lieAlgebra i⟩ rfl (Subtype.ext (h2e i))
        (Subtype.ext (h2f i)) ((hmem _).1 hi))
    · refine congrArg Subtype.val (hsl
        (-⟨ρ.coweightOp i, L.lie_mem (ρ.e_mem_lieAlgebra i) (ρ.f_mem_lieAlgebra i)⟩)
        ⟨ρ.f i, ρ.f_mem_lieAlgebra i⟩ ⟨ρ.e i, ρ.e_mem_lieAlgebra i⟩ (Subtype.ext ?_)
        (Subtype.ext ?_) (Subtype.ext ?_) ((hmem _).1 hi))
      · exact (lie_skew _ _).symm
      · show ⁅-ρ.coweightOp i, ρ.f i⁆ = (2 : k) • ρ.f i
        rw [neg_lie, lie_skew, h2f]
      · show ⁅ρ.e i, -ρ.coweightOp i⁆ = (2 : k) • ρ.e i
        rw [lie_neg, lie_skew, h2e]
  refine ⟨(LieSubmodule.eq_bot_iff _).2 fun x hx => Subtype.ext ?_⟩
  have h := (hmem x).2 hx
  rw [hbot, Submodule.mem_bot] at h
  exact h

end RootPairing.Base.WeightRep
