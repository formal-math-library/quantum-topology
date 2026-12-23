import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Criterion
import Canon.Lemmas.ClassicalLanglands.Representation.StableLine
import Canon.Lemmas.MainEquivalence.Borel.ClosedOrbit

/-!
# Highest weight lines and Borel subgroups

The highest weight line of an irreducible representation is the only line that a Borel subgroup
fixes, so its cone is closed.  If the weight is regular, the Lie algebra of its stabiliser is that
of the Borel subgroup; in general a Lie algebra that contains the latter keeps the line if its
negative simple root vectors kill it.

## Main results

* `FDComod.exists_eq_smul_act_of_existsUnique`: the cone of the highest weight line is closed.
* `HopfAlgebra.BorelTorus.mem_borelLie_of_lieAction_mem`: the stabiliser for a regular weight.
* `HopfAlgebra.BorelTorus.lieAction_mem_of_borelLie_le`: larger Lie algebras that keep the line.
-/

noncomputable section

open Module MvPolynomial RootPairing WithConv

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RootPairing.Base

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {R : RootDatum ι X Y}
  [R.IsReduced] {b : R.Base}

/-- A positive coroot is positive on a weight that is positive on the simple coroots. -/
theorem coroot'_pos_of_isPos {μ : X}
    (hμ : ∀ i ∈ b.support, 0 < R.coroot' i μ) {i : ι} (hi : b.IsPos i) : 0 < R.coroot' i μ := by
  have : ∀ y ∈ b.corootCone, y = 0 ∨ 0 < R.toLinearMap μ y := fun y hy ↦ by
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      exact .inr (hμ j hj)
    | zero => exact .inl rfl
    | add y z _ _ hy hz =>
      rcases hy with rfl | hy
      · rwa [zero_add]
      rcases hz with rfl | hz
      · rw [add_zero]
        exact .inr hy
      · rw [map_add]
        exact .inr (add_pos hy hz)
  exact (this _ (b.coroot_mem_corootCone_of_isPos hi)).resolve_left (R.flip.ne_zero i)

end RootPairing.Base

namespace FDComod

section

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] (V : FDComod k H)

/-- The action of a conjugate vector of the Lie algebra. -/
theorem lieAction_adjoint_act (g : H →ₐ[k] k) (ξ : HopfAlgebra.PointDerivation k H) (v : V) :
    V.lieAction (HopfAlgebra.PointDerivation.adjoint g ξ) (act g.toLinearMap V v) =
      act g.toLinearMap V (V.lieAction ξ v) := by
  change V.toRightComodule.convAction (toConv (HopfAlgebra.PointDerivation.toForm k H
      (HopfAlgebra.PointDerivation.adjoint g ξ)))
      (V.toRightComodule.convAction (toConv g.toLinearMap) v) =
    V.toRightComodule.convAction (toConv g.toLinearMap)
      (V.toRightComodule.convAction (toConv (HopfAlgebra.PointDerivation.toForm k H ξ)) v)
  rw [HopfAlgebra.PointDerivation.toConv_toForm_adjoint, ← Module.End.mul_apply,
    ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_assoc,
    HopfAlgebra.toConv_pointInv_mul_toLinearMap, mul_one]

/-- The inverse of a point undoes its action. -/
theorem act_pointInv_act (g : H →ₐ[k] k) (v : V) :
    act (HopfAlgebra.pointInv g).toLinearMap V (act g.toLinearMap V v) = v := by
  refine (act_mul_point V (toConv (HopfAlgebra.pointInv g)) (toConv g) v).symm.trans ?_
  rw [HopfAlgebra.toConv_pointInv, inv_mul_cancel]
  exact LinearMap.congr_fun (act_counit V) v

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsDomain H] (V : FDComod k H) {n : ℕ} (b : Basis (Fin n) k V)
  {J : Ideal H}

/-- The only line fixed by a connected group with solvable points has a closed cone. -/
theorem exists_eq_smul_act_of_existsUnique
    (hJ : HopfAlgebra.IsOppositeBorelPair.IsSmoothConnected k J)
    (hsolv : Group.IsSolvable (HopfAlgebra.pointsOn k J))
    (h : ∃! L : Submodule k V, IsStableLine J L) {v : V}
    (hv : IsStableLine J (Submodule.span k {v})) {u : V} (hu : u ≠ 0)
    (huv : IsConeSpecialization k (fun i ↦ coeffMap V (b.coord i) v) (b.repr u)) :
    ∃ (t : k) (g : H →ₐ[k] k), u = t • act g.toLinearMap V v := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    have := hv.1
    rw [Submodule.span_zero_singleton, finrank_bot] at this
    exact zero_ne_one this
  have : Nontrivial V := ⟨v, 0, hv0⟩
  obtain ⟨w, hw, hwc⟩ := exists_closedOrbit V b
  obtain ⟨x, hx, hxw, hxJ⟩ := exists_isStableLine V b hJ hsolv hw
  have hxv := h.unique hv hxJ
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp
    (hxv ▸ Submodule.mem_span_singleton_self v : v ∈ Submodule.span k {x})
  have hwv : IsConeSpecialization k (fun i ↦ coeffMap V (b.coord i) w) (b.repr (s • x)) := by
    refine hxw.trans ?_
    convert isConeSpecialization_mul s (b.repr x) using 1
    funext i
    simp
  obtain ⟨t, g, ht⟩ := hwc x hx hxw
  obtain ⟨t', g', rfl⟩ := hwc u hu ((isConeSpecialization_coeffMap V b hwv).trans huv)
  have hs : s ≠ 0 := left_ne_zero_of_smul hv0
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hx (ht.trans (zero_smul _ _))
  refine ⟨t' * t⁻¹ * s⁻¹, (toConv g' * (toConv g)⁻¹).ofConv, ?_⟩
  have hg : act (toConv g' * (toConv g)⁻¹).ofConv.toLinearMap V (act g.toLinearMap V w) =
      act g'.toLinearMap V w := by
    refine (act_mul_point V _ (toConv g) w).symm.trans ?_
    rw [inv_mul_cancel_right]
  conv_rhs => rw [ht, map_smul, map_smul, hg, smul_smul, smul_smul]
  congr 1
  field_simp

end FDComod

namespace HopfAlgebra

/-- The adjoint action of a point is surjective. -/
theorem PointDerivation.adjoint_surjective {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
    (g : H →ₐ[k] k) : Function.Surjective (PointDerivation.adjoint g) := fun ξ ↦
  ⟨PointDerivation.adjoint (pointInv g) ξ, by
    rw [PointDerivation.adjoint_adjoint, toConv_pointInv, mul_inv_cancel,
      PointDerivation.adjoint_one]⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  {ι : Type v} {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y}

section

variable {φ : H →ₐc[k] AddMonoidAlgebra k X} (F : RootDecomposition φ R)

omit [IsAlgClosed k] in
/-- A root vector that keeps the line of a weight vector kills it. -/
theorem RootDecomposition.lieAction_rootVec_eq_zero {V : FDComod k H} {μ : X} {v : V}
    (hv : v ∈ FDComod.weightSpace φ V μ) {i : ι}
    (h : V.lieAction (F.rootVec i) v ∈ Submodule.span k {v}) :
    V.lieAction (F.rootVec i) v = 0 := by
  have h1 : V.lieAction (F.rootVec i) v ∈ FDComod.weightSpace φ V (μ + R.root i) :=
    V.mem_weightSpace_of_forall_torusLie fun l ↦ by
      rw [TriangularFrame.lieAction_torusLie_apply V l (F.lie_torus l i) hv, map_add]
  have hne : μ + R.root i ≠ μ := fun h ↦ R.ne_zero i (by simpa using h)
  refine Submodule.disjoint_def.1
    ((FDComod.iSupIndep_weightSpace φ V).pairwiseDisjoint hne) _ h1 ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  rw [← hc]
  exact Submodule.smul_mem _ c hv

end

namespace BorelTorus

variable [Finite ι] [R.IsReduced] [Algebra.FiniteType k H] [Module.Finite ℤ X]
  {P : BorelTorus k H X} (F : RootDecomposition P.torus R) {b : R.Base}
  (hb : P.borelLie = (F.borelSubalgebra b).toSubmodule) {V : FDComod k H} {μ : X} {v : V}

omit [Algebra.FiniteType k H] in
include hb in
/-- The Lie algebra of the stabiliser of the highest weight line is that of the Borel subgroup if
the highest weight is regular. -/
theorem mem_borelLie_of_lieAction_mem (hv0 : v ≠ 0) (hv : v ∈ FDComod.weightSpace P.torus V μ)
    (hμ : ∀ i ∈ b.support, 0 < R.coroot' i μ)
    (hstab : ∀ ξ ∈ P.borelLie, V.lieAction ξ v ∈ Submodule.span k {v}) {ξ : PointDerivation k H}
    (hξ : V.lieAction ξ v ∈ Submodule.span k {v}) : ξ ∈ P.borelLie := by
  let W : Submodule k (PointDerivation k H) :=
    (Submodule.span k {v}).comap (V.lieAction.toLinearMap.flip v)
  have hW (ξ : PointDerivation k H) : ξ ∈ W ↔ V.lieAction ξ v ∈ Submodule.span k {v} := Iff.rfl
  have ht (l : X →+ k) : torusLie P.torus l ∈ W := (hW _).2 (hstab _ (by
    rw [hb]
    exact F.torusLie_mem_borelSubalgebra b l))
  have hlie (l : X →+ k) (ξ) (h : ξ ∈ W) : ⁅torusLie P.torus l, ξ⁆ ∈ W := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((hW _).1 h)
    rw [hW, TriangularFrame.lieAction_lie_apply, V.lieAction_torusLie_of_mem hv, ← hc, map_smul,
      map_smul, V.lieAction_torusLie_of_mem hv, ← hc, smul_comm, sub_self]
    exact zero_mem _
  have h : ξ ∈ W := hξ
  rw [F.eq_torusRootSpan hlie ht] at h
  rw [hb, F.borelSubalgebra_toSubmodule]
  refine F.torusRootSpan_mono (fun i (hi : F.rootVec i ∈ W) ↦ ?_) h
  by_contra hneg
  have hpos : b.IsPos (R.reflectionPerm i i) := (Base.IsPos.neg_iff_not b i).2 hneg
  have h1 := F.lieAction_rootVec_eq_zero hv hi
  have h2 := F.lieAction_rootVec_eq_zero hv (hstab _ (by
    rw [hb]
    exact (F.rootVec_mem_borelSubalgebra_iff b).2 hpos))
  have h3 := TriangularFrame.lieAction_lie_apply V (F.rootVec i)
    (F.rootVec (R.reflectionPerm i i)) v
  rw [F.lie_neg, h1, h2, map_zero, map_zero, sub_zero, V.lieAction_torusLie_of_mem hv,
    smul_eq_zero, or_iff_left hv0, corootMap_apply, Int.cast_eq_zero] at h3
  have h4 := b.coroot'_pos_of_isPos hμ hpos
  have h5 : R.coroot' (R.reflectionPerm i i) μ = -R.coroot' i μ := by
    simp [coroot', coroot_reflectionPerm]
  omega

variable {T : TriangularFrame P.torus b}
  (hT : P.borelLie = (LieSubalgebra.lieSpan k (PointDerivation k H)
    (Set.range (torusLie P.torus) ∪ Set.range T.e)).toSubmodule)

omit [R.IsReduced] in
include hb hT in
/-- A Lie algebra that contains that of the Borel subgroup keeps the highest weight line if its
negative simple root vectors kill that line. -/
theorem lieAction_mem_of_borelLie_le (hV : ∃! L : Submodule k V, FDComod.IsStableLine P.borel L)
    (hv0 : v ≠ 0) (hv : (T.weightRep V).IsSingular μ v)
    (hstab : ∀ ξ ∈ P.borelLie, V.lieAction ξ v ∈ Submodule.span k {v})
    {q : LieSubalgebra k (PointDerivation k H)} (hq : P.borelLie ≤ q.toSubmodule)
    (hf : ∀ i, T.f i ∈ q → V.lieAction (T.f i) v = 0) {ξ : PointDerivation k H} (hξ : ξ ∈ q) :
    V.lieAction ξ v ∈ Submodule.span k {v} := by
  have hvμ : v ∈ FDComod.weightSpace P.torus V μ := hv.mem
  have ht (l : X →+ k) : torusLie P.torus l ∈ q := hq (by
    rw [hb]
    exact F.torusLie_mem_borelSubalgebra b l)
  have he (i : b.support) : T.e i ∈ q := hq (by
    rw [hT]
    exact LieSubalgebra.subset_lieSpan (.inr ⟨i, rfl⟩))
  have key (n : ℕ) : ∀ j, F.rootVec j ∈ q → b.height j = -n → V.lieAction (F.rootVec j) v = 0 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hj hjn
      by_contra hu
      have hju : V.lieAction (F.rootVec j) v ∈ FDComod.weightSpace P.torus V (μ + R.root j) :=
        V.mem_weightSpace_of_forall_torusLie fun l ↦ by
          rw [TriangularFrame.lieAction_torusLie_apply V l (F.lie_torus l j) hvμ, map_add]
      have hsing : (T.weightRep V).IsSingular (μ + R.root j) (V.lieAction (F.rootVec j) v) := by
        refine ⟨hju, fun i ↦ ?_⟩
        set η := ⁅T.e i, F.rootVec j⁆ with hη
        have hηq : η ∈ q := q.lie_mem (he i) hj
        have hηv : V.lieAction (T.e i) (V.lieAction (F.rootVec j) v) = V.lieAction η v := by
          rw [hη, TriangularFrame.lieAction_lie_apply, show V.lieAction (T.e i) v = 0 from
            hv.e_eq_zero i, map_zero, sub_zero]
        refine hηv.trans ?_
        by_cases hη0 : η = 0
        · rw [hη0, map_zero, LinearMap.zero_apply]
        have hηl (l : X →+ k) : ⁅torusLie P.torus l, η⁆ = l (R.root i + R.root j) • η := by
          rw [hη, leibniz_lie, T.lie_torus_e, F.lie_torus, smul_lie, lie_smul, map_add, add_smul]
        rcases F.eigen_cases hη0 hηl with ⟨h0, -⟩ | ⟨m, hm, hηm⟩
        · -- the vector is a negative simple root vector
          have hfj : T.f i ∈ Submodule.span k {F.rootVec j} := F.mem_span_rootVec fun l ↦ by
            rw [T.lie_torus_f, eq_neg_of_add_eq_zero_right h0, map_neg]
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hfj
          have hc0 : c ≠ 0 := by
            rintro rfl
            rw [zero_smul] at hc
            have h1 := T.lie_e_f i i
            rw [← hc, lie_zero, if_pos rfl] at h1
            have h2 := T.lie_torus_e (corootMap k R i) i
            rw [← h1, zero_lie, corootMap_apply, root_coroot'_eq_pairing, pairing_same, eq_comm,
              smul_eq_zero, Int.cast_eq_zero, or_iff_right two_ne_zero] at h2
            exact hη0 (by rw [hη, h2, zero_lie])
          refine absurd ?_ hu
          have := hf i (hc ▸ q.smul_mem c hj)
          rw [← hc, map_smul, LinearMap.smul_apply] at this
          exact (smul_eq_zero.1 this).resolve_left hc0
        · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hηm
          have hc0 : c ≠ 0 := by
            rintro rfl
            exact hη0 (hc.symm.trans (zero_smul _ _))
          have hmq : F.rootVec m ∈ q := by
            have := q.smul_mem c⁻¹ hηq
            rwa [← hc, inv_smul_smul₀ hc0] at this
          have h1 := b.height_add hm
          rw [b.height_one_of_mem_support i.2, hjn] at h1
          have h2 := b.height_ne_zero m
          have h3 := b.height_ne_zero j
          rw [← hc, map_smul, LinearMap.smul_apply, ih (n - 1) (by omega) m hmq (by omega),
            smul_zero]
      have hL := hV.unique ((isStableLine_iff hT).2 ⟨_, _, hsing, hu, rfl⟩)
        ((isStableLine_iff hT).2 ⟨_, _, hv, hv0, rfl⟩)
      exact hu (F.lieAction_rootVec_eq_zero hvμ (hL ▸ Submodule.mem_span_singleton_self _))
  have h : ξ ∈ q.toSubmodule := hξ
  rw [F.eq_torusRootSpan (fun l ξ hξ ↦ q.lie_mem (ht l) hξ) ht] at h
  suffices F.torusRootSpan {i | F.rootVec i ∈ q.toSubmodule} ≤
    (Submodule.span k {v}).comap (V.lieAction.toLinearMap.flip v) from this h
  refine sup_le ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨l, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨l μ, (V.lieAction_torusLie_of_mem hvμ l).symm⟩
  · rintro _ ⟨i, hi, rfl⟩
    by_cases hpos : b.IsPos i
    · exact hstab _ (by
        rw [hb]
        exact (F.rootVec_mem_borelSubalgebra_iff b).2 hpos)
    · rw [Base.isPos_iff, not_lt] at hpos
      have := key (b.height i).natAbs i hi (by omega)
      change V.lieAction (F.rootVec i) v ∈ Submodule.span k {v}
      rw [this]
      exact zero_mem _

end BorelTorus

end HopfAlgebra
