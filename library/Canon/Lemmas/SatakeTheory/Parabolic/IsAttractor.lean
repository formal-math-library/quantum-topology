import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Regular.TorusCentralizer
import Canon.Lemmas.FurtherNotions.Ramanathan.ParabolicSubalgebra
import Canon.Lemmas.SatakeTheory.Parabolic.Levi
import Canon.Lemmas.SatakeTheory.Parabolic.Minimal
import Canon.Lemmas.SatakeTheory.RankOne.Hopf.BorelTwo

/-!
# Parabolic subgroups are attractors

A closed subgroup of a connected reductive group that contains a Borel subgroup has the same Lie
algebra as the attractor of some cocharacter `l` of a maximal torus, and normalises it.  The
attractor is the whole normaliser of its Lie algebra, so it is the subgroup: the subgroup consists
of the points `g` whose conjugates `l(t) g l(t)⁻¹` have a limit for `t → 0`.

Original citation: Springer, Linear algebraic groups.
See more: Conrad, Reductive group schemes, Example 4.1.9, Theorem 4.1.7 and Proposition 1.4.7;
Reichstein and Scavia, Specialization and rigidity, arXiv:2506.22314, Lemma 9.2.

## Main results

* `SatakeTheory.Parabolic.eq_attractorIdeal_of_idealLie_eq`: an attractor is the only closed subgroup
  with its Lie algebra.
* `SatakeTheory.Parabolic.isParabolic_iff`: the parabolic subgroups are the attractors.
* `SatakeTheory.Parabolic.exists_isParabolic_between`: parabolic subgroups that are neither Borel
  subgroups nor the whole group.
* `SatakeTheory.Parabolic.eq_attractorIdeal_iff`: attractors, by their points.
-/

universe u v

open HopfAlgebra PositiveGradedBialgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SatakeTheory.Parabolic

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} (l : X →+ ℤ)

variable {l} in
/-- A closed subgroup is the attractor of a cocharacter `l` if its points are those whose conjugates
by `l(t)` extend to `t = 0`. -/
theorem eq_attractorIdeal_iff {I : Ideal H} : I = attractorIdeal (innerAction φ) l ↔
    ∀ (R : Type u) [CommRing R] [Algebra k R] (g : Points k H R),
      (∀ a ∈ I, pointHom g a = 0) ↔ ∀ a, ∃ p : Polynomial R,
        Polynomial.toLaurent p = pointHom (orbit (innerAction φ) l g) a := by
  refine ⟨fun h R _ _ g ↦ h ▸ forall_attractorIdeal_iff _ l g, fun h ↦ ?_⟩
  have h' (R : Type u) [CommRing R] [Algebra k R] (g : Points k H R) :=
    (h R g).trans (forall_attractorIdeal_iff _ l g).symm
  refine le_antisymm (fun a ha ↦ ?_) fun a ha ↦ ?_
  · exact Ideal.Quotient.eq_zero_iff_mem.1 ((h' _ (Points.ofAlgHom k H (Ideal.Quotient.mkₐ k
      (attractorIdeal (innerAction φ) l)))).2 (fun b hb ↦ Ideal.Quotient.eq_zero_iff_mem.2 hb) a ha)
  · exact Ideal.Quotient.eq_zero_iff_mem.1 ((h' _ (Points.ofAlgHom k H (Ideal.Quotient.mkₐ k
      I))).1 (fun b hb ↦ Ideal.Quotient.eq_zero_iff_mem.2 hb) a ha)

/-- The points of a closed subgroup keep its Lie algebra. -/
private theorem adjoint_mem {J : Ideal H} [hJ : J.IsHopfIdeal k] {g : H →ₐ[k] k}
    (hg : ∀ a ∈ J, g a = 0) {ξ : PointDerivation k H} (hξ : ξ ∈ idealLie k J) :
    PointDerivation.adjoint g ξ ∈ idealLie k J := fun a ha ↦
  (congrArg (fun φ ↦ φ.ofConv a) (PointDerivation.toConv_toForm_adjoint g ξ)).trans
    (convMul_apply_eq_zero_of_mem (fun _ hb ↦ convMul_apply_eq_zero_of_mem hg hξ hb)
      (fun _ hb ↦ hg _ (hJ.antipode_mem hb)) ha)

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ X] [Module.Finite ℤ X]

section Decomposition

variable {ι : Type v} [Finite ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} [R.IsReduced]
  (F : RootDecomposition φ R)

include F

/-- A point of the subgroup opposite to an attractor lies in the torus if it normalises the Lie
algebra of the attractor. -/
theorem mem_range_torusPointHom_of_unipotent {v : WithConv (H →ₐ[k] k)}
    (hv : ∀ a ∈ unipotentIdeal (innerAction φ) (-l), v.ofConv a = 0)
    (h : ∀ ξ ∈ idealLie k (attractorIdeal (innerAction φ) l),
      PointDerivation.adjoint v.ofConv ξ ∈ idealLie k (attractorIdeal (innerAction φ) l)) :
    v ∈ Set.range (torusPointHom φ) := by
  refine FurtherTheory.mem_range_torusPointHom_of_adjoint_eq F fun x ↦ ?_
  obtain ⟨m, rfl⟩ := exists_torusVector_eq x
  rw [map_torusVector]
  have ht : torusLie φ m ∈ idealLie k (attractorIdeal (innerAction φ) l) :=
    (toSubmodule_idealLie_attractor F l).ge (F.torusLie_mem _ m)
  have hU := toSubmodule_idealLie_unipotent F (-l)
  have hle : (idealLie k (unipotentIdeal (innerAction φ) (-l))).toSubmodule ≤
      F.torusRootSpan {i | 0 < (-l) (R.root i)} := hU.trans_le le_sup_right
  have hlie : ∀ ξ ∈ idealLie k (unipotentIdeal (innerAction φ) (-l)),
      ∀ η ∈ F.torusRootSpan {i | 0 < (-l) (R.root i)},
        ⁅ξ, η⁆ ∈ idealLie k (unipotentIdeal (innerAction φ) (-l)) := fun ξ hξ η hη ↦ by
    obtain ⟨_, ⟨m, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1 hη
    rw [lie_add, ← lie_skew]
    exact add_mem (neg_mem (hU.ge (F.lie_torus_mem_rootSpan m (hU.le hξ))))
      ((idealLie k _).lie_mem hξ (hU.ge hu))
  have h1 : PointDerivation.adjoint v.ofConv (torusLie φ m) - torusLie φ m ∈
      idealLie k (unipotentIdeal (innerAction φ) (-l)) := by
    have h := FDComod.act_sub_smul_mem_of_generatedIdeal (M := adjointComodule k H)
      (s := (idealLie k (unipotentIdeal (innerAction φ) (-l))).toSubmodule)
      (W := F.torusRootSpan {i | 0 < (-l) (R.root i)})
      (W' := (idealLie k (unipotentIdeal (innerAction φ) (-l))).toSubmodule) hle
      (fun ξ hξ η hη ↦ Set.mem_of_eq_of_mem (lieAction_adjointComodule ξ η) (hlie ξ hξ η hη))
      v.ofConv.toLinearMap (by
        rw [← eq_generatedIdeal_idealLie]
        exact hv) (F.torusLie_mem _ m)
    exact Set.mem_of_eq_of_mem (congrArg₂ (· - ·)
      (convAction_adjointComodule_point v.ofConv (torusLie φ m)).symm
      ((one_smul k _).symm.trans (congrArg (· • torusLie φ m) (map_one v.ofConv).symm))) h
  have h2 := sub_mem (h _ ht) ht
  refine sub_eq_zero.1 (PointDerivation.ext fun a ↦ LinearMap.congr_fun
    (linearMap_ext_grading (innerAction φ) (g := PointDerivation.toForm k H 0) fun x b hb ↦ ?_) a)
  rw [map_zero, LinearMap.zero_apply]
  rcases lt_or_ge (l x) 0 with hx | hx
  · exact (mem_idealLie_attractorIdeal _ l).1 h2 x hx b hb
  · exact (mem_idealLie_unipotentIdeal _ (-l)).1 h1 x (neg_nonpos.2 hx) b hb

/-- **An attractor is the only closed subgroup with its Lie algebra.** -/
theorem eq_attractorIdeal_of_idealLie_eq {I : Ideal H} [I.IsHopfIdeal k]
    (hI : (idealLie k I).toSubmodule = F.torusRootSpan {i | 0 ≤ l (R.root i)}) :
    I = attractorIdeal (innerAction φ) l := by
  have hI' : idealLie k I = idealLie k (attractorIdeal (innerAction φ) l) :=
    LieSubalgebra.toSubmodule_injective (hI.trans (toSubmodule_idealLie_attractor F l).symm)
  refine le_antisymm ?_ fun a ha ↦ mem_of_forall_point (k := k) I fun g hg ↦ ?_
  · rw [attractorIdeal_eq_generatedIdeal, ← hI']
    exact le_generatedIdeal_idealLie I
  obtain ⟨p, p', u, u', h⟩ := exists_mul_mul_eq (attractorIdeal (innerAction φ) l)
    (unipotentIdeal (innerAction φ) (-l)) (exists_add_eq_of_attractor _ l) (Points.ofAlgHom k H g)
  obtain ⟨v, hv⟩ : ∃ v : Points k H k,
    v = subgroupPoints (unipotentIdeal (innerAction φ) (-l)) (u' * u⁻¹) := ⟨_, rfl⟩
  have hv' : v = subgroupPoints (attractorIdeal (innerAction φ) l) p'⁻¹ *
      Points.ofAlgHom k H g * subgroupPoints (attractorIdeal (innerAction φ) l) p := by
    rw [hv, map_mul, map_inv, map_inv, mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, h,
      inv_mul_cancel_left]
  have hp (q : Points k (H ⧸ attractorIdeal (innerAction φ) l) k) :
      ∀ ξ ∈ idealLie k (attractorIdeal (innerAction φ) l),
        lieAdjointRepresentation k H (subgroupPoints _ q).val ξ ∈
          idealLie k (attractorIdeal (innerAction φ) l) := fun ξ hξ ↦
    adjoint_mem (fun _ ↦ subgroupPoints_vanish _ q) hξ
  obtain ⟨t, ht⟩ := mem_range_torusPointHom_of_unipotent l F (v := v.val) (fun a ha ↦ by
    rw [hv]
    exact subgroupPoints_vanish _ _ ha) fun ξ hξ ↦ by
      change lieAdjointRepresentation k H v.val ξ ∈ _
      rw [hv', Units.val_mul, Units.val_mul, map_mul, map_mul, Module.End.mul_apply,
        Module.End.mul_apply]
      exact hp _ _ (hI' ▸ adjoint_mem hg (hI' ▸ hp _ _ hξ))
  obtain ⟨q, hq⟩ := exists_subgroupPoints_eq (attractorIdeal (innerAction φ) l) (g := v)
    fun a ha ↦ by
      rw [← ht]
      exact (congrArg t.ofConv (apply_eq_zero_of_mem_fixedIdeal φ l
        (attractorIdeal_le_fixedIdeal _ l ha))).trans (map_zero _)
  have hz : Points.ofAlgHom k H g =
      subgroupPoints (attractorIdeal (innerAction φ) l) (p' * q * p⁻¹) := by
    rw [map_mul, map_mul, hq, hv', map_inv, map_inv]
    group
  have := subgroupPoints_vanish (attractorIdeal (innerAction φ) l) (p' * q * p⁻¹) ha
  rw [← hz] at this
  exact this

end Decomposition

/-- **Parabolic subgroups are attractors**: a closed subgroup of a connected reductive group is
parabolic exactly if it is the attractor of a cocharacter of a maximal torus. -/
theorem isParabolic_iff (hH : IsReductive k H) (P₀ : BorelTorus k H X) {H' : Type u} [CommRing H']
    [HopfAlgebra k H'] {π : H →ₐc[k] H'} :
    IsParabolic π ↔ Function.Surjective π ∧ ∃ (P : BorelTorus k H X) (l : X →+ ℤ),
      RingHom.ker (π : H →ₐ[k] H') = attractorIdeal (innerAction P.torus) l := by
  refine ⟨fun ⟨hπ, J, hJ, hle⟩ ↦ ⟨hπ, ?_⟩, fun ⟨hπ, P, l, h⟩ ↦ ⟨hπ, ?_⟩⟩
  · obtain ⟨ι, _, R, -, _, ⟨F₀⟩⟩ := hH.exists_rootDecomposition P₀.torus_surjective fun _ hξ ↦
      IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P₀.torus_surjective
        P₀.isMaximalTorus hH hξ
    have := hJ.prop.1.1
    obtain ⟨g, b, hb⟩ := F₀.exists_idealLie_eq hJ
    let F := F₀.comp (pointConjugationEquiv g)
    have : (RingHom.ker (π : H →ₐ[k] H')).IsHopfIdeal k :=
      SatakeTheory.RankOne.BorelTwo.isHopfIdeal_ker k (π : H →ₐ[k] H') (Bialgebra.comulAlgHom k H')
        (AlgHom.ext fun a ↦ CoalgHomClass.map_comp_comul_apply π a) (Bialgebra.counitAlgHom k H')
        (AlgHom.ext fun a ↦ CoalgHomClass.counit_comp_apply π a) (antipodeAlgHom k H')
        (AlgHom.ext fun a ↦ Hopf.bialgHom_antipode π a)
    obtain ⟨l, hl⟩ := F.exists_eq_torusRootSpan_of_borelSubalgebra_le b
      (q := idealLie k (RingHom.ker (π : H →ₐ[k] H'))) (hb ▸ fun ξ hξ a ha ↦ hξ a (hle ha))
    exact ⟨F.toBorelTorus F.minimal_isTorus_ker b, l, eq_attractorIdeal_of_idealLie_eq l F hl⟩
  · obtain ⟨-, J, hJ, hle⟩ := isParabolic_attractor hH P l
    exact ⟨J, hJ, h.trans_le (Ideal.mk_ker.ge.trans hle)⟩

/-- In a connected reductive group with two simple roots, some parabolic subgroup lies strictly
between a Borel subgroup and the whole group. -/
theorem exists_isParabolic_between (hH : IsReductive k H) (P : BorelTorus k H X) {α β : X}
    (hα : α ∈ P.simpleRoots) (hβ : β ∈ P.simpleRoots) (hαβ : α ≠ β) :
    ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (π : H →ₐc[k] H'), IsParabolic π ∧
      ⊥ < RingHom.ker (π : H →ₐ[k] H') ∧ RingHom.ker (π : H →ₐ[k] H') < P.borel := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ ↦
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  rw [F.simpleRoots_eq hb] at hα hβ
  obtain ⟨i, hi, rfl⟩ := hα
  obtain ⟨j, hj, rfl⟩ := hβ
  obtain ⟨l, hl⟩ := exists_face b {i}
  obtain ⟨m, hm⟩ := exists_regular b
  have hm' (i : ι) : b.IsPos i ↔ 0 ≤ m (R.root i) :=
    (hm i).1.trans ⟨le_of_lt, fun h ↦ h.lt_of_ne' (hm i).2⟩
  let := R.indexNeg
  have hneg (j : ι) : R.root (-j) = -R.root j := by simp
  refine ⟨_, inferInstance, inferInstance, _, isParabolic_attractor hH P l, ?_⟩
  rw [show RingHom.ker (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction P.torus) l) :
        H →ₐ[k] H ⧸ attractorIdeal (innerAction P.torus) l) =
      attractorIdeal (innerAction P.torus) l from Ideal.mk_ker, bot_lt_iff_ne_bot, hb,
    ← attractorIdeal_eq_borelIdeal F m hm']
  refine ⟨fun h ↦ ?_, lt_of_le_of_ne ?_ fun h ↦ ?_⟩
  · have h1 : F.rootVec (-j) ∈
        (idealLie k (attractorIdeal (innerAction P.torus) l)).toSubmodule := fun a ha ↦ by
      rw [h] at ha
      rw [Ideal.mem_bot.1 ha, map_zero]
    rw [toSubmodule_idealLie_attractor F, F.rootVec_mem_torusRootSpan_iff] at h1
    simp only [Set.mem_ofPred_eq, hneg, map_neg] at h1
    have h2 := hl j hj
    exact hαβ (congrArg R.root (h2.2.1 (by omega)).symm)
  · rw [attractorIdeal_eq_borelIdeal F m hm', attractorIdeal_le_borelIdeal_iff F]
    exact fun i hi ↦ (nonneg_and_eq_of_isPos hl hi).1
  · have h1 := (attractorIdeal_eq_iff F l m).1 h (-i)
    have h2 := (hl i hi).2.2 rfl
    have h3 := (hm' i).1 (b.isPos_of_mem_support hi)
    have h4 := (hm i).2
    rw [hneg, map_neg, map_neg] at h1
    omega

end SatakeTheory.Parabolic
