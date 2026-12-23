import Canon.Lemmas.MainEquivalence.Groups.Adjoint
import Canon.Lemmas.MainEquivalence.Slice.FixedParameters
import Canon.Lemmas.MainEquivalence.Slice.ReducibleClasses

/-!
# Families with reducible and irreducible members

On a curve of genus at least two the class of a reducible local system has an irreducible family
with reducible and with irreducible members.

## Main results

* `MainEquivalence.SliceFamily.isUnit_of_isUnit_param`: the invertible parameters.
* `MainEquivalence.SliceFamily.exists_members`: reducible and irreducible members.
* `SatakeTheory.MainEquivalence.exists_isDomain_of_not_isIrreducible`: the family.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands HopfAlgebra

namespace MainEquivalence.SliceFamily

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H]

/-- An invariant parameter that is invertible on a slice family is invertible. -/
theorem isUnit_of_isUnit_param {R : Type u} [CommRing R] [Algebra k R] {s : R}
    (S : SliceFamily H X s) {r : R} (h : IsUnit (S.param r)) : IsUnit r := by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  obtain ⟨g, hg⟩ := exists_monoidHom_eq_zpow ((Units.mk0 (2 : k) two_ne_zero).map
    (algebraMap k S.family.toBunPoint.algebra).toMonoidHom)
  have h₁ : (S.move g (𝟙 _)).toBunHom.map.hom u = u := by
    refine left_inv_eq_right_inv (a := S.param r) ?_ hu
    have h₂ := congrArg (S.move g (𝟙 _)).toBunHom.map.hom hu
    rw [map_mul, S.move_param, map_one, mul_comm] at h₂
    exact h₂
  obtain ⟨r', rfl⟩ := (S.exists_param_of_move (c := 2) (g := g) ((hg 1).trans (by simp))
    fun n hn h => absurd h (by exact_mod_cast (one_lt_pow₀ one_lt_two hn.ne').ne')).1 u h₁
  exact .of_mul_eq_one r' (S.param_injective (by rw [map_mul, hu, map_one]))

/-- **A slice family over an open part of the line** that contains zero has reducible and
irreducible members over the ground field. -/
theorem exists_members {f : Polynomial k} (hf : f.eval 0 ≠ 0)
    (S : SliceFamily H X (algebraMap (Polynomial k) (Localization.Away f) .X))
    [IsDomain S.family.toBunPoint.algebra] :
    ∃ B B' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      (Function.Bijective (algebraMap k B.toBunPoint.algebra) ∧ ¬ B.IsIrreducible ∧
        Nonempty (S.family ⟶ B)) ∧
      Function.Bijective (algebraMap k B'.toBunPoint.algebra) ∧ B'.IsIrreducible ∧
        Nonempty (S.family ⟶ B') := by
  have := S.finiteType
  have hf₀ : f ≠ 0 := by
    rintro rfl
    exact hf Polynomial.eval_zero
  let s : Localization.Away f := algebraMap (Polynomial k) _ .X
  have key (φ : S.family.toBunPoint.algebra →ₐ[k] k) :
      ∃ (B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (m : S.family ⟶ B),
        Function.Bijective (algebraMap k B.toBunPoint.algebra) ∧
          ∀ x, m.toBunHom.map.hom x = 0 ↔ φ x = 0 := by
    obtain ⟨B, e, m, hm⟩ := S.family.exists_lift_equiv φ
    exact ⟨B, m, funext e.symm.commutes ▸ e.symm.bijective, fun x => by
      rw [← hm, map_eq_zero_iff e e.injective]⟩
  obtain ⟨M, hM, hs⟩ := exists_max_ideal_of_mem_nonunits (a := S.param s) fun h => by
    have h₁ := (S.isUnit_of_isUnit_param h).map (IsLocalization.Away.lift f
      (g := Polynomial.evalRingHom (0 : k)) (isUnit_iff_ne_zero.2 hf))
    rw [IsLocalization.Away.lift_eq, Polynomial.coe_evalRingHom, Polynomial.eval_X] at h₁
    exact not_isUnit_zero h₁
  obtain ⟨φ, hφ⟩ := Unicity.exists_algHom_ker_eq (k := k) M
  obtain ⟨φ', hφ'⟩ := Unicity.exists_algHom_apply_ne_zero (k := k) (c := S.param s)
    ((map_ne_zero_iff _ S.param_injective).2 ((map_ne_zero_iff _ (IsLocalization.injective _
      (powers_le_nonZeroDivisors_of_noZeroDivisors hf₀))).2 Polynomial.X_ne_zero))
  obtain ⟨B, m, hB, hm⟩ := key φ
  obtain ⟨B', m', hB', hm'⟩ := key φ'
  exact ⟨B, B', ⟨hB, S.not_isIrreducible m ((RingEquiv.ofBijective _ hB).toMulEquiv.symm.isField
    (Field.toIsField k)) ((hm _).2 (by rwa [← RingHom.mem_ker, hφ])), ⟨m⟩⟩,
    hB', S.isIrreducible m' hB' fun h => hφ' ((hm' _).1 h), ⟨m'⟩⟩

end MainEquivalence.SliceFamily

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

/-- **The class of a reducible local system has an irreducible family with reducible and irreducible
members**, for the dual of a simply connected group and curves of genus at least two. -/
theorem exists_isDomain_of_not_isIrreducible {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
    {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} (hGd : IsReductive k Hd)
    (hdual : P.IsDual Pd) (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤)
    (hX : 2 ≤ curveGenus X) (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra))
    (hA' : ¬ A.IsIrreducible) :
    ∃ C B B' : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
      IsDomain C.toBunPoint.algebra ∧ Algebra.FiniteType k C.toBunPoint.algebra ∧
        (Function.Bijective (algebraMap k B.toBunPoint.algebra) ∧ ¬ B.IsIrreducible ∧
          Nonempty (C ⟶ B)) ∧
        (Function.Bijective (algebraMap k B'.toBunPoint.algebra) ∧ B'.IsIrreducible ∧
          Nonempty (C ⟶ B')) ∧
        A.toBunPoint.SameClass B.toBunPoint := by
  have := isKilling_of_closure_positiveCoroots hGd hdual hP
  obtain ⟨f, S, hf, hS, hSA⟩ := exists_sliceFamily_sameClass hX hGd Pd.toBorelTorus
    (fun α hα => exists_isFundamental hGd hdual hP hα) hA hA'
  obtain ⟨B, B', ⟨hB, hB₁, ⟨n⟩⟩, hB'⟩ := S.exists_members hf
  exact ⟨S.family, B, B', hS, S.finiteType, ⟨hB, hB₁, ⟨n⟩⟩, hB', (hSA B n hB).symm⟩

end SatakeTheory.MainEquivalence

end
