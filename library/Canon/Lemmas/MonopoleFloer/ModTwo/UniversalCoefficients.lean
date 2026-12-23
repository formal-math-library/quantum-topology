/-
The homology modulo two of a complex of free abelian groups is determined by its homology.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Universal coefficients modulo two

Let `δ` square to zero on a group without elements of order two and let `ε` be its reduction modulo
two.  The homology of `ε` is the sum of the homology `H` of `δ` modulo its doubles and of the
elements of order two of `H`.  There is no condition of finiteness.

## Main definitions

* `MonopoleFloer.ModTwo H`: the sum of `H / 2H` and the elements of order two of `H`.

## Main results

* `MonopoleFloer.nonempty_addEquiv_modTwo`: the homology of the reduction.
-/

open Function

namespace MonopoleFloer

/-- The sum of the quotient of the group `H` by its doubles and of its elements of order two. -/
abbrev ModTwo (H : Type*) [AddCommGroup H] : Type _ :=
  (H ⧸ (nsmulAddMonoidHom (α := H) 2).range) × (nsmulAddMonoidHom (α := H) 2).ker

/-- The images of two homomorphisms with one kernel are isomorphic. -/
theorem nonempty_addEquiv_of_ker_eq {P A B : Type*} [AddCommGroup P] [AddCommGroup A]
    [AddCommGroup B] {f : P →+ A} {g : P →+ B} (hf : Surjective f) (hg : Surjective g)
    (h : ∀ x, f x = 0 ↔ g x = 0) : Nonempty (A ≃+ B) :=
  ⟨((QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq (M := f.ker) (N := g.ker) (AddSubgroup.ext h))).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective g hg)⟩

/-- The sum depends on the group up to isomorphism. -/
theorem nonempty_modTwo_congr {H H' : Type*} [AddCommGroup H] [AddCommGroup H'] (f : H ≃+ H') :
    Nonempty (ModTwo H ≃+ ModTwo H') := by
  have h1 : (nsmulAddMonoidHom (α := H) 2).range.map (f : H →+ H') =
      (nsmulAddMonoidHom (α := H') 2).range := by
    ext x
    refine ⟨?_, fun ⟨y, hy⟩ => ⟨2 • f.symm y, ⟨_, rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨f y, (map_nsmul f 2 y).symm⟩
    · exact ((map_nsmul f 2 _).trans (congrArg _ (f.apply_symm_apply y))).trans hy
  refine ⟨(QuotientAddGroup.congr _ _ f h1).prodCongr
    { toFun := fun x => ⟨f x, (map_nsmul f 2 x.1).symm.trans ((congrArg f x.2).trans (map_zero f))⟩
      invFun := fun x => ⟨f.symm x, (map_nsmul f.symm 2 x.1).symm.trans
        ((congrArg f.symm x.2).trans (map_zero f.symm))⟩
      left_inv := fun x => Subtype.ext (f.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (f.apply_symm_apply x)
      map_add' := fun x y => Subtype.ext (map_add f x.1 y.1) }⟩

/-- **Universal coefficients modulo two.** -/
theorem nonempty_addEquiv_modTwo {C D : Type*} [AddCommGroup C] [AddCommGroup D] [Module (ZMod 2) D]
    {δ : C →ₗ[ℤ] C} {ε : D →ₗ[ZMod 2] D} {r : C →+ D} (hr : Surjective r)
    (hk : ∀ v, r v = 0 → ∃ u, 2 • u = v) (ht : ∀ v : C, 2 • v = 0 → v = 0)
    (hd : ∀ v, δ (δ v) = 0) (hc : ∀ v, r (δ v) = ε (r v)) :
    Nonempty ((↥(LinearMap.ker ε) ⧸ (LinearMap.range ε).submoduleOf (LinearMap.ker ε)) ≃+
      ModTwo (↥(LinearMap.ker δ) ⧸ (LinearMap.range δ).submoduleOf (LinearMap.ker δ))) := by
  have h2 (v : D) : 2 • v = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2)]
    exact zero_smul _ v
  -- the reduction of classes
  let f : ↥(LinearMap.ker δ) →+ ↥(LinearMap.ker ε) ⧸ (LinearMap.range ε).submoduleOf _ :=
    AddMonoidHom.mk' (fun v => Submodule.Quotient.mk
        ⟨r v, LinearMap.mem_ker.2 (by rw [← hc, LinearMap.mem_ker.1 v.2, map_zero])⟩)
      fun v w => congrArg Submodule.Quotient.mk (Subtype.ext (map_add r v.1 w.1))
  have hf (v) : f v = 0 ↔ ∃ u w, δ u = 0 ∧ v.1 = 2 • u + δ w := by
    refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun ⟨w, hw⟩ => ?_, fun ⟨u, w, _, h⟩ => ?_⟩
    · obtain ⟨w, rfl⟩ := hr w
      obtain ⟨u, hu⟩ := hk (v.1 - δ w) (by rw [map_sub, hc, sub_eq_zero]; exact hw.symm)
      refine ⟨u, w, ht _ ?_, by rw [hu, sub_add_cancel]⟩
      rw [← map_nsmul, hu, map_sub, hd, LinearMap.mem_ker.1 v.2, sub_zero]
    · refine ⟨r w, ?_⟩
      change ε (r w) = r v.1
      rw [h, map_add, map_nsmul, h2, zero_add, hc]
  let S := AddSubgroup.toZModSubmodule 2 f.range
  -- its image is the quotient by the doubles
  obtain ⟨e₁⟩ : Nonempty (S ≃+ _ ⧸ (nsmulAddMonoidHom (α := ↥(LinearMap.ker δ) ⧸
      (LinearMap.range δ).submoduleOf (LinearMap.ker δ)) 2).range) := by
    refine nonempty_addEquiv_of_ker_eq (f := f.rangeRestrict)
      (g := (QuotientAddGroup.mk' _).comp (Submodule.mkQ _).toAddMonoidHom)
      f.rangeRestrict_surjective
      ((QuotientAddGroup.mk'_surjective _).comp (Submodule.mkQ_surjective _)) fun v => ?_
    refine (Subtype.ext_iff.trans (hf v)).trans
      (Iff.trans ?_ (QuotientAddGroup.eq_zero_iff (Submodule.Quotient.mk v)).symm)
    constructor
    · rintro ⟨u, w, hu, h⟩
      refine ⟨Submodule.Quotient.mk ⟨u, hu⟩, (Submodule.Quotient.eq _).2 ⟨-w, ?_⟩⟩
      change δ (-w) = 2 • u - v.1
      rw [h, map_neg, sub_add_cancel_left]
    · rintro ⟨x, hx⟩
      obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).1 hx
      refine ⟨u, -w, u.2, ?_⟩
      have hw' : δ w = 2 • u.1 - v.1 := hw
      rw [map_neg, hw', neg_sub, add_sub_cancel]
  -- what is missing is measured by halves of boundaries
  let P : AddSubgroup (C × C) :=
    (δ.toAddMonoidHom.comp (AddMonoidHom.fst C C) - 2 • AddMonoidHom.snd C C).ker
  have hP (x : P) : δ x.1.1 = 2 • x.1.2 := sub_eq_zero.1 x.2
  have hP' (x : P) : δ x.1.2 = 0 := ht _ (by rw [← map_nsmul, ← hP, hd])
  obtain ⟨e₂⟩ : Nonempty ((_ ⧸ S) ≃+ (nsmulAddMonoidHom (α := ↥(LinearMap.ker δ) ⧸
      (LinearMap.range δ).submoduleOf (LinearMap.ker δ)) 2).ker) := by
    have ha (x : P) : ε (r x.1.1) = 0 := by rw [← hc, hP, map_nsmul, h2]
    let a : P →+ ↥(LinearMap.ker ε) ⧸ (LinearMap.range ε).submoduleOf _ :=
      AddMonoidHom.mk' (fun x => Submodule.Quotient.mk ⟨r x.1.1, ha x⟩)
        fun v w => congrArg Submodule.Quotient.mk (Subtype.ext (map_add r v.1.1 w.1.1))
    let b : P →+ (nsmulAddMonoidHom (α := ↥(LinearMap.ker δ) ⧸
        (LinearMap.range δ).submoduleOf (LinearMap.ker δ)) 2).ker :=
      AddMonoidHom.mk' (fun x => ⟨Submodule.Quotient.mk ⟨x.1.2, hP' x⟩,
          (Submodule.Quotient.mk_eq_zero _).2 ⟨x.1.1, hP x⟩⟩) fun v w => rfl
    refine nonempty_addEquiv_of_ker_eq (f := (S.mkQ : _ →+ _ ⧸ S).comp a) (g := b) ?_ ?_ fun x => ?_
    · refine S.mkQ_surjective.comp fun z => ?_
      obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ z
      obtain ⟨v, rfl⟩ := hr z
      obtain ⟨u, hu⟩ := hk (δ v) ((hc v).trans hz)
      exact ⟨⟨(v, u), sub_eq_zero.2 hu.symm⟩, rfl⟩
    · rintro ⟨z, hz⟩
      obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.mkQ_surjective _ z
      obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).1 hz
      exact ⟨⟨(v, u), sub_eq_zero.2 hv⟩, rfl⟩
    · refine ((Submodule.Quotient.mk_eq_zero S).trans ?_).trans
        (Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero _)).symm
      constructor
      · rintro ⟨z, hz⟩
        obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).1 hz
        obtain ⟨w, rfl⟩ := hr w
        have hw' : ε (r w) = r z.1 - r x.1.1 := hw
        obtain ⟨u, hu⟩ := hk (z.1 - x.1.1 - δ w) (by rw [map_sub, map_sub, hc, hw', sub_self])
        refine ⟨-u, sub_eq_zero.1 (ht _ ?_)⟩
        change 2 • (δ (-u) - x.1.2) = 0
        rw [smul_sub, ← hP, map_neg, smul_neg, ← map_nsmul, hu, map_sub, map_sub, hd,
          LinearMap.mem_ker.1 z.2]
        abel
      · rintro ⟨u, hu⟩
        have hu' : δ u = x.1.2 := hu
        refine ⟨⟨x.1.1 - 2 • u, ?_⟩, congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
        · rw [LinearMap.mem_ker, map_sub, map_nsmul, hu', hP, sub_self]
        · change r (x.1.1 - 2 • u) = r x.1.1
          rw [map_sub, map_nsmul, h2, sub_zero]
  obtain ⟨T, hT⟩ := S.exists_isCompl
  exact ⟨(((S.prodEquivOfIsCompl T hT).symm.toAddEquiv).trans
    ((AddEquiv.refl S).prodCongr (S.quotientEquivOfIsCompl T hT).symm.toAddEquiv)).trans
      (e₁.prodCongr e₂)⟩

end MonopoleFloer
