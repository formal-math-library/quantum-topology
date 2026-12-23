/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Diagonalisable groups of finite type

A commutative Hopf algebra of finite type over a field that is spanned by its group-like elements is
the group algebra of a product of cyclic groups.

## Main results

* `SatakeTheory.exists_hom_units_apply_ne_one`: characters separate the elements of a commutative
  group.
* `SatakeTheory.exists_bialgEquiv_piZMod`: the functions on a diagonalisable group.

Original citation: Jantzen, Representations of Algebraic Groups.
See more: Baker, Notes on Hopf algebras over fields, Definition 2.26.
-/

noncomputable section

universe u v

open scoped DirectSum

namespace SatakeTheory

/-- Characters with values in an algebraically closed field of characteristic zero separate the
elements of a commutative group. -/
theorem exists_hom_units_apply_ne_one (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {G : Type*} [CommGroup G] {x : G} (hx : x ≠ 1) : ∃ φ : G →* kˣ, φ x ≠ 1 := by
  let _ : DivisibleBy (Additive kˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn z => by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z.toMul : k) (Nat.pos_of_ne_zero hn)
    have hw0 : w ≠ 0 := fun h => z.toMul.ne_zero (by rw [← hw, h, zero_pow hn])
    exact ⟨.ofMul (Units.mk0 w hw0), congrArg Additive.ofMul (Units.ext hw)⟩
  let _ : DivisibleBy (Additive kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨ζ, hζ, hζ1⟩ : ∃ ζ : kˣ, ζ ^ orderOf x = 1 ∧ ζ ≠ 1 := by
    rcases eq_or_ne (orderOf x) 0 with h0 | h0
    · exact ⟨-1, by rw [h0, pow_zero], fun h => by
        have := congrArg Units.val h
        norm_num [neg_eq_iff_add_eq_zero, one_add_one_eq_two] at this⟩
    · have : NeZero (orderOf x) := ⟨h0⟩
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (orderOf x)
      refine ⟨(hζ.isUnit h0).unit, Units.ext hζ.pow_eq_one, fun h => hx (orderOf_eq_one_iff.1 ?_)⟩
      rw [hζ.eq_orderOf, orderOf_eq_one_iff]
      exact congrArg Units.val h
  let f := ZMod.lift (orderOf x) ⟨zmultiplesHom (Additive G) (.ofMul x),
    (natCast_zsmul (Additive.ofMul x) _).trans (congrArg Additive.ofMul (pow_orderOf_eq_one x))⟩
  let g := ZMod.lift (orderOf x) ⟨zmultiplesHom (Additive kˣ) (.ofMul ζ),
    (natCast_zsmul (Additive.ofMul ζ) _).trans (congrArg Additive.ofMul hζ)⟩
  have hf : Function.Injective f := (ZMod.lift_injective _).2 fun m hm =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd m _).2 (orderOf_dvd_iff_zpow_eq_one.2 hm)
  obtain ⟨φ, hφ⟩ := (Module.Baer.of_divisible (Additive kˣ)).extension_property_addMonoidHom f hf g
  have h1 := DFunLike.congr_fun hφ ((1 : ℤ) : ZMod (orderOf x))
  rw [AddMonoidHom.comp_apply, ZMod.lift_coe, ZMod.lift_coe] at h1
  refine ⟨AddMonoidHom.toMultiplicative φ, fun h => hζ1 ?_⟩
  exact (one_zsmul (Additive.ofMul ζ)).symm.trans
    (h1.symm.trans ((congrArg φ (one_zsmul _)).trans h))

/-- A finitely generated commutative group is a product of cyclic groups. -/
theorem exists_addEquiv_piZMod (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (n : ι → ℕ),
      Nonempty ((∀ j, ZMod (n j)) ≃+ G) := by
  classical
  obtain ⟨n, ι, _, p, -, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let m : Fin n ⊕ ι → ℕ := Sum.elim (fun _ => 0) fun i => p i ^ e i
  refine ⟨Fin n ⊕ ι, inferInstance, inferInstance, m, ⟨AddEquiv.symm (f.trans ?_)⟩⟩
  refine (AddEquiv.prodCongr (Finsupp.addEquivFunOnFinite (M := ℤ))
    (DirectSum.addEquivProd _)).trans ?_
  exact { (Equiv.sumPiEquivProdPi fun j => ZMod (m j)).symm with
    map_add' := fun x y => funext fun j => by rcases j with j | j <;> rfl }

variable {k : Type u} [Field k] {B : Type v} [CommRing B] [HopfAlgebra k B]

/-- A Hopf algebra spanned by group-like elements is their group algebra. -/
theorem bijective_liftGroupLikeBialgHom
    (hB : Submodule.span k {b : B | IsGroupLikeElem k b} = ⊤) :
    Function.Bijective (MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := B)) := by
  have h : ∀ x, MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := B) x =
      Finsupp.linearCombination k GroupLike.val x.coeff := fun x => MonoidAlgebra.lift_apply _ _
  refine ⟨fun x y hxy => ?_, fun b => ?_⟩
  · rw [h, h] at hxy
    exact MonoidAlgebra.ext (linearIndep_groupLikeVal hxy)
  · have hb : b ∈ Submodule.span k (Set.range (GroupLike.val : GroupLike k B → B)) := by
      refine Submodule.span_mono ?_ (hB ▸ Submodule.mem_top : b ∈ Submodule.span k _)
      exact fun g hg => ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hb
    exact ⟨.ofCoeff c, h _⟩

/-- **A diagonalisable group** of finite type has the functions of a product of cyclic groups. -/
theorem exists_bialgEquiv_piZMod [Algebra.FiniteType k B]
    (hB : Submodule.span k {b : B | IsGroupLikeElem k b} = ⊤) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (n : ι → ℕ)
      (e : AddMonoidAlgebra k (∀ j, ZMod (n j)) ≃ₐc[k] B)
      (c : GroupLike k B ≃* Multiplicative (∀ j, ZMod (n j))),
      ∀ g, e (AddMonoidAlgebra.single (c g).toAdd 1) = g.val := by
  let E := BialgEquiv.ofBijective _ (bijective_liftGroupLikeBialgHom hB)
  have : Group.FG (GroupLike k B) := MonoidAlgebra.finiteType_iff_group_fg.1
    (Algebra.FiniteType.equiv ‹_› (E : MonoidAlgebra k (GroupLike k B) ≃ₐ[k] B).symm)
  obtain ⟨ι, _, _, n, ⟨f⟩⟩ := exists_addEquiv_piZMod (Additive (GroupLike k B))
  refine ⟨ι, inferInstance, inferInstance, n,
    (AddMonoidAlgebra.domCongrBialgEquiv k k f).trans
      ((MonoidAlgebra.toAdditiveBialgEquiv k k (GroupLike k B)).symm.trans E),
    AddEquiv.toMultiplicativeRight f.symm, fun g => ?_⟩
  have h₁ : AddMonoidAlgebra.domCongrBialgEquiv k k f
      (AddMonoidAlgebra.single (f.symm (.ofMul g)) 1) = .single (.ofMul g) 1 := by
    refine (AddMonoidAlgebra.mapDomain_single).trans ?_
    exact congrArg (fun x => AddMonoidAlgebra.single x 1) (f.apply_symm_apply _)
  have h₂ : (MonoidAlgebra.toAdditiveBialgEquiv k k (GroupLike k B)).symm
      (.single (.ofMul g) 1) = .single g 1 := by
    rw [← MonoidAlgebra.toAdditiveBialgEquiv_single (R := k), BialgEquiv.symm_apply_apply]
  refine (congrArg (fun x => E ((MonoidAlgebra.toAdditiveBialgEquiv k k _).symm x)) h₁).trans ?_
  rw [h₂]
  exact (MonoidAlgebra.lift_single _ _ _).trans (one_smul k _)

end SatakeTheory

end
