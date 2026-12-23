import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictEquivariance

/-!
# Strictly equivariant factorizations

The differential of an equivariant factorization without corrections commutes with the whole group.
So do the maps without corrections between such factorizations.  These are the strictly equivariant
factorizations: equivariant modules with an invariant differential, and invariant maps.

## Main definitions

* `FurtherNotions.StrictFactorization S F`: the category of strictly equivariant factorizations.
* `FurtherNotions.strictInclusion S F`: its functor to the homotopy category of all factorizations.

## Main results

* `FurtherNotions.StrictFactorization.hom_smul`: the maps commute with the whole group.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace FurtherNotions

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

section

variable (S : BorelSpace G R₀ n ℓ) (F : S.Point → ℂ)

/-- The strictly equivariant factorizations: those without corrections. -/
abbrev StrictFactorization : Type 1 :=
  {X : MixedFactorization S F // ∀ T, T ≠ ∅ → X.diff T = 0}

/-- The maps of strictly equivariant factorizations are the maps without corrections. -/
instance : Category (StrictFactorization S F) where
  Hom X Y := {f : X.1 ⟶ Y.1 // ∀ T, T ≠ ∅ → f.field T = 0}
  id X := ⟨𝟙 X.1, fun _ hT => Forms.single_apply_ne hT _⟩
  comp f g := ⟨f.1 ≫ g.1, fun T hT => by
    rw [EquivariantFactorization.comp_field]
    refine funext fun z => Finset.sum_eq_zero fun U _ => ?_
    by_cases hU : U = ∅
    · subst hU
      rw [Finset.sdiff_empty, f.2 T hT]
      simp
    · rw [g.2 U hU]
      simp⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The strictly equivariant factorizations among all factorizations. -/
def strictForget : StrictFactorization S F ⥤ MixedFactorization S F where
  obj X := X.1
  map f := f.1

/-- The strictly equivariant factorizations in the homotopy category of all factorizations. -/
abbrev strictInclusion : StrictFactorization S F ⥤ LargeHomotopyCategory S F (split := false) :=
  strictForget S F ⋙ CategoryTheory.Quotient.functor _

end

variable {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ}

open EquivariantFactorization in
/-- **The maps of strictly equivariant factorizations commute with the whole group.** -/
theorem StrictFactorization.hom_smul {X Y : StrictFactorization S F} (f : X ⟶ Y)
    (h : EquivGroup G n ℓ) (z : S.Point) (w : X.1.carrier) :
    f.1.field ∅ (h • z) (X.1.rep h w) = Y.1.rep h (f.1.field ∅ z w) := by
  set L := f.1.field ∅
  have heven : ∀ z w, Y.1.sign (L z w) = L z (X.1.sign w) := fun z w => by
    simpa using f.1.homogeneous.parity ∅ z w
  have hfield : f.1.field = Forms.single ∅ L := funext fun T => by
    by_cases hT : T = ∅
    · rw [hT, Forms.single_apply_self]
    · rw [f.2 T hT, Forms.single_apply_ne hT]
  have hce : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (EquivGroup G n ℓ) W)
      (a : Root n ℓ) (g : S.Point → W), S.ce ρ (Forms.single ∅ g) {a} = S.lie ρ a g :=
    fun ρ a g => by
      rw [BorelSpace.ce, BorelSpace.ceOn_single_empty, Finset.sum_apply,
        Finset.sum_eq_single_of_mem a (by simp) fun b _ hb => ?_, ← Forms.single_singleton,
        Forms.single_apply_self]
      rw [← Forms.single_singleton, Forms.single_apply_ne (by simpa using hb.symm)]
  have hs : ∀ g : S.Point → X.1.carrier, (fun T z => L z (Forms.single ∅ g T z)) =
      Forms.single (∅ : Finset (Root n ℓ)) fun z => L z (g z) := fun g => funext fun T => by
    by_cases hT : T = ∅
    · subst hT
      funext z
      simp [Forms.single_apply_self]
    · funext z
      simp [Forms.single_apply_ne hT]
  have hlie : ∀ a : Root n ℓ, ∀ g ∈ regularMaps S.ring X.1.carrier,
      S.lie Y.1.rep a (fun z => L z (g z)) = fun z => L z (S.lie X.1.rep a g z) := by
    intro a g hg
    have hne : ({a} : Finset (Root n ℓ)) ≠ ∅ := Finset.singleton_ne_empty a
    have h := congrFun (f.1.comm (Forms.single ∅ g) (BorelSpace.single_mem_cochains ∅ hg)) {a}
    rw [hfield, BorelSpace.act_single_empty_of_even X.1.sign_sign heven,
      BorelSpace.act_single_empty_of_even X.1.sign_sign heven, hs, total_eq_of_strict X.2,
      total_eq_of_strict Y.2] at h
    funext z
    have hz := congrFun h z
    simp only [Pi.add_apply, Forms.signedMap, Forms.single_apply_ne hne, Pi.zero_apply, map_zero,
      smul_zero, add_zero, hce] at hz
    exact hz.symm
  let H : Subgroup (EquivGroup G n ℓ) :=
    { carrier := {h | ∀ z w, L (h • z) (X.1.rep h w) = Y.1.rep h (L z w)}
      one_mem' := fun z w => by simp
      mul_mem' := fun {g h} hg hh z w => by
        rw [map_mul, mul_smul, Module.End.mul_apply, hg, hh, map_mul, Module.End.mul_apply]
      inv_mem' := fun {h} hh z w => by
        have e := hh (h⁻¹ • z) (X.1.rep h⁻¹ w)
        rw [smul_inv_smul, ← Module.End.mul_apply (X.1.rep h), ← map_mul, mul_inv_cancel, map_one,
          Module.End.one_apply] at e
        rw [e, ← Module.End.mul_apply (Y.1.rep h⁻¹), ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_apply] }
  refine equivGroup_mem_of_root_mem (H := H) (fun s z w => ?_) (fun a t z w => ?_) h z w
  · simpa using f.1.homogeneous.equivariant s ∅ z w
  · have e := congrFun (BorelSpace.mapRep_apply_of_lie X.1.rational Y.1.rational
      (f.1.homogeneous.regular ∅) (hlie a) t (const_mem_regularMaps w))
        (rootSubgroup (G := G) a t • z)
    rw [BorelSpace.mapRep_apply, BorelSpace.mapRep_apply, inv_smul_smul] at e
    exact e.symm

end FurtherNotions
