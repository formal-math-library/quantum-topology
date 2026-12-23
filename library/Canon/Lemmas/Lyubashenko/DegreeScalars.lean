import Canon.Lemmas.TensorCat.VecG.CoendHopfMap

/-!
# Automorphisms of graded vector spaces with a scalar for each degree

Every family of units `s g` gives an automorphism of the identity functor of graded vector spaces,
in general no twist. On the coend it is the scalar `s g` in the summand of `g`, so with the counit
and a uniform morphism it and its inverse give the sums of the `s g` and of the `(s g)⁻¹`.

* `TensorCat.VecG.degreeAut`: the automorphism of the identity functor.
* `TensorCat.VecG.coendDegreeIso`: the automorphism of the coend it induces.
* `TensorCat.VecG.halfScalars`: scalars on `ℤ/3` whose sum is `3 / 2` and whose inverses have the
  sum zero.
-/

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat.VecG

variable {k : Type} [Field k] {G : Type} [CommGroup G]

section Identity

variable (ω : mulCocycles₃ G kˣ)

/-- The automorphism of the identity functor that is the scalar `s g` in degree `g`. -/
def degreeAut (s : G → kˣ) : 𝟭 (VecG k ω) ≅ 𝟭 (VecG k ω) :=
  NatIso.ofComponents
    (fun X => monoIso (Equiv.refl X.ι) (Obj.DegPreserving.refl X) fun i => s (X.deg i))
    fun {X Y} f => hom_ext fun i j => by
      change mat (f ≫ mono (Equiv.refl Y.ι) (Obj.DegPreserving.refl Y)
          (fun i => (s (Y.deg i) : k))) i j =
        mat (mono (Equiv.refl X.ι) (Obj.DegPreserving.refl X) (fun i => (s (X.deg i) : k)) ≫ f) i j
      rw [mat_comp_mono, mat_mono_comp]
      by_cases h : X.deg i = Y.deg j
      · simp [h, mul_comm]
      · simp [mat_eq_zero f h]

end Identity

variable [Fintype G] [DecidableEq G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The automorphism of the coend that is the scalar `s g` in the summand of `g`. -/
def coendDegreeIso (s : G → kˣ) : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ≅
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) :=
  monoIso (Equiv.refl G) (Obj.DegPreserving.refl _) s

/-- The automorphism of the identity functor induces that of the coend. -/
theorem coendι_comp_coendDegreeIso (s : G → kˣ)
    (L : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    coendι L ≫ (coendDegreeIso ζ s).hom =
      (degreeAut (mulAbelianCocycles₃.toCocycle ζ) s).hom.app L ▷
        (ᘁL : VecG k (mulAbelianCocycles₃.toCocycle ζ)) ≫ coendι L := by
  have h : (degreeAut (mulAbelianCocycles₃.toCocycle ζ) s).hom.app L =
      mono (Equiv.refl L.ι) (Obj.DegPreserving.refl L) (fun i => (s (L.deg i) : k)) := rfl
  rw [h, mono_whiskerRight]
  apply hom_ext
  rintro ⟨x, x'⟩ g
  rw [coendDegreeIso, monoIso_hom, mat_comp_mono, mat_mono_comp]
  change (if x = x' ∧ L.deg x = g then (1 : k) else 0) * (s g : k) =
    (s (L.deg x) : k) * if x = x' ∧ L.deg x = g then 1 else 0
  by_cases hx : x = x' ∧ L.deg x = g
  · rw [if_pos hx, one_mul, mul_one, hx.2]
  · rw [if_neg hx, zero_mul, mul_zero]

/-- The value at a uniform morphism and the counit is the sum of the scalars. -/
theorem coendUniform_comp_degree (s : G → kˣ) (c : k) :
    coendUniform ζ c ≫ (coendDegreeIso ζ s).hom ≫ coendCounit k ζ =
      (c * ∑ g, (s g : k)) • 𝟙 (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) := by
  refine hom_ext fun u v => ?_
  cases u
  cases v
  rw [mat_smul_apply, mat_id_apply, if_pos rfl, mul_one, ← Category.assoc, mat_comp_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [coendDegreeIso, monoIso_hom, mat_comp_mono, mat_coendUniform, mat_coendSum]
  simp

/-- The value of the inverse is the sum of the inverse scalars. -/
theorem coendUniform_comp_degree_inv (s : G → kˣ) (c : k) :
    coendUniform ζ c ≫ (coendDegreeIso ζ s).inv ≫ coendCounit k ζ =
      (c * ∑ g, ((s g)⁻¹ : kˣ).val) • 𝟙 (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) := by
  refine hom_ext fun u v => ?_
  cases u
  cases v
  rw [mat_smul_apply, mat_id_apply, if_pos rfl, mul_one, ← Category.assoc, mat_comp_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [coendDegreeIso, monoIso_inv, mat_comp_mono, mat_coendUniform, mat_coendSum]
  simp

/-- The scalars `1`, `1`, `-1 / 2` on the cyclic group of order three. -/
def halfScalars (g : Multiplicative (ZMod 3)) : ℚˣ :=
  if g = Multiplicative.ofAdd 2 then Units.mk0 (-1 / 2) (by norm_num) else 1

theorem sum_halfScalars : ∑ g, (halfScalars g : ℚ) = 3 / 2 := by
  decide +kernel

theorem sum_halfScalars_inv : ∑ g, ((halfScalars g)⁻¹ : ℚˣ).val = 0 := by
  decide +kernel

end TensorCat.VecG
