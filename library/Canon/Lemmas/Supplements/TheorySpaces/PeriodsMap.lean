import Canon.Lemmas.FurtherNotions.TheorySpaces.ExponentialInclusion

/-!
# The periods in the Anderson dual of the sphere

The only homotopy group of `Iℤ(1)` in a degree at least `-1` is `π_0`, the group of the periods
`2πi n` of the exponential function. The Eilenberg–MacLane spectrum of `ℤ` maps to `Iℤ(1)` by an
isomorphism on `π_0`.

## Main results

* `Supplements.TheorySpaces.exists_periodsMap`: this map.
* `Supplements.TheorySpaces.IsInclusionOfDegree.subsingleton_fiber`: the homotopy fibre of such a
  map.
-/

open CategoryTheory SequentialSpectrum
open FurtherNotions.CharacterDual FurtherNotions.TheorySpaces

noncomputable section

namespace Supplements.TheorySpaces

variable {X Y : SequentialSpectrum.{0}}

/-- The map `f` is the inclusion of the homotopy in the degree `n`, above the degree `a`: its source
has homotopy in the degree `n` only, in the degrees above `a` so does its target, and it is
bijective in the degree `n`. -/
structure IsInclusionOfDegree (f : X ⟶ Y) (n a : ℤ) : Prop where
  /-- The homotopy of the source. -/
  source : ∀ k ≠ n, Subsingleton (X.homotopyGroup k)
  /-- The homotopy of the target. -/
  target : ∀ k > a, k ≠ n → Subsingleton (Y.homotopyGroup k)
  /-- The map in the degree `n`. -/
  bijective : Function.Bijective (f.homotopyGroupMap n)

namespace IsInclusionOfDegree

variable {f : X ⟶ Y} {n a : ℤ} (h : IsInclusionOfDegree f n a)

include h

/-- Suspension raises the degrees. -/
theorem suspension : IsInclusionOfDegree (suspensionMap f) (n + 1) (a + 1) where
  source k hk := by
    obtain ⟨k, rfl⟩ : ∃ l : ℤ, k = l + 1 := ⟨k - 1, by omega⟩
    have := h.source k (by omega)
    exact (X.suspensionHomotopyGroupEquiv k).symm.toEquiv.subsingleton
  target k hk hn := by
    obtain ⟨k, rfl⟩ : ∃ l : ℤ, k = l + 1 := ⟨k - 1, by omega⟩
    have := h.target k (by omega) (by omega)
    exact (Y.suspensionHomotopyGroupEquiv k).symm.toEquiv.subsingleton
  bijective := by
    have e : (suspensionMap f).homotopyGroupMap (n + 1) ∘ X.suspensionHomotopyGroupEquiv n =
        Y.suspensionHomotopyGroupEquiv n ∘ f.homotopyGroupMap n :=
      funext fun x => Hom.homotopyGroupMap_suspensionHomotopyGroupEquiv f n x
    rw [← Function.Bijective.of_comp_iff _ (X.suspensionHomotopyGroupEquiv n).bijective, e]
    exact (Y.suspensionHomotopyGroupEquiv n).bijective.comp h.bijective

/-- The homotopy fibre has no homotopy in the degrees from `a` on. -/
theorem subsingleton_fiber {k : ℤ} (hk : a ≤ k) : Subsingleton ((fiber f).homotopyGroup k) := by
  obtain rfl | hn := eq_or_ne k n
  · have hi := injective_homotopyGroupMap_fiberProj f k (h.target _ (by omega) (by omega))
    have e (x : (fiber f).homotopyGroup k) := homotopyGroupMap_fiberProj_comp f k x
    exact ⟨fun x y => hi (h.bijective.1 ((e x).trans (e y).symm))⟩
  · obtain rfl | hn' := eq_or_ne (k + 1) n
    · exact subsingleton_homotopyGroup_fiber_of_surjective f k (h.source _ hn) h.bijective.2
    · exact subsingleton_homotopyGroup_fiber f k (h.source _ hn) (h.target _ (by omega) hn')

end IsInclusionOfDegree

/-- **The map of the periods**: the Eilenberg–MacLane spectrum of `ℤ` has a map to `Iℤ(1)` that is
the inclusion of the homotopy in degree zero, above the degree `-2`. An integer `n` goes to the
element whose image in `ℂ` is `2πi n`. -/
theorem exists_periodsMap {C : SequentialSpectrum.{0}} (hC : IsConcentrated ℤ 0 C) :
    ∃ (B : SequentialSpectrum.{0}) (b : B ⟶ C) (t : B ⟶ andersonDual), weakEquivalences b ∧
      IsInclusionOfDegree t 0 (-2) := by
  obtain ⟨H, I, θ, ε, f, ⟨hH, hθ⟩, hI, hf, e⟩ := isExponentialFiber_andersonDual
  rw [← e]
  obtain ⟨c⟩ := hC.nonempty_equiv
  let m : Multiplicative ℤ →* Multiplicative ℂ :=
    (zmultiplesHom ℂ (2 * Real.pi * Complex.I)).toMultiplicative
  have hm (n : Multiplicative ℤ) :
      Multiplicative.toAdd (m n) = (n.toAdd : ℂ) * (2 * Real.pi * Complex.I) :=
    zsmul_eq_mul _ _
  obtain ⟨u, hu⟩ := (hθ C).2 (m.comp c.toMonoidHom)
  have hu' (x : C.homotopyGroup 0) : θ (((hoHomotopyGroupCommGrp 0).map u).hom x) = m (c x) :=
    DFunLike.congr_fun hu x
  have h0 : u ≫ toHomotopyCategory.map f = 0 := by
    have h₁ (x : C.homotopyGroup 0) : pullbackCharacter ε (0 : HomotopyClasses C I) x = 1 :=
      mul_eq_left.1 ((DFunLike.congr_fun ((hI C).2 0 0) x).symm.trans
        (congrArg (fun g => pullbackCharacter ε g x) (add_zero _)))
    refine (hI C).1.1 (MonoidHom.ext fun x => (Units.ext ?_).trans (h₁ x).symm)
    rw [pullbackCharacter_comp]
    exact (hf _).trans ((congrArg (fun z => Complex.exp (Multiplicative.toAdd z)) (hu' x)).trans
      ((congrArg Complex.exp (hm _)).trans (Complex.exp_int_mul_two_pi_mul_I _)))
  obtain ⟨w, hw⟩ := exists_comp_map_fiberProj_eq f u h0
  obtain ⟨⟨B, b, hb, t⟩, rfl⟩ := Roof.exists_toHom_eq w
  refine ⟨B, b, t, hb, fun k hk => have := hC.subsingleton k hk; (hb k).1.subsingleton,
    fun k hk hn => ?_, ?_⟩
  · obtain rfl | hk := eq_or_ne k (-1)
    exacts [subsingleton_fiber_neg_one hH hI hf, subsingleton_fiber_of_pos hH hI (by omega)]
  have key (x : B.homotopyGroup 0) : θ ((fiberProj f).homotopyGroupMap 0 (t.homotopyGroupMap 0 x)) =
      m (c (b.homotopyGroupMap 0 x)) := by
    have h := Functor.congr_map (hoHomotopyGroupCommGrp 0)
      ((congrArg (toHomotopyCategory.map b ≫ ·) hw.symm).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (Roof.map_back_comp_toHom ⟨B, b, hb, t⟩))))
    rw [Functor.map_comp, Functor.map_comp] at h
    exact (congrArg θ (ConcreteCategory.congr_hom h x).symm).trans (hu' _)
  have hinj : Function.Injective m := fun n n' h => Multiplicative.toAdd.injective
    (Int.cast_injective (mul_right_cancel₀ Complex.two_pi_I_ne_zero
      ((hm n).symm.trans ((congrArg Multiplicative.toAdd h).trans (hm n')))))
  refine ⟨fun x y h => (hb 0).1 (c.injective (hinj ((key x).symm.trans
    ((congrArg (θ ∘ (fiberProj f).homotopyGroupMap 0) h).trans (key y))))), fun z => ?_⟩
  obtain ⟨n, hn⟩ :=
    Complex.exp_eq_one_iff.1 ((Set.ext_iff.1 (range_fiberProj hH hI hf) _).1 ⟨z, rfl⟩)
  obtain ⟨x, hx⟩ := (hb 0).2 (c.symm (Multiplicative.ofAdd n))
  refine ⟨x, injective_fiberProj hH hI ((key x).trans (Multiplicative.toAdd.injective ?_))⟩
  rw [hx, c.apply_symm_apply, hm]
  exact hn.symm

end Supplements.TheorySpaces
