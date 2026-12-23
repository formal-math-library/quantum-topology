/-
The complex class of a rational class of a group.
-/
import Canon.Lemmas.StableMappingClass.Kappa.CochainPower
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Coefficients

/-!
# Complex classes of rational classes

A rational cocycle read with complex values is a cocycle, so a rational class has a complex class.
It commutes with pull-backs and with the powers of classes of degree two, and does not vanish
when the rational class does not.

## Main definitions and results

* `StableMappingClass.Recon.complexClass`: the complex class.
-/

open CategoryTheory groupCohomology

noncomputable section

namespace StableMappingClass.Recon

variable {G H : Type} [Group G] [Group H]

/-- The differential commutes with reading rational values as complex ones. -/
theorem d_ratCast {n : ℕ} (f : (Fin n → G) → ℚ) (x : Fin (n + 1) → G) :
    inhomogeneousCochains.d (Rep.trivial ℂ G ℂ) n (fun y => (f y : ℂ)) x =
      ((inhomogeneousCochains.d (Rep.trivial ℚ G ℚ) n f x : ℚ) : ℂ) := by
  rw [inhomogeneousCochains.d_hom_apply, inhomogeneousCochains.d_hom_apply]
  simp [Rep.trivial]

/-- A rational cocycle read with complex values. -/
def complexCocycle {n : ℕ} (z : cocycles (Rep.trivial ℚ G ℚ) n) :
    cocycles (Rep.trivial ℂ G ℂ) n :=
  cocyclesMk (A := Rep.trivial ℂ G ℂ)
    (fun y => ((iCocycles (Rep.trivial ℚ G ℚ) n z y : ℚ) : ℂ)) (funext fun x => by
      rw [d_ratCast, TrivialCup.d_iCocycles]
      exact Rat.cast_zero)

/-- Its values. -/
theorem iCocycles_complexCocycle {n : ℕ} (z : cocycles (Rep.trivial ℚ G ℚ) n) (y : Fin n → G) :
    iCocycles (Rep.trivial ℂ G ℂ) n (complexCocycle z) y =
      ((iCocycles (Rep.trivial ℚ G ℚ) n z y : ℚ) : ℂ) := by
  rw [complexCocycle, iCocycles_mk]

/-- Every class of a group is that of a cocycle. -/
theorem exists_π_eq {k G : Type} [CommRing k] [Group G] {A : Rep k G} {n : ℕ}
    (a : groupCohomology A n) : ∃ z, π A n z = a := by
  induction a using groupCohomology_induction_on with
  | h z => exact ⟨z, rfl⟩

/-- **The complex class** of a rational class. -/
def complexClass {n : ℕ} (a : groupCohomology (Rep.trivial ℚ G ℚ) n) :
    groupCohomology (Rep.trivial ℂ G ℂ) n :=
  π _ n (complexCocycle (exists_π_eq a).choose)

/-- The complex class of the class of a cocycle. -/
theorem complexClass_π {n : ℕ} (z : cocycles (Rep.trivial ℚ G ℚ) n) :
    complexClass (π _ n z) = π _ n (complexCocycle z) := by
  obtain ⟨w, hw, he⟩ : ∃ w, π (Rep.trivial ℚ G ℚ) n w = π _ n z ∧
      complexClass (π _ n z) = π _ n (complexCocycle w) :=
    ⟨_, (exists_π_eq (π _ n z)).choose_spec, rfl⟩
  rw [he]
  cases n with
  | zero =>
    obtain ⟨u, hu⟩ := (TrivialCup.π_eq_zero_iff _).1
      ((map_sub (π (Rep.trivial ℚ G ℚ) 0).hom w z).trans (sub_eq_zero.2 hw))
    have e : iCocycles (Rep.trivial ℚ G ℚ) 0 w = iCocycles (Rep.trivial ℚ G ℚ) 0 z := by
      rw [← sub_eq_zero, ← map_sub, ← hu, iCocycles_toCocycles,
        HomologicalComplex.shape _ _ _ (by simp)]
      rfl
    rw [(ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance e]
  | succ n =>
    obtain ⟨v, hv⟩ := exists_eq_add_d hw
    refine π_eq_of_sub_eq_d (fun y => (v y : ℂ)) (funext fun x => ?_)
    rw [Pi.sub_apply, iCocycles_complexCocycle, iCocycles_complexCocycle, d_ratCast, congrFun hv x,
      Pi.add_apply, Rat.cast_add, add_sub_cancel_left]

/-- Complex classes commute with pull-backs. -/
theorem map_complexClass (f : H →* G) {n : ℕ} (a : groupCohomology (Rep.trivial ℚ G ℚ) n) :
    groupCohomology.map (A := Rep.trivial ℂ G ℂ) (B := Rep.trivial ℂ H ℂ) f (𝟙 _) n
        (complexClass a) =
      complexClass (groupCohomology.map (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ H ℚ) f (𝟙 _)
        n a) := by
  induction a using groupCohomology_induction_on with
  | h z =>
    obtain ⟨z', hz', hz'x⟩ := map_π f z
    obtain ⟨w, hw, hwx⟩ := map_π f (complexCocycle z)
    rw [complexClass_π]
    refine hw.trans ?_
    refine Eq.trans ?_ (congrArg complexClass hz').symm
    rw [complexClass_π]
    congr 1
    apply (ModuleCat.mono_iff_injective (iCocycles _ n)).1 inferInstance
    funext y
    rw [hwx, iCocycles_complexCocycle, iCocycles_complexCocycle, hz'x]

/-- Complex classes commute with the powers of a class of degree two. -/
theorem cupPow_complexClass (a : groupCohomology (Rep.trivial ℚ G ℚ) 2) (n : ℕ) :
    cupPow (complexClass a) n = complexClass (cupPow a n) := by
  induction a using groupCohomology_induction_on with
  | h z =>
    obtain ⟨w, hw, hwx⟩ := exists_powCocycle z n
    obtain ⟨W, hW, hWx⟩ := exists_powCocycle (complexCocycle z) n
    rw [complexClass_π, ← hW, ← hw, complexClass_π]
    congr 1
    apply (ModuleCat.mono_iff_injective (iCocycles _ (2 * n + 2))).1 inferInstance
    have key : ∀ (m : ℕ) (y : Fin (2 * m + 2) → G),
        powCochain (fun u => ((iCocycles (Rep.trivial ℚ G ℚ) 2 z u : ℚ) : ℂ)) m y =
          ((powCochain (iCocycles (Rep.trivial ℚ G ℚ) 2 z) m y : ℚ) : ℂ) := by
      intro m
      induction m with
      | zero => intro y; rfl
      | succ m ih =>
        intro y
        simp only [powCochain, TrivialCup.mulAt, ih, Rat.cast_mul]
    funext y
    rw [iCocycles_complexCocycle, hWx, hwx, ← key,
      show iCocycles (Rep.trivial ℂ G ℂ) 2 (complexCocycle z) =
        fun u => ((iCocycles (Rep.trivial ℚ G ℚ) 2 z u : ℚ) : ℂ) from
        funext fun u => iCocycles_complexCocycle z u]

/-- The complex class of a class other than zero is not zero. -/
theorem complexClass_ne_zero {n : ℕ} {a : groupCohomology (Rep.trivial ℚ G ℚ) n} (ha : a ≠ 0) :
    complexClass a ≠ 0 := by
  obtain ⟨z, rfl⟩ := exists_π_eq a
  rw [complexClass_π]
  exact (linearIndependent_complexClasses (ι := Unit) (fun _ => z) (fun _ => complexCocycle z)
    (fun _ y => iCocycles_complexCocycle z y) (linearIndependent_unique_iff.2 ha)).ne_zero ()

end StableMappingClass.Recon
