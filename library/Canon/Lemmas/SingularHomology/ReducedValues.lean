import Canon.Lemmas.SingularHomology.Reduced
import Canon.Lemmas.SingularHomology.SphereHomology

/-!
# Values of reduced singular homology

The reduced singular homology `TopCat.reducedSingularHomology R X n` of some spaces:

* it vanishes for the empty space, for a one-point space, and for a contractible space;
* in degree zero it vanishes exactly when a nonempty space is path-connected
  (`TopCat.subsingleton_reducedSingularHomology_zero_iff`);
* in positive degrees it is the singular homology
  (`TopCat.reducedSingularHomologySuccLinearEquiv`);
* for a totally disconnected space with two points it is the module of coefficients in degree
  zero and vanishes in positive degrees;
* for the sphere `S^d` it is the module of coefficients in degree `d` and vanishes in the other
  degrees (`TopCat.nonempty_reducedSingularHomology_sphere_linearEquiv`,
  `TopCat.subsingleton_reducedSingularHomology_sphere`);
* homeomorphic spaces have isomorphic reduced homology
  (`TopCat.reducedSingularHomologyLinearEquivOfHomeomorph`).
-/

universe u

open CategoryTheory Limits AlgebraicTopology

namespace TopCat

section

variable (R : Type u) [CommRing R] (X : Type u) [TopologicalSpace X]

/-- In a positive degree the reduced singular homology of a space is its singular homology. -/
noncomputable def reducedSingularHomologySuccLinearEquiv (n : ℕ) :
    reducedSingularHomology R (TopCat.of X) (n + 1) ≃ₗ[R]
      ((singularHomologyFunctor (ModuleCat.{u} R) (n + 1)).obj (ModuleCat.of R R)).obj
        (TopCat.of X) :=
  (reducedSingularHomologySuccIso R (TopCat.of X) n).toLinearEquiv

/-- The reduced singular homology of the empty space vanishes in every degree. -/
theorem subsingleton_reducedSingularHomology_of_isEmpty [IsEmpty X] (k : ℕ) :
    Subsingleton (reducedSingularHomology R (TopCat.of X) k) :=
  ModuleCat.isZero_iff_subsingleton.1 (isZero_reducedSingularHomology_of_isEmpty R (TopCat.of X) k)

/-- The reduced singular homology of a path-connected space vanishes in degree zero. -/
theorem subsingleton_reducedSingularHomology_zero_of_pathConnectedSpace [PathConnectedSpace X] :
    Subsingleton (reducedSingularHomology R (TopCat.of X) 0) :=
  ModuleCat.isZero_iff_subsingleton.1
    (isZero_reducedSingularHomology_zero_of_pathConnectedSpace R (TopCat.of X))

/-- A nonempty space whose reduced singular homology, with coefficients in a nontrivial ring,
vanishes in degree zero is path-connected. -/
theorem pathConnectedSpace_of_subsingleton_reducedSingularHomology_zero [Nontrivial R]
    [Nonempty X] (h : Subsingleton (reducedSingularHomology R (TopCat.of X) 0)) :
    PathConnectedSpace X := by
  have hk : IsZero (kernel (Sigma.desc fun _ : (toSSet.obj (TopCat.of X)).π₀ =>
      𝟙 (ModuleCat.of R R))) :=
    (ModuleCat.isZero_iff_subsingleton.2 h).of_iso
      (reducedSingularHomologyZeroIso R (TopCat.of X)).symm
  have hmono : Mono (Sigma.desc fun _ : (toSSet.obj (TopCat.of X)).π₀ => 𝟙 (ModuleCat.of R R)) :=
    Preadditive.mono_of_kernel_zero (hk.eq_of_src _ _)
  have hsub : Subsingleton (toSSet.obj (TopCat.of X)).π₀ := by
    refine ⟨fun a b => ?_⟩
    by_contra hab
    have e : Sigma.ι (fun _ : (toSSet.obj (TopCat.of X)).π₀ => ModuleCat.of R R) a =
        Sigma.ι (fun _ : (toSSet.obj (TopCat.of X)).π₀ => ModuleCat.of R R) b := by
      rw [← cancel_mono (Sigma.desc fun _ : (toSSet.obj (TopCat.of X)).π₀ =>
        𝟙 (ModuleCat.of R R))]
      simp
    classical
    have e' := congrArg (· ≫ Sigma.desc fun c : (toSSet.obj (TopCat.of X)).π₀ =>
      if c = a then 𝟙 (ModuleCat.of R R) else 0) e
    simp only [colimit.ι_desc, Cofan.mk_ι_app, if_true, if_neg (Ne.symm hab)] at e'
    have h1 := congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R => f.hom (1 : R)) e'
    exact one_ne_zero (α := R) h1
  have hsub' : Subsingleton (ZerothHomotopy X) :=
    (zerothHomotopyEquiv (X := TopCat.of X)).subsingleton
  exact pathConnectedSpace_iff_zerothHomotopy.2 ⟨inferInstance, hsub'⟩

/-- The reduced singular homology of a nonempty space, with coefficients in a nontrivial ring,
vanishes in degree zero exactly when the space is path-connected. -/
theorem subsingleton_reducedSingularHomology_zero_iff [Nontrivial R] [Nonempty X] :
    Subsingleton (reducedSingularHomology R (TopCat.of X) 0) ↔ PathConnectedSpace X :=
  ⟨pathConnectedSpace_of_subsingleton_reducedSingularHomology_zero R X,
    fun _ => subsingleton_reducedSingularHomology_zero_of_pathConnectedSpace R X⟩

/-- The reduced singular homology of a totally disconnected space vanishes in positive
degrees. -/
theorem subsingleton_reducedSingularHomology_succ_of_totallyDisconnectedSpace
    [TotallyDisconnectedSpace X] (k : ℕ) :
    Subsingleton (reducedSingularHomology R (TopCat.of X) (k + 1)) :=
  ModuleCat.isZero_iff_subsingleton.1
    (isZero_reducedSingularHomology_succ_of_totallyDisconnectedSpace R (TopCat.of X) k)

/-- The reduced singular homology of a one-point space vanishes in every degree. -/
theorem subsingleton_reducedSingularHomology_of_unique [Unique X] (k : ℕ) :
    Subsingleton (reducedSingularHomology R (TopCat.of X) k) := by
  cases k with
  | zero => exact subsingleton_reducedSingularHomology_zero_of_pathConnectedSpace R X
  | succ k => exact subsingleton_reducedSingularHomology_succ_of_totallyDisconnectedSpace R X k

/-- The reduced singular homology of a contractible space vanishes in every degree. -/
theorem subsingleton_reducedSingularHomology_of_contractibleSpace [ContractibleSpace X] (k : ℕ) :
    Subsingleton (reducedSingularHomology R (TopCat.of X) k) := by
  cases k with
  | zero => exact subsingleton_reducedSingularHomology_zero_of_pathConnectedSpace R X
  | succ k =>
    have := subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of R R)
      (Nat.succ_ne_zero k) X
    exact (reducedSingularHomologySuccLinearEquiv R X k).toEquiv.subsingleton

/-- The reduced singular homology in degree zero of a totally disconnected space with exactly
two points is the module of coefficients. -/
theorem nonempty_reducedSingularHomology_zero_linearEquiv_of_two [TotallyDisconnectedSpace X]
    {a b : X} (hab : a ≠ b) (h : ∀ c, c = a ∨ c = b) :
    Nonempty (reducedSingularHomology R (TopCat.of X) 0 ≃ₗ[R] R) := by
  have hab' : (Quotient.mk _ a : ZerothHomotopy X) ≠ Quotient.mk _ b := fun e =>
    hab (Joined.eq_of_totallyDisconnectedSpace (Quotient.exact e))
  have h' : ∀ c : ZerothHomotopy X, c = Quotient.mk _ a ∨ c = Quotient.mk _ b := by
    intro c
    induction c using Quotient.inductionOn with
    | _ x =>
      rcases h x with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  obtain ⟨e⟩ := nonempty_reducedSingularHomology_zero_iso R (TopCat.of X) hab' h'
  exact ⟨e.toLinearEquiv⟩

variable {X} in
/-- Homeomorphic spaces have isomorphic reduced singular homology. -/
noncomputable def reducedSingularHomologyLinearEquivOfHomeomorph {Y : Type u}
    [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) :
    reducedSingularHomology R (TopCat.of X) n ≃ₗ[R] reducedSingularHomology R (TopCat.of Y) n :=
  (reducedSingularHomologyIsoOfIso R (TopCat.isoOfHomeo e) n).toLinearEquiv

end

section Sphere

variable (R : Type) [CommRing R]

/-- The reduced singular homology of the sphere `S^d` vanishes in every degree other than
`d`. -/
theorem subsingleton_reducedSingularHomology_sphere {k d : ℕ} (hkd : k ≠ d) :
    Subsingleton (reducedSingularHomology R
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) k) := by
  cases k with
  | zero =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Ne.symm hkd)
    have := EuclideanSpace.pathConnectedSpace_sphere d
    exact subsingleton_reducedSingularHomology_zero_of_pathConnectedSpace R _
  | succ k =>
    have := subsingleton_singularHomology_sphere (M := ModuleCat.of R R) (Nat.succ_ne_zero k) hkd
    exact (reducedSingularHomologySuccLinearEquiv R _ k).toEquiv.subsingleton

/-- The reduced singular homology of the sphere `S^d` in degree `d` is the module of
coefficients. -/
theorem nonempty_reducedSingularHomology_sphere_linearEquiv (d : ℕ) :
    Nonempty (reducedSingularHomology R
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) d ≃ₗ[R] R) := by
  cases d with
  | zero =>
    obtain ⟨a, b, hab, h⟩ := exists_zerothHomotopy_sphere_zero
    obtain ⟨e⟩ := nonempty_reducedSingularHomology_zero_iso R _ hab h
    exact ⟨e.toLinearEquiv⟩
  | succ d =>
    obtain ⟨e⟩ := nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of R R)
      (Nat.succ_ne_zero d)
    exact ⟨(reducedSingularHomologySuccLinearEquiv R _ d).trans e⟩

end Sphere

end TopCat
