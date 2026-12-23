import Canon.Lemmas.MainEquivalence.Centre.Proofs.IsolatedValues

/-!
# Crystals with given values at an isolated point

Let the automorphisms of a rational point of a prestack in groupoids be a finite disjoint union of
affine spaces, with an element of a finite central group in each of them, and let a smooth chart
meet this point once.  Then crystals on which the group acts by a given character have all values at
the point.  So an object with the maps of a shift of these values is not zero.

## Main results

* `SatakeTheory.MainEquivalence.exists_valuesAt_iso`: crystals with given values.
* `SatakeTheory.MainEquivalence.not_isZero_of_values`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh point toPoint)
open SatakeTheory.CoarseFunctor (hoPull hoPull_obj_unitObject unitObject)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- The structure sheaf of the point is not zero. -/
theorem not_isZero_unitObject_point : ¬ IsZero (unitObject (point k)) := fun h => by
  have := quasicategory_dgAlgebra k
  obtain ⟨O, rfl, -, ⟨σ, hσ⟩, -⟩ :=
    exists_scalars_structureSheaf_point (isCoCartesianFamily_moduleFamilyProj k)
  exact one_ne_zero (hσ.1 (h.eq_of_src (σ 1) (σ 0)))

variable {X : ClassicalPrestack k} {x c : X.obj}

/-- The structure sheaf of a rational point is not zero. -/
theorem not_isZero_unitObject (hx : Function.Bijective (algebraMap k (X.p.obj x))) :
    ¬ IsZero (unitObject _ : crystalsAt x) := fun h => by
  let T := hoPull (toPoint (elementsPrestack X (coyoneda.obj (op x))).deRham)
  have : T.IsEquivalence := isEquivalence_hoPull_toPoint hx
  refine not_isZero_unitObject_point (k := k) (.of_full_of_faithful_of_isZero T _ (h.of_iso ?_))
  exact eqToIso (hoPull_obj_unitObject (toPoint _))

variable (hx : Function.Bijective (algebraMap k (X.p.obj x))) {Γ : Type u} [Group Γ] [Finite Γ]
  [DecidableEq Γ] {m m' : x ⟶ c} {r : ℕ} (φ : X.p.obj c ≃ₐ[k] (Γ → MvPolynomial (Fin r) k))
  (ρ : Γ →* X.baseCenter)
  (hc : ∀ {z : X.obj} (f g : x ⟶ z), ∃! t : c ⟶ z, m ≫ t = f ∧ m' ≫ t = g)
  (hφ : ∀ (γ : Γ) (i : c ⟶ x), m ≫ i = 𝟙 x → m' ≫ i = (ρ γ).1.app x →
    (X.p.map i).hom (φ.symm (Pi.single γ 1)) = 1)
  {a : X.obj} [IsNoetherianRing (X.p.obj a)]
  (ha : ∀ y : X.obj, ∃ (d : X.obj) (m : y ⟶ d) (n : a ⟶ d), (X.p.map m).hom.toRingHom.Smooth ∧
    ∀ {z : X.obj} (f : y ⟶ z) (g : a ⟶ z), ∃! t : d ⟶ z, m ≫ t = f ∧ n ≫ t = g)
  {s : a ⟶ x} (hs : ∀ {z : X.obj} (_ : x ⟶ z) (g : a ⟶ z), ∃ h : x ⟶ z, s ≫ h = g)

include hx hc hφ ha hs

/-- **Crystals with given values at an isolated point** on which the central group acts by a given
character. -/
theorem exists_valuesAt_iso (χ : Γ →* kˣ) (V : crystalsAt x) :
    ∃ F, (∀ γ, (crystalAction X (ρ γ)).app F = (χ γ : k) • 𝟙 F) ∧
      Nonempty ((valuesAt x).obj F ≅ V) := by
  have hs' : Function.Surjective (X.p.map s).hom := fun y => by
    obtain ⟨b, rfl⟩ := hx.2 y
    exact ⟨algebraMap k _ b, AlgHom.commutes _ b⟩
  obtain ⟨Z, ⟨j⟩, -⟩ := exists_bijective_map_crystalsAlong hs' V
  obtain ⟨M, ε, -, h⟩ := exists_couniversal_split hx φ ρ hc hφ ha hs Z
  let τ : Γ →* CatCenter (StableHomotopy (isStableCategory_qcoh X.deRham)) :=
    (crystalAction X).comp ρ
  let i : (isotypicPart τ χ).obj M ⟶ M := (fixedPartι k (twistAction τ χ)).app M
  have : IsIso ((crystalsAlong s).map ((valuesAt a).map i ≫ ε)) :=
    isIso_map_isotypicPart (ρ := τ) (w := valuesAt a) (s := crystalsAlong s) h
  exact ⟨_, app_isotypicPart τ χ M, ⟨eqToIso (Functor.congr_obj (valuesAt_comp_crystalsAlong s)
    _).symm ≪≫ asIso ((crystalsAlong s).map ((valuesAt a).map i ≫ ε)) ≪≫ j⟩⟩

/-- **An object with the maps of a shift of the values at an isolated point is not zero**. -/
theorem not_isZero_of_values {χ : Γ →* kˣ} {y : StableHomotopy (isStableCategory_qcoh X.deRham)}
    {n : ℤ} (hn : ∀ F, (∀ γ, (crystalAction X (ρ γ)).app F = (χ γ : k) • 𝟙 F) → ∀ i : ℤ,
      Nonempty ((y ⟶ F⟦i⟧) ≃ₗ[k]
        ((unitObject _ : crystalsAt x) ⟶ ((valuesAt x).obj F)⟦i + n⟧))) : ¬ IsZero y := by
  obtain ⟨F, hF, ⟨i⟩⟩ := exists_valuesAt_iso hx φ ρ hc hφ ha hs χ (unitObject _)
  obtain ⟨e⟩ := hn F hF (-n)
  let j : (valuesAt x).obj F ≅ ((valuesAt x).obj F)⟦-n + n⟧ :=
    (shiftFunctorZero _ ℤ).symm.app _ ≪≫
      eqToIso (congrArg (fun n : ℤ => ((valuesAt x).obj F)⟦n⟧) (neg_add_cancel n).symm)
  intro hy
  refine not_isZero_unitObject hx ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← cancel_mono (i.symm ≪≫ j).hom]
  exact e.symm.injective (hy.eq_of_src _ _)

end SatakeTheory.MainEquivalence

end
