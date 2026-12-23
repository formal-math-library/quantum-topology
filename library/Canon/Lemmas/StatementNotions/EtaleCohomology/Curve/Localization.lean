/-
Flasque complexes of functors at localisations.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.Functors
import Canon.Lemmas.StatementNotions.EtaleCohomology.Framework

/-!
# Values at localisations

A localisation of `A` is the filtered colimit of the localisations at its denominators. So a class
that vanishes on the localisation vanishes as soon as one denominator is invertible.

## Main result

* `EtaleCohomology.FlasqueComplex.exists_d_eq_away`
-/

universe u

open CategoryTheory Limits

namespace StatementNotions.EtaleCohomology

variable (k : Type u) {A : Type u} [CommRing k] [CommRing A] [Algebra k A] (M : Submonoid A)

/-- The elements of a submonoid, ordered by divisibility. -/
structure Denominator where
  /-- The element. -/
  val : A
  mem : val ∈ M

namespace Denominator

instance : Preorder (Denominator M) where
  le m m' := m.1 ∣ m'.1
  le_refl _ := dvd_rfl
  le_trans _ _ _ := dvd_trans

instance : IsDirectedOrder (Denominator M) where
  directed m m' := ⟨⟨m.1 * m'.1, M.mul_mem m.2 m'.2⟩, dvd_mul_right _ _, dvd_mul_left _ _⟩

instance : Nonempty (Denominator M) := ⟨⟨1, M.one_mem⟩⟩

variable {M} (S : Type u) [CommRing S] [Algebra A S]

/-- The map from the localisation at one element to an algebra in which it is invertible. -/
noncomputable def lift (m : Denominator M) (h : IsUnit (algebraMap A S m.1)) :
    Localization.Away m.1 →ₐ[A] S :=
  IsLocalization.liftAlgHom (M := .powers m.1) (f := Algebra.ofId A S) (by
    rintro ⟨_, n, rfl⟩
    simpa [Algebra.ofId_apply] using h.pow n)

variable {S} in
lemma hom_ext {m : Denominator M} (f g : Localization.Away m.1 →ₐ[A] S) : f = g :=
  (IsLocalization.algHom_subsingleton (.powers m.1)).elim f g

lemma isUnit_of_le {m m' : Denominator M} (h : m ≤ m') (hS : IsUnit (algebraMap A S m'.1)) :
    IsUnit (algebraMap A S m.1) :=
  isUnit_of_dvd_unit (map_dvd (algebraMap A S) h) hS

variable (M) in
/-- The localisations at single elements. -/
noncomputable def diagram : Denominator M ⥤ CommAlgCat.{u} k where
  obj m := .of k (Localization.Away m.1)
  map {m m'} h := CommAlgCat.ofHom ((lift (Localization.Away m'.1) m
    (isUnit_of_le _ (leOfHom h) (IsLocalization.Away.algebraMap_isUnit m'.1))).restrictScalars k)
  map_id m := by
    ext1
    exact congr_arg (AlgHom.restrictScalars k) (hom_ext _ (AlgHom.id A (Localization.Away m.1)))
  map_comp f g := by
    ext1
    exact congr_arg (AlgHom.restrictScalars k) (hom_ext _ (AlgHom.comp _ _))

variable (M) in
lemma isUnit [IsLocalization M S] (m : Denominator M) : IsUnit (algebraMap A S m.1) :=
  IsLocalization.map_units S ⟨m.1, m.2⟩

lemma exists_lift_eq [IsLocalization M S] (s : S) :
    ∃ (m : Denominator M) (x : Localization.Away m.1), lift S m (m.isUnit M S) x = s := by
  obtain ⟨⟨a, m, hm⟩, h⟩ := IsLocalization.surj M s
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away m) m
  have hS := IsLocalization.map_units S ⟨m, hm⟩
  refine ⟨⟨m, hm⟩, algebraMap A _ a * ↑u⁻¹, hS.mul_right_cancel ?_⟩
  rw [h, ← (lift S ⟨m, hm⟩ hS).commutes m, ← map_mul, ← hu, mul_assoc, Units.inv_mul, mul_one,
    AlgHom.commutes]

lemma exists_lift_eq_lift [IsLocalization M S] {m : Denominator M} {x y : Localization.Away m.1}
    (h : lift S m (m.isUnit M S) x = lift S m (m.isUnit M S) y) :
    ∃ (m' : Denominator M) (hm : m ≤ m'),
      lift (Localization.Away m'.1) m
        (isUnit_of_le _ hm (IsLocalization.Away.algebraMap_isUnit m'.1)) x =
      lift (Localization.Away m'.1) m
        (isUnit_of_le _ hm (IsLocalization.Away.algebraMap_isUnit m'.1)) y := by
  obtain ⟨⟨a, _, n, rfl⟩, hc⟩ := IsLocalization.surj (.powers m.1) (x - y)
  have ha : algebraMap A S a = 0 := by
    rw [← (lift S m (m.isUnit M S)).commutes a, ← hc, map_mul, map_sub, h,
      sub_self, zero_mul]
  obtain ⟨d, hd⟩ := (IsLocalization.map_eq_zero_iff M S a).1 ha
  let T := Localization.Away (m.1 * d)
  have hT : IsUnit (algebraMap A T (m.1 * d)) := IsLocalization.Away.algebraMap_isUnit _
  have hm : IsUnit (algebraMap A T m.1) := isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right _ _)) hT
  have hd' : IsUnit (algebraMap A T d) := isUnit_of_dvd_unit (map_dvd _ (dvd_mul_left _ _)) hT
  have hn : lift T m hm (x - y) * algebraMap A T (m.1 ^ n) = algebraMap A T a := by
    rw [← AlgHom.commutes (lift T m hm), ← map_mul, hc, AlgHom.commutes]
  refine ⟨⟨m.1 * d, M.mul_mem m.2 d.2⟩, dvd_mul_right _ _, ?_⟩
  have : lift T m hm (x - y) = 0 := by
    rw [← (hm.pow n).mul_left_eq_zero, ← map_pow, hn, ← hd'.mul_right_eq_zero, ← map_mul, hd,
      map_zero]
  rwa [map_sub, sub_eq_zero] at this

variable [Algebra k S] [IsScalarTower k A S] [IsLocalization M S]

variable (M) in
/-- The localisations at single elements map to the whole localisation. -/
noncomputable def cocone : Cocone (diagram k M) where
  pt := .of k S
  ι :=
    { app m := CommAlgCat.ofHom ((lift S m (m.isUnit M S)).restrictScalars k)
      naturality m m' h := by
        have e := hom_ext
          ((lift S m' (m'.isUnit M S)).comp (lift (Localization.Away m'.1) m
            (isUnit_of_le _ (leOfHom h) (IsLocalization.Away.algebraMap_isUnit m'.1))))
          (lift S m (m.isUnit M S))
        have e' := congr_arg (AlgHom.restrictScalars k) e
        exact (CommAlgCat.hom_ext e').trans (Category.comp_id _).symm }

/-- The localisation is the filtered colimit of the localisations at single elements. -/
noncomputable def isColimitCocone : IsColimit (cocone k M S) := by
  have := reflectsColimit_of_reflectsIsomorphisms (diagram k M) (forget (CommAlgCat.{u} k))
  refine isColimitOfReflects (forget (CommAlgCat.{u} k))
    (Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ ?_) fun m x y h ↦ ?_)
  · obtain ⟨m, x, h⟩ := exists_lift_eq (M := M) S x
    exact ⟨m, x, h.symm⟩
  · obtain ⟨m', hm, h'⟩ := exists_lift_eq_lift (M := M) S h
    exact ⟨m', homOfLE hm, h'⟩

end Denominator

variable {k} (J : FlasqueComplex k) (n : ℕ)

/-- Restriction to an algebra factors through every algebra that maps to it. -/
lemma FlasqueComplex.map_map_algebraMap {S T : Type u} [CommRing S] [CommRing T] [Algebra A S]
    [Algebra A T] [Algebra k S] [Algebra k T] [IsScalarTower k A S] [IsScalarTower k A T]
    (f : S →ₐ[A] T) (x : J.obj n A) :
    J.map n (f.restrictScalars k) (J.map n (IsScalarTower.toAlgHom k A S) x) =
      J.map n (IsScalarTower.toAlgHom k A T) x := by
  rw [← J.map_comp]
  exact congr_arg (fun g ↦ J.map n g x) (AlgHom.ext f.commutes)

/-- A class that vanishes on a localisation vanishes as soon as one denominator is invertible. -/
theorem FlasqueComplex.exists_d_eq_away (S : Type u) [CommRing S] [Algebra A S] [Algebra k S]
    [IsScalarTower k A S] [IsLocalization M S] {x : J.obj (n + 1) A} {y : J.obj n S}
    (h : J.d n S y = J.map (n + 1) (IsScalarTower.toAlgHom k A S) x) :
    ∃ m ∈ M, ∃ z : J.obj n (Localization.Away m),
      J.d n _ z = J.map (n + 1) (IsScalarTower.toAlgHom k A (Localization.Away m)) x := by
  have := (J.isFlasque n).preservesFilteredColimits
  have := (J.isFlasque (n + 1)).preservesFilteredColimits
  let c := Denominator.isColimitCocone k (M := M) S
  let φ (m : Denominator M) := Denominator.lift S m (m.isUnit M S)
  obtain ⟨m, z, hz⟩ : ∃ (m : Denominator M) (z : J.obj n (Localization.Away m.1)),
      J.map n ((φ m).restrictScalars k) z = y :=
    Concrete.isColimit_exists_rep _ (isColimitOfPreserves (J.X n) c) y
  let T := Localization.Away m.1
  have h' : J.map (n + 1) ((φ m).restrictScalars k) (J.d n T z) =
      J.map (n + 1) ((φ m).restrictScalars k) (J.map (n + 1) (IsScalarTower.toAlgHom k A T) x) := by
    rw [← J.d_map, hz, h, map_map_algebraMap]
  obtain ⟨m', f, g, hf⟩ := Concrete.isColimit_exists_of_rep_eq _
    (isColimitOfPreserves (J.X (n + 1)) c) _ _ h'
  obtain rfl := Subsingleton.elim f g
  let ψ := Denominator.lift (Localization.Away m'.1) m (Denominator.isUnit_of_le _ (leOfHom f)
    (IsLocalization.Away.algebraMap_isUnit m'.1))
  exact ⟨m'.1, m'.2, J.map n (ψ.restrictScalars k) z, (J.d_map n _ z).trans
    (hf.trans (J.map_map_algebraMap (n + 1) ψ x))⟩

end StatementNotions.EtaleCohomology
