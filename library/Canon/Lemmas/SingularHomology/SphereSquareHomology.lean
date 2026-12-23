import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.SingularHomology.MayerVietorisNaturality
import Canon.Lemmas.SingularHomology.SphereSquareCircle

/-!
# The squaring map of a sphere has degree two

The squaring map of the sphere `S^(d+1)` induces the multiplication by `2` on the singular
homology group `H_(d+1)(S^(d+1); ℤ)`, and its `j`-th iterate the multiplication by `2 ^ j`.  As
this group is infinite cyclic, the iterates of the squaring map are pairwise not homotopic.

The proof is an induction on `d`.  The sphere `S^(d+2)` is covered by the complements of its two
poles, which the squaring map preserves, and their intersection contains the equator `S^(d+1)` as
a deformation retract, on which the squaring map restricts to the squaring map of `S^(d+1)`.  The
Mayer-Vietoris connecting morphism `H_(d+2)(S^(d+2)) ⟶ H_(d+1)` of the intersection is an
isomorphism, and it is natural (`SingularHomology.mayerVietorisδ_naturality`).  The base of the
induction is the squaring map of the circle.

## Main results

* `SphereSquare.singularHomology_map_squareMap`: the squaring map induces twice the identity.
* `SphereSquare.squareIterate`: the iterates of the squaring map.
* `SphereSquare.singularHomology_map_squareIterate`: the `j`-th iterate induces `2 ^ j` times the
  identity.
* `SphereSquare.eq_of_homotopic_squareIterate`: homotopic iterates are equal.
-/

open Metric CategoryTheory AlgebraicTopology SingularHomology

namespace SphereSquare

/-- **The squaring map of a sphere has degree two**: it induces the multiplication by `2` on the
homology `H_(d+1)(S^(d+1); A)` with coefficients in a free module `A` of rank one. -/
theorem singularHomology_map_squareMap {R : Type} [CommRing R] {A : ModuleCat.{0} R}
    (φ : A ≃ₗ[R] R) (d : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} R) (d + 1)).obj A).map
      (TopCat.ofHom (squareMap d)) = (2 : ℤ) • 𝟙 _ := by
  induction d with
  | zero => exact singularHomology_map_squareMap_zero φ
  | succ d ih =>
    have hUV := Metric.interior_compl_singleton_union_interior_compl_neg_sphere (pole (d + 1))
    have := Metric.contractibleSpace_sphere_compl_singleton (pole (d + 1))
    have := Metric.contractibleSpace_sphere_compl_singleton (-pole (d + 1))
    have hU : ∀ n, n ≠ 0 → Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} R) n).obj A).obj
        (TopCat.of ↥({pole (d + 1)}ᶜ :
          Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1)))) :=
      fun n hn => isZero_singularHomologyFunctor_of_contractibleSpace A hn _
    have hV : ∀ n, n ≠ 0 → Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} R) n).obj A).obj
        (TopCat.of ↥({-pole (d + 1)}ᶜ :
          Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1)))) :=
      fun n hn => isZero_singularHomologyFunctor_of_contractibleSpace A hn _
    have hδ := mono_mayerVietorisδ A _ _ hUV (d + 1) (hU _ (Nat.succ_ne_zero _))
      (hV _ (Nat.succ_ne_zero _))
    have hfU : Set.MapsTo (squareMap (d + 1)) {pole (d + 1)}ᶜ {pole (d + 1)}ᶜ :=
      fun p hp h => hp ((squareMap_eq_pole_iff d p).1 h)
    have hfV : Set.MapsTo (squareMap (d + 1)) {-pole (d + 1)}ᶜ {-pole (d + 1)}ᶜ :=
      fun p hp h => hp ((squareMap_eq_neg_pole_iff d p).1 h)
    have hI : Set.MapsTo (squareMap (d + 1)) ({pole (d + 1)}ᶜ ∩ {-pole (d + 1)}ᶜ)
        ({pole (d + 1)}ᶜ ∩ {-pole (d + 1)}ᶜ) := fun p hp => ⟨hfU hp.1, hfV hp.2⟩
    have hnat := mayerVietorisδ_naturality A (squareMap (d + 1)) hUV hUV hfU hfV hI (d + 1)
    obtain ⟨e, he⟩ := exists_homotopyEquiv_equator d
    have hcomm : TopCat.ofHom (equator d) ≫ TopCat.ofHom (restrictPair (squareMap (d + 1)) hI)
        = TopCat.ofHom (squareMap d) ≫ TopCat.ofHom (equator d) := by
      refine TopCat.hom_ext (ContinuousMap.ext fun w => ?_)
      exact Subtype.ext (squareMap_equator d w)
    have hE : IsIso (((singularHomologyFunctor (ModuleCat.{0} R) (d + 1)).obj A).map
        (TopCat.ofHom (equator d))) := by
      rw [← he]
      exact (singularHomologyIsoOfHomotopyEquiv A (d + 1) e).isIso_hom
    -- on the homology of the intersection of the two pieces the squaring map induces `2`
    have hmid : ((singularHomologyFunctor (ModuleCat.{0} R) (d + 1)).obj A).map
        (TopCat.ofHom (restrictPair (squareMap (d + 1)) hI)) = (2 : ℤ) • 𝟙 _ := by
      rw [← cancel_epi (((singularHomologyFunctor (ModuleCat.{0} R) (d + 1)).obj A).map
        (TopCat.ofHom (equator d))), ← Functor.map_comp, hcomm, Functor.map_comp, ih,
        Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]
    rw [← cancel_mono (mayerVietorisδ A _ _ hUV (d + 1)), ← hnat, hmid, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp, Category.id_comp, Category.comp_id]

/-- The iterates of the squaring map of the sphere `S^(d+1)`. -/
noncomputable def squareIterate (d : ℕ) :
    ℕ → C(sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
  | 0 => ContinuousMap.id _
  | j + 1 => (squareMap d).comp (squareIterate d j)

/-- The iterates of the squaring map fix the pole. -/
theorem squareIterate_pole (d j : ℕ) : squareIterate d j (pole d) = pole d := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show squareMap d (squareIterate d j (pole d)) = pole d
    rw [ih, squareMap_pole]

/-- The `j`-th iterate of the squaring map of the sphere `S^(d+1)` induces the multiplication by
`2 ^ j` on the homology group `H_(d+1)(S^(d+1); ℤ)`. -/
theorem singularHomology_map_squareIterate (d j : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (squareIterate d j)) = ((2 : ℤ) ^ j) • 𝟙 _ := by
  induction j with
  | zero =>
    rw [pow_zero, one_smul]
    exact CategoryTheory.Functor.map_id _ _
  | succ j ih =>
    have h : TopCat.ofHom (squareIterate d (j + 1))
        = TopCat.ofHom (squareIterate d j) ≫ TopCat.ofHom (squareMap d) := rfl
    rw [h, Functor.map_comp, ih,
      singularHomology_map_squareMap (A := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ), Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.id_comp, smul_smul, pow_succ]

/-- The iterates of the squaring map of a sphere are pairwise not homotopic: they induce
different multiples of the identity on the homology group `H_(d+1)(S^(d+1); ℤ) ≅ ℤ`. -/
theorem eq_of_homotopic_squareIterate {d j j' : ℕ}
    (h : (squareIterate d j).Homotopic (squareIterate d j')) : j = j' := by
  have hmap := singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ ℤ : ModuleCat.{0} ℤ)
    (d + 1) (f := TopCat.ofHom (squareIterate d j)) (g := TopCat.ofHom (squareIterate d j')) h
  rw [singularHomology_map_squareIterate, singularHomology_map_squareIterate] at hmap
  obtain ⟨E⟩ := nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of ℤ ℤ : ModuleCat.{0} ℤ)
    (Nat.succ_ne_zero d)
  have hx := congrArg (fun φ => E (φ.hom (E.symm (1 : ℤ)))) hmap
  simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
    map_zsmul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one] at hx
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast hx)

end SphereSquare
