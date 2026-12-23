import Canon.Lemmas.Manifold3.DiagonalQuotientHomology

/-!
# The two solid tori of a quotient of the sphere by a diagonal rotation

The complements `z ≠ 0` and `w ≠ 0` of the two coordinate circles of the unit sphere of `ℂ²` are
open solid tori, and they meet in the complement of both circles, a thickened torus.  This file
computes the singular homology of that thickened torus in the degrees that
`Canon.Lemmas.Manifold3.DiagonalQuotientHomology` leaves out, and records the cover of a quotient
of the sphere by a diagonal rotation `(z, w) ↦ (ζ z, ζ w)` of finite order by the images of the
two solid tori: the images are open, they cover the quotient, and they and their intersection
are homeomorphic to the pieces of the sphere that they are the images of.

## Main results

* `Manifold3.ComplexSphere.exists_setOf_coord_zero_ne_eq_compl_range`: the complement of the
  circle `z = 0` is the complement of an embedded circle.
* `Manifold3.ComplexSphere.nonempty_singularHomology_one_setOf_coord_ne_linearEquiv`: the first
  homology of the complement of the two circles is the sum of two copies of the coefficient
  module.
* `Manifold3.ComplexSphere.subsingleton_singularHomology_setOf_coord_ne`: the complement of the
  two circles has no homology in degrees at least three.
* `Manifold3.ComplexSphere.exists_cover_of_diagonal`: the cover of the quotient by a diagonal
  rotation.
-/

open Metric AlgebraicTopology Topology CategoryTheory Limits Set

namespace Manifold3.ComplexSphere

/-- The complement of the circle `z = 0` in the unit sphere of `ℂ²` is the complement of the
image of an injective continuous map from the circle. -/
theorem exists_setOf_coord_zero_ne_eq_compl_range :
    ∃ γ : C(Circle, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1), Function.Injective γ ∧
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0} =
        (range γ)ᶜ := by
  let γ : C(Circle, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ⟨fun u => mk 0 (u : ℂ) (by rw [norm_zero, Circle.norm_coe]; norm_num), by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)) _
      fin_cases j
      · exact continuous_const
      · exact continuous_subtype_val⟩
  refine ⟨γ, fun u v h => Circle.ext (congrArg (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
    (x : EuclideanSpace ℂ (Fin 2)) 1) h), ?_⟩
  ext x
  refine not_congr ⟨fun h => ?_, ?_⟩
  · have h1 := norm_sq_add x
    rw [h, norm_zero, zero_pow two_ne_zero, zero_add] at h1
    exact ⟨⟨(x : EuclideanSpace ℂ (Fin 2)) 1, mem_sphere_zero_iff_norm.2
      ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1)⟩, ext h.symm rfl⟩
  · rintro ⟨u, rfl⟩
    rfl

section Homology

variable {R : Type} [Ring R] (M : ModuleCat.{0} R) [Nontrivial M]

/-- The first homology of the complement of the circle `z = 0` in the unit sphere of `ℂ²` is the
coefficient module. -/
theorem nonempty_singularHomology_one_setOf_coord_zero_ne_linearEquiv :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{0} R) 1).obj M).obj
      (TopCat.of ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0})) ≃ₗ[R] M) := by
  obtain ⟨e⟩ := nonempty_homeomorph_real_sphere
  obtain ⟨γ, hγ, hr⟩ := exists_setOf_coord_zero_ne_eq_compl_range
  obtain ⟨l⟩ := SingularHomology.nonempty_singularHomology_compl_range_circle_linearEquiv M
    (n := 3) e γ hγ one_ne_zero rfl
  exact ⟨(singularHomologyLinearEquivOfHomeomorph M 1 (Homeomorph.setCongr hr)).trans l⟩

/-- The covering of the unit sphere of `ℂ²` by the complements of the two coordinate circles. -/
theorem interior_setOf_coord_ne_union :
    interior {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0} ∪
      interior {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0} = univ := by
  rw [(isOpen_ne_fun (continuous_coord 0) continuous_const).interior_eq,
    (isOpen_ne_fun (continuous_coord 1) continuous_const).interior_eq]
  exact eq_univ_of_forall coord_ne_zero

/-- The exchange of the coordinates maps the complement of the circle `w = 0` onto the
complement of the circle `z = 0`. -/
noncomputable def swapSetOfCoordNe :
    ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0} ≃ₜ
      ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0} :=
  swap.subtype (p := fun x => x ∈ {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0})
    (q := fun x => x ∈ {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0}) fun _ => Iff.rfl

/-- The first homology of the complement of the two circles `z = 0` and `w = 0` in the unit
sphere of `ℂ²` is the sum of two copies of the coefficient module: by the Mayer-Vietoris
sequence of the complements of the two circles it is the sum of their first homologies, the
sphere having no homology in degrees one and two. -/
theorem nonempty_singularHomology_one_setOf_coord_ne_linearEquiv :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{0} R) 1).obj M).obj
      (TopCat.of ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0})) ≃ₗ[R]
          M × M) := by
  obtain ⟨e⟩ := nonempty_homeomorph_real_sphere
  obtain ⟨lV⟩ := nonempty_singularHomology_one_setOf_coord_zero_ne_linearEquiv M
  have hS : ∀ k, k ≠ 0 → k ≠ 3 → IsZero (((singularHomologyFunctor (ModuleCat.{0} R) k).obj
      M).obj (TopCat.of (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1))) := fun k hk hk3 =>
    (isZero_singularHomologyFunctor_sphere (A := M) hk hk3).of_iso
      (singularHomologyIsoOfHomeomorph M k e)
  let S₁ := ShortComplex.mk _ _
    (SingularHomology.mayerVietorisδ_comp_lift M _ _ interior_setOf_coord_ne_union 1)
  have hm : Mono S₁.g :=
    (SingularHomology.mayerVietoris_exact₁ M _ _ interior_setOf_coord_ne_union 1).mono_g
      ((hS 2 (by norm_num) (by norm_num)).eq_of_src _ _)
  have he : Epi S₁.g :=
    (SingularHomology.mayerVietoris_exact₂ M _ _ interior_setOf_coord_ne_union 1).epi_f
      ((hS 1 (by norm_num) (by norm_num)).eq_of_tgt _ _)
  have : IsIso S₁.g := isIso_of_mono_of_epi _
  exact ⟨(singularHomologyLinearEquivOfHomeomorph M 1 (Homeomorph.setCongr rfl)).trans
    (((asIso S₁.g ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv).trans
      (LinearEquiv.prodCongr lV
        ((singularHomologyLinearEquivOfHomeomorph M 1 swapSetOfCoordNe).trans lV)))⟩

/-- The complement of the two circles `z = 0` and `w = 0` in the unit sphere of `ℂ²` has no
homology in degrees at least three. -/
theorem subsingleton_singularHomology_setOf_coord_ne {i : ℕ} (hi : 3 ≤ i) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} R) i).obj M).obj
      (TopCat.of ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0})) := by
  obtain ⟨e⟩ := nonempty_homeomorph_real_sphere
  have hS : IsZero (((singularHomologyFunctor (ModuleCat.{0} R) (i + 1)).obj
      M).obj (TopCat.of (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1))) :=
    (isZero_singularHomologyFunctor_sphere (A := M) (by omega) (by omega)).of_iso
      (singularHomologyIsoOfHomeomorph M (i + 1) e)
  have hV : IsZero (((singularHomologyFunctor (ModuleCat.{0} R) i).obj M).obj
      (TopCat.of ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0})) :=
    have := subsingleton_singularHomology_setOf_coord_zero_ne M (i := i) (by omega)
    ModuleCat.isZero_of_subsingleton _
  have hU : IsZero (((singularHomologyFunctor (ModuleCat.{0} R) i).obj M).obj
      (TopCat.of ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0})) :=
    hV.of_iso (singularHomologyIsoOfHomeomorph M i swapSetOfCoordNe)
  let S₁ := ShortComplex.mk _ _
    (SingularHomology.mayerVietorisδ_comp_lift M _ _ interior_setOf_coord_ne_union i)
  have hm : Mono S₁.g :=
    (SingularHomology.mayerVietoris_exact₁ M _ _ interior_setOf_coord_ne_union i).mono_g
      (hS.eq_of_src _ _)
  have hz : IsZero S₁.X₂ := ((biprod_isZero_iff _ _).2 ⟨hV, hU⟩).of_mono S₁.g
  exact @Equiv.subsingleton _ _
    (singularHomologyLinearEquivOfHomeomorph M i (Homeomorph.setCongr rfl)).toEquiv
    (ModuleCat.subsingleton_of_isZero hz)

end Homology

variable {Y : Type*} [TopologicalSpace Y] {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → Y}
  {ζ : Circle} {p : ℕ}

/-- **The cover of a quotient of the sphere by a diagonal rotation.**  A quotient of the unit
sphere of `ℂ²` whose fibres are the orbits of the diagonal rotation `(z, w) ↦ (ζ z, ζ w)` of
finite order is the union of two open subsets, the images of the complements of the circles
`z = 0` and `w = 0`; each of them is homeomorphic to the complement of the circle `z = 0`, and
their intersection is homeomorphic to the complement of both circles. -/
theorem exists_cover_of_diagonal (hf : IsQuotientMap f) (hζ : IsPrimitiveRoot ζ p) (hp : p ≠ 0)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      Nonempty (↥U ≃ₜ ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0}) ∧
      Nonempty (↥V ≃ₜ ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0}) ∧
      Nonempty (↥(U ∩ V) ≃ₜ ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0}) := by
  have hfo : IsOpenMap f := isOpenMap_of_cyclic (m := 1) hf (by simpa only [one_mul] using hfib)
  have hA : IsOpen {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ (univ : Set ℂ)} :=
    (isOpen_ne_fun (continuous_coord 0) continuous_const).inter
      (isOpen_univ.preimage (continuous_coord 1))
  have hAeq : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ (univ : Set ℂ)} =
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0} :=
    Set.ext fun x => and_iff_left (mem_univ _)
  have hint : (f ∘ swap) '' {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ (univ : Set ℂ)} ∩
      f '' {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ (univ : Set ℂ)} =
      f '' {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧
          (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ ({0}ᶜ : Set ℂ)} := by
    ext y
    constructor
    · rintro ⟨⟨a, ⟨ha, -⟩, rfl⟩, b, ⟨hb, -⟩, hab⟩
      obtain ⟨k, -, h1⟩ := (hfib _ _).1 hab.symm
      refine ⟨b, ⟨hb, ?_⟩, hab⟩
      have h2 : (b : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0 := by
        rw [h1, swap_one]
        exact mul_ne_zero (Circle.coe_ne_zero _) ha
      exact h2
    · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
      exact ⟨⟨swap x, ⟨h1, mem_univ _⟩, congrArg f (swap_swap x)⟩, x, ⟨h0, mem_univ _⟩, rfl⟩
  have hg : ∀ x y, (f ∘ swap) x = (f ∘ swap) y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1 := fun x y =>
    (hfib _ _).trans (exists_congr fun k => and_comm)
  obtain ⟨e₁⟩ := nonempty_homeomorph_image_of_diagonal (hf.comp swap.isQuotientMap) hζ hp hg
    isOpen_univ fun _ _ _ => mem_univ _
  obtain ⟨e₂⟩ := nonempty_homeomorph_image_of_diagonal hf hζ hp hfib
    isOpen_univ fun _ _ _ => mem_univ _
  obtain ⟨e₃⟩ := nonempty_homeomorph_image_of_diagonal hf hζ hp hfib
    (isOpen_compl_singleton (x := (0 : ℂ))) fun a w hw => mul_ne_zero (Circle.coe_ne_zero a) hw
  refine ⟨_, _, (hfo.comp swap.isOpenMap) _ hA, hfo _ hA, ?_,
    ⟨e₁.trans (Homeomorph.setCongr hAeq)⟩, ⟨e₂.trans (Homeomorph.setCongr hAeq)⟩,
    ⟨(Homeomorph.setCongr hint).trans (e₃.trans (Homeomorph.setCongr rfl))⟩⟩
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨x, rfl⟩ := hf.surjective y
  rcases coord_ne_zero x with h | h
  · exact Or.inr ⟨x, ⟨h, mem_univ _⟩, rfl⟩
  · exact Or.inl ⟨swap x, ⟨h, mem_univ _⟩, congrArg f (swap_swap x)⟩

end Manifold3.ComplexSphere
