import Canon.Lemmas.Manifold3.DiagonalQuotient
import Canon.Lemmas.Manifold3.LensSpace.Covering
import Canon.Lemmas.SingularHomology.KnotComplement
import Canon.AlgebraicTopology.SingularChainComplex

/-!
# The third homology of the quotient of the sphere by a diagonal rotation is torsion-free

Let `ζ` be a primitive `p`-th root of unity, `p ≠ 0`, and let `f` be a quotient map of the unit
sphere of `ℂ²` whose fibres are the orbits of the diagonal rotation `(z, w) ↦ (ζ z, ζ w)`. The
third integral singular homology of the target of `f` has no torsion.

The proof is a Mayer-Vietoris argument. The complements `z ≠ 0` and `w ≠ 0` of the two coordinate
circles are open, invariant under the rotation, and cover the sphere; so their images `O₂` and
`O₁` are open and cover the quotient, and `O₁ ∩ O₂` is the image of the complement `z ≠ 0`,
`w ≠ 0` of both circles. Each of the three images is homeomorphic to the piece of the sphere that
it is the image of (`Manifold3.ComplexSphere.nonempty_homeomorph_image_of_diagonal`). The
complement of a circle in the three-sphere has no homology in degrees two and three, so the
connecting morphism from the third homology of the quotient to the second homology of
`O₁ ∩ O₂` is injective. The same sequence on the sphere itself identifies the second homology of
the complement of both circles with the third homology of the sphere, which is the group of
integers.

## Main results

* `Manifold3.ComplexSphere.subsingleton_singularHomology_setOf_coord_zero_ne`: the complement of
  the circle `z = 0` in the sphere has no homology in degrees at least two.
* `Manifold3.ComplexSphere.nonempty_singularHomology_two_setOf_coord_ne_linearEquiv`: the second
  homology of the complement of the circles `z = 0` and `w = 0` is the coefficient module.
* `Manifold3.ComplexSphere.eq_zero_of_nsmul_eq_zero_of_diagonal`: the third integral homology of
  the quotient of the sphere by a diagonal rotation of finite order is torsion-free.
-/

open Metric AlgebraicTopology Topology CategoryTheory Limits Set

namespace Manifold3.ComplexSphere

/-- The complement of the circle `z = 0` in the unit sphere of `ℂ²` has no homology in degrees
at least two. -/
theorem subsingleton_singularHomology_setOf_coord_zero_ne {R : Type} [Ring R]
    (M : ModuleCat.{0} R) [Nontrivial M] {i : ℕ} (hi : 2 ≤ i) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} R) i).obj M).obj
      (TopCat.of ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0})) := by
  obtain ⟨e⟩ := nonempty_homeomorph_real_sphere
  let γ : C(Circle, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ⟨fun u => mk 0 (u : ℂ) (by rw [norm_zero, Circle.norm_coe]; norm_num), by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)) _
      fin_cases j
      · exact continuous_const
      · exact continuous_subtype_val⟩
  have hγ : Function.Injective γ := fun u v h =>
    Circle.ext (congrArg (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
      (x : EuclideanSpace ℂ (Fin 2)) 1) h)
  have hr : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0} = (range γ)ᶜ := by
    ext x
    refine not_congr ⟨fun h => ?_, ?_⟩
    · have h1 := norm_sq_add x
      rw [h, norm_zero, zero_pow two_ne_zero, zero_add] at h1
      exact ⟨⟨(x : EuclideanSpace ℂ (Fin 2)) 1, mem_sphere_zero_iff_norm.2
        ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1)⟩, ext h.symm rfl⟩
    · rintro ⟨u, rfl⟩
      rfl
  have h := SingularHomology.subsingleton_singularHomology_compl_range_circle M (n := 3) e γ hγ
    (i := i) (by omega) (by omega)
  exact (singularHomologyLinearEquivOfHomeomorph M i (Homeomorph.setCongr hr)).subsingleton

/-- The second homology of the complement of the two circles `z = 0` and `w = 0` in the unit
sphere of `ℂ²` is the coefficient module: the connecting morphism of the Mayer-Vietoris sequence
of the complements of the two circles identifies it with the third homology of the sphere. -/
theorem nonempty_singularHomology_two_setOf_coord_ne_linearEquiv {R : Type} [Ring R]
    (M : ModuleCat.{0} R) [Nontrivial M] :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{0} R) 2).obj M).obj
      (TopCat.of ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0})) ≃ₗ[R]
          M) := by
  obtain ⟨e⟩ := nonempty_homeomorph_real_sphere
  obtain ⟨l⟩ := nonempty_singularHomology_sphere_linearEquiv M (d := 3) (by norm_num)
  have hV : ∀ i, 2 ≤ i → IsZero (((singularHomologyFunctor (ModuleCat.{0} R) i).obj M).obj
      (TopCat.of ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0})) := fun i hi =>
    have := subsingleton_singularHomology_setOf_coord_zero_ne M hi
    ModuleCat.isZero_of_subsingleton _
  have hU : ∀ i, 2 ≤ i → IsZero (((singularHomologyFunctor (ModuleCat.{0} R) i).obj M).obj
      (TopCat.of ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0})) := fun i hi =>
    (hV i hi).of_iso (singularHomologyIsoOfHomeomorph M i
      (swap.subtype (p := fun x => x ∈ {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
          (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0})
        (q := fun x => x ∈ {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
          (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0}) fun x => Iff.rfl))
  have hcov : interior {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0} ∪
      interior {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0} = univ := by
    rw [(isOpen_ne_fun (continuous_coord 0) continuous_const).interior_eq,
      (isOpen_ne_fun (continuous_coord 1) continuous_const).interior_eq]
    exact eq_univ_of_forall coord_ne_zero
  have := SingularHomology.isIso_mayerVietorisδ M _ _ hcov 2 (hV 2 le_rfl) (hU 2 le_rfl)
    (hV 3 (by norm_num)) (hU 3 (by norm_num))
  exact ⟨((singularHomologyIsoOfHomeomorph M 2 (Homeomorph.setCongr rfl) ≪≫
    (asIso (SingularHomology.mayerVietorisδ M _ _ hcov 2)).symm ≪≫
      singularHomologyIsoOfHomeomorph M 3 e).toLinearEquiv).trans l⟩

/-- **The third integral homology of the quotient of the sphere by a diagonal rotation of finite
order is torsion-free.** -/
theorem eq_zero_of_nsmul_eq_zero_of_diagonal {Y : Type} [TopologicalSpace Y]
    {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → Y} {ζ : Circle} {p : ℕ}
    (hf : IsQuotientMap f) (hζ : IsPrimitiveRoot ζ p) (hp : p ≠ 0)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (n : ℕ) (hn : n ≠ 0) (c : (singularChainComplexB ℤ Y).homology 3) (hc : n • c = 0) :
    c = 0 := by
  -- the image `O₂` of the piece `z ≠ 0`, the image `O₁` of the piece `w ≠ 0`, their intersection
  have hfo : IsOpenMap f := isOpenMap_of_cyclic (m := 1) hf (by simpa only [one_mul] using hfib)
  have hA : IsOpen {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ (univ : Set ℂ)} :=
    (isOpen_ne_fun (continuous_coord 0) continuous_const).inter
      (isOpen_univ.preimage (continuous_coord 1))
  have hcov : interior ((f ∘ swap) '' {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ (univ : Set ℂ)}) ∪
      interior (f '' {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ (univ : Set ℂ)}) =
        univ := by
    rw [((hfo.comp swap.isOpenMap) _ hA).interior_eq, (hfo _ hA).interior_eq]
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨x, rfl⟩ := hf.surjective y
    rcases coord_ne_zero x with h | h
    · exact Or.inr ⟨x, ⟨h, mem_univ _⟩, rfl⟩
    · exact Or.inl ⟨swap x, ⟨h, mem_univ _⟩, congrArg f (swap_swap x)⟩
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
  -- the three pieces downstairs are homeomorphic to the pieces upstairs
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
  -- the connecting morphism of the Mayer-Vietoris sequence is injective
  have hAeq : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ (univ : Set ℂ)} =
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0} :=
    Set.ext fun x => and_iff_left (mem_univ _)
  have hZ : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧
          (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ (univ : Set ℂ)})) := by
    have := subsingleton_singularHomology_setOf_coord_zero_ne (ModuleCat.of ℤ (ULift.{0} ℤ))
      (i := 3) (by norm_num)
    exact (ModuleCat.isZero_of_subsingleton _).of_iso (singularHomologyIsoOfHomeomorph _ 3
      (Homeomorph.setCongr hAeq))
  have := SingularHomology.mono_mayerVietorisδ (ModuleCat.of ℤ (ULift.{0} ℤ)) _ _ hcov 2
    (hZ.of_iso (singularHomologyIsoOfHomeomorph _ 3 e₁))
    (hZ.of_iso (singularHomologyIsoOfHomeomorph _ 3 e₂))
  have hδ := (ModuleCat.mono_iff_injective
    (SingularHomology.mayerVietorisδ (ModuleCat.of ℤ (ULift.{0} ℤ)) _ _ hcov 2)).1 this
  -- its target is the second homology of the complement of the two circles upstairs
  obtain ⟨l⟩ := nonempty_singularHomology_two_setOf_coord_ne_linearEquiv
    (ModuleCat.of ℤ (ULift.{0} ℤ))
  have hW : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧
      (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ ({0}ᶜ : Set ℂ)} =
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧
        (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0} :=
    rfl
  have ψ := ((singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
    ((Homeomorph.setCongr hint).trans (e₃.trans (Homeomorph.setCongr hW)))).trans l).trans
      ULift.moduleEquiv
  -- hence an injective linear map from the third homology of the quotient to the integers
  obtain ⟨φ, hφ⟩ : ∃ φ : (singularChainComplexB ℤ Y).homology 3 →ₗ[ℤ] ℤ, Function.Injective φ :=
    ⟨ψ.toLinearMap ∘ₗ (SingularHomology.mayerVietorisδ (ModuleCat.of ℤ (ULift.{0} ℤ)) _ _
      hcov 2).hom, ψ.injective.comp hδ⟩
  have h := congrArg φ hc
  rw [map_nsmul, map_zero, nsmul_eq_mul] at h
  exact hφ (((mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hn)).trans (map_zero φ).symm)

end Manifold3.ComplexSphere
