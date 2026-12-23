/-
Tests for the Thurston norm of a second homology class.
-/
import Canon.Manifold3.ThurstonNorm
import Canon.Manifold3.ThurstonNormOfHom.Sanity
import Canon.Surface.ChiMinus.Sanity
import Canon.TopManifold.Witnesses.ClosedSurface
import Canon.Lemmas.SingularHomology.GenusTwoCup
import Canon.Lemmas.SingularHomology.GenusTwoPair
import Canon.Lemmas.SingularHomology.ParallelSlices
import Canon.Lemmas.SingularHomology.SphereClass
import Canon.Lemmas.SingularHomology.TorusClass
import Canon.Lemmas.TopManifold.ProdRat

/-!
# Tests for `Manifold3.thurstonNorm`

Properties: the norm is the least complexity of an embedded representative (it is at most the
complexity of each one, and a finite norm is attained); it is `⊤` exactly when there is no
representative; only closed surfaces enter, by the sources' formula: the norm is at most `c`
exactly when some embedded representative is a finite disjoint union of closed surfaces of genera
`gⱼ` with `∑ max (2 gⱼ - 2) 0 ≤ c`; so the classes of norm `0` are those carried by spheres and
tori, and a finite norm is even; the class `0` has norm `0`; opposite classes have the same norm;
the norm is invariant under homeomorphisms; it is at most the sum of the complexities of two
disjoint representatives of two summands, whose union is a disconnected representative.
Examples: in the 3-torus and in the product of the torus with the real line, the torus slice
carries a non-zero class of norm `0`; every class carried by the sphere `{u} × S²` of `S¹ × S²`
has norm `0`, and there is one; in the closed 3-manifold `Σ₂ × S¹` and in `Σ₂ × ℝ`, where `Σ₂` is
the closed surface of genus two, the fibre carries a class of norm `2 = 2 · 2 - 2`, which no
union of spheres and tori carries.
Disconnected representatives: in the 3-torus the multiples of the class of a slice are carried by
parallel tori and have norm `0`, so the norm is homogeneous there; in `Σ₂ × S¹` the multiple by
`m ≠ 0` of the class of the fibre has norm between `2` and `2 |m|`; in the disjoint union of two
copies of `Σ₂ × S¹` the two fibres together carry a class of norm `4 = 2 + 2`, and no connected
surface carries it.
Link: on `S¹ × S²` and on the 3-torus the norm of the class of a fibre agrees with the norm
`Manifold3.thurstonNormOfHom` of the class of the projection to the circle, to which the fibre
is dual.
Convention: in the product of the torus with the rational numbers, which is not a 3-manifold,
every non-zero class has norm `⊤`.
-/

namespace Manifold3.ThurstonNormSanity

universe u

open CategoryTheory AlgebraicTopology TopManifold

variable {W : Type u} [TopologicalSpace W]

/-- Property. The norm of a class is at most the complexity of every embedded surface that
represents it. -/
theorem thurstonNorm_le_of_surface
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W))
    (S : Set W) (c : ℕ) (hS : IsProperSubmanifold 3 2 S) (hα : IsSurfaceClass S α)
    (hc : Surface.HasChiMinus S c) : thurstonNorm α ≤ c :=
  iInf_le_of_le S (iInf_le_of_le c (iInf_le_of_le hS (iInf_le_of_le hα (iInf_le _ hc))))

/-- Property. A finite norm is attained: if the norm of `α` is the number `n`, some embedded
surface representing `α` has complexity `n`.  With the previous test, the norm is the least
complexity of a representative. -/
theorem exists_surface_of_thurstonNorm_eq
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W))
    (n : ℕ) (h : thurstonNorm α = n) :
    ∃ S : Set W, IsProperSubmanifold 3 2 S ∧ IsSurfaceClass S α ∧ Surface.HasChiMinus S n := by
  by_contra hcon
  push Not at hcon
  have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ thurstonNorm α := by
    refine le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hα =>
      le_iInf fun hc => ?_
    have h2 : thurstonNorm α ≤ c := thurstonNorm_le_of_surface α S c hS hα hc
    rw [h] at h2
    have h3 : n ≤ c := by exact_mod_cast h2
    have h4 : n ≠ c := fun e => hcon S hS hα (e ▸ hc)
    exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne h3 h4)
  rw [h] at h1
  have h5 : n + 1 ≤ n := by exact_mod_cast h1
  omega

/-- Property. The norm is `⊤` exactly when no embedded surface with a complexity represents the
class. -/
theorem thurstonNorm_eq_top_iff
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W)) :
    thurstonNorm α = ⊤ ↔ ∀ (S : Set W) (c : ℕ), IsProperSubmanifold 3 2 S →
      IsSurfaceClass S α → ¬ Surface.HasChiMinus S c := by
  constructor
  · intro h S c hS hα hc
    have h1 := thurstonNorm_le_of_surface α S c hS hα hc
    rw [h, top_le_iff] at h1
    exact ENat.natCast_ne_top c h1
  · intro h
    unfold thurstonNorm
    simp only [iInf_eq_top]
    intro S c hS hα hc
    exact absurd hc (h S c hS hα)

/-- Property. The norm is computed on closed surfaces only, by the sources' formula: the norm of
`α` is at most `c` exactly when `α` is carried by an embedded surface that is a finite disjoint
union of closed connected orientable surfaces, of genera `g j`, with `∑ max (2 (g j) - 2) 0 ≤ c`.
The pieces with boundary circles that `Surface.HasChiMinus` admits never occur. -/
theorem thurstonNorm_le_iff_closed_pieces
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W)) (c : ℕ) :
    thurstonNorm α ≤ c ↔
      ∃ (S : Set W) (k : ℕ) (C : Fin k → Set S) (g : Fin k → ℕ),
        IsProperSubmanifold 3 2 S ∧ IsSurfaceClass S α ∧ (∀ j, IsOpen (C j)) ∧
          Pairwise (fun i j => Disjoint (C i) (C j)) ∧ ⋃ j, C j = Set.univ ∧
            (∀ j, Surface.IsOfType (C j) (g j) 0 0) ∧ ∑ j, (2 * g j - 2) ≤ c := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ : ∃ m : ℕ, thurstonNorm α = m :=
      ⟨(thurstonNorm α).toNat,
        (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top c) h)).symm⟩
    obtain ⟨S, hS, hα, k, C, g, n, hopen, hdisj, hcover, htype, hc⟩ :=
      exists_surface_of_thurstonNorm_eq α m hm
    have hn : ∀ j, n j = 0 := fun j =>
      (htype j).forall_isPlanarAt_iff.1 fun x =>
        (Surface.isPlanarAt_subtype_iff (hopen j)).1 (hα.2.1 x.1)
    refine ⟨S, k, C, g, hS, hα, hopen, hdisj, hcover, fun j => hn j ▸ htype j, ?_⟩
    have hmc : m ≤ c := by
      rw [hm] at h
      exact_mod_cast h
    refine le_trans (le_of_eq ?_) hmc
    rw [hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hn j, Surface.ChiMinusSanity.chiMinusOfType_closed]
  · rintro ⟨S, k, C, g, hS, hα, hopen, hdisj, hcover, htype, hc⟩
    refine le_trans (thurstonNorm_le_of_surface α S (∑ j, (2 * g j - 2)) hS hα
      ⟨k, C, g, fun _ => 0, hopen, hdisj, hcover, htype, ?_⟩) (by exact_mod_cast hc)
    exact Finset.sum_congr rfl fun j _ =>
      (Surface.ChiMinusSanity.chiMinusOfType_closed (g j)).symm

/-- Property. The classes of norm `0` are exactly the classes carried by an embedded surface all
of whose components are spheres and tori. -/
theorem thurstonNorm_eq_zero_iff
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W)) :
    thurstonNorm α = 0 ↔
      ∃ (S : Set W) (k : ℕ) (C : Fin k → Set S) (g : Fin k → ℕ),
        IsProperSubmanifold 3 2 S ∧ IsSurfaceClass S α ∧ (∀ j, IsOpen (C j)) ∧
          Pairwise (fun i j => Disjoint (C i) (C j)) ∧ ⋃ j, C j = Set.univ ∧
            (∀ j, Surface.IsOfType (C j) (g j) 0 0) ∧ ∀ j, g j ≤ 1 := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, thurstonNorm_le_iff_closed_pieces]
  constructor
  · rintro ⟨S, k, C, g, hS, hα, hopen, hdisj, hcover, htype, hc⟩
    refine ⟨S, k, C, g, hS, hα, hopen, hdisj, hcover, htype, fun j => ?_⟩
    have h1 : 2 * g j - 2 ≤ ∑ i, (2 * g i - 2) :=
      Finset.single_le_sum (f := fun i => 2 * g i - 2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    omega
  · rintro ⟨S, k, C, g, hS, hα, hopen, hdisj, hcover, htype, hg⟩
    refine ⟨S, k, C, g, hS, hα, hopen, hdisj, hcover, htype, ?_⟩
    refine le_of_eq (Finset.sum_eq_zero fun j _ => ?_)
    have := hg j
    omega

/-- Property. A finite norm is an even number: each component of a closed surface contributes
`0` or `2 g - 2`. -/
theorem even_of_thurstonNorm_eq
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W)) (m : ℕ) (h : thurstonNorm α = m) :
    Even m := by
  obtain ⟨S, k, C, g, hS, hα, hopen, hdisj, hcover, htype, hc⟩ :=
    (thurstonNorm_le_iff_closed_pieces α m).1 h.le
  have h1 : thurstonNorm α ≤ (∑ j, (2 * g j - 2) : ℕ) :=
    (thurstonNorm_le_iff_closed_pieces α _).2
      ⟨S, k, C, g, hS, hα, hopen, hdisj, hcover, htype, le_rfl⟩
  rw [h] at h1
  have h2 : m = ∑ j, (2 * g j - 2) := le_antisymm (by exact_mod_cast h1) hc
  rw [h2]
  refine Finset.even_sum _ fun j _ => ?_
  rcases Nat.eq_zero_or_pos (g j) with h0 | h0
  · rw [h0]
    decide
  · exact ⟨g j - 1, by omega⟩

/-- Value. The class `0` has norm `0`: the empty surface represents it. -/
theorem thurstonNorm_zero :
    thurstonNorm (0 : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W)) = 0 := by
  have h := thurstonNorm_le_of_surface
    (0 : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W)) ∅ 0
    ⟨by norm_num, isClosed_empty, fun x hx => absurd hx (Set.notMem_empty x)⟩
    (isSurfaceClass_empty_iff.2 rfl) (Surface.ChiMinusSanity.hasChiMinus_empty_set W)
  exact le_antisymm (by simpa using h) zero_le

/-- Property. Opposite classes have the same norm. -/
theorem thurstonNorm_neg
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W)) :
    thurstonNorm (-α) = thurstonNorm α :=
  iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr_Prop isSurfaceClass_neg_iff fun _ => rfl

/-- Property. A homeomorphism does not raise the norm of a class. -/
theorem thurstonNorm_map_homeomorph_le {W' : Type u} [TopologicalSpace W'] (e : W ≃ₜ W')
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W)) :
    thurstonNorm ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom (e : C(W, W')))).hom α) ≤
        thurstonNorm α :=
  le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hα => le_iInf fun hc =>
    thurstonNorm_le_of_surface _ (e '' S) c (hS.image_homeomorph e)
      (hα.map (e : C(W, W')) e.isEmbedding)
      (Surface.ChiMinusSanity.hasChiMinus_of_homeomorph (e.image S) hc)

/-- Property. The norm is invariant under homeomorphisms: a class and its image have the same
norm. -/
theorem thurstonNorm_map_homeomorph {W' : Type u} [TopologicalSpace W'] (e : W ≃ₜ W')
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W)) :
    thurstonNorm ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom (e : C(W, W')))).hom α) =
        thurstonNorm α := by
  refine le_antisymm (thurstonNorm_map_homeomorph_le e α) ?_
  have h := thurstonNorm_map_homeomorph_le e.symm
    ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom (e : C(W, W')))).hom α)
  rwa [singularHomology_map_map_of_leftInverse 2 (e : C(W, W')) (e.symm : C(W', W))
    (fun x => e.symm_apply_apply x) α] at h

/-- Example. In the 3-torus `(S¹ × S¹) × S¹`, every class carried by the torus
`(S¹ × S¹) × {u}` has norm `0`: tori count for nothing. -/
theorem thurstonNorm_eq_zero_of_torus_slice (u : Circle)
    (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ((Circle × Circle) × Circle)))
    (h : IsSurfaceClass ((Set.univ : Set (Circle × Circle)) ×ˢ ({u} : Set Circle)) α) :
    thurstonNorm α = 0 := by
  have h1 := thurstonNorm_le_of_surface α _ _ (isProperSubmanifold_torus_prod_singleton u) h
    (Surface.ChiMinusSanity.hasChiMinus_of_isOfType (isOfType_torus_prod_singleton u))
  have h2 : Surface.chiMinusOfType 1 0 = 0 := by decide
  rw [h2] at h1
  exact le_antisymm (by simpa using h1) zero_le

/-- Example. The 3-torus has a non-zero class of norm `0`, the class of a torus slice. -/
theorem exists_ne_zero_thurstonNorm_eq_zero_threeTorus :
    ∃ α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ((Circle × Circle) × Circle)),
      α ≠ 0 ∧ thurstonNorm α = 0 := by
  obtain ⟨α, hα, h⟩ := exists_isSurfaceClass_torus_prod_singleton (1 : Circle)
  exact ⟨α, hα, thurstonNorm_eq_zero_of_torus_slice 1 α h⟩

/-- Example. The product of the torus with the real line, an open 3-manifold, has a non-zero
class of norm `0`, the class of a torus slice. -/
theorem exists_ne_zero_thurstonNorm_eq_zero_torus_prod_real :
    ∃ α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ((Circle × Circle) × ℝ)),
      α ≠ 0 ∧ thurstonNorm α = 0 := by
  obtain ⟨α, hα, h⟩ := exists_isSurfaceClass_torus_prod_singleton (0 : ℝ)
  have h1 := thurstonNorm_le_of_surface α _ _
    (isProperSubmanifold_prod_singleton (k := 2) (m := 1) exists_chart_circle_prod_circle
      ⟨realEuclidean.toOpenPartialHomeomorph, by simp⟩) h
    (Surface.ChiMinusSanity.hasChiMinus_of_isOfType
      (Surface.isOfType_torus.of_homeomorph (prodSingletonHomeomorph _ _ (0 : ℝ)).symm))
  have h2 : Surface.chiMinusOfType 1 0 = 0 := by decide
  rw [h2] at h1
  exact ⟨α, hα, le_antisymm (by simpa using h1) zero_le⟩

/-- Example. In `S¹ × S²`, every class carried by the sphere `{u} × S²` has norm `0`: spheres
count for nothing. -/
theorem thurstonNorm_eq_zero_of_sphere_slice (u : Circle)
    (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (h : IsSurfaceClass (({u} : Set Circle) ×ˢ
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) α) :
    thurstonNorm α = 0 := by
  have h1 := thurstonNorm_le_of_surface α _ _ (isProperSubmanifold_singleton_prod_sphere u) h
    (Surface.ChiMinusSanity.hasChiMinus_of_isOfType (isOfType_singleton_prod_sphere u))
  have h2 : Surface.chiMinusOfType 0 0 = 0 := by decide
  rw [h2] at h1
  exact le_antisymm (by simpa using h1) zero_le

/-- Example. In `S¹ × S²`, the zero surgery on the unknot, the sphere `{u} × S²` carries a
class, and this class has norm `0`. -/
theorem exists_thurstonNorm_singleton_prod_sphere (u : Circle) :
    ∃ α, IsSurfaceClass (({u} : Set Circle) ×ˢ
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) α ∧
        thurstonNorm α = 0 := by
  obtain ⟨α, hα⟩ := exists_isSurfaceClass_singleton_prod_sphere u
  exact ⟨α, hα, thurstonNorm_eq_zero_of_sphere_slice u α hα⟩

/-- Example. In the product of the standard closed surface of genus two with a space `P` in
which the point `p` has a chart into the real line, for instance the real line or the circle,
every class carried by the slice `Σ₂ × {p}` has norm at most `2 = 2 · 2 - 2`, the complexity of
the slice. -/
theorem thurstonNorm_le_two_of_genusTwo_slice {P : Type} [TopologicalSpace P] [T1Space P]
    (p : P) (hp : ∃ φ : OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin 1)), p ∈ φ.source)
    (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard 2 × P)))
    (h : IsSurfaceClass ((Set.univ : Set (Surface.standard 2)) ×ˢ ({p} : Set P)) α) :
    thurstonNorm α ≤ 2 := by
  have h1 := thurstonNorm_le_of_surface α _ _
    (isProperSubmanifold_prod_singleton (k := 2) (m := 1) (Surface.StandardModel.exists_chart 2)
      hp) h
    (Surface.ChiMinusSanity.hasChiMinus_of_isOfType
      ((Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)).of_homeomorph
        (prodSingletonHomeomorph _ _ p).symm))
  have h2 : Surface.chiMinusOfType 2 0 = 2 := by decide
  rw [h2] at h1
  exact h1

/-- Value. A positive norm: in the product of the standard closed surface of genus two with a
space `P` in which `p` has a chart into the real line, the slice `Σ₂ × {p}` carries a class of
norm exactly `2 = 2 · 2 - 2`.  The slice, of genus two, represents it, and no surface of smaller
complexity does: such a surface is a union of spheres and tori, and the cup product of the two
angles of a handle of `Σ₂` is a functional on the second homology that vanishes on every class
carried by spheres and tori but not on this one. -/
theorem exists_thurstonNorm_eq_two_genusTwo_slice {P : Type} [TopologicalSpace P] [T1Space P]
    (p : P) (hp : ∃ φ : OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin 1)), p ∈ φ.source) :
    ∃ α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard 2 × P)),
      IsSurfaceClass ((Set.univ : Set (Surface.standard 2)) ×ˢ ({p} : Set P)) α ∧
        thurstonNorm α = 2 := by
  obtain ⟨α, hα, hlow⟩ := exists_isSurfaceClass_standard_two_prod_singleton p
  refine ⟨α, hα, le_antisymm (thurstonNorm_le_two_of_genusTwo_slice p hp α hα) ?_⟩
  refine le_iInf fun S => le_iInf fun c => le_iInf fun _ => le_iInf fun hSα =>
    le_iInf fun hc => ?_
  exact_mod_cast hlow S c hSα hc

/-- Example. In the closed 3-manifold `Σ₂ × S¹`, the product of the closed surface of genus two
with the circle, the fibre `Σ₂ × {1}` carries a class of norm `2`. -/
theorem exists_thurstonNorm_eq_two_genusTwo_prod_circle :
    ∃ α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard 2 × Circle)),
      IsSurfaceClass ((Set.univ : Set (Surface.standard 2)) ×ˢ ({1} : Set Circle)) α ∧
        thurstonNorm α = 2 :=
  exists_thurstonNorm_eq_two_genusTwo_slice 1
    ⟨chartAt (EuclideanSpace ℝ (Fin 1)) (1 : Circle), mem_chart_source _ _⟩

/-- Example. In the open 3-manifold `Σ₂ × ℝ` the slice `Σ₂ × {0}` carries a class of norm
`2`. -/
theorem exists_thurstonNorm_eq_two_genusTwo_prod_real :
    ∃ α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard 2 × ℝ)),
      IsSurfaceClass ((Set.univ : Set (Surface.standard 2)) ×ˢ ({0} : Set ℝ)) α ∧
        thurstonNorm α = 2 :=
  exists_thurstonNorm_eq_two_genusTwo_slice 0 ⟨realEuclidean.toOpenPartialHomeomorph, by simp⟩

/-- Link. On `S¹ × S²` the norm of a second homology class agrees with the norm
`Manifold3.thurstonNormOfHom` of a class in `Hom(π₁, ℤ)`: the class carried by the sphere
`{1} × S²` and the class of the projection to the circle, to which that sphere is dual, have the
same norm. -/
theorem exists_thurstonNorm_eq_thurstonNormOfHom_circle_prod_sphere
    (x₀ : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ α, IsSurfaceClass (({1} : Set Circle) ×ˢ
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) α ∧
        thurstonNorm α = thurstonNormOfHom
          ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) := by
  obtain ⟨α, hα, h⟩ := exists_thurstonNorm_singleton_prod_sphere 1
  have key : ∀ (s : Set (EuclideanSpace ℝ (Fin 3)))
      (_ : s = {q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1}) (x : Circle × s),
      thurstonNormOfHom
        ((Circle.windingNumber x.1).comp (FundamentalGroup.map ContinuousMap.fst x)) = 0 := by
    intro s hs x
    subst hs
    exact ThurstonNormOfHomSanity.thurstonNormOfHom_circle_prod_sphere x
  exact ⟨α, hα, h.trans (key _ Surface.ChiMinusSanity.sphere_eq x₀).symm⟩

/-- Link. On the 3-torus `S¹ × (S¹ × S¹)` the two norms agree as well: a non-zero class carried
by the torus `{1} × (S¹ × S¹)` and the class of the projection to the first circle, to which
that torus is dual, have the same norm. -/
theorem exists_ne_zero_thurstonNorm_eq_thurstonNormOfHom_torus
    (x₀ : Circle × (Circle × Circle)) :
    ∃ α, α ≠ 0 ∧
      IsSurfaceClass (({1} : Set Circle) ×ˢ (Set.univ : Set (Circle × Circle))) α ∧
        thurstonNorm α = thurstonNormOfHom
          ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) := by
  obtain ⟨α, hα, h⟩ := exists_isSurfaceClass_singleton_prod_torus (1 : Circle)
  have hS : IsProperSubmanifold 3 2
      (({1} : Set Circle) ×ˢ (Set.univ : Set (Circle × Circle))) := by
    have h1 := (isProperSubmanifold_torus_prod_singleton 1).image_homeomorph
      (Homeomorph.prodComm (Circle × Circle) Circle)
    rwa [Homeomorph.coe_prodComm, Set.image_swap_prod] at h1
  have h1 := thurstonNorm_le_of_surface α _ _ hS h
    (Surface.ChiMinusSanity.hasChiMinus_of_isOfType
      (Surface.isOfType_torus.of_homeomorph (singletonProdHomeomorph _ _ (1 : Circle)).symm))
  have h2 : Surface.chiMinusOfType 1 0 = 0 := by decide
  rw [h2] at h1
  have h3 : thurstonNorm α = 0 := le_antisymm (by simpa using h1) zero_le
  exact ⟨α, hα, h, h3.trans (ThurstonNormOfHomSanity.thurstonNormOfHom_torus x₀).symm⟩

/-! ### Disconnected representatives -/

/-- Property.  If two classes are carried by disjoint embedded surfaces, of complexities `c₁` and
`c₂`, their sum is carried by the union, so its norm is at most `c₁ + c₂`. -/
theorem thurstonNorm_add_le_of_disjoint [T2Space W]
    (α β : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W))
    (S T : Set W) (c₁ c₂ : ℕ) (hS : IsProperSubmanifold 3 2 S) (hT : IsProperSubmanifold 3 2 T)
    (hα : IsSurfaceClass S α) (hβ : IsSurfaceClass T β) (hc₁ : Surface.HasChiMinus S c₁)
    (hc₂ : Surface.HasChiMinus T c₂) (hd : Disjoint S T) :
    thurstonNorm (α + β) ≤ (c₁ + c₂ : ℕ) := by
  refine thurstonNorm_le_of_surface _ (S ∪ T) _ (hS.union hT hd) (hα.union hβ hd) ?_
  have : CompactSpace S := isCompact_iff_compactSpace.1 hα.isCompact
  have : CompactSpace T := isCompact_iff_compactSpace.1 hβ.isCompact
  let f : S ⊕ T → ↥(S ∪ T) :=
    Sum.elim (Set.inclusion Set.subset_union_left) (Set.inclusion Set.subset_union_right)
  have hf : Continuous f :=
    (continuous_inclusion Set.subset_union_left).sumElim
      (continuous_inclusion Set.subset_union_right)
  have hb : Function.Bijective f := by
    refine ⟨?_, fun x => x.2.elim (fun h => ⟨Sum.inl ⟨x, h⟩, rfl⟩) fun h => ⟨Sum.inr ⟨x, h⟩, rfl⟩⟩
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg Subtype.val h :))
    · exact (Set.disjoint_left.1 hd a.2 ((congrArg Subtype.val h :) ▸ b.2)).elim
    · exact (Set.disjoint_left.1 hd b.2 ((congrArg Subtype.val h :) ▸ a.2)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg Subtype.val h :))
  exact Surface.ChiMinusSanity.hasChiMinus_of_homeomorph
    (hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb))
    (Surface.ChiMinusSanity.hasChiMinus_sum hc₁ hc₂)

/-- Property.  Parallel copies: if the whole of a compact surface `Y` of complexity `c` carries
`β` and `P` is a path-connected 1-manifold containing `k` distinct points, then `k` times the
class of a slice of `Y × P` has norm at most `k c`. -/
theorem thurstonNorm_natCast_smul_slice_le {Y P : Type} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace P] [T2Space P] [PathConnectedSpace P] [Infinite P]
    (hY : ∀ y : Y, ∃ ψ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 2)), y ∈ ψ.source)
    (hP : ∀ q : P, ∃ φ : OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin 1)), q ∈ φ.source)
    {c : ℕ} (hc : Surface.HasChiMinus Y c)
    {β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)}
    (hβ : IsSurfaceClass (Set.univ : Set Y) β) (p₀ : P) (k : ℕ) :
    thurstonNorm ((k : ℤ) • ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
        (⟨fun y => (y, p₀), continuous_id.prodMk continuous_const⟩ : C(Y, Y × P)))).hom β)) ≤
      (k * c : ℕ) := by
  obtain ⟨p, hp⟩ : ∃ p : Fin k → P, Function.Injective p :=
    ⟨fun i => Infinite.natEmbedding P i,
      fun i j h => Fin.ext ((Infinite.natEmbedding P).injective h)⟩
  refine thurstonNorm_le_of_surface _ _ _ (isProperSubmanifold_slices (k := 2) (m := 1) hY hP p hp)
    (isSurfaceClass_slices hβ p₀ p hp) ?_
  have h := Surface.ChiMinusSanity.hasChiMinus_prod_of_finite (D := Fin k) hc
  rw [Nat.card_fin] at h
  have hf : Topology.IsEmbedding fun x : Fin k × Y => (x.2, p x.1) := by
    have : CompactSpace Y := Surface.ChiMinusSanity.compactSpace_of_hasChiMinus hc
    refine ((continuous_snd.prodMk (continuous_of_discreteTopology.comp continuous_fst)
      ).isClosedEmbedding ?_).isEmbedding
    intro a b hab
    exact Prod.ext (hp (congrArg Prod.snd hab)) (congrArg Prod.fst hab :)
  have hr : Set.range (fun x : Fin k × Y => (x.2, p x.1)) =
      (Set.univ : Set Y) ×ˢ Set.range p := by
    ext ⟨y, q⟩
    simp
  exact Surface.ChiMinusSanity.hasChiMinus_of_homeomorph
    (hf.toHomeomorph.trans (Homeomorph.setCongr hr)) h

/-- Value.  Homogeneity in the 3-torus, where disconnected surfaces are needed: the class `α` of
a torus slice has norm `0` and so has each of its multiples `m • α`, carried by `|m|` parallel
tori, and these multiples are non-zero for `m ≠ 0`. -/
theorem exists_thurstonNorm_smul_torus_eq_zero :
    ∃ α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ((Circle × Circle) × Circle)),
      ∀ m : ℤ, thurstonNorm (m • α) = (m.natAbs : ℕ∞) * thurstonNorm α ∧
        thurstonNorm (m • α) = 0 ∧ (m ≠ 0 → m • α ≠ 0) := by
  obtain ⟨z, hz, -⟩ := exists_torus_cycle
  obtain ⟨Φ, hΦ⟩ := exists_circleCup_homology
    ((ContinuousMap.fst : C(Circle × Circle, Circle)).comp
      (ContinuousMap.fst : C((Circle × Circle) × Circle, Circle × Circle)))
    ((ContinuousMap.snd : C(Circle × Circle, Circle)).comp ContinuousMap.fst)
  have hS := IsSurfaceClass.of_fintype (S := (Set.univ : Set (Circle × Circle))) inferInstance
    (exists_planeChart_of_homeomorph (Homeomorph.Set.univ (Circle × Circle)).symm
      exists_planeChart_torus) torusTriangle torusSign
    (fun i => ((torusTriangle i).continuous.isClosedEmbedding
      (injective_torusTriangle i)).isEmbedding)
    iUnion_range_torusTriangle disjoint_torusTriangle torusTriangle_comp_stdFace_eq_or_disjoint
    z hz rfl
  let j : C(Circle × Circle, (Circle × Circle) × Circle) :=
    ⟨fun x => (x, 1), continuous_id.prodMk continuous_const⟩
  let α := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j)).hom
      (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))).homologyπ 2).hom z)
  have : Nontrivial Circle := ⟨⟨1, -1, fun h => by
    have h' := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at h'⟩⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  have hnat : ∀ k : ℕ, thurstonNorm ((k : ℤ) • α) = 0 := fun k => by
    have h := thurstonNorm_natCast_smul_slice_le (P := Circle) exists_planeChart_torus
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 1)) q, mem_chart_source _ _⟩)
      Surface.ChiMinusSanity.hasChiMinus_torus hS 1 k
    rw [Nat.mul_zero, Nat.cast_zero] at h
    exact le_antisymm h zero_le
  have hint : ∀ m : ℤ, thurstonNorm (m • α) = 0 := fun m => by
    rcases m.eq_nat_or_neg with ⟨k, rfl | rfl⟩
    · exact hnat k
    · rw [neg_zsmul, thurstonNorm_neg]
      exact hnat k
  have h1 : thurstonNorm α = 0 := by simpa using hint 1
  refine ⟨α, fun m => ⟨by rw [hint m, h1, mul_zero], hint m, fun hm h0 => ?_⟩⟩
  have hv := circleCup_homology_map j _ _ Φ hΦ z torusTriangle
    (fun i => ((torusSign i : ℤˣ) : ℤ)) hz
  have h2 : (m : ℝ) * Φ α = 0 := by
    rw [← zsmul_eq_mul, ← map_zsmul, h0, map_zero]
  rw [hv] at h2
  simp only [circleCup_comp] at h2
  change (m : ℝ) * ∑ i, (((torusSign i : ℤˣ) : ℤ) : ℝ) *
    circleCup (ContinuousMap.fst : C(Circle × Circle, Circle)) ContinuousMap.snd
      (torusTriangle i) = 0 at h2
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, torusSign,
    torusTriangle, if_true, Bool.false_eq_true, if_false, circleCup_torusUpper,
    circleCup_torusLower, mul_zero, add_zero, Units.val_one, Int.cast_one, one_mul] at h2
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hm (by exact_mod_cast h3)
  · have hpi := Real.pi_pos
    nlinarith

/-- Value.  In `Σ₂ × S¹` the multiple by `m ≠ 0` of the class of the fibre has norm at least `2`
and at most `|m|` times the complexity `2` of the fibre: it is carried by `|m|` parallel
fibres. -/
theorem exists_two_le_thurstonNorm_smul_genusTwo :
    ∃ α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard 2 × Circle)),
      ∀ m : ℤ, m ≠ 0 → 2 ≤ thurstonNorm (m • α) ∧
        thurstonNorm (m • α) ≤ (m.natAbs * 2 : ℕ) := by
  obtain ⟨β, hβ, hlow⟩ := exists_isSurfaceClass_genusTwo_multiples (1 : Circle)
  refine ⟨_, fun m hm => ⟨le_iInf fun S => le_iInf fun c => le_iInf fun _ => le_iInf fun hS =>
    le_iInf fun hc => by exact_mod_cast hlow m hm S c hS hc, ?_⟩⟩
  have : Nontrivial Circle := ⟨⟨1, -1, fun h => by
    have h' := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at h'⟩⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  have h := thurstonNorm_natCast_smul_slice_le (P := Circle)
    (Surface.StandardModel.exists_chart 2)
    (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 1)) q, mem_chart_source _ _⟩)
    Surface.ChiMinusSanity.hasChiMinus_standard_two hβ 1 m.natAbs
  rcases m.natAbs_eq with e | e
  · rw [← e] at h
    exact h
  · generalize m.natAbs = k at e h ⊢
    rw [e, neg_zsmul, thurstonNorm_neg]
    exact h

/-- Value.  A disconnected representative is needed: in the closed 3-manifold that is the
disjoint union of two copies of `Σ₂ × S¹` the fibres of the copies carry classes of norm at most
`2`, the sum of these classes has norm `4`, and no connected surface carries the sum. -/
theorem exists_thurstonNorm_add_eq_four :
    ∃ α₁ α₂ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of ((Surface.standard 2 × Circle) ⊕ (Surface.standard 2 × Circle))),
      thurstonNorm α₁ ≤ 2 ∧ thurstonNorm α₂ ≤ 2 ∧ thurstonNorm (α₁ + α₂) = 4 ∧
        ∀ S, IsSurfaceClass S (α₁ + α₂) → ¬ IsPreconnected S := by
  obtain ⟨α₁, α₂, h₁, h₂, hlow⟩ := exists_isSurfaceClass_pair_genusTwo (1 : Circle)
  have hc : Surface.HasChiMinus
      ↥((Set.univ : Set (Surface.standard 2)) ×ˢ ({1} : Set Circle)) 2 :=
    Surface.ChiMinusSanity.hasChiMinus_of_homeomorph (prodSingletonHomeomorph _ _ 1).symm
      Surface.ChiMinusSanity.hasChiMinus_standard_two
  have hS : IsProperSubmanifold 3 2
      ((Set.univ : Set (Surface.standard 2)) ×ˢ ({1} : Set Circle)) :=
    isProperSubmanifold_prod_singleton (k := 2) (m := 1) (Surface.StandardModel.exists_chart 2)
      ⟨chartAt (EuclideanSpace ℝ (Fin 1)) (1 : Circle), mem_chart_source _ _⟩
  have key : ∀ (f : Surface.standard 2 × Circle →
      (Surface.standard 2 × Circle) ⊕ (Surface.standard 2 × Circle)),
      Topology.IsOpenEmbedding f → IsClosed (Set.range f) →
      IsProperSubmanifold 3 2 (f '' ((Set.univ : Set (Surface.standard 2)) ×ˢ {1})) ∧
        Surface.HasChiMinus ↥(f '' ((Set.univ : Set (Surface.standard 2)) ×ˢ {1})) 2 := by
    intro f hf hcl
    refine ⟨⟨hS.1, (Topology.IsClosedEmbedding.mk hf.isEmbedding hcl).isClosedMap _ hS.2.1, ?_⟩,
      Surface.ChiMinusSanity.hasChiMinus_of_homeomorph (hf.isEmbedding.homeomorphImage _) hc⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases hS.2.2 x hx with h | h
    · exact Or.inl (HasFlatChartAt.of_isOpenEmbedding hf
        (by rwa [hf.injective.preimage_image]))
    · exact Or.inr (HasBoundaryChartAt.of_isOpenEmbedding hf
        (by rwa [hf.injective.preimage_image]))
  obtain ⟨hp₁, hc₁⟩ := key Sum.inl Topology.IsOpenEmbedding.inl isClosed_range_inl
  obtain ⟨hp₂, hc₂⟩ := key Sum.inr Topology.IsOpenEmbedding.inr isClosed_range_inr
  have hd : Disjoint (Sum.inl '' ((Set.univ : Set (Surface.standard 2)) ×ˢ ({1} : Set Circle)) :
      Set ((Surface.standard 2 × Circle) ⊕ (Surface.standard 2 × Circle)))
      (Sum.inr '' ((Set.univ : Set (Surface.standard 2)) ×ˢ ({1} : Set Circle))) :=
    Set.isCompl_range_inl_range_inr.disjoint.mono (Set.image_subset_range _ _)
      (Set.image_subset_range _ _)
  refine ⟨α₁, α₂, thurstonNorm_le_of_surface α₁ _ 2 hp₁ h₁ hc₁,
    thurstonNorm_le_of_surface α₂ _ 2 hp₂ h₂ hc₂,
    le_antisymm (thurstonNorm_add_le_of_disjoint α₁ α₂ _ _ 2 2 hp₁ hp₂ h₁ h₂ hc₁ hc₂ hd) ?_,
    fun S hS' => (hlow S hS').1⟩
  exact le_iInf fun S => le_iInf fun c => le_iInf fun _ => le_iInf fun hS' => le_iInf fun hc' => by
    exact_mod_cast (hlow S hS').2 c hc'

/-- Convention. The product of the torus with the rational numbers is not a 3-manifold and
contains no embedded surface, so each of its non-zero classes has norm `⊤`. -/
theorem thurstonNorm_eq_top_of_ne_zero_torus_prod_rat
    (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ((Circle × Circle) × ℚ)))
    (hα : α ≠ 0) : thurstonNorm α = ⊤ := by
  rw [thurstonNorm_eq_top_iff]
  intro S c hS hS' _
  rw [hS.eq_empty_of_prod_rat] at hS'
  exact hα (isSurfaceClass_empty_iff.1 hS')

/-- Convention. The value `⊤` occurs: the torus slice of the product of the torus with the
rational numbers carries a class of norm `⊤`. -/
theorem exists_thurstonNorm_eq_top :
    ∃ α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ((Circle × Circle) × ℚ)),
      IsSurfaceClass ((Set.univ : Set (Circle × Circle)) ×ˢ ({0} : Set ℚ)) α ∧
        thurstonNorm α = ⊤ := by
  obtain ⟨α, hα, h⟩ := exists_isSurfaceClass_torus_prod_singleton (0 : ℚ)
  exact ⟨α, h, thurstonNorm_eq_top_of_ne_zero_torus_prod_rat α hα⟩

end Manifold3.ThurstonNormSanity
