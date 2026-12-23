/-
A reflection of a sphere changes the sign of the top cohomology.
-/
import Canon.Lemmas.SingularCohomology.Connecting
import Canon.Lemmas.SingularCohomology.SphereClass

/-!
# Reflections of spheres in cohomology

A reflection of a sphere in the hyperplane orthogonal to `v` exchanges the complements of `v` and
of `-v` and is homotopic to the identity on their intersection. By Mayer-Vietoris it acts by `-1`
on the classes of positive degree.

## Main results

* `FarTopology.SkeinFloer.IsMayerVietorisLift.symm`: exchanging the two sets changes the sign.
* `FarTopology.SkeinFloer.map_sphereReflection`: the reflection acts by `-1`.
-/

open AlgebraicTopology Metric
open scoped RealInnerProductSpace

universe u v w

noncomputable section

namespace FarTopology.SkeinFloer

section Exchange

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v}
  [AddCommGroup A] [Module R A] {U V : Set X}

/-- The identification of `V ∩ U` with `U ∩ V`. -/
def interSwap (U V : Set X) : C(↥(V ∩ U), ↥(U ∩ V)) :=
  inclusionMap (Set.inter_comm V U).subset

/-- Exchanging the two sets in the connecting relation changes the sign. -/
theorem IsMayerVietorisLift.symm {k : ℕ} {γ : singularCohomologyB R X A (k + 1)}
    {g : singularCohomologyB R ↥(U ∩ V) A k} (h : IsMayerVietorisLift U V γ g) :
    IsMayerVietorisLift V U γ (-singularCohomologyB.map R A k (interSwap U V) g) := by
  obtain ⟨φ, a, b, c, rfl, rfl, ha, hb, hc⟩ := h
  refine ⟨φ, b, a, -singularCocycleMap R A k (interSwap U V) c, rfl, ?_, hb, ha, ?_⟩
  · rw [singularCohomologyB.map_mk]
    rfl
  · rw [Submodule.coe_neg, coe_singularCocycleMap, ← hc, map_sub, neg_sub]
    rfl

/-- An involution that exchanges two open sets of a cover and acts as the identity on the
cohomology of their intersection acts by `-1` on the classes that vanish on both sets. -/
theorem map_eq_neg_of_swap (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (ρ : C(X, X))
    (hρU : C(V, U)) (hρV : C(U, V)) (hρI : C(↥(V ∩ U), ↥(U ∩ V)))
    (eU : (subsetInclusion U).comp hρU = ρ.comp (subsetInclusion V))
    (eV : (subsetInclusion V).comp hρV = ρ.comp (subsetInclusion U))
    (eIU : hρU.comp (inclusionMap Set.inter_subset_left) =
      (inclusionMap Set.inter_subset_left : C(↥(U ∩ V), U)).comp hρI)
    (eIV : hρV.comp (inclusionMap Set.inter_subset_right) =
      (inclusionMap Set.inter_subset_right : C(↥(U ∩ V), V)).comp hρI)
    (hI : hρI.Homotopic (interSwap U V)) {k : ℕ} (γ : singularCohomologyB R X A (k + 1))
    (hγU : singularCohomologyB.map R A (k + 1) (subsetInclusion U) γ = 0)
    (hγV : singularCohomologyB.map R A (k + 1) (subsetInclusion V) γ = 0) :
    singularCohomologyB.map R A (k + 1) ρ γ = -γ := by
  obtain ⟨g, hg⟩ := IsMayerVietorisLift.exists_right γ hγU hγV
  have h₁ := hg.map (U' := V) (V' := U) ρ hρU hρV hρI eU eV eIU eIV
  rw [singularCohomologyB.map_eq_of_homotopic R A k hI] at h₁
  have h₂ := h₁.add (IsMayerVietorisLift.symm hg)
  rw [add_neg_cancel] at h₂
  refine eq_neg_of_add_eq_zero_left (IsMayerVietorisLift.eq_zero hV hU
    (by rw [Set.union_comm, hUV]) 0 0 ?_)
  simpa using h₂

end Exchange

section Sphere

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Moving `x` towards its mirror image in the hyperplane orthogonal to `v`, on the sphere: the
point `x - 2 t ⟪v, x⟫ v`, normalised. -/
def reflectPath (v x : E) (t : ℝ) : E :=
  ‖x - (2 * t * ⟪v, x⟫) • v‖⁻¹ • (x - (2 * t * ⟪v, x⟫) • v)

/-- Reflecting the space does not change the norm. -/
theorem norm_sub_two_inner_smul (v : sphere (0 : E) 1) (x : E) :
    ‖x - (2 * ⟪(v : E), x⟫) • (v : E)‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, norm_eq_of_mem_sphere v, inner_smul_right, real_inner_comm]
  ring

/-- The mirror image of a point of the unit sphere. -/
def sphereReflection (v : sphere (0 : E) 1) : C(sphere (0 : E) 1, sphere (0 : E) 1) where
  toFun x := ⟨(x : E) - (2 * ⟪(v : E), x⟫) • (v : E), by
    have hv : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
    have hx : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hv, hx, inner_smul_right,
      real_inner_comm]
    ring⟩
  continuous_toFun := by fun_prop

/-- The mirror image of `v` is `-v`. -/
theorem sphereReflection_apply_self (v : sphere (0 : E) 1) : sphereReflection v v = -v := by
  refine Subtype.ext ?_
  change (v : E) - (2 * ⟪(v : E), v⟫) • (v : E) = -(v : E)
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v]
  module

/-- Reflecting twice is the identity. -/
theorem sphereReflection_involutive (v : sphere (0 : E) 1) :
    Function.Involutive (sphereReflection v) := fun x => by
  refine Subtype.ext ?_
  change ((x : E) - (2 * ⟪(v : E), x⟫) • (v : E)) -
    (2 * ⟪(v : E), (x : E) - (2 * ⟪(v : E), x⟫) • (v : E)⟫) • (v : E) = x
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v]
  module

/-- A point other than `±v` of the sphere is not a multiple of `v`. -/
theorem smul_ne_of_mem_inter {v x : sphere (0 : E) 1} (hx : x ≠ v) (hx' : x ≠ -v) (s : ℝ) :
    (x : E) - s • (v : E) ≠ 0 := fun h => by
  have h' : (x : E) = s • (v : E) := sub_eq_zero.1 h
  have hs : |s| = 1 := by
    have := congrArg norm h'
    rwa [norm_smul, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere v, mul_one, Real.norm_eq_abs,
      eq_comm] at this
  rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
  · exact hx (Subtype.ext (by simpa using h'))
  · exact hx' (Subtype.ext (by simpa using h'))

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- A reflection of a sphere acts by `-1` on the cohomology classes of positive degree that
vanish off each pole, in particular on all of them when the punctured spheres are contractible. -/
theorem map_sphereReflection (v : sphere (0 : E) 1) {k : ℕ}
    (γ : singularCohomologyB R (sphere (0 : E) 1) A (k + 1))
    (hc : ∀ w : sphere (0 : E) 1,
      Subsingleton (singularCohomologyB R ↥({w}ᶜ : Set (sphere (0 : E) 1)) A (k + 1))) :
    singularCohomologyB.map R A (k + 1) (sphereReflection v) γ = -γ := by
  have hinv := sphereReflection_involutive v
  have hne : (-v : sphere (0 : E) 1) ≠ v := (ne_neg_of_mem_unit_sphere ℝ v).symm
  have hneg : sphereReflection v (-v) = v := by
    rw [← sphereReflection_apply_self v, hinv]
  let ρU : C(↥({-v}ᶜ : Set (sphere (0 : E) 1)), ↥({v}ᶜ : Set (sphere (0 : E) 1))) :=
    ⟨fun x => ⟨sphereReflection v x.1, fun h => x.2 (Set.mem_singleton_iff.2 <| by
      rw [← hinv x.1, Set.mem_singleton_iff.1 h, sphereReflection_apply_self])⟩,
      ((sphereReflection v).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ρV : C(↥({v}ᶜ : Set (sphere (0 : E) 1)), ↥({-v}ᶜ : Set (sphere (0 : E) 1))) :=
    ⟨fun x => ⟨sphereReflection v x.1, fun h => x.2 (Set.mem_singleton_iff.2 <| by
      rw [← hinv x.1, Set.mem_singleton_iff.1 h, hneg])⟩,
      ((sphereReflection v).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ρI : C(↥({-v}ᶜ ∩ {v}ᶜ : Set (sphere (0 : E) 1)), ↥({v}ᶜ ∩ {-v}ᶜ : Set (sphere (0 : E) 1))) :=
    ⟨fun x => ⟨sphereReflection v x.1, (ρU ⟨x.1, x.2.1⟩).2, (ρV ⟨x.1, x.2.2⟩).2⟩,
      ((sphereReflection v).continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine map_eq_neg_of_swap isOpen_compl_singleton isOpen_compl_singleton ?_ _ ρU ρV ρI rfl rfl
    rfl rfl ?_ γ ((hc v).elim _ _) ((hc (-v)).elim _ _)
  · exact Set.eq_univ_iff_forall.2 fun x => by
      by_cases h : x = v
      · exact Or.inr fun h' => hne ((Set.mem_singleton_iff.1 h').symm.trans h)
      · exact Or.inl h
  have hpos : ∀ (x : ↥({-v}ᶜ ∩ {v}ᶜ : Set (sphere (0 : E) 1))) (t : ℝ),
      ‖(x : E) - (2 * t * ⟪(v : E), x⟫) • (v : E)‖ ≠ 0 := fun x t =>
    norm_ne_zero_iff.2 (smul_ne_of_mem_inter (fun h => x.2.2 h) (fun h => x.2.1 h) _)
  let P : unitInterval × ↥({-v}ᶜ ∩ {v}ᶜ : Set (sphere (0 : E) 1)) → sphere (0 : E) 1 := fun p =>
    ⟨reflectPath (v : E) (p.2 : E) (1 - (p.1 : ℝ)), by
      rw [mem_sphere_zero_iff_norm, reflectPath, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (hpos p.2 _)]⟩
  have hP : Continuous P := by
    refine Continuous.subtype_mk ?_ _
    have hc' : Continuous fun p : unitInterval × ↥({-v}ᶜ ∩ {v}ᶜ : Set (sphere (0 : E) 1)) =>
        (p.2 : E) - (2 * (1 - (p.1 : ℝ)) * ⟪(v : E), (p.2 : E)⟫) • (v : E) := by fun_prop
    exact (hc'.norm.inv₀ fun p => hpos p.2 _).smul hc'
  have hPmem : ∀ p, P p ∈ ({v}ᶜ ∩ {-v}ᶜ : Set (sphere (0 : E) 1)) := by
    rintro ⟨t, x⟩
    have key : ∀ w : ℝ, (P (t, x) : E) ≠ w • (v : E) := fun w h => by
      refine smul_ne_of_mem_inter (fun h => x.2.2 h) (fun h => x.2.1 h)
        (2 * (1 - (t : ℝ)) * ⟪(v : E), (x : E)⟫ +
          ‖(x : E) - (2 * (1 - (t : ℝ)) * ⟪(v : E), (x : E)⟫) • (v : E)‖ * w) ?_
      have h' := congrArg
        (‖(x : E) - (2 * (1 - (t : ℝ)) * ⟪(v : E), (x : E)⟫) • (v : E)‖ • ·) h
      simp only [P, reflectPath, smul_smul, mul_inv_cancel₀ (hpos x _), one_smul] at h'
      rw [add_smul, sub_add_eq_sub_sub, ← h', sub_self]
    exact ⟨fun h => key 1 (by rw [Set.mem_singleton_iff.1 h, one_smul]),
      fun h => key (-1) (by rw [Set.mem_singleton_iff.1 h]; simp)⟩
  refine ⟨{ toFun := fun p => ⟨P p, hPmem p⟩
            continuous_toFun := hP.subtype_mk _
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_ }⟩
  · refine Subtype.ext (Subtype.ext ?_)
    change reflectPath (v : E) (x.1 : E) (1 - ((0 : unitInterval) : ℝ)) =
      (sphereReflection v x.1 : E)
    have h1 : ‖(sphereReflection v x.1 : E)‖ = 1 := norm_eq_of_mem_sphere _
    rw [reflectPath, Set.Icc.coe_zero, sub_zero, mul_one]
    change ‖(sphereReflection v x.1 : E)‖⁻¹ • (sphereReflection v x.1 : E) = _
    rw [h1, inv_one, one_smul]
  · refine Subtype.ext (Subtype.ext ?_)
    change reflectPath (v : E) (x.1 : E) (1 - ((1 : unitInterval) : ℝ)) = (x.1 : E)
    rw [reflectPath, Set.Icc.coe_one, sub_self, mul_zero, zero_mul, zero_smul, sub_zero,
      norm_eq_of_mem_sphere x.1, inv_one, one_smul]

end Sphere

end FarTopology.SkeinFloer
