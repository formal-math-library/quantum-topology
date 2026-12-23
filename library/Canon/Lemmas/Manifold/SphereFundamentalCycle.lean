/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/AlternatingFaceMapComplex.lean
  Copyright (c) 2021 Joël Riou. Authors: Joël Riou, Adam Topaz, Johan Commelin
-/
/-
The boundary of a simplex around the origin, projected radially, is a fundamental cycle of the
sphere.
-/
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Manifold.FundamentalCycle
import Canon.Lemmas.Manifold.SphereFundamentalCycle.Core

/-!
# A fundamental cycle of the sphere

Let `v` be the `n + 2` vertices of a simplex of `ℝⁿ⁺¹` that surrounds the origin.  The boundary of
the affine simplex on `v`, projected radially from the origin, is a singular `n`-chain of the
unit sphere `Sⁿ`, the alternating sum of the radial projections of the faces.  This file proves
that it is a fundamental cycle of the sphere with its standard orientation
(`Manifold.isFundamentalCycle_sphereBoundaryChain`).

The proof has no local homology in it.  At a point `x` of the sphere:

* one vertex of the simplex is replaced so that `x` lies in the open cone over one face `ρ` of
  the new simplex (`Manifold.Surrounds.exists_update`); the chains of the old and of the new
  simplex differ by the boundary of the radial projection of the affine simplices on the old
  vertex, the new vertex and all other vertices but one, which miss the origin
  (`AlgebraicTopology.exists_boundary_eq_sphereBoundaryChain_sub`, an instance of `∂∂ = 0` in
  `ℝⁿ⁺¹`);
* in Mathlib's stereographic chart at `x` the face `ρ` is a positive multiple `κ(t)` of an affine
  simplex around the origin, so the homotopy along the rays misses `x` on the boundary, and the
  prism gives the affine simplex of the definition
  (`AlgebraicTopology.exists_boundary_eq_sub_of_chart_ray`);
* the other faces of the new simplex miss `x`, and the sign is a determinant, which Cramer's
  relation carries from one face to the next.

## Main definitions

* `AlgebraicTopology.radialChain`: radial projection of the singular chains of a normed space.
* `AlgebraicTopology.sphereBoundaryChain v`: the radially projected boundary of the simplex `v`.
* `Manifold.Surrounds v`: the simplex with the vertices `v` surrounds the origin.

## Main results

* `Manifold.isFundamentalCycle_sphereBoundaryChain`: the radially projected boundary of a simplex
  that surrounds the origin is a fundamental cycle of the sphere with its standard orientation.
* `Manifold.exists_chart_simplex_of_mem_openCone`: the face through a point, read in the chart
  at the point.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace AlgebraicTopology

section Radial

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A non-zero vector divided by its norm lies on the unit sphere. -/
theorem inv_norm_smul_mem_sphere {y : E} (hy : y ≠ 0) : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]

/-- The radial projection to the unit sphere of a singular simplex of a normed space that misses
the origin. -/
noncomputable def radialSimplex {m : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋m⦌)
    (h : ∀ t, SingularSimplex.toMap σ t ≠ 0) :
    (TopCat.toSSet.obj (TopCat.of (Metric.sphere (0 : E) 1))) _⦋m⦌ :=
  SingularSimplex.ofMap ⟨fun t => ⟨‖SingularSimplex.toMap σ t‖⁻¹ • SingularSimplex.toMap σ t,
      inv_norm_smul_mem_sphere (h t)⟩,
    Continuous.subtype_mk (((SingularSimplex.toMap σ).continuous.norm.inv₀
      fun t => norm_ne_zero_iff.2 (h t)).smul (SingularSimplex.toMap σ).continuous) _⟩

/-- The points of the radial projection of a simplex. -/
theorem toMap_radialSimplex {m : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋m⦌)
    (h : ∀ t, SingularSimplex.toMap σ t ≠ 0) (t : stdSimplex ℝ (Fin (m + 1))) :
    (SingularSimplex.toMap (radialSimplex σ h) t : E) =
      ‖SingularSimplex.toMap σ t‖⁻¹ • SingularSimplex.toMap σ t := by
  rw [radialSimplex, SingularSimplex.toMap_ofMap]
  rfl

/-- The points of a face of a singular simplex are points of the simplex. -/
theorem toMap_δ {Y : Type u} [TopologicalSpace Y] {m : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋m + 1⦌) (i : Fin (m + 2))
    (t : stdSimplex ℝ (Fin (m + 1))) :
    SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of Y)).δ i σ) t =
      SingularSimplex.toMap σ (stdSimplex.map i.succAbove t) := by
  conv_lhs => rw [← SingularSimplex.ofMap_toMap σ, SingularSimplex.δ_ofMap,
    SingularSimplex.toMap_ofMap]
  rfl

/-- The faces of the radial projection of a simplex are the radial projections of its faces. -/
theorem δ_radialSimplex {m : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋m + 1⦌)
    (h : ∀ t, SingularSimplex.toMap σ t ≠ 0) (i : Fin (m + 2)) :
    (TopCat.toSSet.obj (TopCat.of (Metric.sphere (0 : E) 1))).δ i (radialSimplex σ h) =
      radialSimplex ((TopCat.toSSet.obj (TopCat.of E)).δ i σ)
        (fun t => by rw [toMap_δ]; exact h _) := by
  refine SingularSimplex.ext_toMap fun t => Subtype.ext ?_
  rw [toMap_δ, toMap_radialSimplex, toMap_radialSimplex, toMap_δ]

open Classical in
/-- The radial projection of singular chains of a normed space to chains of its unit sphere:
a simplex that misses the origin goes to its radial projection, any other simplex to zero. -/
noncomputable def radialChain (m : ℕ) :
    singularChain E m →ₗ[ℤ] singularChain (Metric.sphere (0 : E) 1) m :=
  Finsupp.linearCombination ℤ fun σ =>
    if h : ∀ t, SingularSimplex.toMap σ t ≠ 0 then Finsupp.single (radialSimplex σ h) 1 else 0

/-- The radial projection of a simplex that misses the origin, with a coefficient. -/
theorem radialChain_single {m : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋m⦌)
    (h : ∀ t, SingularSimplex.toMap σ t ≠ 0) (a : ℤ) :
    radialChain m (Finsupp.single σ a) = Finsupp.single (radialSimplex σ h) a := by
  rw [radialChain, Finsupp.linearCombination_single, dif_pos h, Finsupp.smul_single, smul_eq_mul,
    mul_one]

/-- On a simplex that misses the origin, the radial projection commutes with the boundary. -/
theorem singularChainBoundary_radialChain_single {m : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋m + 1⦌)
    (h : ∀ t, SingularSimplex.toMap σ t ≠ 0) (a : ℤ) :
    singularChainBoundary (Metric.sphere (0 : E) 1) (m + 1)
        (radialChain (m + 1) (Finsupp.single σ a)) =
      radialChain m (singularChainBoundary E (m + 1) (Finsupp.single σ a)) := by
  rw [radialChain_single σ h, singularChainBoundary_single_eq_sum_single,
    singularChainBoundary_single_eq_sum_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [δ_radialSimplex σ h, radialChain_single _ (fun t => by rw [toMap_δ]; exact h _)]

end Radial

section Replacement

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine singular simplex of a normed space with the vertices `w`. -/
noncomputable abbrev affSimplex {m : ℕ} (w : Fin (m + 1) → E) :
    (TopCat.toSSet.obj (TopCat.of E)) _⦋m⦌ :=
  SingularSimplex.affineSimplex (ContinuousMap.id E) w

/-- The points of an affine singular simplex. -/
theorem toMap_affSimplex {m : ℕ} (w : Fin (m + 1) → E) (t : stdSimplex ℝ (Fin (m + 1))) :
    SingularSimplex.toMap (affSimplex w) t = ∑ i, (t : Fin (m + 1) → ℝ) i • w i := by
  rw [affSimplex, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  rfl

/-- The faces of an affine singular simplex. -/
theorem δ_affSimplex {m : ℕ} (w : Fin (m + 2) → E) (i : Fin (m + 2)) :
    (TopCat.toSSet.obj (TopCat.of E)).δ i (affSimplex w) = affSimplex (w ∘ i.succAbove) :=
  SingularSimplex.δ_affineSimplex _ w i

/-- The chain of the unit sphere given by the boundary of the affine simplex with the vertices
`v`, projected radially from the origin: the alternating sum of the radial projections of the
faces that miss the origin.  When the simplex surrounds the origin this is the sphere,
triangulated as the boundary of the simplex. -/
noncomputable def sphereBoundaryChain {n : ℕ} (v : Fin (n + 2) → E) :
    singularChain (Metric.sphere (0 : E) 1) n :=
  radialChain n (singularChainBoundary E (n + 1) (Finsupp.single (affSimplex v) 1))

/-- The chain of the boundary of a simplex whose faces miss the origin, face by face. -/
theorem sphereBoundaryChain_eq_sum {n : ℕ} (v : Fin (n + 2) → E)
    (h : ∀ (j : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1))),
      SingularSimplex.toMap (affSimplex (v ∘ j.succAbove)) t ≠ 0) :
    sphereBoundaryChain v =
      ∑ j : Fin (n + 2), Finsupp.single (radialSimplex (affSimplex (v ∘ j.succAbove)) (h j))
        ((-1) ^ (j : ℕ)) := by
  rw [sphereBoundaryChain, singularChainBoundary_single_eq_sum_single, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_one]
  have := radialChain_single (affSimplex (v ∘ j.succAbove)) (h j) ((-1) ^ (j : ℕ))
  rw [← this, δ_affSimplex]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Inserting a vertex after the `j`-th one and removing the `j`-th one replaces the `j`-th
vertex. -/
theorem insertNth_succ_comp_succAbove_castSucc {n : ℕ} (v : Fin (n + 2) → E) (j : Fin (n + 2))
    (b : E) :
    (Fin.insertNth j.succ b v : Fin (n + 3) → E) ∘ j.castSucc.succAbove =
      Function.update v j b := by
  funext k
  rw [Function.comp_apply]
  by_cases hk : k = j
  · subst hk
    rw [Function.update_self, Fin.succAbove_castSucc_self, Fin.insertNth_apply_same]
  · rw [Function.update_of_ne hk]
    have h2 : j.castSucc.succAbove k = j.succ.succAbove k := by
      rcases lt_or_gt_of_ne hk with h | h
      · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 h),
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h.le)]
      · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 h.le),
          Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 h)]
    rw [h2, Fin.insertNth_apply_succAbove]

/-- **Replacing a vertex.**  Let `v` be the vertices of a simplex of a normed space and let `b` be
a new vertex in place of the `j`-th.  If the simplices on `v j`, `b` and all other vertices but
one miss the origin, then the radially projected boundaries of the old and of the new simplex
differ by a boundary in the sphere. -/
theorem exists_boundary_eq_sphereBoundaryChain_sub {n : ℕ} (v : Fin (n + 2) → E)
    (j : Fin (n + 2)) (b : E)
    (h : ∀ i : Fin (n + 3), i ≠ j.castSucc → i ≠ j.succ → ∀ t : stdSimplex ℝ (Fin (n + 2)),
      SingularSimplex.toMap (affSimplex ((Fin.insertNth j.succ b v : Fin (n + 3) → E) ∘
        i.succAbove)) t ≠ 0) :
    ∃ W : singularChain (Metric.sphere (0 : E) 1) (n + 1),
      singularChainBoundary (Metric.sphere (0 : E) 1) (n + 1) W =
        sphereBoundaryChain v - sphereBoundaryChain (Function.update v j b) := by
  classical
  set V : Fin (n + 3) → E := Fin.insertNth j.succ b v with hV
  have h0 := singularChainBoundary_singularChainBoundary n
    (Finsupp.single (affSimplex V) (1 : ℤ))
  rw [singularChainBoundary_single_eq_sum_single, map_sum] at h0
  have h1 := congrArg (radialChain n) h0
  rw [map_sum, map_zero] at h1
  have hterm : ∀ i : Fin (n + 3),
      radialChain n (singularChainBoundary E (n + 1)
        (Finsupp.single ((TopCat.toSSet.obj (TopCat.of E)).δ i (affSimplex V))
          ((-1) ^ (i : ℕ) * 1))) =
      ((-1 : ℤ) ^ (i : ℕ)) • sphereBoundaryChain (V ∘ i.succAbove) := by
    intro i
    rw [δ_affSimplex, mul_one, sphereBoundaryChain, ← map_smul, ← map_smul, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  simp only [hterm] at h1
  have hne : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ (i := j)).ne
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.succ),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)] at h1
  have hA : V ∘ j.succ.succAbove = v := by
    funext k
    rw [Function.comp_apply, hV, Fin.insertNth_apply_succAbove]
  have hB : V ∘ j.castSucc.succAbove = Function.update v j b :=
    insertNth_succ_comp_succAbove_castSucc v j b
  rw [hA, hB] at h1
  have hrest : ∀ i ∈ (Finset.univ.erase j.succ).erase j.castSucc,
      ((-1 : ℤ) ^ (i : ℕ)) • sphereBoundaryChain (V ∘ i.succAbove) =
        singularChainBoundary (Metric.sphere (0 : E) 1) (n + 1)
          (radialChain (n + 1) (Finsupp.single (affSimplex (V ∘ i.succAbove))
            ((-1) ^ (i : ℕ)))) := by
    intro i hi
    have hi1 : i ≠ j.castSucc := (Finset.mem_erase.1 hi).1
    have hi2 : i ≠ j.succ := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
    rw [singularChainBoundary_radialChain_single _ (h i hi1 hi2), sphereBoundaryChain,
      ← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl hrest, ← map_sum] at h1
  refine ⟨((-1 : ℤ) ^ (j : ℕ)) • ∑ i ∈ (Finset.univ.erase j.succ).erase j.castSucc,
    radialChain (n + 1) (Finsupp.single (affSimplex (V ∘ i.succAbove)) ((-1) ^ (i : ℕ))), ?_⟩
  rw [map_smul]
  have hsq : ((-1 : ℤ) ^ (j : ℕ)) * ((-1 : ℤ) ^ (j : ℕ)) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [Fin.val_succ, Fin.val_castSucc, pow_succ, mul_neg_one, neg_smul, neg_add_eq_zero] at h1
  have h3 : singularChainBoundary (Metric.sphere (0 : E) 1) (n + 1)
      (∑ i ∈ (Finset.univ.erase j.succ).erase j.castSucc,
        radialChain (n + 1) (Finsupp.single (affSimplex (V ∘ i.succAbove)) ((-1) ^ (i : ℕ)))) =
      ((-1 : ℤ) ^ (j : ℕ)) • sphereBoundaryChain v -
        ((-1 : ℤ) ^ (j : ℕ)) • sphereBoundaryChain (Function.update v j b) := by
    rw [h1]
    abel
  rw [h3, smul_sub, smul_smul, smul_smul, hsq, one_smul, one_smul]

end Replacement

end AlgebraicTopology

open scoped Manifold RealInnerProductSpace
open Module AlgebraicTopology

namespace Manifold

section Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vertices `v` of a simplex with `n + 2` vertices surround the origin: some combination of
them with positive coefficients vanishes, and they span the space.  In a space of dimension
`n + 1` this says that the origin is an interior point of the simplex. -/
structure Surrounds {n : ℕ} (v : Fin (n + 2) → E) : Prop where
  /-- A combination with positive coefficients vanishes. -/
  exists_pos : ∃ γ : Fin (n + 2) → ℝ, (∀ i, 0 < γ i) ∧ ∑ i, γ i • v i = 0
  /-- The vertices span the space. -/
  span_eq_top : Submodule.span ℝ (Set.range v) = ⊤

variable {n : ℕ} {v : Fin (n + 2) → E}

/-- In dimension `n + 1`, the coefficients of a vanishing combination of `n + 2` vectors that
surround the origin are all positive, all zero or all negative. -/
theorem Surrounds.pos_or_zero_or_neg (hv : Surrounds v) (hE : finrank ℝ E = n + 1)
    {c : Fin (n + 2) → ℝ} (hc : ∑ i, c i • v i = 0) :
    (∀ i, 0 < c i) ∨ (∀ i, c i = 0) ∨ (∀ i, c i < 0) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos
      ((Nat.succ_pos _).trans_eq hE.symm)
  obtain ⟨γ, hγ, hγ0⟩ := hv.exists_pos
  let Φ : (Fin (n + 2) → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ v
  have hΦ : ∀ d : Fin (n + 2) → ℝ, Φ d = ∑ i, d i • v i := fun d =>
    Fintype.linearCombination_apply ℝ v d
  have hrange : LinearMap.range Φ = ⊤ := by
    rw [Fintype.range_linearCombination, hv.span_eq_top]
  have hker : finrank ℝ (LinearMap.ker Φ) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hrange, finrank_top, hE, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  have hγmem : γ ∈ LinearMap.ker Φ := by rw [LinearMap.mem_ker, hΦ, hγ0]
  have hcmem : c ∈ LinearMap.ker Φ := by rw [LinearMap.mem_ker, hΦ, hc]
  have hγne : (⟨γ, hγmem⟩ : LinearMap.ker Φ) ≠ 0 := by
    intro h
    have h0 : γ 0 = 0 := congrFun (congrArg Subtype.val h) 0
    exact (hγ 0).ne' h0
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hγne).1 hker ⟨c, hcmem⟩
  have hca : ∀ i, c i = a * γ i := fun i => (congrFun (congrArg Subtype.val ha) i).symm
  rcases lt_trichotomy a 0 with h | h | h
  · exact Or.inr (Or.inr fun i => by rw [hca]; exact mul_neg_of_neg_of_pos h (hγ i))
  · exact Or.inr (Or.inl fun i => by rw [hca, h, zero_mul])
  · exact Or.inl fun i => by rw [hca]; exact mul_pos h (hγ i)

/-- A vanishing combination of vectors that surround the origin with one coefficient zero has
all coefficients zero. -/
theorem Surrounds.eq_zero_of_apply_eq_zero (hv : Surrounds v) (hE : finrank ℝ E = n + 1)
    {c : Fin (n + 2) → ℝ} (hc : ∑ i, c i • v i = 0) {j : Fin (n + 2)}
    (hj : c j = 0) (i : Fin (n + 2)) : c i = 0 := by
  rcases hv.pos_or_zero_or_neg hE hc with h | h | h
  · exact absurd hj (h j).ne'
  · exact h i
  · exact absurd (h j) (by rw [hj]; exact lt_irrefl 0)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A combination of `m + 1` vectors with coefficients extended by a value at an inserted
index. -/
theorem sum_insertNth_smul [AddCommGroup E] [Module ℝ E] {m : ℕ} (u : Fin (m + 1) → E)
    (j : Fin (m + 1)) (a : ℝ) (t : Fin m → ℝ) :
    ∑ i, (Fin.insertNth j a t : Fin (m + 1) → ℝ) i • u i =
      a • u j + ∑ k, t k • u (j.succAbove k) := by
  rw [Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- The vertices other than the `j`-th of a simplex that surrounds the origin are linearly
independent. -/
theorem Surrounds.linearIndependent (hv : Surrounds v) (hE : finrank ℝ E = n + 1)
    (j : Fin (n + 2)) : LinearIndependent ℝ (v ∘ j.succAbove) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have h := hv.eq_zero_of_apply_eq_zero hE (c := Fin.insertNth j 0 g)
    (by rw [sum_insertNth_smul, zero_smul, zero_add]; exact hg)
    (j := j) (by rw [Fin.insertNth_apply_same]) (j.succAbove k)
  rwa [Fin.insertNth_apply_succAbove] at h

/-- No face of a simplex that surrounds the origin passes through the origin. -/
theorem Surrounds.sum_smul_succAbove_ne_zero (hv : Surrounds v) (hE : finrank ℝ E = n + 1)
    (j : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1))) :
    ∑ k, (t : Fin (n + 1) → ℝ) k • v (j.succAbove k) ≠ 0 := by
  intro h
  have h1 := Fintype.linearIndependent_iff.1 (hv.linearIndependent hE j) _ h
  exact zero_ne_one ((Finset.sum_eq_zero fun k _ => h1 k).symm.trans t.2.2)


omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A combination of a family with one member replaced. -/
theorem sum_smul_update [AddCommGroup E] [Module ℝ E] {m : ℕ} (u : Fin m → E) (j : Fin m) (b : E)
    (a : Fin m → ℝ) :
    ∑ i, a i • Function.update u j b i = ∑ i, a i • u i + a j • (b - u j) := by
  have h : ∀ i, a i • Function.update u j b i =
      a i • u i + (if i = j then a j • (b - u j) else 0) := by
    intro i
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self, if_pos rfl, smul_sub]
      abel
    · rw [Function.update_of_ne hi, if_neg hi, add_zero]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j,
    if_pos (Finset.mem_univ j)]

/-- **Replacing a vertex keeps the auxiliary simplices off the origin.**  If the simplex `v` and
the simplex with the `j`-th vertex replaced by `b` both surround the origin, then no simplex on
`v j`, `b` and all other vertices but one passes through the origin. -/
theorem Surrounds.sum_smul_insertNth_ne_zero (hv : Surrounds v) (hE : finrank ℝ E = n + 1)
    {j : Fin (n + 2)} {b : E} (hv' : Surrounds (Function.update v j b))
    (i : Fin (n + 3)) (hi1 : i ≠ j.castSucc) (hi2 : i ≠ j.succ)
    (t : stdSimplex ℝ (Fin (n + 2))) :
    ∑ k, (t : Fin (n + 2) → ℝ) k •
      (Fin.insertNth j.succ b v : Fin (n + 3) → E) (i.succAbove k) ≠ 0 := by
  intro h
  obtain ⟨γ', hγ', hγ'0⟩ := hv'.exists_pos
  -- the coefficients on all `n + 3` points
  set T : Fin (n + 3) → ℝ := Fin.insertNth i 0 (t : Fin (n + 2) → ℝ) with hT
  have hT0 : ∀ m, 0 ≤ T m := by
    intro m
    rcases Fin.eq_self_or_eq_succAbove i m with hm | ⟨k, hk⟩
    · rw [hm, hT, Fin.insertNth_apply_same]
    · rw [hk, hT, Fin.insertNth_apply_succAbove]
      exact t.2.1 k
  have hTi : T i = 0 := by rw [hT, Fin.insertNth_apply_same]
  have hsum : ∑ m, T m • (Fin.insertNth j.succ b v : Fin (n + 3) → E) m = 0 := by
    rw [hT, sum_insertNth_smul, zero_smul, zero_add]
    exact h
  rw [Fin.sum_univ_succAbove _ j.succ] at hsum
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hsum
  -- `i` is one of the old vertices other than the `j`-th
  obtain ⟨i', hi'⟩ : ∃ i' : Fin (n + 2), i = j.succ.succAbove i' := by
    rcases Fin.eq_self_or_eq_succAbove j.succ i with h1 | h1
    · exact absurd h1 hi2
    · exact h1
  have hi'j : i' ≠ j := by
    rintro rfl
    apply hi1
    rw [hi']
    exact Fin.succAbove_succ_self i'
  set β : ℝ := T j.succ with hβ
  set d : Fin (n + 2) → ℝ := fun k => T (j.succ.succAbove k) with hd
  have hdi' : d i' = 0 := by rw [hd]; simp only; rw [← hi', hTi]
  -- eliminate `b`
  rw [sum_smul_update] at hγ'0
  have hb : γ' j • b = γ' j • v j - ∑ k, γ' k • v k := by
    have h5 := eq_neg_of_add_eq_zero_right hγ'0
    rw [smul_sub, sub_eq_iff_eq_add] at h5
    rw [h5]
    abel
  have hcomb : ∑ k, (γ' j * d k - β * γ' k + if k = j then β * γ' j else 0) • v k = 0 := by
    have h2 : γ' j • (β • b + ∑ k, d k • v k) = 0 := by rw [hsum, smul_zero]
    rw [smul_add, smul_comm, hb, Finset.smul_sum] at h2
    rw [← h2]
    simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_smul, smul_sub, Finset.smul_sum]
    abel
  rcases hv.pos_or_zero_or_neg hE hcomb with hp | hz | hn
  · have := hp i'
    rw [if_neg hi'j, hdi', mul_zero, zero_sub, add_zero] at this
    have h3 : 0 ≤ β * γ' i' := mul_nonneg (hT0 _) (hγ' i').le
    linarith
  · have hβ0 : β = 0 := by
      have := hz i'
      rw [if_neg hi'j, hdi', mul_zero, zero_sub, add_zero, neg_eq_zero] at this
      exact (mul_eq_zero.1 this).resolve_right (hγ' i').ne'
    have hd0 : ∀ k, d k = 0 := by
      intro k
      have := hz k
      rw [hβ0] at this
      simp only [zero_mul, sub_zero, ite_self, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (hγ' j).ne'
    have hTall : ∀ m, T m = 0 := by
      intro m
      rcases Fin.eq_self_or_eq_succAbove j.succ m with hm | ⟨k, hk⟩
      · rw [hm]; exact hβ0
      · rw [hk]; exact hd0 k
    have h1 : ∑ k, (t : Fin (n + 2) → ℝ) k = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have := hTall (i.succAbove k)
      rwa [hT, Fin.insertNth_apply_succAbove] at this
    exact zero_ne_one (h1.symm.trans t.2.2)
  · have := hn j
    rw [if_pos rfl] at this
    have h3 : 0 ≤ γ' j * d j := mul_nonneg (hγ' j).le (hT0 _)
    linarith


/-- A point in the open cone over a face of a simplex that surrounds the origin lies on no ray
through a point of another face. -/
theorem Surrounds.sum_smul_succAbove_ne_smul (hv : Surrounds v) (hE : finrank ℝ E = n + 1)
    {j₀ j : Fin (n + 2)} (hj : j ≠ j₀) {lam : Fin (n + 1) → ℝ} (hlam : ∀ k, 0 < lam k)
    (t : stdSimplex ℝ (Fin (n + 1))) {μ : ℝ} (hμ : 0 < μ) :
    ∑ k, (t : Fin (n + 1) → ℝ) k • v (j.succAbove k) ≠ μ • ∑ k, lam k • v (j₀.succAbove k) := by
  intro h
  have hc : ∑ i, ((Fin.insertNth j 0 (t : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) i -
      μ * (Fin.insertNth j₀ 0 lam : Fin (n + 2) → ℝ) i) • v i = 0 := by
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [sum_insertNth_smul, sum_insertNth_smul, zero_smul, zero_smul, zero_add, zero_add, h,
      sub_self]
  obtain ⟨k, hk⟩ : ∃ k, j = j₀.succAbove k := by
    rcases Fin.eq_self_or_eq_succAbove j₀ j with h1 | h1
    · exact absurd h1 hj
    · exact h1
  have hcj : ((Fin.insertNth j 0 (t : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) j -
      μ * (Fin.insertNth j₀ 0 lam : Fin (n + 2) → ℝ) j) < 0 := by
    rw [Fin.insertNth_apply_same, hk, Fin.insertNth_apply_succAbove, zero_sub, neg_lt_zero]
    exact mul_pos hμ (hlam k)
  have hcj₀ : 0 ≤ ((Fin.insertNth j 0 (t : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) j₀ -
      μ * (Fin.insertNth j₀ 0 lam : Fin (n + 2) → ℝ) j₀) := by
    have e1 : (Fin.insertNth j₀ 0 lam : Fin (n + 2) → ℝ) j₀ = 0 := Fin.insertNth_apply_same _ _ _
    rw [e1, mul_zero, sub_zero]
    rcases Fin.eq_self_or_eq_succAbove j j₀ with h1 | ⟨k', hk'⟩
    · rw [h1, Fin.insertNth_apply_same]
    · rw [hk', Fin.insertNth_apply_succAbove]
      exact t.2.1 k'
  rcases hv.pos_or_zero_or_neg hE hc with hp | hz | hn
  · exact absurd (hp j) (not_lt.2 hcj.le)
  · exact absurd (hz j) hcj.ne
  · exact absurd (hn j₀) (not_lt.2 hcj₀)

/-- **One vertex replacement puts a point into the open cone of a facet.**  For a simplex that
surrounds the origin and a point `x` other than the origin, one vertex can be replaced so that
the new simplex surrounds the origin and `x` is a combination with positive coefficients of the
vertices of one of its facets. -/
theorem Surrounds.exists_update (hv : Surrounds v) {x : E} (hx : x ≠ 0) :
    ∃ (j : Fin (n + 2)) (b : E) (j₀ : Fin (n + 2)) (lam : Fin (n + 1) → ℝ),
      Surrounds (Function.update v j b) ∧ (∀ k, 0 < lam k) ∧
        x = ∑ k, lam k • Function.update v j b (j₀.succAbove k) := by
  classical
  obtain ⟨γ, hγ, hγ0⟩ := hv.exists_pos
  obtain ⟨c, hc⟩ : ∃ c : Fin (n + 2) → ℝ, ∑ i, c i • v i = x :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (by rw [hv.span_eq_top]; exact Submodule.mem_top)
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun i => c i / γ i
  set c' : Fin (n + 2) → ℝ := fun i => c i - c j₀ / γ j₀ * γ i with hc'
  have hc'0 : ∀ i, 0 ≤ c' i := by
    intro i
    have := hj₀ i
    rw [le_div_iff₀ (hγ i)] at this
    rw [hc']
    simp only
    linarith
  have hc'j₀ : c' j₀ = 0 := by
    rw [hc']
    simp only
    rw [div_mul_cancel₀ _ (hγ j₀).ne', sub_self]
  have hc'x : ∑ i, c' i • v i = x := by
    rw [hc']
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [hc, hγ0, smul_zero, sub_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, c' i₀ ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hx
    rw [← hc'x]
    exact Finset.sum_eq_zero fun i _ => by rw [hcon i, zero_smul]
  have hi₀pos : 0 < c' i₀ := lt_of_le_of_ne (hc'0 i₀) (Ne.symm hi₀)
  have hi₀j₀ : i₀ ≠ j₀ := fun h => hi₀ (h ▸ hc'j₀)
  set F : Finset (Fin (n + 2)) := Finset.univ.filter fun k => k ≠ j₀ ∧ k ≠ i₀ with hF
  set b : E := v i₀ - ∑ k ∈ F, v k with hb
  have hsumF : ∀ a : ℝ, ∑ i, (if i ≠ j₀ ∧ i ≠ i₀ then a else 0) • v i = a • ∑ k ∈ F, v k := by
    intro a
    rw [Finset.smul_sum, hF, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rfl
    · rw [zero_smul]
  have hcomb : ∀ d : Fin (n + 2) → ℝ,
      ∑ i, (d i + if i ≠ j₀ ∧ i ≠ i₀ then d i₀ else 0) • Function.update v i₀ b i =
        ∑ i, d i • v i := by
    intro d
    rw [sum_smul_update, if_neg (by simp), add_zero]
    simp only [add_smul, Finset.sum_add_distrib]
    rw [hsumF, hb, sub_sub_cancel_left, smul_neg]
    abel
  refine ⟨i₀, b, j₀, fun k => c' (j₀.succAbove k) +
    if j₀.succAbove k ≠ j₀ ∧ j₀.succAbove k ≠ i₀ then c' i₀ else 0, ⟨⟨fun i => γ i +
      if i ≠ j₀ ∧ i ≠ i₀ then γ i₀ else 0, fun i => ?_, ?_⟩, ?_⟩, fun k => ?_, ?_⟩
  · show 0 < γ i + if i ≠ j₀ ∧ i ≠ i₀ then γ i₀ else 0
    split_ifs
    · exact add_pos (hγ i) (hγ i₀)
    · rw [add_zero]; exact hγ i
  · rw [hcomb γ, hγ0]
  · rw [eq_top_iff, ← hv.span_eq_top, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hmem : ∀ m, Function.update v i₀ b m ∈
        Submodule.span ℝ (Set.range (Function.update v i₀ b)) :=
      fun m => Submodule.subset_span ⟨m, rfl⟩
    by_cases hk : k = i₀
    · have h1 : v k = Function.update v i₀ b i₀ + ∑ m ∈ F, Function.update v i₀ b m := by
        rw [Function.update_self, hk, hb]
        have : ∑ m ∈ F, Function.update v i₀ b m = ∑ m ∈ F, v m :=
          Finset.sum_congr rfl fun m hm => by
            rw [Function.update_of_ne (Finset.mem_filter.1 hm).2.2]
        rw [this]
        abel
      rw [SetLike.mem_coe, h1]
      exact add_mem (hmem _) (Submodule.sum_mem _ fun m _ => hmem m)
    · have := hmem k
      rwa [Function.update_of_ne hk] at this
  · show 0 < c' (j₀.succAbove k) +
      if j₀.succAbove k ≠ j₀ ∧ j₀.succAbove k ≠ i₀ then c' i₀ else 0
    by_cases hk : j₀.succAbove k = i₀
    · rw [if_neg (fun h => h.2 hk), add_zero, hk]
      exact hi₀pos
    · rw [if_pos ⟨Fin.succAbove_ne j₀ k, hk⟩]
      exact add_pos_of_nonneg_of_pos (hc'0 _) hi₀pos
  · have h1 := hcomb c'
    rw [hc'x, Fin.sum_univ_succAbove _ j₀, if_neg (by simp), add_zero, hc'j₀, zero_smul,
      zero_add] at h1
    exact h1.symm


end Cone

section Determinant

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- **Cramer's relation.**  For `n + 2` vectors of a space with a basis of `n + 1` vectors, the
alternating combination of the vectors, each weighted by the determinant of the others,
vanishes. -/
theorem sum_neg_one_pow_mul_det_smul (e : Basis (Fin (n + 1)) ℝ E) (v : Fin (n + 2) → E) :
    ∑ j : Fin (n + 2), ((-1 : ℝ) ^ (j : ℕ) * e.det (v ∘ j.succAbove)) • v j = 0 := by
  apply e.ext_elem
  intro i
  rw [map_sum, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply]
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of fun r c => Fin.cases (e.repr (v c) i) (fun r' => e.repr (v c) r') r
  have hM : M.det = 0 :=
    Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm (by
      funext c
      simp [M])
  rw [Matrix.det_succ_row_zero] at hM
  rw [← hM]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : M.submatrix Fin.succ j.succAbove = e.toMatrix (v ∘ j.succAbove) := by
    ext r c
    simp [M, Basis.toMatrix_apply]
  rw [h1, ← Basis.det_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have h2 : M 0 j = e.repr (v j) i := by simp [M]
  rw [h2]
  ring


/-- Subtracting multiples of the first vector from the other vectors does not change a
determinant. -/
theorem det_cons_sub_smul (e : Basis (Fin (n + 1)) ℝ E) (x : E) (w : Fin n → E) (c : Fin n → ℝ) :
    e.det (Fin.cons x fun k => w k - c k • x : Fin (n + 1) → E) = e.det (Fin.cons x w) := by
  rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose,
    ← Matrix.det_transpose (e.toMatrix (Fin.cons x w))]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 fun k => -c k) 0
    (by simp) fun i j => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [Basis.toMatrix_apply]
  · simp [Basis.toMatrix_apply]
    ring

/-- The determinant of a combination of `n + 1` vectors followed by the differences of the
vectors with the first one is the sum of the coefficients times the determinant of the
vectors. -/
theorem det_cons_sum_smul (e : Basis (Fin (n + 1)) ℝ E) (q : Fin (n + 1) → E)
    (lam : Fin (n + 1) → ℝ) :
    e.det (Fin.cons (∑ k, lam k • q k) fun j : Fin n => q j.succ - q 0 : Fin (n + 1) → E) =
      (∑ k, lam k) * e.det q := by
  have h1 : ∑ k, lam k • q k =
      (∑ k, lam k) • q 0 + ∑ j : Fin n, lam j.succ • (q j.succ - q 0) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [smul_sub, Finset.sum_sub_distrib, add_smul, Finset.sum_smul]
    abel
  have h2 : ∀ u : E, e.det (Fin.cons u fun j : Fin n => q j.succ - q 0 : Fin (n + 1) → E) =
      e.det.toMultilinearMap.toLinearMap (Fin.cons 0 fun j : Fin n => q j.succ - q 0) 0 u := by
    intro u
    rw [MultilinearMap.toLinearMap_apply, Fin.update_cons_zero]
    rfl
  rw [h2, h1, map_add, map_smul, map_sum, smul_eq_mul]
  have h4 : ∀ j : Fin n, e.det.toMultilinearMap.toLinearMap
      (Fin.cons 0 fun j : Fin n => q j.succ - q 0) 0 (lam j.succ • (q j.succ - q 0)) = 0 := by
    intro j
    rw [map_smul, ← h2,
      e.det.map_eq_zero_of_eq (i := 0) (j := j.succ) _ (by simp) (Fin.succ_ne_zero j).symm,
      smul_zero]
  rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_const_zero, add_zero, ← h2]
  congr 1
  have h3 := det_cons_sub_smul e (q 0) (fun j : Fin n => q j.succ) (fun _ => 1)
  simp only [one_smul] at h3
  rw [h3]
  congr 1
  exact Fin.cons_self_tail q


end Determinant

end Manifold

namespace Manifold

/-- **The face through a point, in the chart at the point.**  Let `x` be a point of the sphere
`Sⁿ` which is a combination with positive coefficients of `n + 1` linearly independent vectors
`q`.  Then the radial projection of the affine simplex on `q` differs, by a boundary and a chain
that misses `x`, from a singular simplex `τ` which is affine in Mathlib's chart at `x` and has
`x` in its interior; the edge vectors of `τ` form a basis of the tangent space at `x` which is
positive for the standard orientation exactly when `q` has positive determinant. -/
theorem exists_chart_simplex_of_mem_openCone (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (q : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) (hq : LinearIndependent ℝ q)
    (lam : Fin (n + 1) → ℝ) (hlam : ∀ k, 0 < lam k)
    (hx : (x : EuclideanSpace ℝ (Fin (n + 1))) = ∑ k, lam k • q k)
    (h0 : ∀ t, SingularSimplex.toMap (affSimplex q) t ≠ 0) :
    ∃ (a : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
      (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x))
      (t₀ : stdSimplex ℝ (Fin (n + 1)))
      (τ : (TopCat.toSSet.obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) _⦋n⦌)
      (w : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (n + 1))
      (u : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n),
      (∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (k : Fin (n + 1)),
        (k : ℕ) = i + 1 → b i = a k - a 0) ∧
      (b.orientation = (sphereOrientation n).toFun x ↔
        0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det q) ∧
      (∀ k, 0 < t₀.1 k) ∧ ∑ k, t₀.1 k • a k = extChartAt (𝓡 n) x x ∧
      (∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, t.1 k • a k ∈ (extChartAt (𝓡 n) x).target ∧
        TopCat.toSSetObjEquiv (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
            (op ⦋n⦌) τ t =
          (extChartAt (𝓡 n) x).symm (∑ k, t.1 k • a k)) ∧
      u ∈ singularChainsIn (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) {x}ᶜ n ∧
      singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (n + 1) w =
        Finsupp.single τ 1 - Finsupp.single (radialSimplex (affSimplex q) h0) 1 - u := by
  classical
  obtain ⟨A, B, hBA, hAB, hsrc, htgt, hchart, hderiv⟩ := exists_linearMap_extChartAt_sphere n x
  have hxx : ⟪x.1, x.1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
  have hAx : A x = 0 := by
    have h := hBA x
    rw [hxx, one_smul, sub_self] at h
    have h2 := hAB (A x)
    rw [h, map_zero] at h2
    exact h2.symm
  have hAker : ∀ y, A y = 0 → y = ⟪x.1, y⟫ • x.1 := by
    intro y hy
    have h := hBA y
    rw [hy, map_zero] at h
    exact sub_eq_zero.1 h.symm
  set a : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun k => A (q k) with ha
  have hAsum : ∀ c : Fin (n + 1) → ℝ, A (∑ k, c k • q k) = ∑ k, c k • a k := by
    intro c
    rw [map_sum]
    simp only [map_smul, ha]
  have hlamsum : 0 < ∑ k, lam k := Finset.sum_pos (fun k _ => hlam k) Finset.univ_nonempty
  -- the linear relations among the `a k`
  have key : ∀ c : Fin (n + 1) → ℝ, ∑ k, c k • a k = 0 → ∃ ν : ℝ, ∀ k, c k = ν * lam k := by
    intro c hc
    rw [← hAsum] at hc
    have h1 := hAker _ hc
    refine ⟨⟪x.1, ∑ k, c k • q k⟫, fun k => ?_⟩
    have h2 : ∑ k, (c k - ⟪x.1, ∑ k, c k • q k⟫ * lam k) • q k = 0 := by
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [← hx, sub_eq_zero]
      exact h1
    have h3 := Fintype.linearIndependent_iff.1 hq _ h2 k
    linarith
  -- the face as a map into the sphere
  have hy : ∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, (t : Fin (n + 1) → ℝ) k • q k ≠ 0 := by
    intro t
    have := h0 t
    rwa [toMap_affSimplex] at this
  set ρ : C(stdSimplex ℝ (Fin (n + 1)), Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    SingularSimplex.toMap (radialSimplex (affSimplex q) h0) with hρdef
  have hρval : ∀ t : stdSimplex ℝ (Fin (n + 1)), (ρ t).1 =
      ‖∑ k, (t : Fin (n + 1) → ℝ) k • q k‖⁻¹ • ∑ k, (t : Fin (n + 1) → ℝ) k • q k := by
    intro t
    rw [hρdef, toMap_radialSimplex, toMap_affSimplex]
  have hρne : ∀ t, ρ t ≠ -x := by
    intro t h
    have h1 : (ρ t).1 = -x.1 := by rw [h, coe_neg_sphere]
    rw [hρval] at h1
    have hnorm : 0 < ‖∑ k, (t : Fin (n + 1) → ℝ) k • q k‖ := norm_pos_iff.2 (hy t)
    have hY : ∑ k, (t : Fin (n + 1) → ℝ) k • q k =
        -(‖∑ k, (t : Fin (n + 1) → ℝ) k • q k‖ • x.1) := by
      rw [← smul_neg, ← h1, smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
    have h2 : ∑ k, ((t : Fin (n + 1) → ℝ) k +
        ‖∑ k, (t : Fin (n + 1) → ℝ) k • q k‖ * lam k) • q k = 0 := by
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [← hx]
      nth_rewrite 1 [hY]
      exact neg_add_cancel _
    have h4 := Fintype.linearIndependent_iff.1 hq _ h2 0
    have h5 : 0 ≤ (t : Fin (n + 1) → ℝ) 0 := t.2.1 0
    have h6 := mul_pos hnorm (hlam 0)
    linarith
  have hden : ∀ t, 0 < 1 + ⟪x.1, (ρ t).1⟫ := by
    intro t
    have h1 : -1 ≤ ⟪x.1, (ρ t).1⟫ := by
      have := abs_real_inner_le_norm x.1 (ρ t).1
      rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one] at this
      exact (abs_le.1 this).1
    have h2 : ⟪x.1, (ρ t).1⟫ ≠ -1 := by
      intro h
      have h3 := (inner_eq_neg_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x)
        (norm_eq_of_mem_sphere (ρ t))).1 h
      apply hρne t
      apply Subtype.ext
      rw [coe_neg_sphere, h3, neg_neg]
    have h3 := lt_of_le_of_ne h1 (Ne.symm h2)
    linarith
  set κ : stdSimplex ℝ (Fin (n + 1)) → ℝ := fun t =>
    2 / (1 + ⟪x.1, (ρ t).1⟫) *
      ‖∑ k, (t : Fin (n + 1) → ℝ) k • q k‖⁻¹ with hκdef
  have hκpos : ∀ t, 0 < κ t := fun t =>
    mul_pos (div_pos two_pos (hden t)) (inv_pos.2 (norm_pos_iff.2 (hy t)))
  have hcont_y : Continuous fun t : stdSimplex ℝ (Fin (n + 1)) =>
      ∑ k, (t : Fin (n + 1) → ℝ) k • q k :=
    continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp continuous_subtype_val).smul continuous_const
  have hκ : Continuous κ := by
    refine Continuous.mul (Continuous.div continuous_const ?_ fun t => (hden t).ne')
      (hcont_y.norm.inv₀ fun t => norm_ne_zero_iff.2 (hy t))
    exact continuous_const.add
      (continuous_const.inner (continuous_subtype_val.comp ρ.continuous))
  have hρa : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      extChartAt (𝓡 n) x (ρ t) = κ t • ∑ k, (t : Fin (n + 1) → ℝ) k • a k := by
    intro t
    have hA : A (ρ t).1 =
        ‖∑ k, (t : Fin (n + 1) → ℝ) k • q k‖⁻¹ • ∑ k, (t : Fin (n + 1) → ℝ) k • a k := by
      rw [hρval, map_smul, hAsum]
    rw [hchart (ρ t) (hρne t), hA, smul_smul]
  have hbd : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, (t : Fin (n + 1) → ℝ) i = 0) →
      ∑ k, (t : Fin (n + 1) → ℝ) k • a k ≠ 0 := by
    rintro t ⟨i, hi⟩ h
    obtain ⟨ν, hν⟩ := key _ h
    have hν0 : ν = 0 := by
      have := hν i
      rw [hi] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (hlam i).ne'
    have h1 : ∑ k, (t : Fin (n + 1) → ℝ) k = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hν k, hν0, zero_mul]
    exact zero_ne_one (h1.symm.trans t.2.2)
  have hx0 : extChartAt (𝓡 n) x x = 0 := by
    rw [hchart x (fun h => by
      have h1 : x.1 = -x.1 := by
        conv_lhs => rw [h, coe_neg_sphere]
      have h2 : x.1 = 0 := by
        have h3 : (2 : ℝ) • x.1 = 0 := by
          rw [two_smul]
          nth_rewrite 1 [h1]
          exact neg_add_cancel _
        exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
      exact (ne_zero_of_mem_unit_sphere x) h2), hAx, smul_zero]
  obtain ⟨τ, w, u, hτ, hu, hw⟩ := exists_boundary_eq_sub_of_chart_ray (extChartAt (𝓡 n) x)
    (continuousOn_extChartAt_symm x) htgt hx0 ρ
    (fun t => by rw [hsrc]; exact hρne t) κ hκ hκpos a hρa hbd
  -- the interior point
  have ht₀mem : (fun k => lam k / ∑ k, lam k) ∈ stdSimplex ℝ (Fin (n + 1)) :=
    ⟨fun k => (div_pos (hlam k) hlamsum).le, by
      rw [← Finset.sum_div, div_self hlamsum.ne']⟩
  -- the basis of edge vectors
  have hli : LinearIndependent ℝ fun j : Fin n => a j.succ - a 0 := by
    rw [Fintype.linearIndependent_iff]
    intro μ hμ j
    have h1 : ∑ k, (Fin.cons (-∑ j, μ j) μ : Fin (n + 1) → ℝ) k • a k = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hμ]
      simp only [smul_sub, Finset.sum_sub_distrib, neg_smul, Finset.sum_smul]
      abel
    obtain ⟨ν, hν⟩ := key _ h1
    have hν0 : ν = 0 := by
      have h2 : ∑ k, (Fin.cons (-∑ j, μ j) μ : Fin (n + 1) → ℝ) k = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact neg_add_cancel _
      rw [Finset.sum_congr rfl fun k _ => hν k, ← Finset.mul_sum] at h2
      exact (mul_eq_zero.1 h2).resolve_right hlamsum.ne'
    have := hν j.succ
    rwa [Fin.cons_succ, hν0, zero_mul] at this
  let b₀ : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp)
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x) :=
    b₀.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hb : ∀ j : Fin n, b (finCongr finrank_euclideanSpace_fin.symm j) = a j.succ - a 0 := by
    intro j
    show (b₀.reindex (finCongr finrank_euclideanSpace_fin.symm))
      (finCongr finrank_euclideanSpace_fin.symm j) = a j.succ - a 0
    rw [Basis.reindex_apply, Equiv.symm_apply_apply]
    show (basisOfLinearIndependentOfCardEqFinrank' _ hli _) j = _
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  refine ⟨a, b, ⟨_, ht₀mem⟩, SingularSimplex.ofMap τ, w, u, ?_, ?_, ?_, ?_, ?_, hu, hw⟩
  · intro i k hk
    obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = finCongr finrank_euclideanSpace_fin.symm j :=
      ⟨(finCongr finrank_euclideanSpace_fin.symm).symm i, (Equiv.apply_symm_apply _ _).symm⟩
    have hkj : k = j.succ := Fin.ext (by simpa using hk)
    rw [hb, hkj]
  · rw [basis_orientation_eq_sphereOrientation_iff]
    have hfam : (Fin.cons x.1 fun j : Fin n =>
        mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) x
          (b (finCongr finrank_euclideanSpace_fin.symm j)) :
            Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) =
        Fin.cons x.1 fun j : Fin n =>
          (q j.succ - q 0) - ⟪x.1, q j.succ - q 0⟫ • x.1 := by
      congr 1
      funext j
      rw [hderiv, hb, ha]
      simp only
      rw [← map_sub, hBA]
    rw [hfam, det_cons_sub_smul, hx, det_cons_sum_smul]
    exact mul_pos_iff_of_pos_left hlamsum
  · intro k
    exact div_pos (hlam k) hlamsum
  · rw [hx0]
    have h1 : ∑ k, (lam k / ∑ k, lam k) • a k = (∑ k, lam k)⁻¹ • ∑ k, lam k • a k := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, div_eq_inv_mul]
    show ∑ k, (lam k / ∑ k, lam k) • a k = 0
    rw [h1, ← hAsum, ← hx, hAx, smul_zero]
  · intro t
    refine ⟨by rw [htgt]; exact Set.mem_univ _, ?_⟩
    have h1 : TopCat.toSSetObjEquiv
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) (op ⦋n⦌)
        (SingularSimplex.ofMap τ) = τ := SingularSimplex.toMap_ofMap τ
    rw [h1]
    exact hτ t

/-- **A fundamental cycle of the sphere.**  Let `v` be the `n + 2` vertices of a simplex of
`ℝⁿ⁺¹` that surrounds the origin, numbered so that the face opposite the vertex `0` has positive
determinant.  Then the boundary of the simplex, projected radially onto the unit sphere, is a
fundamental cycle of `Sⁿ` with its standard orientation. -/
theorem isFundamentalCycle_sphereBoundaryChain (n : ℕ)
    {v : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1))}
    (hv : Surrounds v)
    (hdet : 0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (v ∘ Fin.succAbove 0)) :
    IsFundamentalCycle (sphereOrientation n) (sphereBoundaryChain v) := by
  classical
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  set e := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis with he
  have hface : ∀ (j : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1))),
      SingularSimplex.toMap (affSimplex (v ∘ j.succAbove)) t ≠ 0 := by
    intro j t
    rw [toMap_affSimplex]
    exact hv.sum_smul_succAbove_ne_zero hE j t
  refine ⟨finrank_euclideanSpace_fin, ?_, ?_⟩
  · -- the chain is a cycle
    have h0 : singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n
        (sphereBoundaryChain v) = 0 := by
      cases n with
      | zero => rfl
      | succ m =>
        unfold sphereBoundaryChain
        rw [singularChainBoundary_single_eq_sum_single, map_sum, map_sum]
        have key : ∀ i : Fin (m + 3),
            singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1)
              (m + 1) (radialChain (m + 1) (Finsupp.single
                ((TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin (m + 1 + 1))))).δ i
                  (affSimplex v)) ((-1) ^ (i : ℕ) * 1))) =
            radialChain m (singularChainBoundary (EuclideanSpace ℝ (Fin (m + 1 + 1))) (m + 1)
              (Finsupp.single
                ((TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin (m + 1 + 1))))).δ i
                  (affSimplex v)) ((-1) ^ (i : ℕ) * 1))) := fun i =>
          singularChainBoundary_radialChain_single _
            (by rw [δ_affSimplex]; exact hface i) _
        rw [Finset.sum_congr rfl fun i _ => key i, ← map_sum, ← map_sum,
          ← singularChainBoundary_single_eq_sum_single,
          singularChainBoundary_singularChainBoundary, map_zero]
    rw [h0]
    exact Submodule.zero_mem _
  · intro x _
    have hx0 : x.1 ≠ 0 := ne_zero_of_mem_unit_sphere x
    obtain ⟨j, b₁, j₀, lam, hv', hlam, hxlam⟩ := hv.exists_update hx0
    obtain ⟨W, hW⟩ := exists_boundary_eq_sphereBoundaryChain_sub v j b₁ (fun i hi1 hi2 t => by
      rw [toMap_affSimplex]
      exact hv.sum_smul_insertNth_ne_zero hE hv' i hi1 hi2 t)
    have hface' : ∀ (k : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1))),
        SingularSimplex.toMap (affSimplex (Function.update v j b₁ ∘ k.succAbove)) t ≠ 0 := by
      intro k t
      rw [toMap_affSimplex]
      exact hv'.sum_smul_succAbove_ne_zero hE k t
    have hsum := sphereBoundaryChain_eq_sum (Function.update v j b₁) hface'
    obtain ⟨a, b, t₀, τ, w', u', hb, hor, ht₀, hcenter, hτ, hu', hw'⟩ :=
      exists_chart_simplex_of_mem_openCone n x (Function.update v j b₁ ∘ j₀.succAbove)
        (hv'.linearIndependent hE j₀) lam hlam hxlam (hface' j₀)
    -- the signs of the faces
    have hpos : ∀ i : Fin (n + 2), 0 < (-1 : ℝ) ^ (i : ℕ) * e.det (v ∘ i.succAbove) := by
      rcases hv.pos_or_zero_or_neg hE (sum_neg_one_pow_mul_det_smul e v) with h | h | h
      · exact h
      · have := h 0
        simp only [Fin.val_zero, pow_zero, one_mul] at this
        exact absurd this hdet.ne'
      · have := h 0
        simp only [Fin.val_zero, pow_zero, one_mul] at this
        exact absurd this (not_lt.2 hdet.le)
    have hupd : Function.update v j b₁ ∘ j.succAbove = v ∘ j.succAbove := by
      funext k
      simp only [Function.comp_apply]
      rw [Function.update_of_ne (Fin.succAbove_ne j k)]
    have hpos' : ∀ i : Fin (n + 2),
        0 < (-1 : ℝ) ^ (i : ℕ) * e.det (Function.update v j b₁ ∘ i.succAbove) := by
      rcases hv'.pos_or_zero_or_neg hE
        (sum_neg_one_pow_mul_det_smul e (Function.update v j b₁)) with h | h | h
      · exact h
      · have := h j
        rw [hupd] at this
        exact absurd this (hpos j).ne'
      · have := h j
        rw [hupd] at this
        exact absurd this (not_lt.2 (hpos j).le)
    -- the other faces miss the point
    have hRmem : ∑ k ∈ Finset.univ.erase j₀, Finsupp.single
          (radialSimplex (affSimplex (Function.update v j b₁ ∘ k.succAbove)) (hface' k))
          ((-1 : ℤ) ^ (k : ℕ)) ∈
        singularChainsIn (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) {x}ᶜ n := by
      refine Submodule.sum_mem _ fun k hk => ?_
      refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) _
      rw [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hxt
      have h1 := congrArg
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) hxt
      rw [toMap_radialSimplex, toMap_affSimplex] at h1
      simp only [Function.comp_apply] at h1
      have hy := hv'.sum_smul_succAbove_ne_zero hE k t
      have hnorm : 0 < ‖∑ i, (t : Fin (n + 1) → ℝ) i • Function.update v j b₁ (k.succAbove i)‖ :=
        norm_pos_iff.2 hy
      refine hv'.sum_smul_succAbove_ne_smul hE (Finset.ne_of_mem_erase hk) hlam t hnorm ?_
      rw [← hxlam, ← h1, smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
    have hsplit : sphereBoundaryChain (Function.update v j b₁) =
        Finsupp.single (radialSimplex (affSimplex (Function.update v j b₁ ∘ j₀.succAbove))
          (hface' j₀)) ((-1 : ℤ) ^ (j₀ : ℕ)) +
        ∑ k ∈ Finset.univ.erase j₀, Finsupp.single
          (radialSimplex (affSimplex (Function.update v j b₁ ∘ k.succAbove)) (hface' k))
          ((-1 : ℤ) ^ (k : ℕ)) := by
      rw [hsum]
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
    refine ⟨a, b, t₀, τ, W - ((-1 : ℤ) ^ (j₀ : ℕ)) • w',
      ∑ k ∈ Finset.univ.erase j₀, Finsupp.single
          (radialSimplex (affSimplex (Function.update v j b₁ ∘ k.succAbove)) (hface' k))
          ((-1 : ℤ) ^ (k : ℕ)) - ((-1 : ℤ) ^ (j₀ : ℕ)) • u', (-1 : ℤ) ^ (j₀ : ℕ),
      hb, ?_, ht₀, hcenter, hτ, ?_, ?_⟩
    · rcases Nat.even_or_odd (j₀ : ℕ) with hj | hj
      · left
        refine ⟨hor.2 ?_, hj.neg_one_pow⟩
        have := hpos' j₀
        rwa [hj.neg_one_pow, one_mul] at this
      · right
        refine ⟨?_, hj.neg_one_pow⟩
        have h1 := hpos' j₀
        rw [hj.neg_one_pow, neg_one_mul, neg_pos] at h1
        have h2 : b.orientation ≠ (sphereOrientation n).toFun x := fun h =>
          absurd (hor.1 h) (not_lt.2 h1.le)
        have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
          inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
        exact (Orientation.ne_iff_eq_neg _ _ (Fintype.card_fin _)).1 h2
    · exact Submodule.sub_mem _ hRmem (Submodule.smul_mem _ _ hu')
    · rw [map_sub, map_smul, hW, hw', hsplit]
      have h2 : Finsupp.single
          (radialSimplex (affSimplex (Function.update v j b₁ ∘ j₀.succAbove)) (hface' j₀))
          ((-1 : ℤ) ^ (j₀ : ℕ)) = ((-1 : ℤ) ^ (j₀ : ℕ)) • Finsupp.single
          (radialSimplex (affSimplex (Function.update v j b₁ ∘ j₀.succAbove)) (hface' j₀))
          (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have h3 : Finsupp.single τ ((-1 : ℤ) ^ (j₀ : ℕ)) =
          ((-1 : ℤ) ^ (j₀ : ℕ)) • Finsupp.single τ (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h2, h3]
      generalize ((-1 : ℤ) ^ (j₀ : ℕ)) = c
      module

end Manifold
