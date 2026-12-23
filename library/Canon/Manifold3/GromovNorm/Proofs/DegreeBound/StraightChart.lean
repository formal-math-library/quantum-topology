/-
Straight simplices in the Klein coordinates.
-/
import Canon.Lemmas.AlgebraicTopology.OpenSimplex
import Canon.Manifold3.GromovNorm.Proofs.Straighten.Volume

/-!
# Straight simplices in the Klein coordinates

In the Klein coordinates, the ratios of the last three coordinates of the hyperboloid point to
the first, a straight tetrahedron with independent vertices is an embedded simplex whose open
interior is the open interior of a Euclidean simplex.  The points of hyperbolic space whose
hyperboloid points lie in a proper subspace form a null set, so degenerate straight simplices and
the faces of all straight tetrahedra are null.

## Main definitions

* `Manifold3.GromovThurston.kleinMap`: the Klein coordinates.

## Main results

* `Manifold3.GromovThurston.isOpenEmbedding_kleinMap`.
* `Manifold3.GromovThurston.straightSimplex_injective`,
  `Manifold3.GromovThurston.isOpen_straightSimplex_interior`,
  `Manifold3.GromovThurston.convex_kleinMap_straightSimplex_interior`: the embedded simplex.
* `Manifold3.GromovThurston.volume_preimage_submodule_eq_zero`: proper subspaces are null.
-/

noncomputable section

open Set Topology MeasureTheory Hyperbolic Hyperbolic.UpperHalfSpace AlgebraicTopology Module
open Manifold3.Straighten

namespace Manifold3.GromovThurston

/-- The Klein coordinates of a point of hyperbolic 3-space. -/
def kleinMap : C(UpperHalfSpace, Fin 3 → ℝ) :=
  ⟨fun p i => toHyperboloid p i.succ / toHyperboloid p 0, continuous_pi fun i =>
    ((continuous_apply i.succ).comp continuous_toHyperboloid).div
      ((continuous_apply 0).comp continuous_toHyperboloid) fun p => (toHyperboloid_zero_pos p).ne'⟩

/-- The values of the Klein coordinates. -/
theorem kleinMap_apply (p : UpperHalfSpace) (i : Fin 3) :
    kleinMap p i = toHyperboloid p i.succ / toHyperboloid p 0 :=
  rfl

/-- A point of the hyperboloid is a positive multiple of `(1, x)`, `x` its Klein coordinates. -/
theorem toHyperboloid_eq_smul_cons (p : UpperHalfSpace) :
    toHyperboloid p = toHyperboloid p 0 • (Fin.cons 1 (kleinMap p) : Fin 4 → ℝ) := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp
  · simp [kleinMap_apply, mul_div_cancel₀ _ (toHyperboloid_zero_pos p).ne']

/-- The Klein coordinates take the point of a ray to the ratios of its coordinates. -/
theorem kleinMap_rayPoint {Y : Fin 4 → ℝ} (h : Y ∈ futureCone) (i : Fin 3) :
    kleinMap (rayPoint Y) i = Y i.succ / Y 0 := by
  have hs : √(-lorentz Y Y) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 h.1)).ne'
  rw [kleinMap_apply, toHyperboloid_rayPoint h]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The point with given Klein coordinates. -/
theorem rayPoint_cons_kleinMap (p : UpperHalfSpace) :
    (Fin.cons 1 (kleinMap p) : Fin 4 → ℝ) ∈ futureCone ∧
      rayPoint (Fin.cons 1 (kleinMap p)) = p := by
  have h0 := toHyperboloid_zero_pos p
  have hmem : (Fin.cons 1 (kleinMap p) : Fin 4 → ℝ) ∈ futureCone := by
    refine ⟨?_, by simp⟩
    have h := (toHyperboloid_mem_futureCone p).1
    rw [toHyperboloid_eq_smul_cons, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul] at h
    by_contra hle
    exact h.not_ge (mul_nonneg h0.le (mul_nonneg h0.le (not_lt.1 hle)))
  refine ⟨hmem, ?_⟩
  rw [← rayPoint_smul h0 hmem, ← toHyperboloid_eq_smul_cons, rayPoint_toHyperboloid]

/-- The Klein coordinates are an open embedding. -/
theorem isOpenEmbedding_kleinMap : IsOpenEmbedding kleinMap := by
  have hcons : Continuous fun x : Fin 3 → ℝ => (Fin.cons 1 x : Fin 4 → ℝ) := by fun_prop
  let e : OpenPartialHomeomorph UpperHalfSpace (Fin 3 → ℝ) :=
    { toFun := kleinMap
      invFun := fun x => rayPoint (Fin.cons 1 x)
      source := univ
      target := (fun x => (Fin.cons 1 x : Fin 4 → ℝ)) ⁻¹' futureCone
      map_source' := fun p _ => (rayPoint_cons_kleinMap p).1
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun p _ => (rayPoint_cons_kleinMap p).2
      right_inv' := fun x hx => by
        funext i
        rw [kleinMap_rayPoint hx]
        simp
      open_source := isOpen_univ
      open_target := isOpen_futureCone.preimage hcons
      continuousOn_toFun := kleinMap.continuous.continuousOn
      continuousOn_invFun := continuousOn_rayPoint.comp hcons.continuousOn fun _ hx => hx }
  exact e.isOpenEmbedding rfl

section Tetrahedron

variable (v : Fin 4 → UpperHalfSpace)

/-- The weights in the Klein coordinates of the point with given hyperboloid weights. -/
theorem exists_affine_eq_kleinMap_straightSimplex (w : stdSimplex ℝ (Fin 4)) :
    ∃ s : stdSimplex ℝ (Fin 4),
      (∀ i, s i = w i * toHyperboloid (v i) 0 / ∑ j, w j * toHyperboloid (v j) 0) ∧
      kleinMap (straightSimplex v w) = SingularSimplex.affine (fun i => kleinMap (v i)) s := by
  have hX := weightedSum_mem_futureCone v w
  have hD : 0 < ∑ j, w j * toHyperboloid (v j) 0 := by
    simpa [weightedSum] using hX.2
  refine ⟨⟨fun i => w i * toHyperboloid (v i) 0 / ∑ j, w j * toHyperboloid (v j) 0, fun i => ?_,
    by rw [← Finset.sum_div, div_self hD.ne']⟩, fun i => rfl, ?_⟩
  · have := mul_nonneg (stdSimplex.zero_le w i) (toHyperboloid_zero_pos (v i)).le
    positivity
  · funext k
    have h0 : weightedSum v w 0 = ∑ j, w j * toHyperboloid (v j) 0 := by simp [weightedSum]
    rw [straightSimplex_apply, straightPoint, kleinMap_rayPoint hX, h0,
      SingularSimplex.affine_apply]
    simp only [weightedSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = w i * toHyperboloid (v i) 0 / _ * kleinMap (v i) k
    rw [kleinMap_apply]
    field_simp [(toHyperboloid_zero_pos (v i)).ne']

variable {v}

/-- Independent vertices have Klein coordinates whose edges from the first form a basis. -/
theorem exists_basis_kleinMap (hv : LinearIndependent ℝ fun i => toHyperboloid (v i)) :
    ∃ b : Basis (Fin 3) ℝ (Fin 3 → ℝ), ∀ i, b i = kleinMap (v i.succ) - kleinMap (v 0) := by
  have hc : LinearIndependent ℝ fun i => (Fin.cons 1 (kleinMap (v i)) : Fin 4 → ℝ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := Fintype.linearIndependent_iff.1 hv (fun i => g i / toHyperboloid (v i) 0) ?_ i
    · exact (div_eq_zero_iff.1 h).resolve_right (toHyperboloid_zero_pos _).ne'
    · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hg
      conv_lhs => arg 2; rw [toHyperboloid_eq_smul_cons]
      rw [smul_smul, div_mul_cancel₀ _ (toHyperboloid_zero_pos _).ne']
  have hi : LinearIndependent ℝ fun i : Fin 3 => kleinMap (v i.succ) - kleinMap (v 0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := Fintype.linearIndependent_iff.1 hc (Fin.cons (-∑ j, g j) g) ?_ i.succ
    · simpa using h
    · funext k
      rw [Finset.sum_apply, Fin.sum_univ_succ, Pi.zero_apply]
      refine Fin.cases ?_ (fun l => ?_) k
      · simp
      · have := congrFun hg l
        simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at this ⊢
        linarith
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hi (by simp), fun i => by simp⟩

/-- A straight tetrahedron with independent vertices is injective. -/
theorem straightSimplex_injective (hv : LinearIndependent ℝ fun i => toHyperboloid (v i)) :
    Function.Injective (straightSimplex v) := by
  obtain ⟨b, hb⟩ := exists_basis_kleinMap hv
  intro w w' h
  obtain ⟨s, hs, hsk⟩ := exists_affine_eq_kleinMap_straightSimplex v w
  obtain ⟨s', hs', hsk'⟩ := exists_affine_eq_kleinMap_straightSimplex v w'
  have hss : s = s' :=
    affine_injective_of_basis _ b hb (hsk.symm.trans ((congrArg kleinMap h).trans hsk'))
  have hD : ∀ u : stdSimplex ℝ (Fin 4), 0 < ∑ j, u j * toHyperboloid (v j) 0 := fun u => by
    simpa [weightedSum] using (weightedSum_mem_futureCone v u).2
  -- the weights are proportional, hence equal
  have hprop : ∀ i, w i = (∑ j, w j * toHyperboloid (v j) 0) /
      (∑ j, w' j * toHyperboloid (v j) 0) * w' i := fun i => by
    have h1 := (hs i).symm.trans
      ((congrArg (fun u : stdSimplex ℝ (Fin 4) => u i) hss).trans (hs' i))
    have := hD w
    have := hD w'
    have := toHyperboloid_zero_pos (v i)
    field_simp at h1 ⊢
    nlinarith
  have hone := stdSimplex.sum_eq_one w
  rw [Finset.sum_congr rfl fun i _ => hprop i, ← Finset.mul_sum, stdSimplex.sum_eq_one,
    mul_one] at hone
  ext i
  rw [hprop i, hone, one_mul]

/-- In the Klein coordinates the open interior of a straight tetrahedron with independent
vertices is an open Euclidean simplex. -/
theorem image_straightSimplex_interior :
    kleinMap '' (straightSimplex v '' {t | ∀ i, t i ≠ 0}) =
      openSimplex fun i => kleinMap (v i) := by
  ext x
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨s, hs, hsk⟩ := exists_affine_eq_kleinMap_straightSimplex v w
    refine ⟨s, fun k => ?_, hsk.symm⟩
    have h0 : 0 < ∑ j, w j * toHyperboloid (v j) 0 := by
      simpa [weightedSum] using (weightedSum_mem_futureCone v w).2
    rw [hs]
    have := (stdSimplex.zero_le w k).lt_of_ne (Ne.symm (hw k))
    have := toHyperboloid_zero_pos (v k)
    positivity
  · rintro ⟨s, hs, rfl⟩
    have hpos : ∀ i, 0 < s i / toHyperboloid (v i) 0 := fun i =>
      div_pos (hs i) (toHyperboloid_zero_pos _)
    set Z := ∑ i, s i / toHyperboloid (v i) 0 with hZ
    have hZ0 : 0 < Z := Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
    let w : stdSimplex ℝ (Fin 4) := ⟨fun i => s i / toHyperboloid (v i) 0 / Z,
      fun i => (div_pos (hpos i) hZ0).le, by rw [← Finset.sum_div, div_self hZ0.ne']⟩
    refine ⟨_, ⟨w, fun i => (div_pos (hpos i) hZ0).ne', rfl⟩, ?_⟩
    obtain ⟨s', hs', hsk'⟩ := exists_affine_eq_kleinMap_straightSimplex v w
    rw [hsk']
    congr 1
    ext i
    rw [hs']
    have hw : ∀ j, w j * toHyperboloid (v j) 0 = s j / Z := fun j => by
      show s j / toHyperboloid (v j) 0 / Z * _ = _
      field_simp [(toHyperboloid_zero_pos (v j)).ne']
    simp only [hw, ← Finset.sum_div, stdSimplex.sum_eq_one]
    field_simp

/-- The open interior of a straight tetrahedron with independent vertices is open. -/
theorem isOpen_straightSimplex_interior (hv : LinearIndependent ℝ fun i => toHyperboloid (v i)) :
    IsOpen (straightSimplex v '' {t | ∀ i, t i ≠ 0}) := by
  obtain ⟨b, hb⟩ := exists_basis_kleinMap hv
  rw [← isOpenEmbedding_kleinMap.injective.preimage_image (straightSimplex v '' {t | ∀ i, t i ≠ 0}),
    image_straightSimplex_interior]
  exact (isOpen_openSimplex _ b hb).preimage kleinMap.continuous

/-- The open interior of a straight tetrahedron with independent vertices is convex in the Klein
coordinates. -/
theorem convex_kleinMap_straightSimplex_interior
    (hv : LinearIndependent ℝ fun i => toHyperboloid (v i)) :
    Convex ℝ (kleinMap '' (straightSimplex v '' {t | ∀ i, t i ≠ 0})) := by
  obtain ⟨b, hb⟩ := exists_basis_kleinMap hv
  rw [image_straightSimplex_interior]
  exact convex_openSimplex _ b hb

end Tetrahedron

open Canon.UpperHalfSpace3 in
/-- The points whose hyperboloid points lie in a proper subspace form a null set. -/
theorem volume_preimage_submodule_eq_zero {P : Submodule ℝ (Fin 4 → ℝ)} (hP : P ≠ ⊤) :
    volume (toHyperboloid ⁻¹' (P : Set (Fin 4 → ℝ))) = 0 := by
  have hm : MeasurableSet (toHyperboloid ⁻¹' (P : Set (Fin 4 → ℝ))) :=
    (P.closed_of_finiteDimensional.preimage continuous_toHyperboloid).measurableSet
  obtain ⟨φ, hφ, hPφ⟩ := Submodule.exists_le_ker_of_lt_top P (lt_top_iff_ne_top.2 hP)
  set a : Fin 4 → ℝ := ![(φ (Pi.single 0 1) + φ (Pi.single 3 1)) / 2,
    (φ (Pi.single 0 1) - φ (Pi.single 3 1)) / 2, φ (Pi.single 1 1), φ (Pi.single 2 1)] with ha
  have hφa : ∀ Y, a ⬝ᵥ formLinear Y = φ Y := fun Y => by
    conv_rhs => rw [pi_eq_sum_univ' Y]
    simp [Fin.sum_univ_four, dotProduct, formLinear, ha]
    ring
  have ha0 : a ≠ 0 := fun h => hφ (LinearMap.ext fun Y => by
    rw [← hφa Y, h, zero_dotProduct, LinearMap.zero_apply])
  rw [← hyperbolicMeasure_image_toOther hm]
  refine measure_mono_null ?_ (measure_linear_eq_zero ha0)
  rintro _ ⟨p, hp, rfl⟩
  show a ⬝ᵥ lorentzPoint (toOther p) = 0
  rw [lorentzPoint_toOther, hφa]
  exact LinearMap.mem_ker.1 (hPφ hp)

variable {ι : Type*} [Fintype ι]

/-- The points of a straight simplex lie over the span of the vertices. -/
theorem toHyperboloid_straightSimplex_mem_span (v : ι → UpperHalfSpace) (w : stdSimplex ℝ ι)
    {s : Set ι} (hw : ∀ i ∉ s, w i = 0) :
    toHyperboloid (straightSimplex v w) ∈
      Submodule.span ℝ ((fun i => toHyperboloid (v i)) '' s) := by
  rw [straightSimplex_apply, straightPoint, toHyperboloid_rayPoint (weightedSum_mem_futureCone v w)]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
  by_cases hi : i ∈ s
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rw [hw i hi, zero_smul]
    exact Submodule.zero_mem _

/-- A face of a straight tetrahedron is null. -/
theorem volume_straightSimplex_face_eq_zero (v : Fin 4 → UpperHalfSpace) (i : Fin 4) :
    volume (straightSimplex v '' {t | t i = 0}) = 0 := by
  refine measure_mono_null ?_ (volume_preimage_submodule_eq_zero
    (P := Submodule.span ℝ ((fun j => toHyperboloid (v j)) '' {i}ᶜ)) fun htop => ?_)
  · rintro _ ⟨w, hw, rfl⟩
    exact toHyperboloid_straightSimplex_mem_span v w fun j hj => by
      rw [not_not.1 hj]
      exact hw
  · classical
    have h := finrank_span_finset_le_card (R := ℝ)
      (({i}ᶜ : Finset (Fin 4)).image fun j => toHyperboloid (v j))
    rw [Finset.coe_image, Finset.coe_compl, Finset.coe_singleton] at h
    change finrank ℝ ↥(Submodule.span ℝ ((fun j => toHyperboloid (v j)) '' {i}ᶜ)) ≤ _ at h
    rw [htop, finrank_top, finrank_fin_fun] at h
    have h' := h.trans Finset.card_image_le
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin] at h'
    omega

/-- A straight tetrahedron with dependent vertices is null. -/
theorem volume_range_straightSimplex_eq_zero {v : Fin 4 → UpperHalfSpace}
    (hv : ¬LinearIndependent ℝ fun i => toHyperboloid (v i)) :
    volume (range (straightSimplex v)) = 0 := by
  refine measure_mono_null ?_ (volume_preimage_submodule_eq_zero
    (P := Submodule.span ℝ (range fun i => toHyperboloid (v i))) fun htop => hv
      (linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge (by simp)))
  rintro _ ⟨w, rfl⟩
  rw [← image_univ]
  exact toHyperboloid_straightSimplex_mem_span v w fun i hi => absurd (mem_univ i) hi

end Manifold3.GromovThurston

end
