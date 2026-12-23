/-
Piecewise affine maps on polyhedra of finite complexes.
-/
import Canon.Lemmas.SimplicialComplex.SignSubdivision
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Affine

/-!
# Piecewise affine maps on polyhedra

A continuous map on the polyhedron of a finite complex which takes at every point the value of
one of finitely many affine maps is piecewise linear: after a subdivision on whose simplices
every difference of two of the affine coordinates keeps its sign, it is affine on each simplex.

## Main result

* `Geometry.SimplicialComplex.isPLMap_of_forall_exists_mem`
-/

open Set

noncomputable section

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {W : Type*}

/-- On a simplex where all differences of the affine coordinates keep their sign, a continuous
map that takes at every point one of the values of the affine maps agrees with one of them. -/
theorem eqOn_convexHull_of_sameSign {f : E → W → ℝ} {t : Finset E} (ht : t.Nonempty)
    (hf : ContinuousOn f (convexHull ℝ (t : Set E))) {A : Finset (E →ᵃ[ℝ] (W → ℝ))}
    (hA : ∀ x ∈ convexHull ℝ (t : Set E), ∃ g ∈ A, f x = g x)
    (hsign : ∀ a ∈ A, ∀ b ∈ A, ∀ w,
      (∀ v ∈ t, a v w ≤ b v w) ∨ ∀ v ∈ t, b v w ≤ a v w) :
    ∃ g ∈ A, EqOn f g (convexHull ℝ (t : Set E)) := by
  classical
  set S := convexHull ℝ (t : Set E) with hS
  set c := t.centroid ℝ id with hc
  have hwt : ∑ i ∈ t, t.centroidWeights ℝ i = 1 :=
    t.sum_centroidWeights_eq_one_of_nonempty ℝ ht
  have hcS : c ∈ S := by
    rw [hc, Finset.centroid_def, t.affineCombination_eq_linear_combination id _ hwt]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) hwt
      fun i hi => subset_convexHull ℝ _ hi
    rw [Finset.centroidWeights_apply]
    positivity
  obtain ⟨g, hg, hfc⟩ := hA c hcS
  refine ⟨g, hg, fun x hx => funext fun w => ?_⟩
  let z : ℝ → E := AffineMap.lineMap c x
  have hz : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ S := fun s hs =>
    (convex_convexHull ℝ _).lineMap_mem hcS hx hs
  -- the difference of two coordinates vanishes on the simplex or nowhere before the end
  have key : ∀ a ∈ A, (∀ y ∈ S, a y w = g y w) ∨ ∀ s ∈ Ico (0 : ℝ) 1, a (z s) w ≠ g (z s) w := by
    intro a ha
    let h : E →ᵃ[ℝ] ℝ := (LinearMap.proj w).toAffineMap.comp a -
      (LinearMap.proj w).toAffineMap.comp g
    have hval : ∀ y, h y = a y w - g y w := fun y => rfl
    by_cases hcw : a c w = g c w
    · left
      have hsum : ∑ v ∈ t, t.centroidWeights ℝ v * h v = 0 := by
        have e := Finset.map_affineCombination t id (t.centroidWeights ℝ) hwt h
        rw [← Finset.centroid_def, ← hc, hval, hcw, sub_self,
          t.affineCombination_eq_linear_combination _ _ hwt] at e
        simpa using e.symm
      have hv0 : ∀ v ∈ t, h v = 0 := by
        have hpos : 0 < (t.card : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast ht.card_pos)
        simp only [Finset.centroidWeights_apply, ← Finset.mul_sum, mul_eq_zero,
          hpos.ne', false_or] at hsum
        rcases hsign a ha g hg w with hle | hle
        · exact (Finset.sum_eq_zero_iff_of_nonpos fun v hv => by
            rw [hval]; linarith [hle v hv]).1 hsum
        · exact (Finset.sum_eq_zero_iff_of_nonneg fun v hv => by
            rw [hval]; linarith [hle v hv]).1 hsum
      intro y hy
      have hy0 : h y ∈ ({0} : Set ℝ) :=
        convexHull_min (fun v hv => by simpa using hv0 v hv)
          ((convex_singleton (0 : ℝ)).affine_preimage h) hy
      rw [mem_singleton_iff, hval] at hy0
      linarith
    · right
      intro s hs hEq
      have hzs : h (z s) = (1 - s) * h c + s * h x := by
        show h (AffineMap.lineMap c x s) = _
        rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
        simp only [smul_eq_mul]
      rw [hval, hval, hval, hEq, sub_self] at hzs
      have hxa : (a c w ≤ g c w ∧ a x w ≤ g x w) ∨ (g c w ≤ a c w ∧ g x w ≤ a x w) := by
        rcases hsign a ha g hg w with hle | hle
        · have hsub : S ⊆ h ⁻¹' Iic (0 : ℝ) := convexHull_min
            (fun v hv => by simp only [mem_preimage, mem_Iic, hval]; linarith [hle v hv])
            ((convex_Iic (0 : ℝ)).affine_preimage h)
          have h1 := hsub hcS; have h2 := hsub hx
          simp only [mem_preimage, mem_Iic, hval] at h1 h2
          exact Or.inl ⟨by linarith, by linarith⟩
        · have hsub : S ⊆ h ⁻¹' Ici (0 : ℝ) := convexHull_min
            (fun v hv => by simp only [mem_preimage, mem_Ici, hval]; linarith [hle v hv])
            ((convex_Ici (0 : ℝ)).affine_preimage h)
          have h1 := hsub hcS; have h2 := hsub hx
          simp only [mem_preimage, mem_Ici, hval] at h1 h2
          exact Or.inr ⟨by linarith, by linarith⟩
      rcases hxa with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases h1.lt_or_eq with h1 | h1
        · nlinarith [hs.1, hs.2]
        · exact hcw h1
      · rcases h1.lt_or_eq with h1 | h1
        · nlinarith [hs.1, hs.2]
        · exact hcw h1.symm
  have hzc : Continuous z := AffineMap.lineMap_continuous
  have hfz : ContinuousOn (fun s => f (z s) w) (Icc 0 1) :=
    (continuous_apply w).comp_continuousOn (hf.comp hzc.continuousOn hz)
  have haz : ∀ a : E →ᵃ[ℝ] (W → ℝ), Continuous fun s => a (z s) w := fun a =>
    have h' : Continuous ((LinearMap.proj w).toAffineMap.comp a : E →ᵃ[ℝ] ℝ) :=
      AffineMap.continuous_of_finiteDimensional _
    h'.comp hzc
  let U : (E →ᵃ[ℝ] (W → ℝ)) → Set ℝ := fun a => {s | s ∈ Icc (0 : ℝ) 1 ∧ f (z s) w = a (z s) w}
  have hU : ∀ a, IsClosed (U a) := fun a => by
    have := (hfz.sub (haz a).continuousOn).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0 : ℝ)))
    convert this using 1
    ext s
    simp [U, sub_eq_zero]
  let B := A.filter fun a => ¬∀ y ∈ S, a y w = g y w
  have hcover : Ico (0 : ℝ) 1 ⊆ U g ∪ ⋃ a ∈ B, U a := fun s hs => by
    obtain ⟨a, ha, has⟩ := hA (z s) (hz s (Ico_subset_Icc_self hs))
    by_cases haB : ∀ y ∈ S, a y w = g y w
    · exact Or.inl ⟨Ico_subset_Icc_self hs, by rw [has, haB _ (hz s (Ico_subset_Icc_self hs))]⟩
    · exact Or.inr (mem_biUnion (Finset.mem_filter.2 ⟨ha, haB⟩)
        ⟨Ico_subset_Icc_self hs, congrFun has w⟩)
  have hdisj : Ico (0 : ℝ) 1 ∩ (U g ∩ ⋃ a ∈ B, U a) = ∅ := by
    refine eq_empty_of_forall_notMem fun s ⟨hs, hsg, hsB⟩ => ?_
    obtain ⟨a, ha, hsa⟩ := mem_iUnion₂.1 hsB
    obtain ⟨ha, haB⟩ := Finset.mem_filter.1 ha
    exact ((key a ha).resolve_left haB) s hs (hsa.2.symm.trans hsg.2)
  have hsub : Ico (0 : ℝ) 1 ⊆ U g := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_Ico _ _ (hU g)
      (B.finite_toSet.isClosed_biUnion fun a _ => hU a) hcover hdisj).resolve_right fun h => ?_
    refine eq_empty_iff_forall_notMem.1 hdisj 0 ⟨⟨le_rfl, zero_lt_one⟩, ⟨?_, ?_⟩,
      h ⟨le_rfl, zero_lt_one⟩⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · simp [z, hfc]
  have h1 : (1 : ℝ) ∈ U g := by
    have := closure_minimal hsub (hU g)
    rw [closure_Ico zero_ne_one] at this
    exact this ⟨zero_le_one, le_rfl⟩
  simpa [z] using h1.2

/-- A continuous map on the polyhedron of a finite complex with values in a space of functions
on a finite type, which takes at every point the value of one of finitely many affine maps, is
piecewise linear. -/
theorem isPLMap_of_forall_exists_mem [Fintype W] {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {f : E → W → ℝ} (hf : ContinuousOn f K.space) {A : Finset (E →ᵃ[ℝ] (W → ℝ))}
    (hA : ∀ x ∈ K.space, ∃ g ∈ A, f x = g x) : K.IsPLMap fun x => f x := by
  classical
  let H : Finset (E →ᵃ[ℝ] ℝ) := (A ×ˢ A ×ˢ (Finset.univ : Finset W)).image fun p =>
    (LinearMap.proj p.2.2).toAffineMap.comp p.1 - (LinearMap.proj p.2.2).toAffineMap.comp p.2.1
  obtain ⟨T, hT, hTK, -, hsign⟩ := exists_subdivision_sign_of_finite K hK H.finite_toSet
  refine ⟨hK, T, hT, hTK, fun t ht => ?_⟩
  have hsub : convexHull ℝ (t : Set E) ⊆ K.space := hTK ▸ T.convexHull_subset_space ht
  obtain ⟨g, -, hg⟩ := eqOn_convexHull_of_sameSign (T.nonempty_of_mem_faces ht) (hf.mono hsub)
    (fun x hx => hA x (hsub hx)) fun a ha b hb w => by
      refine (hsign t ht _ (Finset.mem_image.2 ⟨(a, b, w), Finset.mem_product.2
        ⟨ha, Finset.mem_product.2 ⟨hb, Finset.mem_univ w⟩⟩, rfl⟩)).elim (fun h => Or.inr fun v hv => ?_)
        fun h => Or.inl fun v hv => ?_
      all_goals simpa using h v (subset_convexHull ℝ _ hv)
  exact ⟨g, fun x hx => hg hx⟩

end Geometry.SimplicialComplex
