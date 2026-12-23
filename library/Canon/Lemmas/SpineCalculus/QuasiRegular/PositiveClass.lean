/-
Positive numberings and the local classes of the tetrahedra.
-/
import Canon.Lemmas.SpineCalculus.OrientationModel
import Canon.Lemmas.SpineCalculus.QuasiRegular.Numberings
import Canon.Lemmas.Manifold.LocalSignCycle
import Canon.Lemmas.Manifold.LocalCycleAffine

/-!
# Positive numberings and local classes

A numbering of a tetrahedron of a quasi-regular triangulation is positive exactly when the
singular simplex with the vertices in this order has the class of the orientation at its
barycentre: shrunk towards the barycentre it is an affine simplex with a positive frame read
through the chart of the numbering.

## Main results

* `SpineCalculus.hasLocalSign_one_iff_relChainClass`: one tetrahedron.
-/

open TuraevViro Module AlgebraicTopology Set
open scoped Manifold Topology

noncomputable section

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M}
  {ν : TopManifold.ROrientation ℤ 3 M} {T : GluedTetrahedra M}

/-- The corners of the simplex of half the size around the barycentre. -/
private def halfCorner (k : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => 1 / 8 + if k = i.succ then 1 / 2 else 0

/-- The barycentric coordinates of the shrunk simplex. -/
private theorem positionCoords_affine_halfCorner (x : stdSimplex ℝ (Fin 4)) (l : Fin 4) :
    positionCoords (SingularSimplex.affine halfCorner x) l = 1 / 8 + x l / 2 := by
  have h : ∀ i : Fin 3, SingularSimplex.affine halfCorner x i = 1 / 8 + x i.succ / 2 := fun i => by
    have hs := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_four] at hs
    rw [SingularSimplex.affine_apply]
    fin_cases i <;> simp [Fin.sum_univ_four, halfCorner] <;> linarith
  cases l using Fin.cases with
  | zero =>
    have hs := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_four] at hs
    simp [positionCoords, Fin.sum_univ_three, h]
    linarith
  | succ i => simpa using h i

/-- **One tetrahedron.** The chart of a numbering has local sign one at the barycentre exactly
when the simplex in this order has the class of the orientation. -/
theorem hasLocalSign_one_iff_relChainClass
    (ho : ∀ x : M, -(ν.toFun x).val ≠ (ν.toFun x).val ∧ ∀ z : singularChain M 3,
      Manifold.IsLocalCycleAt o z x → relChainClass ({x}ᶜ : Set M) 3 z = (ν.toFun x).val)
    (hT : T.IsQuasiRegular) (t : T.Tet) (π : Equiv.Perm (Fin 4))
    {σ : C(stdSimplex ℝ (Fin 4), M)}
    (hσ : ∀ x, σ x = T.tetrahedronMap t (simplexPoint hT t (stdSimplex.map π x))) :
    o.HasLocalSign (tetPoint hT t π) barycentre 1 ↔
      relChainClass ({σ stdSimplex.barycenter}ᶜ : Set M) 3
          (Finsupp.single (SingularSimplex.ofMap σ) 1) =
        (ν.toFun (σ stdSimplex.barycenter)).val := by
  set D := {y : EuclideanSpace ℝ (Fin 3) | ∀ l, 0 < positionCoords y l}
  have hmap : ∀ (x : stdSimplex ℝ (Fin 4)) a, stdSimplex.map π x a = x (π.symm a) := fun x a => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    rw [Finset.sum_eq_single (π.symm a)] <;> simp +contextual [Equiv.eq_symm_apply]
  have hbar : ∀ l, (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)) l = 1 / 4 := fun l => by
    show (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 l = 1 / 4
    simp [stdSimplex.barycenter]
  have hf : ContinuousOn (tetPoint hT t π) D :=
    (continuousOn_tetPoint hT t π).mono fun y hy l => (hy l).le
  have hi : InjOn (tetPoint hT t π) D := (injOn_tetPoint hT t π).mono fun y hy l => (hy l).le
  have ha : ∀ x, SingularSimplex.affine halfCorner x ∈ D := fun x l => by
    rw [positionCoords_affine_halfCorner]
    have := stdSimplex.zero_le x l
    positivity
  have hat : SingularSimplex.affine halfCorner stdSimplex.barycenter = barycentre :=
    positionCoords_injective (funext fun l => by
      rw [positionCoords_affine_halfCorner, hbar, positionCoords_barycentre]; norm_num)
  let τ : C(stdSimplex ℝ (Fin 4), M) :=
    ⟨fun x => tetPoint hT t π (SingularSimplex.affine halfCorner x),
    hf.comp_continuous (SingularSimplex.affine halfCorner).continuous ha⟩
  have hτσ : τ stdSimplex.barycenter = σ stdSimplex.barycenter := by
    rw [hσ]
    show tetPoint hT t π (SingularSimplex.affine halfCorner stdSimplex.barycenter) = _
    rw [hat, tetPoint_eq hT t (fun l => by norm_num [positionCoords_barycentre])]
    refine congrArg _ (Subtype.ext (funext fun a => ?_))
    show tetCoords π barycentre a = stdSimplex.map π stdSimplex.barycenter a
    rw [hmap, hbar]
    simp [tetCoords]
  set x₀ := σ stdSimplex.barycenter
  -- the straight deformation of the simplex to the shrunk one
  let z : stdSimplex ℝ (Fin 4) × unitInterval → stdSimplex ℝ (Fin 4) := fun p =>
    ⟨fun a => (1 - (p.2 : ℝ) / 2) * p.1 (π.symm a) + (p.2 : ℝ) / 8,
      fun a => by
        have := stdSimplex.zero_le p.1 (π.symm a)
        have := p.2.2.1
        have : (0 : ℝ) ≤ 1 - (p.2 : ℝ) / 2 := by linarith [p.2.2.2]
        positivity,
      by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp π.symm p.1,
          stdSimplex.sum_eq_one]
        simp
        ring⟩
  have hz : Continuous z := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    have h1 : Continuous fun p : stdSimplex ℝ (Fin 4) × unitInterval => p.1 (π.symm a) :=
      (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
    fun_prop
  let K : C(stdSimplex ℝ (Fin 4) × unitInterval, M) :=
    ⟨fun p => T.tetrahedronMap t (simplexPoint hT t (z p)),
      T.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp
        ((continuous_subtype_val.comp hz).subtype_mk _)))⟩
  have hhom : HomologousRel ({x₀}ᶜ : Set M) (Finsupp.single (SingularSimplex.ofMap σ) (1 : ℤ))
      (Finsupp.single (SingularSimplex.ofMap τ) 1) := by
    refine Manifold.homologousRel_single_ofMap_of_homotopy ({x₀}ᶜ : Set M) K
      (fun x ⟨i, hxi⟩ u h => ?_) (fun x => ?_)
      fun x => ?_
    · simp only [x₀, hσ, mem_singleton_iff] at h
      have e := congrArg (fun w : TuraevViro.truncatedTetrahedron (T.ideal t) =>
        (w : Fin 4 → ℝ) (π i)) (hT.2 t h)
      have e' : (1 - (u : ℝ) / 2) * x (π.symm (π i)) + (u : ℝ) / 8 =
          stdSimplex.map π stdSimplex.barycenter (π i) := e
      rw [hmap, hbar, Equiv.symm_apply_apply, hxi] at e'
      linarith [u.2.2]
    · rw [hσ]
      refine congrArg (T.tetrahedronMap t) (Subtype.ext (funext fun a => ?_))
      show stdSimplex.map π x a = (1 - ((0 : unitInterval) : ℝ) / 2) * x (π.symm a) +
        ((0 : unitInterval) : ℝ) / 8
      simp [hmap]
    · show tetPoint hT t π (SingularSimplex.affine halfCorner x) = _
      rw [tetPoint_eq hT t (fun l => (ha x l).le)]
      refine congrArg (T.tetrahedronMap t) (Subtype.ext (funext fun a => ?_))
      show tetCoords π (SingularSimplex.affine halfCorner x) a =
        (1 - ((1 : unitInterval) : ℝ) / 2) * x (π.symm a) + ((1 : unitInterval) : ℝ) / 8
      simp [tetCoords, positionCoords_affine_halfCorner]
      ring
  have hw : ∀ i : Fin 3, ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
      (LinearEquiv.smulOfNeZero ℝ _ (1 / 2 : ℝ) (by norm_num))) i =
        halfCorner i.succ - halfCorner 0 := fun i => by
    ext j
    simp [halfCorner, Fin.succ_ne_zero, eq_comm (a := (0 : Fin 4)), eq_comm]
  have hω : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
      (LinearEquiv.smulOfNeZero ℝ _ (1 / 2 : ℝ) (by norm_num))).orientation =
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
    rw [Basis.orientation_map, _root_.Orientation.map_eq_iff_det_pos _ _
      (by simp)]
    rw [show (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 3)) (1 / 2 : ℝ)
        (by norm_num)).toLinearMap =
      (1 / 2 : ℝ) • LinearMap.id from LinearMap.ext fun v => rfl, LinearMap.det_smul,
      LinearMap.det_id, mul_one]
    positivity
  have hx₀ : ({x₀} : Set M) ⊆ tetPoint hT t π '' openSimplex halfCorner := by
    rw [singleton_subset_iff]
    exact ⟨_, affine_mem_openSimplex halfCorner (fun k => by rw [hbar]; norm_num), hτσ⟩
  have hbd : singularChainBoundary M 3 (Finsupp.single (SingularSimplex.ofMap τ) (1 : ℤ)) ∈
      singularChainsIn M ({x₀}ᶜ : Set M) (3 - 1) :=
    singularChainBoundary_single_affineSimplexOn_mem_compl (hg := hf) hi halfCorner ha _ hw 1 hx₀
  obtain ⟨s, hs⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num) o isOpen_openSimplex
    hf hi barycentre_mem
  have hcyc := hs.isLocalCycleAt isOpen_openSimplex hf hi halfCorner ha stdSimplex.barycenter
    (fun k => by rw [hbar]; norm_num) hat _ hw hω
  have hst : Finsupp.single (SingularSimplex.ofMap τ) s =
      s • Finsupp.single (SingularSimplex.ofMap τ) (1 : ℤ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hν := (ho x₀).2 _ (by rw [← hτσ]; exact hat ▸ hcyc)
  rw [affineSimplexOn, show (⟨fun x => tetPoint hT t π (SingularSimplex.affine halfCorner x), _⟩ :
    C(stdSimplex ℝ (Fin 4), M)) = τ from rfl, hst, relChainClass_zsmul hbd,
    relChainClass_eq_of_homologousRel hbd hhom.symm] at hν
  rcases hs.eq_one_or_neg_one with rfl | rfl
  · exact iff_of_true hs (by rwa [one_zsmul] at hν)
  · refine iff_of_false (fun h1 => ?_) fun h1 => ?_
    · exact absurd (h1.unique isOpen_openSimplex hf hi barycentre_mem hs) (by norm_num)
    · rw [h1, neg_one_zsmul] at hν
      exact (ho x₀).1 hν

end SpineCalculus

end
