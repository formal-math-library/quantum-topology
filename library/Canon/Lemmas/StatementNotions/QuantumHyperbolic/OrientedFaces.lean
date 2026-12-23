/-
The signs of the two tetrahedra at a face of a D-triangulation.
-/
import Canon.QuantumHyperbolic.StateSum
import Canon.Lemmas.SpineCalculus.DTriangulation.LinkDegree
import Canon.Lemmas.SpineCalculus.QuasiRegular.OrientedGluing
import Canon.Lemmas.SpineCalculus.OrientationModel
import Canon.Lemmas.Manifold.LocalCycleAffine
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Lemmas.TopManifold.Closed

/-!
# The two sides of a face have opposite orientations

An orientation of a topological 3-manifold that agrees with the affine simplices of one handedness
at one point of a connected region carried injectively into the manifold agrees with them at all.
Applied to the two tetrahedra at a face of a D-triangulation, fitted together along it, this
relates their signs to the parity of the gluing read in the orders of the branching. No smooth
structure is used.

## Main results

* `StatementNotions.QuantumHyperbolic.hasSimplexClass_of_isPreconnected`: handedness is constant
  on a connected region.
* `StatementNotions.QuantumHyperbolic.isPositive_side_iff`: the signs of the two tetrahedra at a face.
-/

open Set Topology Filter Module AlgebraicTopology TuraevViro QuantumHyperbolic
open scoped Manifold
open SpineCalculus

noncomputable section

namespace StatementNotions.QuantumHyperbolic

variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- If the affine simplices of one handedness, read through an injective open map of a connected
region, have the classes of a locally consistent family at one point, they do at all. -/
theorem hasSimplexClass_of_isPreconnected
    (hchart : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), x ∈ e.source)
    {D : Set (EuclideanSpace ℝ (Fin 3))} {g : EuclideanSpace ℝ (Fin 3) → X}
    {hg : ContinuousOn g D} (hD : IsOpen D) (hconn : IsPreconnected D) (hinj : InjOn g D)
    (hopen : ∀ U ⊆ D, IsOpen U → IsOpen (g '' U))
    (ω : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3))
    {μ : ∀ x : X, homologyAlong ℤ ({x} : Set X) 3}
    (hμ : IsLocallyConsistent ℤ 3 μ) {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ D) (hq : q ∈ D)
    (h : HasSimplexClass hg (g p) ω (μ (g p))) : HasSimplexClass hg (g q) ω (μ (g q)) := by
  refine (hconn.induction₂' (fun a b => HasSimplexClass hg (g a) ω (μ (g a)) →
    HasSimplexClass hg (g b) ω (μ (g b))) (fun r hr => ?_)
    (fun _ _ _ _ _ _ hab hbc ha => hbc (hab ha)) hp hq) h
  obtain ⟨κ, -, hκ⟩ := exists_hasSimplexClass (hg := hg) finrank_euclideanSpace_fin (by norm_num)
    hD hinj hopen hr ω
  obtain ⟨U, hU, hrU, ζ, hζ⟩ := hκ.exists_nhds hinj hopen
  obtain ⟨V, hV, hrV, w, hw⟩ := hμ (g r)
  obtain ⟨e, he⟩ := hchart (g r)
  have hev := homologyAlong.eventually_restrict_eq_iff ℤ e he (hU.mem_nhds hrU)
    (hV.mem_nhds hrV) ζ w
  have hiff : ∀ y (hyU : y ∈ U) (hyV : y ∈ V), HasSimplexClass hg y ω (μ y) ↔
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 hyU) 3).hom ζ =
        (homologyAlong.restrict ℤ (singleton_subset_iff.2 hyV) 3).hom w := fun y hyU hyV => by
    rw [hw y hyV]
    exact ⟨fun h => (hζ y hyU).unique h hD hinj, fun h => h ▸ hζ y hyU⟩
  refine nhdsWithin_le_nhds ?_
  have hc : ContinuousAt g r := hg.continuousAt (hD.mem_nhds hr)
  filter_upwards [hc.eventually hev, hc.preimage_mem_nhds (hU.mem_nhds hrU),
    hc.preimage_mem_nhds (hV.mem_nhds hrV)] with y hy hyU hyV
  rw [hiff _ hyU hyV, hiff _ hrU hrV, hy hyU hyV]
  exact ⟨id, id⟩

/-- An affine change of coordinates carries affine simplices to affine simplices. -/
theorem affineChange_affine (W : Matrix (Fin 4) (Fin 4) ℤ) (a : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (x : stdSimplex ℝ (Fin 4)) :
    affineChange W (SingularSimplex.affine a x) =
      SingularSimplex.affine (fun k => affineChange W (a k)) x := by
  simp only [SingularSimplex.affine_apply, affineChange, map_sum, map_smul, smul_add,
    Finset.sum_add_distrib, ← Finset.sum_smul, stdSimplex.sum_eq_one, one_smul]

/-- The coordinates after two reflections in the same face. -/
theorem reflectCoords_fold (j : Fin 4) (y : EuclideanSpace ℝ (Fin 3)) (l : Fin 4) :
    reflectCoords j (affineChange (foldMatrix j 1) y) l = positionCoords y l := by
  have h : ∀ i, positionCoords (affineChange (foldMatrix j 1) y) i = reflectCoords j y i :=
    fun i => positionCoords_fold j 1 y i
  simp only [reflectCoords, h]
  fin_cases j <;> fin_cases l <;> simp +decide

/-- The barycentric coordinates on an affine simplex are averages of those of its vertices. -/
theorem positionCoords_affine (a : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (x : stdSimplex ℝ (Fin 4)) (l : Fin 4) :
    positionCoords (SingularSimplex.affine a x) l = ∑ k, x k * positionCoords (a k) l := by
  cases l using Fin.cases with
  | succ i => simp [SingularSimplex.affine_apply]
  | zero =>
    have hx := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_four] at hx
    simp [positionCoords, SingularSimplex.affine_apply, Fin.sum_univ_four, Fin.sum_univ_three]
    linear_combination -hx

/-- The corners of the simplex of half the size around the barycentre. -/
def innerCorner (k : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => 1 / 8 + if k = i.succ then 1 / 2 else 0

/-- The coordinates of the inner simplex. -/
theorem positionCoords_inner (x : stdSimplex ℝ (Fin 4)) (l : Fin 4) :
    positionCoords (SingularSimplex.affine innerCorner x) l = 1 / 8 + x l / 2 := by
  have h : ∀ k l, positionCoords (innerCorner k) l = 1 / 8 + if k = l then 1 / 2 else 0 := by
    intro k l
    cases l using Fin.cases with
    | succ i => simp [innerCorner]
    | zero =>
      fin_cases k <;> simp +decide [positionCoords, innerCorner, Fin.sum_univ_three] <;> norm_num
  simp only [positionCoords_affine, h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    stdSimplex.sum_eq_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- The frame of the inner simplex is positive. -/
theorem exists_basis_innerCorner : ∃ w : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
    (∀ i, w i = innerCorner i.succ - innerCorner 0) ∧
      w.orientation = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
  refine ⟨(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
    (LinearEquiv.smulOfNeZero ℝ _ (1 / 2 : ℝ) (by norm_num)), fun i => ?_, ?_⟩
  · ext j
    simp [innerCorner, Fin.succ_ne_zero, eq_comm (a := (0 : Fin 4)), eq_comm]
  · rw [Basis.orientation_map, _root_.Orientation.map_eq_iff_det_pos _ _ (by simp),
      show (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 3)) (1 / 2 : ℝ)
          (by norm_num)).toLinearMap = (1 / 2 : ℝ) • LinearMap.id from LinearMap.ext fun v => rfl,
      LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity

omit [T2Space X] in
/-- A tetrahedron and its half around the barycentre are homologous away from the image of the
barycentre. -/
theorem homologousRel_inner {T : GluedTetrahedra X} (hT : T.IsQuasiRegular) (t : T.Tet)
    (π : Equiv.Perm (Fin 4)) {σ τ : C(stdSimplex ℝ (Fin 4), X)}
    (hσ : ∀ x, σ x = T.tetrahedronMap t (simplexPoint hT t (stdSimplex.map π x)))
    (hτ : ∀ x, τ x = tetPoint hT t π (SingularSimplex.affine innerCorner x)) :
    HomologousRel ({σ stdSimplex.barycenter}ᶜ : Set X)
      (Finsupp.single (SingularSimplex.ofMap σ) (1 : ℤ))
      (Finsupp.single (SingularSimplex.ofMap τ) 1) := by
  have hb : ∀ l, (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 l = 1 / 4 := fun l => by
    simp [stdSimplex.barycenter]
  have hmap : ∀ (x : stdSimplex ℝ (Fin 4)) b, stdSimplex.map π x b = x (π.symm b) := fun x b => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single (π.symm b)] <;>
      simp +contextual [Equiv.eq_symm_apply]
  -- the segment towards the barycentre
  let z : C(stdSimplex ℝ (Fin 4) × unitInterval, stdSimplex ℝ (Fin 4)) :=
    ⟨fun p => ⟨fun b => (1 - (p.2 : ℝ) / 2) * p.1.1 b + (p.2 : ℝ) / 8,
      fun b => add_nonneg (mul_nonneg (by linarith [p.2.2.2]) (p.1.2.1 b))
        (by linarith [p.2.2.1]),
      by rw [Finset.sum_add_distrib, ← Finset.mul_sum, p.1.2.2]; simp; ring⟩,
    Continuous.subtype_mk (continuous_pi fun b => by
      have h1 : Continuous fun p : stdSimplex ℝ (Fin 4) × unitInterval => p.1.1 b :=
        (continuous_apply b).comp (continuous_subtype_val.comp continuous_fst)
      have h2 : Continuous fun p : stdSimplex ℝ (Fin 4) × unitInterval => (p.2 : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      fun_prop) _⟩
  refine Manifold.homologousRel_single_ofMap_of_homotopy ({σ stdSimplex.barycenter}ᶜ : Set X)
    (σ.comp z) (fun x ⟨i, hi⟩ u h => ?_) (fun x => congrArg σ (Subtype.ext (funext fun b => ?_)))
    fun x => ?_
  · rw [mem_singleton_iff, ContinuousMap.comp_apply, hσ, hσ] at h
    have e := congrArg (fun w : TuraevViro.truncatedTetrahedron (T.ideal t) =>
      (w : Fin 4 → ℝ) (π i)) (hT.2 t h)
    change stdSimplex.map π (z (x, u)) (π i) = stdSimplex.map π stdSimplex.barycenter (π i) at e
    rw [hmap, hmap, Equiv.symm_apply_apply] at e
    change (1 - (u : ℝ) / 2) * x.1 i + (u : ℝ) / 8 =
      (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 i at e
    rw [hb, show x.1 i = 0 from hi] at e
    linarith [u.2.2]
  · simp [z]
  · rw [hτ, ContinuousMap.comp_apply, hσ, tetPoint_eq hT t fun l => by
      rw [positionCoords_inner]; have := stdSimplex.zero_le x l; positivity]
    refine congrArg (T.tetrahedronMap t) (Subtype.ext (funext fun b => ?_))
    change tetCoords π (SingularSimplex.affine innerCorner x) b = stdSimplex.map π (z (x, 1)) b
    rw [hmap]
    show tetCoords π (SingularSimplex.affine innerCorner x) b =
      (1 - ((1 : unitInterval) : ℝ) / 2) * x.1 (π.symm b) + ((1 : unitInterval) : ℝ) / 8
    simp only [tetCoords, Function.comp_apply, positionCoords_inner, Set.Icc.coe_one]
    change 1 / 8 + x.1 (π.symm b) / 2 = _
    ring

variable {L : Set X} {x₀ : X} {ρ : FundamentalGroup X x₀ →* PSL2}

/-- **The two tetrahedra at a face.** The gluing, read in the orders of the branching, is odd
exactly if the two tetrahedra have one sign. -/
theorem isPositive_side_iff (hW : TopManifold.IsClosedManifold 3 X) (T : DTriangulation X L ρ)
    (μ : TopManifold.ROrientation ℤ 3 X) (f : T.tri.Face) :
    (IsPositive T μ (T.tri.side (f, false)).1 ↔ IsPositive T μ (T.tri.side (f, true)).1) ↔
      Equiv.Perm.sign (T.rank (T.tri.side (f, true)).1 * T.tri.perm f *
        (T.rank (T.tri.side (f, false)).1)⁻¹) = -1 := by
  have hT := T.toDecoratedTriangulation.isQuasiRegular
  set s := T.tri.side (f, false)
  set u := (T.tri.side (f, true)).1
  set π := (T.rank s.1).symm
  set π' := (T.rank u).symm
  set j := π.symm s.2
  set ρf := π'.symm * sideGluing T.tri s * π
  have hρf : ρf = T.rank u * T.tri.perm f * (T.rank s.1)⁻¹ := by
    simp [ρf, π, π', s, Equiv.Perm.inv_def]
  rw [← hρf]
  clear hρf
  set g := foldedMap hT s π π'
  set D := doubleRegion j
  have hu : (otherSide T.tri s).1 = u := by simp [s, u]
  have hD : IsOpen D := isOpen_doubleRegion j
  have hg : ContinuousOn g D := continuousOn_foldedMap hT s π π'
  have hinj : InjOn g D := injOn_foldedMap hT s π π'
  have hM : TopManifold.IsTopologicalManifold 3 X :=
    (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hW).1
  have hopen : ∀ U ⊆ D, IsOpen U → IsOpen (g '' U) := fun U hU hUo =>
    (TopManifold.isOpen_image_and_exists_chart_of_injOn hM hUo (hg.mono hU) (hinj.mono hU)).1
  set m : ∀ x : X, homologyAlong ℤ ({x} : Set X) 3 := fun x => (μ.toFun x).val
  have hm : IsLocallyConsistent ℤ 3 m := fun x => by
    obtain ⟨U, hU, hxU, z, -, hz⟩ := μ.locally_consistent x
    exact ⟨U, hU, hxU, z, hz⟩
  have hgen : ∀ x (κ : homologyAlong ℤ ({x} : Set X) 3), Submodule.span ℤ {κ} = ⊤ →
      (κ = m x ∨ κ = -m x) ∧ -m x ≠ m x := fun x κ hκ => by
    obtain ⟨e, he⟩ := hW.exists_chart x
    obtain ⟨μ₀, hμ₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e he
      finrank_euclideanSpace_fin
    have hmb := (span_singleton_eq_top_iff_bijective_smul hμ₀ (m x)).1 (μ.toFun x).span_eq_top
    refine ⟨?_, neg_ne_self_of_bijective_smul hmb (by norm_num)⟩
    obtain ⟨c, hc⟩ := (span_singleton_eq_top_iff_exists_units_smul hmb κ).1 hκ
    rcases Int.units_eq_one_or c with rfl | rfl
    · exact Or.inl (hc.trans ((int_smul_eq_zsmul _ _ _).trans (one_zsmul _)))
    · exact Or.inr (hc.trans ((int_smul_eq_zsmul _ _ _).trans (neg_one_zsmul _)))
  have hhalf : ∀ x l, 0 < positionCoords (SingularSimplex.affine innerCorner x) l := fun x l => by
    rw [positionCoords_inner]
    have := stdSimplex.zero_le x l
    positivity
  have hbar : ∀ k, 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)) k := fun k => by
    show 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 k
    simp [stdSimplex.barycenter]
  -- a simplex of the region over the half of a tetrahedron has the class of the tetrahedron
  have key : ∀ (t : T.tri.Tet) (a : Fin 4 → EuclideanSpace ℝ (Fin 3))
      (w : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))),
      (∀ i, w i = a i.succ - a 0) → ∀ ha : ∀ x, SingularSimplex.affine a x ∈ D,
      (∀ x, g (SingularSimplex.affine a x) =
        tetPoint hT t (T.rank t).symm (SingularSimplex.affine innerCorner x)) →
      (IsPositive T μ t ↔ HasSimplexClass hg (g (SingularSimplex.affine a stdSimplex.barycenter))
        w.orientation (m (g (SingularSimplex.affine a stdSimplex.barycenter)))) := by
    intro t a w hw ha hga
    let τ : C(stdSimplex ℝ (Fin 4), X) := ⟨fun x => g (SingularSimplex.affine a x),
      hg.comp_continuous (SingularSimplex.affine a).continuous ha⟩
    have hpt : T.simplex t stdSimplex.barycenter =
        g (SingularSimplex.affine a stdSimplex.barycenter) := by
      rw [hga, tetPoint_eq hT t fun l => (hhalf _ l).le]
      refine congrArg (T.tri.tetrahedronMap t) (Subtype.ext (funext fun b => ?_))
      show stdSimplex.map (T.rank t).symm stdSimplex.barycenter b =
        tetCoords (T.rank t).symm (SingularSimplex.affine innerCorner stdSimplex.barycenter) b
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
        Finset.sum_eq_single (T.rank t b)] <;>
        simp +contextual [tetCoords, positionCoords_inner, stdSimplex.barycenter,
          Equiv.symm_apply_eq]
      show (4⁻¹ : ℝ) = 8⁻¹ + 4⁻¹ / 2
      norm_num
    have hhom := homologousRel_inner hT t (T.rank t).symm (σ := T.simplex t) (τ := τ)
      (fun _ => rfl) hga
    have hbd : singularChainBoundary X 3 (Finsupp.single (affineSimplexOn hg a ha) (1 : ℤ)) ∈
        singularChainsIn X ({T.simplex t stdSimplex.barycenter}ᶜ : Set X) (3 - 1) :=
      singularChainBoundary_single_affineSimplexOn_mem_compl hinj a ha w hw 1
        (singleton_subset_iff.2 ⟨_, affine_mem_openSimplex a hbar, hpt.symm⟩)
    have hcl : relativeHomology.ofSimplex ℤ (univ : Set X)
        ({T.simplex t stdSimplex.barycenter}ᶜ : Set X) (subset_univ _) 3 (T.simplex t) =
      relChainClass ({T.simplex t stdSimplex.barycenter}ᶜ : Set X) 3
        (Finsupp.single (affineSimplexOn hg a ha) 1) :=
      (ofSimplex_univ_eq_relChainClass _ _ _).trans
        (relChainClass_eq_of_homologousRel hbd hhom.symm).symm
    rw [IsPositive, hcl]
    refine (?_ : ∀ z, z = g (SingularSimplex.affine a stdSimplex.barycenter) →
      (relChainClass ({z}ᶜ : Set X) 3 (Finsupp.single (affineSimplexOn hg a ha) 1) = m z ↔ _))
      _ hpt
    rintro _ rfl
    exact ⟨fun h => ⟨a, ha, _, w, hbar, rfl, hw, rfl, h⟩,
      fun h => h.relChainClass_eq hD hinj a ha _ hbar rfl w hw rfl⟩
  obtain ⟨w, hw, hω⟩ := exists_basis_innerCorner
  -- the first tetrahedron
  have ha : ∀ x, SingularSimplex.affine innerCorner x ∈ D := fun x l hl => by
    refine ⟨hhalf x l, ?_⟩
    simp only [reflectCoords, if_neg hl]
    have := hhalf x l
    have := hhalf x j
    split_ifs <;> linarith
  have h1 := key s.1 innerCorner w hw ha fun x => if_pos (hhalf x _).le
  -- the second, before the fold
  let a' : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun k =>
    affineChange (foldMatrix j 1) (affineChange (renumberMatrix ρf.symm) (innerCorner k))
  have haff : ∀ x, SingularSimplex.affine a' x = affineChange (foldMatrix j 1)
      (affineChange (renumberMatrix ρf.symm) (SingularSimplex.affine innerCorner x)) := fun x => by
    rw [affineChange_affine (renumberMatrix ρf.symm), affineChange_affine (foldMatrix j 1)]
  have hz : ∀ x l, 0 < positionCoords
      (affineChange (renumberMatrix ρf.symm) (SingularSimplex.affine innerCorner x)) l :=
    fun x l => by
      rw [positionCoords_renumber]
      exact hhalf x _
  have hcoord : ∀ x l, positionCoords (SingularSimplex.affine a' x) l = reflectCoords j
      (affineChange (renumberMatrix ρf.symm) (SingularSimplex.affine innerCorner x)) l :=
    fun x l => by rw [haff, positionCoords_fold]; rfl
  have hj : ∀ x, positionCoords (SingularSimplex.affine a' x) j < 0 := fun x => by
    simpa [hcoord, reflectCoords] using hz x j
  have ha' : ∀ x, SingularSimplex.affine a' x ∈ D := fun x l hl => by
    refine ⟨?_, by rw [haff, reflectCoords_fold]; exact hz x l⟩
    rw [hcoord]
    simp only [reflectCoords, if_neg hl]
    have := hz x l
    have := hz x j
    split_ifs <;> linarith
  have hga' : ∀ x, g (SingularSimplex.affine a' x) =
      tetPoint hT u π' (SingularSimplex.affine innerCorner x) := fun x => by
    have e : affineChange (foldMatrix j ρf) (SingularSimplex.affine a' x) =
        SingularSimplex.affine innerCorner x := positionCoords_injective (funext fun i => by
      rw [positionCoords_fold, haff, reflectCoords_fold, positionCoords_renumber]
      simp)
    exact (if_neg (not_le.2 (hj x))).trans (by rw [e, hu])
  let A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := LinearEquiv.ofIsUnitDet
    (f := changeLinear (foldMatrix j 1) ∘ₗ changeLinear (renumberMatrix ρf.symm))
    (v := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
    (v' := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) (by
      rw [LinearMap.det_toMatrix, LinearMap.det_comp, det_changeLinear, det_changeLinear,
        det_foldMatrix, det_renumberMatrix]
      rcases Int.units_eq_one_or (Equiv.Perm.sign ρf.symm) with e | e <;> simp [e])
  have hA : LinearMap.det A.toLinearMap = -((Equiv.Perm.sign ρf : ℤ) : ℝ) := by
    rw [show A.toLinearMap =
        changeLinear (foldMatrix j 1) ∘ₗ changeLinear (renumberMatrix ρf.symm) from
      LinearMap.ext fun v => rfl, LinearMap.det_comp, det_changeLinear, det_changeLinear,
      det_foldMatrix, det_renumberMatrix]
    simp
  have hw' : ∀ i, w.map A i = a' i.succ - a' 0 := fun i => by
    simp [a', A, hw, affineChange, map_sub]
  have h2 := key u a' (w.map A) hw' ha' hga'
  rw [Basis.orientation_map, hω] at h2
  rw [hω] at h1
  set p := SingularSimplex.affine innerCorner stdSimplex.barycenter
  set q := SingularSimplex.affine a' stdSimplex.barycenter
  set ω₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
  have hconn : IsPreconnected D := (convex_doubleRegion j).isPreconnected
  have hpq := hasSimplexClass_of_isPreconnected hW.exists_chart hD hconn hinj hopen (hg := hg)
  have hp : p ∈ D := ha _
  have hq : q ∈ D := ha' _
  rw [h1, h2]
  rcases Int.units_eq_one_or (Equiv.Perm.sign ρf) with e | e
  · -- opposite handedness
    have hneg : _root_.Orientation.map (Fin 3) A ω₀ = -ω₀ :=
      (_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp)).2 (by rw [hA, e]; norm_num)
    rw [hneg]
    refine iff_of_false (fun h => ?_) (by rw [e]; decide)
    obtain ⟨κ, hκgen, hκ⟩ := exists_hasSimplexClass (hg := hg) finrank_euclideanSpace_fin
      (by norm_num) hD hinj hopen hp ω₀
    obtain ⟨hor, hne⟩ := hgen (g p) κ hκgen
    rcases hor with rfl | rfl
    · have hq1 := hpq ω₀ hm hp hq hκ
      have hq2 := hq1.neg finrank_euclideanSpace_fin (by norm_num) hD hinj
      exact (hgen _ _ (μ.toFun (g q)).span_eq_top).2 (hq2.unique (h.1 hκ) hD hinj)
    · have hq1 := (hpq ω₀ hm.neg hp hq hκ).neg finrank_euclideanSpace_fin (by norm_num) hD hinj
      rw [neg_neg] at hq1
      exact hne (hκ.unique (h.2 hq1) hD hinj)
  · have hpos : _root_.Orientation.map (Fin 3) A ω₀ = ω₀ :=
      (_root_.Orientation.map_eq_iff_det_pos _ _ (by simp)).2 (by rw [hA, e]; norm_num)
    rw [hpos]
    exact iff_of_true ⟨hpq ω₀ hm hp hq, hpq ω₀ hm hq hp⟩ e

end StatementNotions.QuantumHyperbolic

end
