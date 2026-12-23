import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.LocalClass
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Cycle
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ManifoldTop
import Canon.Other.Proofs.TQFT.FiniteGauge.Action
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Local orientation classes of three-manifolds are of infinite order

On the flat three-torus the cup product of the three coordinate classes takes the value of a
given element on the fundamental cycle, so some, and hence every, straight tetrahedron has no
non-zero multiple that is null away from an inner point.
-/

noncomputable section

open Module Set
open scoped Manifold Topology

namespace Canon

open FiniteGauge FiniteGauge.TorusCover

namespace FlatTorus

/-- The cup product of the three coordinate classes, with values multiples of `z`. -/
def volumeCochain (z : Additive Circle) : CircleCochain (Lattice 3) 3 :=
  fun g ↦ ((g 0).toAdd 0 * (g 1).toAdd 1 * (g 2).toAdd 2) • z

theorem isCircleCocycle_volumeCochain (z : Additive Circle) :
    IsCircleCocycle (volumeCochain z) := by
  rw [IsCircleCocycle]
  funext g
  simp [inhomogeneousCochains.d_hom_apply, volumeCochain, Fin.sum_univ_succ, Fin.contractNth,
    circleCoefficients]
  show _ = (0 : Additive Circle)
  module

theorem pullbackEval_kuhnChain (z : Additive Circle) :
    (bundle 3).pullbackEval (volumeCochain z) floorLabel kuhnChain = -z := by
  rw [kuhnChain, map_sum]
  simp only [map_zsmul, PrincipalBundle.pullbackEval, evalChain_toChain,
    pullbackCochain_torusSimplex]
  have h : ∀ (π : Equiv.Perm (Fin 3)) (k : Fin 4) (i : Fin 3),
      ⌊kuhnVertices π k i⌋ = if (π.symm i : ℕ) < (k : ℕ) then 1 else 0 := fun π k i ↦ by
    rw [kuhnVertices]
    split_ifs <;> simp
  simp only [volumeCochain, edgeLabels, toAdd_mul, toAdd_inv, toAdd_ofAdd, Pi.add_apply,
    Pi.neg_apply, h, smul_smul, ← Finset.sum_smul]
  rw [show (∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤˣ) : ℤ) * _) = (-1 : ℤ) from by decide,
    neg_one_zsmul]

theorem exists_zsmul_ne_zero {k : ℤ} (hk : k ≠ 0) : ∃ z : Additive Circle, k • z ≠ 0 := by
  refine ⟨Additive.ofMul (Circle.exp (Real.pi / k)), fun h ↦ ?_⟩
  have h' : Circle.exp (Real.pi / k) ^ k = 1 := h
  rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hk)] at h'
  exact Circle.exp_pi_ne_one h'

theorem exists_not_isNullAway_kuhnChain {k : ℤ} (hk : k ≠ 0) :
    ∃ x : Space 3, ¬ IsNullAway {x} (k • kuhnChain) := by
  by_contra! h
  obtain ⟨a, ha⟩ := IsNullAway.exists_eq_boundary (z := k • kuhnChain)
    (isTopExact_univ (show 3 ≠ 0 by norm_num) 3 _ le_rfl (by
      rw [IsCycleAway, map_zsmul]
      exact zsmul_mem (by
        show singularBoundary (Space 3) 2 kuhnChain ∈ _
        rw [singularBoundary_kuhnChain]
        exact zero_mem _) _) fun _ x _ ↦ h x)
  obtain ⟨z, hz⟩ := exists_zsmul_ne_zero hk
  have h0 : (bundle 3).pullbackEval (inhomogeneousCochains.d (circleCoefficients (Lattice 3)) 3
      (volumeCochain z)) floorLabel a = 0 := by
    rw [isCircleCocycle_volumeCochain z]
    have : (bundle 3).pullbackEval (X := Space 3)
      (0 : CircleCochain (Lattice 3) 4) floorLabel = 0 :=
      singularChains_addHom_ext fun σ ↦ by
        simp [PrincipalBundle.pullbackEval, PrincipalBundle.pullbackCochain]
    rw [this]
    rfl
  have := congrArg ((bundle 3).pullbackEval (volumeCochain z) floorLabel) ha
  rw [(bundle 3).pullbackEval_boundary _ isLabelling_floorLabel, h0, map_zsmul,
    pullbackEval_kuhnChain, smul_neg, eq_comm, neg_eq_zero] at this
  exact hz this

end FlatTorus

variable {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}

theorem straightSimplex_add_const {n : ℕ} (v : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (d : EuclideanSpace ℝ (Fin 3)) (t : stdSimplex ℝ (Fin (n + 1))) :
    straightSimplex (fun k ↦ v k + d) t = straightSimplex v t + d := by
  simp only [straightSimplex_apply, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    stdSimplex.sum_eq_one, one_smul]

/-- If some multiple of one straight tetrahedron is null away from an inner point, then it is so
for every straight tetrahedron. -/
theorem isNullAway_straight_transfer {w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : LinearIndependent ℝ (simplexEdges v)) (hw : LinearIndependent ℝ (simplexEdges w))
    {t t' : stdSimplex ℝ (Fin 4)} (ht : ∀ j, 0 < t j) (ht' : ∀ j, 0 < t' j) {k : ℤ}
    (h : IsNullAway {straightSimplex v t} (k • SingularSimplex.toChain (straightSimplex v))) :
    IsNullAway {straightSimplex w t'} (k • SingularSimplex.toChain (straightSimplex w)) := by
  set d := straightSimplex w t' - straightSimplex v t
  let T : C(EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun y ↦ y + d, continuous_id.add continuous_const⟩
  have h1 := h.pushChain T (B := {straightSimplex w t'}) fun y hy (hy' : y + d = _) ↦
    hy (eq_sub_of_add_eq hy' |>.trans (sub_sub_cancel _ _))
  rw [map_zsmul, pushChain_toChain,
    show T.comp (straightSimplex v) = straightSimplex (fun j ↦ v j + d) from
      ContinuousMap.ext fun s ↦ (straightSimplex_add_const v d s).symm] at h1
  set v' := fun j ↦ v j + d
  have hp : straightSimplex v' t = straightSimplex w t' := by
    rw [straightSimplex_add_const]
    exact add_sub_cancel _ _
  have hev : simplexEdges v' = simplexEdges v := funext fun j ↦ by simp [simplexEdges, v']
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hne : ∀ u, LinearIndependent ℝ u → b.det u ≠ 0 := fun u hu ↦ by
    have hs : ⊤ ≤ Submodule.span ℝ (range u) :=
      (hu.span_eq_top_of_card_eq_finrank (by simp)).ge
    exact ((b.is_basis_iff_det).1 ⟨hu, hs.antisymm' le_top⟩).ne_zero
  let p : (univ : Set (EuclideanSpace ℝ (Fin 3))) := ⟨straightSimplex w t', mem_univ _⟩
  have hpush : ∀ {c : singularChains (univ : Set (EuclideanSpace ℝ (Fin 3))) 3},
      IsNullAway {p} c → IsNullAway {straightSimplex w t'}
        (pushChain (subtypeInclusion _) 3 c) := fun hc ↦
    hc.pushChain _ fun y hy hy' ↦ hy (Subtype.ext hy')
  have hcomp : ∀ u : Fin 4 → EuclideanSpace ℝ (Fin 3),
      (subtypeInclusion univ).comp (straightSimplexIn convex_univ u fun _ ↦ mem_univ _) =
        straightSimplex u := fun u ↦ ContinuousMap.ext fun s ↦ rfl
  have hsmul : ∀ {c : singularChains (EuclideanSpace ℝ (Fin 3)) 3},
      IsNullAway {straightSimplex w t'} c → IsNullAway {straightSimplex w t'} (k • c) := by
    rintro c ⟨a, ha⟩
    exact ⟨k • a, by rw [map_zsmul, ← zsmul_sub]; exact zsmul_mem ha k⟩
  rcases lt_or_gt_of_ne (mul_ne_zero (hne _ (hev ▸ hv)) (hne _ hw)) with hs | hs
  · have hswap : 0 < b.det (simplexEdges (v' ∘ Equiv.swap 0 1)) * b.det (simplexEdges w) := by
      rw [det_simplexEdges_swap]; linarith
    have hts : straightSimplex (v' ∘ Equiv.swap 0 1) (stdSimplex.map (Equiv.swap 0 1) t) =
        straightSimplex w t' := by
      rw [straightSimplex_comp, ← hp]
      congr 1
      ext j
      simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.filter_eq',
        ← Equiv.eq_symm_apply]
    have key := hsmul (hpush ((isNullAway_swap convex_univ (p := p) (fun j ↦ mem_univ (v' j))
      (hev ▸ hv) ht hp).sub (isNullAway_straight b convex_univ Filter.univ_mem
        (v := v' ∘ Equiv.swap 0 1) (w := w) (fun _ ↦ mem_univ _) (fun _ ↦ mem_univ _) hswap
        (t := stdSimplex.map (Equiv.swap 0 1) t)
        (fun j ↦ by
          simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.filter_eq',
            ← Equiv.eq_symm_apply, ht]) ht' hts rfl)))
    simp only [map_sub, map_add, pushChain_toChain, hcomp, zsmul_sub, zsmul_add] at key
    convert key.sub h1 using 1 <;> first | rfl | abel
  · have key := hsmul (hpush (isNullAway_straight b convex_univ Filter.univ_mem (p := p)
      (fun j ↦ mem_univ (v' j)) (fun j ↦ mem_univ (w j)) hs ht ht' hp rfl))
    simp only [map_sub, pushChain_toChain, hcomp, zsmul_sub] at key
    convert h1.sub key using 1 <;> first | rfl | abel

section Charts

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : ManifoldOrientation (𝓡 3) M} {x : M} {σ : SingularSimplex M 3} {s : ℤ}

/-- A multiple of a local orientation simplex is null away from its point exactly when the same
multiple of a straight tetrahedron in the chart is. -/
theorem IsLocalOrientationSimplex.exists_straight (h : IsLocalOrientationSimplex o x σ s) :
    ∃ (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) (t : stdSimplex ℝ (Fin 4)),
      LinearIndependent ℝ (simplexEdges w) ∧ (∀ j, 0 < t j) ∧ ∀ k : ℤ,
        (IsNullAway {x} (k • σ.toChain) ↔
          IsNullAway {straightSimplex w t} (k • SingularSimplex.toChain (straightSimplex w))) := by
  obtain ⟨hE, v, hv, ⟨t, ht, hp⟩, hσ, hs⟩ := h
  set φ := extChartAt (𝓡 3) x
  have hind : LinearIndependent ℝ (simplexEdges v) := by
    obtain ⟨b, ε, -, hsign⟩ := exists_basis_isPositiveFrame (m := 2) (o.orient x) hE
    refine linearIndependent_of_det_ne_zero b fun h0 ↦ ?_
    rcases hs with ⟨-, h1⟩ | ⟨-, h1⟩
    · simpa [h0] using (hsign (simplexEdges v)).1.1 h1
    · simpa [h0] using (hsign (simplexEdges v)).2.1 h1
  obtain ⟨ρ, hρ, hB⟩ := Metric.mem_nhds_iff.1 (extChartAt_target_mem_nhds (I := 𝓡 3) x)
  obtain ⟨c, hc, w, hw, hew, hpw, hnull⟩ :=
    exists_isNullAway_shrink (m := 2) (y := x) hv hσ hind ht hp hρ hB
  refine ⟨w, t, ?_, ht, fun k ↦ ?_⟩
  · rw [hew]
    exact hind.units_smul fun _ ↦ Units.mk0 c hc.ne'
  set B := Metric.ball (φ x) ρ
  let g := chartInverse x hB
  let σ' := straightSimplexIn (convex_ball (φ x) ρ) w hw
  have hk : IsNullAway {x} (k • σ.toChain) ↔
      IsNullAway {x} (k • pushChain g _ σ'.toChain) := by
    obtain ⟨a, ha⟩ := hnull
    have hd : IsNullAway {x} (k • σ.toChain - k • pushChain g _ σ'.toChain) :=
      ⟨k • a, by rw [map_zsmul, ← zsmul_sub, ← zsmul_sub]; exact zsmul_mem ha k⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · convert h.sub hd using 1
      abel
    · convert hd.add h using 1
      abel
  rw [hk, hpw]
  have hpB : φ x ∈ B := Metric.mem_ball_self hρ
  have hcyc : ∀ {X : Type} [TopologicalSpace X] {A : Set X} {τ : SingularSimplex X 3},
      IsCycleAway A τ.toChain → IsCycleAway A (k • τ.toChain) := fun h ↦ by
    rw [isCycleAway_succ] at h ⊢
    rw [map_zsmul]
    exact zsmul_mem h k
  have hσ'c : IsCycleAway ({⟨φ x, hpB⟩} : Set B) σ'.toChain := by
    rw [isCycleAway_succ, ← ContinuousMap.comp_id σ', ← pushChain_toChain,
      ← pushChain_singularBoundary]
    refine pushChain_mem_chainsWithin σ' ?_ (singularBoundary_id_mem_simplexFrontier 2)
    intro s hs he
    refine straightSimplex_ne_of_interior ?_ ht hs ((congrArg Subtype.val he).trans hpw.symm)
    rw [hew]
    exact hind.units_smul fun _ ↦ Units.mk0 c hc.ne'
  constructor
  · intro h
    -- pull back to the part of the source over the ball, then carry over by the chart
    let U : Set M := φ.source ∩ φ ⁻¹' B
    have hU : IsOpen U := isOpen_extChartAt_preimage' x Metric.isOpen_ball
    have hxU : x ∈ U := ⟨mem_extChartAt_source x, hpB⟩
    let g' : C(B, U) := ⟨fun z ↦ ⟨φ.symm z, φ.map_target (hB z.2), by
      show φ (φ.symm z) ∈ B
      rw [φ.right_inv (hB z.2)]; exact z.2⟩, (g.continuous).subtype_mk _⟩
    let f : C(U, EuclideanSpace ℝ (Fin 3)) :=
      ⟨fun y ↦ φ y,
        (continuousOn_extChartAt x).comp_continuous continuous_subtype_val fun y ↦ y.2.1⟩
    have hg : MapsTo g' ({⟨φ x, hpB⟩}ᶜ : Set B) ((Subtype.val : U → M) ⁻¹' {x})ᶜ :=
      fun z hz hz' ↦ hz (Subtype.ext (by
        rw [← φ.right_inv (hB z.2)]; exact congrArg φ hz'))
    have hzc := (hcyc hσ'c).pushChain g' hg
    have hU' := IsNullAway.of_pushChain isClosed_singleton
      (singleton_subset_iff.2 (by rwa [hU.interior_eq])) hzc (by
        rw [← pushChain_comp, map_zsmul]
        exact h)
    have hf := hU'.pushChain f (B := {φ x}) fun y hy hy' ↦
      hy (φ.injOn y.2.1 (mem_extChartAt_source x) hy')
    rw [← pushChain_comp, map_zsmul, pushChain_toChain] at hf
    convert hf using 4 <;>
      first | rfl | exact ContinuousMap.ext fun s ↦ (φ.right_inv (hB (σ' s).2)).symm
  · intro h
    have h' := IsNullAway.of_pushChain (U := B) (A := {φ x}) (z := k • σ'.toChain)
      isClosed_singleton (singleton_subset_iff.2 (by rwa [Metric.isOpen_ball.interior_eq]))
      ((hcyc hσ'c).mono fun z hz ↦ Subtype.ext hz) (by
        rw [map_zsmul, pushChain_toChain]
        exact h)
    rw [← map_zsmul]
    exact h'.pushChain g fun z hz hz' ↦ hz (show (z : EuclideanSpace ℝ (Fin 3)) = φ x by
      rw [← φ.right_inv (hB z.2)]; exact congrArg φ hz')

/-- No non-zero multiple of a local orientation simplex of a three-manifold is null away from its
point. -/
theorem IsLocalOrientationSimplex.not_isNullAway_zsmul (h : IsLocalOrientationSimplex o x σ s)
    {k : ℤ} (hk : k ≠ 0) : ¬ IsNullAway {x} (k • σ.toChain) := by
  obtain ⟨w, t, hw, ht, hiff⟩ := h.exists_straight
  rw [hiff]
  intro hnull
  obtain ⟨y, hy⟩ := FlatTorus.exists_not_isNullAway_kuhnChain hk
  obtain ⟨τ, e, b, hτ, hb⟩ :=
    FlatTorus.isFundamentalCycle_kuhnChain.2 y BoundarylessManifold.isInteriorPoint
  obtain ⟨w', t', hw', ht', hiff'⟩ := hτ.exists_straight
  obtain ⟨a, ha⟩ := (hiff' k).2 (isNullAway_straight_transfer hw hw' ht ht' hnull)
  refine hy ⟨k • b + e • a, ?_⟩
  have hmem := add_mem (zsmul_mem hb k) (zsmul_mem ha e)
  simp only [zsmul_sub, ← map_zsmul] at hmem
  rw [map_add]
  convert hmem using 1
  rw [smul_comm k e τ.toChain]
  abel

/-- A chain has the local class of at most one orientation. -/
theorem HasLocalOrientationClass.not_neg {c : singularChains M 3}
    (h : HasLocalOrientationClass (n := 3) o x c) :
    ¬ HasLocalOrientationClass (n := 3) (-o) x c := by
  rintro ⟨σ', s', ⟨hE, v, hv, hp, hσ', hs'⟩, hc'⟩
  obtain ⟨τ, e, hτ, hc⟩ := h
  have h' : IsLocalOrientationSimplex o x σ' (-s') := by
    refine ⟨hE, v, hv, hp, hσ', ?_⟩
    simp only [ManifoldOrientation.neg_orient] at hs'
    rcases hs' with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
    · exact Or.inr ⟨rfl, h1⟩
    · refine Or.inl ⟨by norm_num, ?_⟩
      rwa [show -(-o.orient x) = o.orient x from congrArg (·.orient x) (neg_neg o)] at h1
  have he : e = 1 ∨ e = -1 := by
    obtain ⟨-, -, -, -, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hτ <;> simp
  refine hτ.not_isNullAway_zsmul (k := 2 * e) (by rcases he with rfl | rfl <;> norm_num) ?_
  convert (hτ.isNullAway_sub (m := 2) h').add (hc'.sub hc) using 1
  rw [two_mul, add_zsmul, neg_zsmul]
  abel

end Charts

end Canon

end
