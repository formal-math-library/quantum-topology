import Canon.Other.Proofs.Lemmas.Manifold.Link.SpaceComplementClasses
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AngleCharacter
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantModB
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMeridianLinking
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EuclideanPair
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SpanningChains

/-!
# Spanning chains with boundary a longitude and meridians

For tubes with the framings of a framed link, each longitude, less the multiples of the meridians
given by the linking matrix and the turns of the meridians, bounds in the complement of the link.
The boundary of every chain of the complement that a chain in the open tubes completes to one
bounded by a component differs from this cycle by a boundary in the collars.

## Main results

* `Canon.SpatialFramedLink.exists_chain_boundary_eq_tubeBoundary`
* `Canon.FieldDegree.exists_boundary_eq_sub_tubeBoundary`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff Real

namespace Canon

namespace FieldDegree

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}

/-- The linking cocycle on a closed curve of the complement is the linking number. -/
theorem evalChain_linkingCocycle_curveEdge {γ : ℝ → (EuclideanSpace ℝ (Fin 3))} (hγ : Continuous γ)
    (hL : ∀ t, γ t ∈ L.complement) {k : Fin L.numComponents}
    (hd : AreDisjointLoops γ (L.curve k)) :
    evalChain (L.linkingCocycle k) (pushChain L.complementMap 1
      (chainRestriction L.complement 1 (curveEdge γ hγ).toChain)) = Canon.linkingNumber hd := by
  let γ' : C(unitInterval, ↥(L.sphereImage)ᶜ) :=
    L.complementMap.comp ⟨fun t => ⟨γ t, hL _⟩, (hγ.comp continuous_subtype_val).subtype_mk _⟩
  rw [← L.linkingCocycle_eq_linkingNumber k γ' hd fun t => rfl, chainRestriction,
    evalChain_toChain, dif_pos (by rintro _ ⟨t, rfl⟩; exact hL _), pushChain_toChain,
    evalChain_toChain]
  rfl

theorem mem_complement_of_tube (hτ : L.IsOpenTubeFamily τ) (j : Fin L.numComponents) (t : ℝ)
    {w : ℂ} (hw : w ≠ 0) : τ j (t, w) ∈ L.complement :=
  hτ.apply_notMem_image t hw

variable (τ) in
/-- The open unit tubes. -/
def openTubes : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ j, τ j '' (univ ×ˢ ball 0 1)

variable (τ) in
/-- The closed tubes of a radius. -/
def closedTubes (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ j, τ j '' {p : ℝ × ℂ | ‖p.2‖ ≤ r}

theorem mem_closedTubes_tube {r : ℝ} (j : Fin L.numComponents) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ r) :
    τ j p ∈ closedTubes τ r :=
  mem_iUnion.2 ⟨j, p, hp, rfl⟩

theorem closedTubes_subset_openTubes {r : ℝ} (hr : r < 1) : closedTubes τ r ⊆ openTubes τ :=
  iUnion_mono fun _ => image_mono fun _ hp =>
    ⟨mem_univ _, mem_ball_zero_iff.2 (lt_of_le_of_lt hp hr)⟩

theorem isOpen_openTubes (hτ : L.IsOpenTubeFamily τ) : IsOpen (openTubes τ) := by
  refine isOpen_iUnion fun j => ?_
  refine isOpenMap_iff_nhds_le.2 (fun p => ?_) _ (isOpen_univ.prod isOpen_ball)
  set e := (LinearEquiv.ofBijective (fderiv ℝ (τ j) p).toLinearMap
    (hτ.deriv_bijective j p)).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt (τ j) (e : ℝ × ℂ →L[ℝ] (EuclideanSpace ℝ (Fin 3))) p :=
    ((hτ.smooth j).contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  exact hd.map_nhds_eq_of_equiv.ge

theorem openTubes_union_complement (hτ : L.IsOpenTubeFamily τ) :
    openTubes τ ∪ L.complement = univ :=
  eq_univ_of_forall fun x => by
    by_cases hx : x ∈ L.image
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
      exact Or.inl (mem_iUnion.2 ⟨j, (t, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, hτ.core j t⟩)
    · exact Or.inr hx

theorem openTubes_inter_complement (hτ : L.IsOpenTubeFamily τ) :
    openTubes τ ∩ L.complement = tubeCollars τ := by
  ext x
  constructor
  · rintro ⟨hx, hxL⟩
    obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    refine ⟨j, (t, w), fun h0 => hxL (mem_iUnion.2 ⟨j, t, ?_⟩), mem_ball_zero_iff.1 hw, rfl⟩
    rw [show w = 0 from h0, hτ.core]
  · rintro ⟨j, ⟨t, w⟩, hw0, hw, rfl⟩
    exact ⟨mem_iUnion.2 ⟨j, (t, w), ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩, rfl⟩,
      mem_complement_of_tube hτ j t hw0⟩

theorem tubeBoundary_mem_complement (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents)
    (c : Fin L.numComponents → ℤ) {r : ℝ} (hr : 0 < r) :
    tubeBoundary hτ i c r ∈ chainsWithin L.complement 1 :=
  add_mem (chainsWithin_mono (range_subset_iff.2 fun t =>
      mem_complement_of_tube hτ i t (Complex.ofReal_ne_zero.2 hr.ne')) (curveEdge_mem _))
    (sum_mem fun j _ => zsmul_mem (chainsWithin_mono (range_subset_iff.2 fun _ =>
      mem_complement_of_tube hτ j 0 (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
        (Circle.coe_ne_zero _))) (curveEdge_mem _)) _)

theorem singularBoundary_tubeBoundary (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents)
    (c : Fin L.numComponents → ℤ) (r : ℝ) :
    singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 (tubeBoundary hτ i c r) = 0 := by
  rw [tubeBoundary, tubeLongitudeChain, map_add, map_sum,
    singularBoundary_curveEdge _ fun t => hτ.periodic i t _, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_zsmul, tubeMeridianChain, singularBoundary_curveEdge _ fun t => by
    simp only [unitPoint, mul_add, mul_one, Circle.periodic_exp _], zsmul_zero]

/-- A meridian bounds in the closed tubes of its radius. -/
theorem exists_boundary_eq_tubeMeridianChain (hτ : L.IsOpenTubeFamily τ)
    (j : Fin L.numComponents) {r : ℝ} (hr : 0 < r) :
    ∃ Q ∈ chainsWithin (closedTubes τ r) 2,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 Q = tubeMeridianChain hτ j r := by
  have hne : ∀ w : ℂ, max 1 ‖w‖ ≠ 0 := fun w => (one_pos.trans_le (le_max_left _ _)).ne'
  let f : C(ℂ, (EuclideanSpace ℝ (Fin 3))) :=
    ⟨fun w => τ j (0, (r : ℂ) * ((max 1 ‖w‖)⁻¹ • w)), (hτ.smooth j).continuous.comp
      (continuous_const.prodMk (continuous_const.mul
        (((continuous_const.max continuous_norm).inv₀ hne).smul continuous_id)))⟩
  let z : singularChains ℂ 1 := (Canon.pathSimplex
    ⟨fun t => unitPoint (t : ℝ), contDiff_unitPoint.continuous.comp continuous_subtype_val⟩).toChain
  obtain ⟨Q, hQ⟩ := exists_boundary_eq_of_cycle (z := z) (by
    rw [singularBoundary_pathSimplex]; simp [unitPoint])
  refine ⟨pushChain f 2 Q, pushChain_mem (B := closedTubes τ r) f
    (fun w => mem_closedTubes_tube j ?_) _, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_smul,
      norm_inv, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
    refine mul_le_of_le_one_right hr.le ?_
    exact (inv_mul_le_one₀ (one_pos.trans_le (le_max_left _ _))).2 (le_max_right _ _)
  · rw [← pushChain_singularBoundary, hQ, pushChain_toChain]
    refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => ?_)
    show τ j (0, (r : ℂ) * ((max 1 ‖unitPoint _‖)⁻¹ • unitPoint _)) = τ j (0, _)
    have h1 : ∀ u : ℝ, ‖unitPoint u‖ = 1 := fun u => Circle.norm_coe _
    rw [h1, max_self, inv_one, one_smul]

/-- A component and its longitude differ by a boundary in the closed tubes of its radius. -/
theorem exists_boundary_eq_tubeLongitudeChain_sub (hτ : L.IsOpenTubeFamily τ)
    (i : Fin L.numComponents) {r : ℝ} (hr : 0 < r) :
    ∃ P ∈ chainsWithin (closedTubes τ r) 2, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 P =
      tubeLongitudeChain hτ i r - (curveEdge (L.curve i) (L.smooth i).continuous).toChain := by
  let J : C(Circle × ℝ, (EuclideanSpace ℝ (Fin 3))) :=
    ⟨fun p => Link.onSolidTorus (τ i) (p.1, (((projIcc 0 1 zero_le_one p.2 : ℝ) * r : ℝ) : ℂ)),
      (Link.continuous_onSolidTorus (hτ.periodic i) (hτ.smooth i).continuous).comp
        (continuous_fst.prodMk (Complex.continuous_ofReal.comp
          (((continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one' ℝ))).comp
            continuous_snd).mul continuous_const)))⟩
  let c : singularChains Circle 1 := (Canon.pathSimplex circlePath.toContinuousMap).toChain
  have hc : singularBoundary Circle 0 c = 0 := by rw [singularBoundary_pathSimplex]; simp
  refine ⟨pushChain J 2 (prismChain Circle 1 1 c), pushChain_mem (B := closedTubes τ r) J
    (fun p => ?_) _, ?_⟩
  · refine mem_closedTubes_tube i ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr,
      abs_of_nonneg (projIcc 0 1 zero_le_one p.2).2.1]
    exact mul_le_of_le_one_left hr.le (projIcc 0 1 zero_le_one p.2).2.2
  · rw [← pushChain_singularBoundary, singularBoundary_prismChain, hc, map_zero, sub_zero,
      map_sub, ← pushChain_comp, ← pushChain_comp, pushChain_toChain, pushChain_toChain]
    refine congrArg₂ (fun a b => SingularSimplex.toChain a - SingularSimplex.toChain b)
      (ContinuousMap.ext fun t => ?_) (ContinuousMap.ext fun t => ?_)
    · refine Eq.trans ?_ (Link.onSolidTorus_tubeCover (hτ.periodic i)
        (((stdSimplexHomeomorphUnitInterval t : unitInterval) : ℝ), (r : ℂ)))
      show Link.onSolidTorus (τ i) _ = _
      show Link.onSolidTorus (τ i) (_, (((projIcc 0 1 zero_le_one (1 : ℝ) : ℝ) * r : ℝ) : ℂ)) = _
      rw [projIcc_right, one_mul]
      rfl
    · refine Eq.trans ?_ ((Link.onSolidTorus_tubeCover (hτ.periodic i)
        (((stdSimplexHomeomorphUnitInterval t : unitInterval) : ℝ), 0)).trans (hτ.core i _))
      show Link.onSolidTorus (τ i) _ = _
      show Link.onSolidTorus (τ i) (_, (((projIcc 0 1 zero_le_one (0 : ℝ) : ℝ) * r : ℝ) : ℂ)) = _
      rw [projIcc_left, zero_mul, Complex.ofReal_zero]
      rfl

/-- The boundary of a chain of the complement that a chain in the open tubes completes to one
bounded by a component differs from a longitude with meridians by a boundary in the collars, if
this cycle bounds in the complement. -/
theorem exists_boundary_eq_sub_tubeBoundary (hτ : L.IsOpenTubeFamily τ) {i : Fin L.numComponents}
    {c : Fin L.numComponents → ℤ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {S₀ : singularChains (EuclideanSpace ℝ (Fin 3)) 2} (hS₀ : S₀ ∈ chainsWithin L.complement 2)
    (h₀ : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S₀ = tubeBoundary hτ i c r)
        {S D : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hS : S ∈ chainsWithin L.complement 2) (hD : D ∈ chainsWithin (openTubes τ) 2)
    (hSD : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S + D) =
      (curveEdge (L.curve i) (L.smooth i).continuous).toChain) :
    ∃ w ∈ chainsWithin (tubeCollars τ) 2,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S = tubeBoundary hτ i c r + singularBoundary
          (EuclideanSpace ℝ (Fin 3)) 1 w := by
  obtain ⟨P, hP₀, hPb⟩ := exists_boundary_eq_tubeLongitudeChain_sub hτ i hr
  choose Q hQ₀ hQb using fun j => exists_boundary_eq_tubeMeridianChain hτ j hr
  have hsub := closedTubes_subset_openTubes (τ := τ) hr1
  have hP := chainsWithin_mono hsub hP₀
  have hQ := fun j => chainsWithin_mono hsub (hQ₀ j)
  obtain ⟨w, hw, hwb⟩ := exists_boundary_eq_inter (n := 1) (isOpen_openTubes hτ)
    L.isCompact_image.isClosed.isOpen_compl (openTubes_union_complement hτ)
    (fun v hv => exists_boundary_eq_of_cycle hv)
    (z := singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S - tubeBoundary hτ i c r)
        (p := -D - P - ∑ j, c j • Q j)
    (sub_mem (sub_mem (neg_mem hD) hP) (sum_mem fun j _ => zsmul_mem (hQ j) _))
    (by
      rw [map_add, ← eq_sub_iff_add_eq] at hSD
      rw [hSD]
      simp only [map_sub, map_neg, map_sum, map_zsmul, hPb, hQb, tubeBoundary]
      abel)
    (sub_mem hS hS₀) (by rw [map_sub, h₀])
  rw [show openTubes τ ∩ L.imageᶜ = tubeCollars τ from openTubes_inter_complement hτ] at hw
  exact ⟨w, hw, by rw [hwb]; abel⟩

end FieldDegree

open FieldDegree

namespace SpatialFramedLink

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}

/-- A meridian of any width links its core as often as the unit one and no other core. -/
theorem exists_linkingNumber_tubeMeridian (hτ : F.toLink.IsOpenTubeFamily τ) :
    ∃ ε : Fin F.numComponents → ℤ, (∀ j, ε j * ε j = 1) ∧ ∀ j k {r : ℝ}, 0 < r →
      ∀ hd : AreDisjointLoops (fun t => τ j (0, r * unitPoint t)) (F.curve k),
        Canon.linkingNumber hd = if k = j then ε j else 0 := by
  have hone : ∀ j, ∃ e : ℤ, e * e = 1 ∧ ∀ k,
      Canon.linkingNumber (hτ.areDisjointLoops_tubeMeridian j k) = if k = j then e else 0 := by
    intro j
    rcases preservesOrientationAt_or_neg (o := SolidTorus.coverManifoldOrientation)
      (o' := standardOrientation 3) (f := τ j) (x := 0)
      (by rw [differential, mfderiv_eq_fderiv]; exact hτ.deriv_bijective j 0) with hp | hp
    · exact ⟨1, one_mul 1, fun k => hτ.linkingNumber_tubeMeridian_of_positive hp _⟩
    · exact ⟨-1, by norm_num, fun k => hτ.linkingNumber_tubeMeridian_of_negative hp _⟩
  choose ε hε hlk using hone
  refine ⟨ε, hε, fun j k r hr hd => ?_⟩
  rw [← hlk j k]
  refine linkingNumber_eq_of_eq_intCast hd ?_
  have hf : ContDiff ℝ ∞ (Function.uncurry fun s t : ℝ => τ j (0, (s : ℂ) * unitPoint t)) :=
    (hτ.smooth j).comp (contDiff_const.prodMk
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (contDiff_unitPoint.comp contDiff_snd)))
  have hdis : ∀ s : Ioi (0 : ℝ),
      AreDisjointLoops (fun t => τ j (0, ((s : ℝ) : ℂ) * unitPoint t)) (F.curve k) := fun s =>
    { contDiff_left := (hf.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
      contDiff_right := (F.smooth k).of_le (by simp)
      periodic_left := fun t => by simp [unitPoint_add_one]
      periodic_right := F.periodic k
      apply_ne := fun a b e => mul_ne_zero (Complex.ofReal_ne_zero.2 s.2.ne')
        (Circle.coe_ne_zero _) (hτ.eq_imp j k _ _ (e.trans (hτ.core k b).symm)).2.1 }
  have : PreconnectedSpace (Ioi (0 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioi
  have key := gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun (s : Ioi (0 : ℝ)) t => τ j (0, ((s : ℝ) : ℂ) * unitPoint t))
    (Δ := fun _ : Ioi (0 : ℝ) => F.curve k)
    (hf.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    ((contDiff_deriv_snd hf).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    ((F.smooth k).continuous.comp continuous_snd)
    (((F.smooth k).continuous_deriv (by simp)).comp continuous_snd) hdis
    ⟨r, hr⟩ ⟨1, mem_Ioi.2 one_pos⟩
  rw [key]
  simp only [Complex.ofReal_one, one_mul]
  exact (linkingNumber_cast (hτ.areDisjointLoops_tubeMeridian j k)).symm

/-- Longitudes with the multiples of the meridians given by the linking matrix and signs of the
meridians bound in the complement of the link. -/
theorem exists_chain_boundary_eq_tubeBoundary (hτ : F.toLink.HasTubeFramings τ F.framingNumber) :
    ∃ ε : Fin F.numComponents → ℤ, (∀ j, ε j * ε j = 1) ∧ ∀ i {r : ℝ}, 0 < r →
      ∃ S ∈ chainsWithin F.toLink.complement 2, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S =
        tubeBoundary hτ.1 i (fun j => ε j * F.linkingMatrix i j) r := by
  obtain ⟨e, he, hlk⟩ := exists_linkingNumber_tubeMeridian hτ.1
  refine ⟨fun j => -e j, fun j => by simpa using he j, fun i r hr => ?_⟩
  set c : Fin F.numComponents → ℤ := fun j => -e j * F.linkingMatrix i j
  have hm := tubeBoundary_mem_complement hτ.1 i c hr
  have hz := singularBoundary_tubeBoundary hτ.1 i c r
  suffices hk : ∀ k, evalChain (F.toLink.linkingCocycle k) (pushChain F.toLink.complementMap 1
      (chainRestriction F.toLink.complement 1 (tubeBoundary hτ.1 i c r))) = 0 by
    obtain ⟨S, hS⟩ := F.toLink.exists_boundary_eq_of_linkingCocycle_complementMap_eq_zero
      (z := chainRestriction F.toLink.complement 1 (tubeBoundary hτ.1 i c r))
      (by rw [singularBoundary_chainRestriction hm, hz, map_zero]) hk
    exact ⟨pushChain (subtypeInclusion _) 2 S, pushChain_mem _ (fun x => x.2) _, by
      rw [← pushChain_singularBoundary, hS, pushChain_chainRestriction hm]⟩
  intro k
  have hl : AreDisjointLoops (fun t => τ i (t, (r : ℂ))) (F.curve k) :=
    { contDiff_left := ((hτ.1.smooth i).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
      contDiff_right := (F.smooth k).of_le (by simp)
      periodic_left := fun t => hτ.1.periodic i t _
      periodic_right := F.periodic k
      apply_ne := fun a b e => Complex.ofReal_ne_zero.2 hr.ne'
        (hτ.1.eq_imp i k _ _ (e.trans (hτ.1.core k b).symm)).2.1 }
  have hmu : ∀ j, AreDisjointLoops (fun t => τ j (0, (r : ℂ) * unitPoint t)) (F.curve k) := fun j =>
    { contDiff_left := ((hτ.1.smooth j).comp (contDiff_const.prodMk
        (contDiff_const.mul contDiff_unitPoint))).of_le (by simp)
      contDiff_right := (F.smooth k).of_le (by simp)
      periodic_left := fun t => by simp [unitPoint_add_one]
      periodic_right := F.periodic k
      apply_ne := fun a b e => mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
        (hτ.1.eq_imp j k _ _ (e.trans (hτ.1.core k b).symm)).2.1 }
  simp only [tubeBoundary, map_add, map_sum, map_zsmul]
  rw [tubeLongitudeChain, evalChain_linkingCocycle_curveEdge _
    (fun t => mem_complement_of_tube hτ.1 i t (Complex.ofReal_ne_zero.2 hr.ne')) hl,
    linkingNumber_comm hl.symm, linkingNumber_longitude_of_pos hτ i k hr hl.symm]
  have hμ : ∀ x, evalChain (F.toLink.linkingCocycle k) (pushChain F.toLink.complementMap 1
      (chainRestriction F.toLink.complement 1 (tubeMeridianChain hτ.1 x r))) =
      if k = x then e x else 0 := fun x => by
    rw [tubeMeridianChain, evalChain_linkingCocycle_curveEdge
      (γ := fun t => τ x (0, (r : ℂ) * unitPoint t)) _
      (fun t => mem_complement_of_tube hτ.1 x 0
        (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _))) (hmu x)]
    exact hlk x k hr _
  simp only [hμ, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, c]
  linear_combination (-F.linkingMatrix i k) * he k

end SpatialFramedLink

end Canon

end
