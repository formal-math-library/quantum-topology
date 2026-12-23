import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantTubes
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RegionPushOff

/-!
# The fixed field on cycles of the collars

Turned towards the velocity along the cores, the fixed field of the collars of a link extends
without zeros over the open tubes, so it has degree zero on the cycles of the collars that bound
in the tubes. As every two-cycle of the complement of the link is the sum of a boundary there and
of one of these, the invariant of a field that is the fixed one in the collars does not depend on
the class of the spanning chain.

## Main results

* `Canon.FieldDegree.fieldDegree_collarField_eq_zero`
* `Canon.FieldDegree.fieldInvariant_eq_of_collar`
* `Canon.FieldDegree.exists_boundary_eq_tubeBoundary_sub`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff Real

namespace Canon.FieldDegree

open Link

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}

theorem thinCollar_subset_openTubes : thinCollar τ 1 ⊆ openTubes τ :=
  fun _ ⟨i, p, _, hp, e⟩ =>
    mem_iUnion.2 ⟨i, p, ⟨mem_univ _, mem_ball_zero_iff.2 hp⟩, e⟩

theorem continuousOn_collarField (hτ : L.IsOpenTubeFamily τ) :
    ContinuousOn (collarField τ) (thinCollar τ 1) := by
  rintro _ ⟨i, p, -, -, rfl⟩
  refine (hτ.continuousAt_tubeExtend (fun i t z => by simp only [hτ.fderiv_add_one])
    (Continuous.continuousAt ?_)).continuousWithinAt
  exact (((hτ.smooth i).continuous_fderiv (by simp)).clm_apply
    (continuous_const.prodMk (continuous_const.mul continuous_snd))).const_smul (-tubeSign (τ i))

/-- The fixed field has degree zero on a cycle of the collars that bounds in the open tubes. -/
theorem fieldDegree_collarField_eq_zero (hτ : L.IsOpenTubeFamily τ)
    (hs : ∀ i, tubeSign (τ i) ≠ 0) {q : singularChains (EuclideanSpace ℝ (Fin 3)) 3}
    (hq : q ∈ chainsWithin (openTubes τ) 3)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 q ∈ chainsWithin (thinCollar τ 1) 2) :
    fieldDegree (collarField τ) (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 q) = 0 := by
  set l : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := tubeExtend τ
      (fun i p => fderiv ℝ (τ i) p (1, 0)) 0
  have hper : ∀ i t z, fderiv ℝ (τ i) (t + 1, z) (1, 0) = fderiv ℝ (τ i) (t, z) (1, 0) :=
    fun i t z => by rw [hτ.fderiv_add_one]
  have hl : ContinuousOn l (openTubes τ) := fun x hx => by
    obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hx
    exact (hτ.continuousAt_tubeExtend hper (Continuous.continuousAt
      (((hτ.smooth i).continuous_fderiv (by simp)).clm_apply
        continuous_const))).continuousWithinAt
  have hl0 : MapsTo l (openTubes τ) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun x hx h => by
    obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hx
    rw [mem_singleton_iff, show l (τ i p) = _ from hτ.tubeExtend_apply hper i p] at h
    simpa using (hτ.deriv_bijective i p).1 (h.trans (map_zero _).symm)
  let H : ℝ → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := fun t x => (1 - t) •
      collarField τ x + t • l x
  have hH : ContinuousOn (fun w : ℝ × (EuclideanSpace ℝ (Fin 3)) => H w.1 w.2)
      (Icc 0 1 ×ˢ thinCollar τ 1) :=
    ((continuous_const.sub continuous_fst).continuousOn.smul
      ((continuousOn_collarField hτ).comp continuous_snd.continuousOn fun w hw => hw.2)).add
      (continuous_fst.continuousOn.smul ((hl.mono thinCollar_subset_openTubes).comp
        continuous_snd.continuousOn fun w hw => hw.2))
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ thinCollar τ 1, H t x ≠ 0 := by
    rintro t - _ ⟨i, p, hp, -, rfl⟩ h
    simp only [H, hτ.collarField_apply, show l (τ i p) = _ from hτ.tubeExtend_apply hper i p,
      smul_smul, ← map_smul, ← map_add] at h
    have h2 := (hτ.deriv_bijective i p).1 (h.trans (map_zero _).symm)
    have ht : t = 0 := by simpa using congrArg Prod.fst h2
    have hc := congrArg Prod.snd h2
    simp [ht, hs i, Complex.I_ne_zero, Real.pi_ne_zero, hp] at hc
  have h0 : H 0 = collarField τ := funext fun x => by simp [H]
  have h1 : H 1 = l := funext fun x => by simp [H]
  rw [← h0, fieldDegree_eq_of_homotopy hb (singularBoundary_boundary q) H hH hne, h1, fieldDegree,
    ← singularBoundary_fieldPush hl hq]
  exact sphereDegree_boundary (fieldPush_mem hl hl0 hq)

/-- A two-cycle of the complement is a boundary there plus a cycle of the collars bounding in the
open tubes. -/
theorem exists_boundary_add_collar (hτ : L.IsOpenTubeFamily τ)
    {z : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hz : z ∈ chainsWithin L.complement 2) (hz0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 z =
        0) :
    ∃ p ∈ chainsWithin L.complement 3, ∃ q ∈ chainsWithin (openTubes τ) 3,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 q ∈ chainsWithin (thinCollar τ 1) 2 ∧
      z = singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 p + singularBoundary
          (EuclideanSpace ℝ (Fin 3)) 2 q := by
  obtain ⟨D, rfl⟩ := exists_boundary_eq_of_cycle hz0
  obtain ⟨p, hp, q, hq, w, -, hw⟩ := exists_boundary_eq_sub_pair
    (L.isCompact_image.isClosed.isOpen_compl : IsOpen L.complement) (isOpen_openTubes hτ)
    (c := D) (by
      rw [union_comm, show openTubes τ ∪ L.imageᶜ = univ from openTubes_union_complement hτ]
      simp [chainsWithin_univ]) hz
  have h := congrArg (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2) hw
  rw [singularBoundary_boundary, map_sub, eq_comm, sub_eq_zero, map_add] at h
  refine ⟨p, hp, q, hq, ?_, h⟩
  rw [show thinCollar τ 1 = openTubes τ ∩ L.complement from
    (openTubes_inter_complement hτ).symm]
  refine mem_chainsWithin_inter (singularBoundary_mem_chainsWithin hq) ?_
  rw [show singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 q = singularBoundary
      (EuclideanSpace ℝ (Fin 3)) 2 D - singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 p by
    rw [h, add_sub_cancel_left]]
  exact sub_mem hz (singularBoundary_mem_chainsWithin hp)

/-- The invariant of a field equal to the fixed one in the collars is the same on spanning chains
with the same boundary there, whatever their classes. -/
theorem fieldInvariant_eq_of_collar (hτ : L.IsOpenTubeFamily τ) (hs : ∀ i, tubeSign (τ i) ≠ 0)
    {g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))}
        {P : Finset (EuclideanSpace ℝ (Fin 3))} (hg : IsSingularField L.complement g P)
    (hgc : EqOn g (collarField τ) (thinCollar τ 1)) (hP : Disjoint (↑P) (thinCollar τ 1))
    {A : Set (EuclideanSpace ℝ (Fin 3))} {S S' : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
        (hS : S ∈ chainsWithin A 2)
    (hS' : S' ∈ chainsWithin A 2) (hA : A ⊆ L.complement \ ↑P)
    {cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
        (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush g 1
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S))
    (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin (thinCollar τ 1) 1)
    (hSS' : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S' = singularBoundary
        (EuclideanSpace ℝ (Fin 3)) 1 S) {η : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
    (hη : η ∈ chainsOf (IsSweepEdge A (thinCollar τ 1)))
    (hη' : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 η = ∑ p ∈ P, fieldIndex g p • pointChain
        p) :
    fieldInvariant g S cb η = fieldInvariant g S' cb η := by
  set K := thinCollar τ 1
  have hK : K ⊆ L.complement \ ↑P := fun x hx =>
    ⟨hτ.thinCollar_subset_complement hx, fun h => Set.disjoint_left.1 hP h hx⟩
  obtain ⟨p, hp, q, hq, hqK, hpq⟩ := exists_boundary_add_collar hτ
    (chainsWithin_mono (hA.trans sdiff_subset) (sub_mem hS hS'))
    (by rw [map_sub, hSS', sub_self])
  set A' := A ∪ K
  have hA' : A' ⊆ L.complement \ ↑P := union_subset hA hK
  have hηA' : η ∈ chainsOf (IsSweepEdge A' K) :=
    chainsOf_le (fun e he => toChain_mem_chainsOf (show IsSweepEdge A' K e from
      ⟨fun h => h.elim he.1 (he.2.2 _), fun h => h.elim he.2.1 (he.2.2 _), he.2.2⟩)) hη
  have hSA := chainsWithin_mono (B := A') subset_union_left hS
  have hS'A := chainsWithin_mono (B := A') subset_union_left hS'
  have hqA := chainsWithin_mono (B := A') subset_union_right hqK
  have h1 := fieldInvariant_eq_of_boundary_eq hg hSA (add_mem hS'A hqA) hA' hcb hb hp
    (show singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 p = S -
        (S' + singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 q) by
      rw [sub_add_eq_sub_sub, hpq, add_sub_cancel_right]) hSK hηA' hη'
  have hgA : ContinuousOn g A' := hg.continuousOn.mono fun x hx => (hA' hx).1
  have hneA : MapsTo g A' ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun x hx => hg.ne_zero x
      (hA' hx).1 (hA' hx).2
  have hd := fieldPush_sub_mem hgA hneA hS'A hcb (hSS'.symm ▸ hb)
  have hq0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1
      (fieldPush g 2 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 q)) = 0 := by
    rw [singularBoundary_fieldPush hgA hqA, singularBoundary_boundary, map_zero]
  have h2 : sphereDegree (fieldPush g 2 (S' + singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 q) -
      cb) =
      sphereDegree (fieldPush g 2 S' - cb) := by
    rw [map_add, add_sub_right_comm,
      sphereDegree_add hd.1 hd.2 (fieldPush_mem hgA hneA hqA) hq0,
      show sphereDegree (fieldPush g 2 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 q)) = 0 by
        rw [fieldPush_congr hgc hqK]; exact fieldDegree_collarField_eq_zero hτ hs hq hqK,
      add_zero]
  have h3 : sweepDegree (S' + singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 q) η = sweepDegree S' η
      := by
    rw [sweepDegree_add_left hS'A (hSS'.symm ▸ hSK) hqA
      (by rw [singularBoundary_boundary]; exact zero_mem _) hηA',
      sweepDegree_eq_zero_of_avoid hqK hηA', add_zero]
  rw [h1]
  simp only [fieldInvariant, h2, h3]

/-- Adding to a spanning chain and, through the fixed field, to its filling a chain of the collars
keeps the invariant of a field equal to the fixed one there. -/
theorem fieldInvariant_add_collar {g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))}
    (hgc : EqOn g (collarField τ) (thinCollar τ 1))
    {A : Set (EuclideanSpace ℝ (Fin 3))} {S w : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
        (hS : S ∈ chainsWithin A 2)
    (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin (thinCollar τ 1) 1)
    (hw : w ∈ chainsWithin (thinCollar τ 1) 2) (cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2)
    {η : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
        (hη : η ∈ chainsOf (IsSweepEdge A (thinCollar τ 1))) :
    fieldInvariant g (S + w) (cb + fieldPush (collarField τ) 2 w) η =
      fieldInvariant g S cb η := by
  have hη' : η ∈ chainsOf (IsSweepEdge (A ∪ thinCollar τ 1) (thinCollar τ 1)) :=
    chainsOf_le (fun e he => toChain_mem_chainsOf
      (show IsSweepEdge (A ∪ thinCollar τ 1) (thinCollar τ 1) e from
        ⟨fun h => h.elim he.1 (he.2.2 _), fun h => h.elim he.2.1 (he.2.2 _), he.2.2⟩)) hη
  have h : sweepDegree (S + w) η = sweepDegree S η := by
    rw [sweepDegree_add_left (chainsWithin_mono subset_union_left hS) hSK
      (chainsWithin_mono subset_union_right hw) (singularBoundary_mem_chainsWithin hw) hη',
      sweepDegree_eq_zero_of_avoid hw hη', add_zero]
  simp only [fieldInvariant, h, map_add, fieldPush_congr hgc hw, add_sub_add_right_eq_sub]

/-- A loop moved along a second parameter gives curves that differ by a boundary. -/
theorem exists_boundary_eq_curveEdge_sub (J : C(Circle × ℝ, (EuclideanSpace ℝ (Fin 3))))
    {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hJ : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, J (a, s) ∈ U) {γ₀ γ₁ : ℝ → (EuclideanSpace ℝ (Fin 3))}
        (h₀c : Continuous γ₀)
    (h₁c : Continuous γ₁) (h₀ : ∀ t : unitInterval, J (circlePath t, 0) = γ₀ t)
    (h₁ : ∀ t : unitInterval, J (circlePath t, 1) = γ₁ t) :
    ∃ w ∈ chainsWithin U 2, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 w =
      (curveEdge γ₁ h₁c).toChain - (curveEdge γ₀ h₀c).toChain := by
  let c : singularChains Circle 1 := (Canon.pathSimplex circlePath.toContinuousMap).toChain
  have hc : singularBoundary Circle 0 c = 0 := by rw [singularBoundary_pathSimplex]; simp
  let J' : C(Circle × ℝ, (EuclideanSpace ℝ (Fin 3))) := J.comp
      ⟨fun q => (q.1, ↑(projIcc (0 : ℝ) 1 zero_le_one q.2)),
    continuous_fst.prodMk ((continuous_subtype_val.comp
      (continuous_projIcc (h := zero_le_one' ℝ))).comp continuous_snd)⟩
  refine ⟨pushChain J' 2 (prismChain Circle 1 1 c), pushChain_mem J'
    (fun q => hJ q.1 _ (projIcc 0 1 zero_le_one q.2).2) _, ?_⟩
  rw [← pushChain_singularBoundary, singularBoundary_prismChain, hc, map_zero, sub_zero,
    map_sub, ← pushChain_comp, ← pushChain_comp, pushChain_toChain, pushChain_toChain]
  exact congrArg₂ (fun a b => SingularSimplex.toChain a - SingularSimplex.toChain b)
    (ContinuousMap.ext fun t => by
      show J (_, ↑(projIcc (0 : ℝ) 1 zero_le_one 1)) = _
      rw [projIcc_right]; exact h₁ _)
    (ContinuousMap.ext fun t => by
      show J (_, ↑(projIcc (0 : ℝ) 1 zero_le_one 0)) = _
      rw [projIcc_left]; exact h₀ _)

/-- The longitudes with meridians at two radii differ by a boundary in the collars. -/
theorem exists_boundary_eq_tubeBoundary_sub (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents)
    (a : Fin L.numComponents → ℤ) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {R : ℝ} (hrR : r < R)
    (hr'R : r' < R) :
    ∃ w ∈ chainsWithin (thinCollar τ R) 2,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 w = tubeBoundary hτ i a r' - tubeBoundary hτ i
          a r := by
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (1 - s) * r + s * r' ∧ (1 - s) * r + s * r' < R :=
    fun s hs => by
      rcases eq_or_lt_of_le hs.1 with rfl | h
      · simpa using ⟨hr, hrR⟩
      · constructor <;> nlinarith [hs.2, mul_lt_mul_of_pos_left hr'R h, mul_pos h hr']
  have hmem : ∀ j u (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ a : Circle,
      τ j (u, (((1 - s) * r + s * r' : ℝ) : ℂ) * a) ∈ thinCollar τ R := fun j u s hs' a =>
    ⟨j, _, mul_ne_zero (Complex.ofReal_ne_zero.2 (hs s hs').1.ne') (Circle.coe_ne_zero _), by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hs s hs').1.le]
      exact (hs s hs').2, rfl⟩
  let ρ : C(Circle × ℝ, ℂ) := ⟨fun q => (((1 - q.2) * r + q.2 * r' : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (by fun_prop)⟩
  obtain ⟨P, hP, hPb⟩ : ∃ P ∈ chainsWithin (thinCollar τ R) 2, singularBoundary
      (EuclideanSpace ℝ (Fin 3)) 1 P =
      tubeLongitudeChain hτ i r' - tubeLongitudeChain hτ i r := by
    refine exists_boundary_eq_curveEdge_sub
      ⟨fun q => onSolidTorus (τ i) (q.1, ρ q),
        (continuous_onSolidTorus (hτ.periodic i) (hτ.smooth i).continuous).comp
          (continuous_fst.prodMk ρ.continuous)⟩ (fun a s hs' => ?_) _ _
      (fun t => ?_) fun t => ?_
    · show τ i _ ∈ thinCollar τ R
      simpa [ρ] using hmem i _ s hs' 1
    all_goals
      show onSolidTorus (τ i) _ = _
      refine Eq.trans ?_ (onSolidTorus_tubeCover (hτ.periodic i) ((t : ℝ), _))
      simp [ρ]
      rfl
  choose Q hQ hQb using fun j => exists_boundary_eq_curveEdge_sub
    (⟨fun q => τ j (0, ρ q * q.1), (hτ.smooth j).continuous.comp
      (continuous_const.prodMk (ρ.continuous.mul (continuous_subtype_val.comp continuous_fst)))⟩ :
        C(Circle × ℝ, (EuclideanSpace ℝ (Fin 3)))) (U := thinCollar τ R)
            (fun b s hs' => hmem j 0 s hs' b)
    (γ₀ := fun t => τ j (0, r * unitPoint t)) (γ₁ := fun t => τ j (0, r' * unitPoint t))
    ((hτ.smooth j).continuous.comp
      (continuous_const.prodMk (continuous_const.mul contDiff_unitPoint.continuous)))
    ((hτ.smooth j).continuous.comp
      (continuous_const.prodMk (continuous_const.mul contDiff_unitPoint.continuous)))
    (fun t => by simp [ρ, circlePath, unitPoint]) fun t => by simp [ρ, circlePath, unitPoint]
  refine ⟨P + ∑ j, a j • Q j, add_mem hP (sum_mem fun j _ => zsmul_mem (hQ j) _), ?_⟩
  simp only [map_add, map_sum, map_zsmul, hPb, hQb, tubeBoundary, tubeMeridianChain,
    zsmul_sub, Finset.sum_sub_distrib]
  abel

end Canon.FieldDegree

end
