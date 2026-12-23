/-
Surgery along a framed circle of the 3-sphere is surgery on a framed knot.
-/
import Canon.Kirby.Surgery
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TraceSphere
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Surgery

/-!
# Surgery along framed circles and on framed knots

Milnor's surgery along a framed circle of a closed oriented three-manifold, in which a handle is
glued in smoothly, is the Dehn surgery along the parallels of its tube.  So in the three-sphere
every framed knot has a framed circle the surgery along which is the surgery on the framed knot.

## Main results

* `SharedLemmasB.FramedCircle.exists_gluing`: a surgery along the framed circle of a tube is the
  complement of the knot with a handle glued in.
* `SharedLemmasB.FramedCircle.isDehnSurgeryVia_of_gluing`: this is a Dehn surgery.
* `SharedLemmasB.FramedCircle.isSurgery_of_isSurgery_traceSphere`: in the three-sphere it is the
  surgery on a framed knot.
* `SharedLemmasB.FramedCircle.exists_embedding_isSurgery`: every framed knot has such a circle.
-/

open Set Metric Filter FloerAnalysis
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace SharedLemmasB.FramedCircle

/-- An injective local diffeomorphism of the complement of a closed set has an inverse which is
smooth on its image. -/
theorem exists_inverse {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [Nonempty N] {i : N → M} {B : Set N}
    (hB : IsClosed B) (hloc : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ i Bᶜ) (hinj : InjOn i Bᶜ) :
    ∃ j : M → N, ∀ y ∉ B, j (i y) = y ∧ ContMDiffAt (𝓡 3) (𝓡 3) ∞ j (i y) := by
  refine ⟨Function.invFunOn i Bᶜ, fun y hy => ⟨hinj.leftInvOn_invFunOn hy, ?_⟩⟩
  obtain ⟨Φ, hyΦ, hΦ⟩ := hloc ⟨y, hy⟩
  have hiy : i y = Φ y := hΦ hyΦ
  have ht : i y ∈ Φ.target := hiy ▸ Φ.map_source hyΦ
  have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ.symm (i y) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds ht)
  have hys : Φ.symm (i y) = y := by
    rw [hiy]
    exact Φ.left_inv hyΦ
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_target.mem_nhds ht, hs.continuousAt.preimage_mem_nhds
    (hB.isOpen_compl.mem_nhds (show Φ.symm (i y) ∈ Bᶜ by rwa [hys]))] with x hx hxB
  have hix : i (Φ.symm x) = x := (hΦ (Φ.symm.map_source hx)).trans (Φ.right_inv hx)
  exact (congrArg (Function.invFunOn i Bᶜ) hix.symm).trans (hinj.leftInvOn_invFunOn hxB)

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  (hT : T.PreservesOrientation X.orientation)
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o' : Manifold.Orientation (𝓡 3) N}

/-- A point of the tube off the knot in the coordinates of the handle. -/
theorem attach_eq (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    attach T ((‖w‖ : ℂ) * Complex.exp (t * Complex.I), (‖w‖ : ℂ) * (conj w / ‖w‖)) =
      T 0 (t, w) := by
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  rw [mul_div_cancel₀ _ hn, attach, Complex.arg_real_mul _ (norm_pos_iff.2 hw), Complex.conj_conj,
    ← Circle.coe_exp]
  exact T.apply_arg_exp 0 t w

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The belt sphere of the handle in complex coordinates. -/
theorem exists_handle {i : N → X.carrier} {B : Set N}
    (h : (traceSphere T hT).IsBeltSphere i B) :
    ∃ g : ℂ × Circle → N, InjOn g (closedBall 0 1 ×ˢ univ) ∧
      ContinuousOn g (ball 0 1 ×ˢ univ) ∧ B = g '' ({0} ×ˢ univ) ∧
      ∀ z v, z ∈ closedBall (0 : ℂ) 1 → z ≠ 0 →
        i (g (z, v)) = attach T (z, (‖z‖ : ℂ) * v) := by
  obtain ⟨G, hGinj, hGsm, -, hB, hG⟩ := h
  let P : ℂ × Circle → EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun p => (planeIso.symm p.1, ⟨planeIso.symm p.2, by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, Circle.norm_coe]⟩)
  have hPc : Continuous P := by fun_prop
  have hPinj : Function.Injective P := fun p q e =>
    Prod.ext (planeIso.symm.injective (congrArg Prod.fst e)) (Subtype.ext
      (planeIso.symm.injective (congrArg (fun r => (r.2 : EuclideanSpace ℝ (Fin 2))) e)))
  refine ⟨G ∘ P, hGinj.comp hPinj.injOn fun p hp => ⟨?_, trivial⟩,
    hGsm.continuousOn.comp hPc.continuousOn fun p hp => ⟨?_, trivial⟩, ?_, fun z v hz hz0 => ?_⟩
  · rw [mem_closedBall_zero_iff]
    exact (planeIso.symm.norm_map _).trans_le (mem_closedBall_zero_iff.1 hp.1)
  · rw [mem_ball_zero_iff]
    exact (planeIso.symm.norm_map _).trans_lt (mem_ball_zero_iff.1 hp.1)
  · rw [hB, image_comp]
    refine congrArg (image G) (Subset.antisymm ?_ ?_)
    · rintro ⟨a, v⟩ ⟨ha, -⟩
      obtain rfl : a = 0 := ha
      exact ⟨(0, ⟨planeIso v, mem_sphere_zero_iff_norm.2
        ((planeIso.norm_map _).trans (norm_eq_of_mem_sphere v))⟩), ⟨rfl, trivial⟩,
          Prod.ext (map_zero planeIso.symm) (Subtype.ext (planeIso.symm_apply_apply _))⟩
    · rintro _ ⟨⟨z, v⟩, ⟨hz, -⟩, rfl⟩
      obtain rfl : z = 0 := hz
      exact ⟨map_zero planeIso.symm, trivial⟩
  · have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    let u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨‖z‖⁻¹ • planeIso.symm z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, planeIso.symm.norm_map,
        inv_mul_cancel₀ hpos.ne']⟩
    let w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨‖z‖ • planeIso.symm v, by
      rw [mem_closedBall_zero_iff, norm_smul, norm_norm, planeIso.symm.norm_map, Circle.norm_coe,
        mul_one]
      exact mem_closedBall_zero_iff.1 hz⟩
    have key := hG u (P (z, v)).2 w ‖z‖ ⟨hpos, mem_closedBall_zero_iff.1 hz⟩ rfl
    rw [show ‖z‖ • (u : EuclideanSpace ℝ (Fin 2)) = planeIso.symm z from
      smul_inv_smul₀ hpos.ne' _] at key
    refine key.trans ?_
    show T 0 (Complex.arg (planeIso (‖z‖⁻¹ • planeIso.symm z)),
      conj (planeIso (‖z‖ • planeIso.symm (v : ℂ)))) = T 0 (Complex.arg z, conj ((‖z‖ : ℂ) * v))
    rw [map_smul, map_smul, planeIso.apply_symm_apply, planeIso.apply_symm_apply,
      Complex.real_smul, Complex.real_smul, Complex.arg_real_mul _ (inv_pos.2 hpos)]

/-- The surgered manifold is the handle and the complement of the knot, glued along the tube. -/
theorem exists_gluing (h : (traceSphere T hT).IsSurgery o') :
    ∃ (g : ℂ × Circle → N) (j : X.carrier → N) (i : N → X.carrier),
      ContinuousOn g (closedBall 0 1 ×ˢ univ) ∧ InjOn g (closedBall 0 1 ×ˢ univ) ∧
      (∀ z v, z ∈ closedBall (0 : ℂ) 1 → z ≠ 0 → g (z, v) = j (attach T (z, (‖z‖ : ℂ) * v))) ∧
      (∀ y ∉ g '' ({0} ×ˢ univ), i y ∉ range (K 0) ∧ j (i y) = y) ∧
      ∀ x ∉ range (K 0), j x ∉ g '' ({0} ×ˢ univ) ∧ i (j x) = x ∧
        ContMDiffAt (𝓡 3) (𝓡 3) ∞ j x ∧ X.orientation.PreservesAt o' j x := by
  obtain ⟨i, B, hB', hloc, hinj, hor, him⟩ := h
  obtain ⟨g, hgi, hgc, rfl, hg⟩ := exists_handle hT hB'
  have : Nonempty N := ⟨g (0, 1)⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨j, hj⟩ := exists_inverse ((isCompact_singleton.prod isCompact_univ).image_of_continuousOn
    (hgc.mono (prod_mono_left (singleton_subset_iff.2 h0)))).isClosed hloc hinj
  have hnot : ∀ z v, z ∈ closedBall (0 : ℂ) 1 → z ≠ 0 → g (z, v) ∉ g '' ({0} ×ˢ univ) := by
    rintro z v hz hz0 ⟨⟨a, w⟩, ⟨rfl, -⟩, e⟩
    exact hz0 (congrArg Prod.fst (hgi ⟨ball_subset_closedBall h0, trivial⟩ ⟨hz, trivial⟩ e)).symm
  have hjg : ∀ z v, z ∈ closedBall (0 : ℂ) 1 → z ≠ 0 →
      g (z, v) = j (attach T (z, (‖z‖ : ℂ) * v)) := fun z v hz hz0 => by
    rw [← hg z v hz hz0, (hj _ (hnot z v hz hz0)).1]
  rw [core_traceSphere] at him
  refine ⟨g, j, i, ?_, hgi, hjg, fun y hy => ⟨him.subset ⟨y, hy, rfl⟩, (hj y hy).1⟩,
    fun x hx => ?_⟩
  · rintro ⟨z, v⟩ ⟨hz, -⟩
    by_cases hz0 : z = 0
    · subst hz0
      exact (hgc.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨h0, trivial⟩)).continuousWithinAt
    · have h1 : ContinuousAt j (attach T (z, (‖z‖ : ℂ) * v)) := by
        rw [← hg z v hz hz0]
        exact (hj _ (hnot z v hz hz0)).2.continuousAt
      have h2 : ContinuousAt (attach T) (z, (‖z‖ : ℂ) * v) :=
        (contMDiffAt_attach T hz0).continuousAt
      have h3 : Continuous fun q : ℂ × Circle => (q.1, (‖q.1‖ : ℂ) * q.2) := by fun_prop
      have h4 : ContinuousAt (fun q : ℂ × Circle => j (attach T (q.1, (‖q.1‖ : ℂ) * q.2)))
          (z, v) :=
        ContinuousAt.comp' (f := fun q : ℂ × Circle => attach T (q.1, (‖q.1‖ : ℂ) * q.2)) h1
          (ContinuousAt.comp' (f := fun q : ℂ × Circle => (q.1, (‖q.1‖ : ℂ) * q.2)) h2
            h3.continuousAt)
      refine h4.continuousWithinAt.congr_of_eventuallyEq ?_ (hjg z v hz hz0)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_compl_singleton.preimage continuous_fst).mem_nhds
          (show (z, v).1 ∈ ({0}ᶜ : Set ℂ) from hz0))] with q hq hq0
      exact hjg q.1 q.2 hq.1 hq0
  · obtain ⟨y, hy, rfl⟩ := him.superset hx
    rw [(hj y hy).1]
    refine ⟨hy, rfl, (hj y hy).2, Manifold.Orientation.PreservesAt.of_comp_left
      (o'' := X.orientation) (g := i) ?_ ?_ ?_ ((hj y hy).2.mdifferentiableAt (by simp))⟩
    · rw [(hj y hy).1]
      exact hor y hy
    · refine (Manifold.Orientation.preservesAt_id X.orientation (i y)).congr_of_eventuallyEq ?_
      filter_upwards [(K.isCompact_range_component 0).isClosed.isOpen_compl.mem_nhds hx] with x hx
      obtain ⟨y, hy, rfl⟩ := him.superset hx
      exact congrArg i (hj y hy).1.symm
    · rw [(hj y hy).1]
      exact (hloc ⟨y, hy⟩).contMDiffAt.mdifferentiableAt (by simp)

/-- Every point of the tube off the knot is a point of the handle. -/
theorem exists_handle_point (t : ℝ) {w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1) :
    ∃ p : closedBall (0 : ℂ) 1 × Circle, ‖(p.1 : ℂ)‖ = ‖w‖ ∧
      attach T (p.1, (‖(p.1 : ℂ)‖ : ℂ) * p.2) = T 0 (t, w) := by
  have hn : ‖(‖w‖ : ℂ) * Complex.exp (t * Complex.I)‖ = ‖w‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
  have hv : ‖conj w / (‖w‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw)]
  refine ⟨(⟨(‖w‖ : ℂ) * Complex.exp (t * Complex.I), mem_closedBall_zero_iff.2 (hn.trans_le hw1)⟩,
    ⟨conj w / ‖w‖, mem_sphere_zero_iff_norm.2 hv⟩), hn, ?_⟩
  rw [← attach_eq t hw]
  exact congrArg (fun r : ℝ => attach T ((‖w‖ : ℂ) * Complex.exp (t * Complex.I),
    (r : ℂ) * (conj w / ‖w‖))) hn

/-- The second coordinate of the attached point has the norm of the first component. -/
theorem norm_conj_norm_mul (p : closedBall (0 : ℂ) 1 × Circle) :
    ‖conj ((‖(p.1 : ℂ)‖ : ℂ) * p.2)‖ = ‖(p.1 : ℂ)‖ := by
  rw [Complex.norm_conj, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]

/-- The exterior of the tube does not meet the circle. -/
theorem notMem_range_of_mem_exterior {x : X.carrier} (hx : x ∈ T.exterior) : x ∉ range (K 0) := by
  rintro ⟨t, rfl⟩
  rw [← T.core, T.apply_mem_exterior_iff, norm_zero] at hx
  exact absurd hx (by norm_num)

omit [IsManifold (𝓡 3) ∞ N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The gluing is a Dehn surgery along the parallel of the tube. -/
theorem isDehnSurgeryVia_of_gluing {g : ℂ × Circle → N} {j : X.carrier → N} {i : N → X.carrier}
    (hgc : ContinuousOn g (closedBall 0 1 ×ˢ univ)) (hgi : InjOn g (closedBall 0 1 ×ˢ univ))
    (hjg : ∀ z v, z ∈ closedBall (0 : ℂ) 1 → z ≠ 0 → g (z, v) = j (attach T (z, (‖z‖ : ℂ) * v)))
    (hi : ∀ y ∉ g '' ({0} ×ˢ univ), i y ∉ range (K 0) ∧ j (i y) = y)
    (hj : ∀ x ∉ range (K 0), j x ∉ g '' ({0} ×ˢ univ) ∧ i (j x) = x ∧ ContinuousAt j x) :
    Manifold3.IsDehnSurgeryVia T (fun _ => 0) (fun _ => 1) (fun x : T.exterior => j x)
      fun _ p => g (p.1, p.2) := by
  have hext := fun x : T.exterior => notMem_range_of_mem_exterior x.2
  have : CompactSpace T.exterior := isCompact_iff_compactSpace.1 T.isClosed_exterior.isCompact
  have hmem : ∀ p : closedBall (0 : ℂ) 1 × Circle,
      ((p.1 : ℂ), p.2) ∈ closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle) := fun p => ⟨p.1.2, trivial⟩
  have htorus : ∀ k : Fin 1, (fun p : closedBall (0 : ℂ) 1 × Circle => g (p.1, p.2)) ''
      {x | ‖(x.1 : ℂ)‖ = 1} =
        (fun x : T.exterior => j x) '' (Subtype.val ⁻¹' T.boundaryTorus k) := by
    intro k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      have hx : attach T (p.1, (‖(p.1 : ℂ)‖ : ℂ) * p.2) ∈ T.boundaryTorus 0 :=
        T.apply_mem_boundaryTorus_iff.2 ⟨rfl, (norm_conj_norm_mul p).trans hp⟩
      exact ⟨⟨_, T.boundaryTorus_subset_exterior 0 hx⟩, hx,
        (hjg _ _ p.1.2 (norm_ne_zero_iff.1 (hp.trans_ne one_ne_zero))).symm⟩
    · rintro _ ⟨⟨x, hx⟩, ⟨⟨t, w⟩, ⟨-, hw⟩, hxt⟩, rfl⟩
      have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      obtain ⟨p, hp, e⟩ := exists_handle_point (T := T) t
        (norm_ne_zero_iff.1 (hw1.trans_ne one_ne_zero)) hw1.le
      exact ⟨p, hp.trans hw1, (hjg _ _ p.1.2 (norm_ne_zero_iff.1
        ((hp.trans hw1).trans_ne one_ne_zero))).trans (congrArg j (e.trans hxt))⟩
  refine ⟨fun k u => ⟨Manifold3.tubeCurve T k 0 1 u, Manifold3.tubeCurve_mem_exterior T k 0 1 u⟩,
    fun _ _ => rfl, ?_, fun _ => ?_, fun k l hkl => absurd (Subsingleton.elim k l) hkl, ?_,
    fun k => ?_, htorus, fun k u => ?_⟩
  · refine Continuous.isClosedEmbedding (continuous_iff_continuousAt.2 fun x =>
      (hj x (hext x)).2.2.comp continuous_subtype_val.continuousAt) fun x y e => Subtype.ext ?_
    rw [← (hj x (hext x)).2.1, ← (hj y (hext y)).2.1]
    exact congrArg i e
  · exact (hgc.comp_continuous (f := fun p : closedBall (0 : ℂ) 1 × Circle => ((p.1 : ℂ), p.2))
      (by fun_prop) hmem).isClosedEmbedding fun p q e =>
        Prod.ext (Subtype.ext (Prod.ext_iff.1 (hgi (hmem p) (hmem q) e)).1)
          (Prod.ext_iff.1 (hgi (hmem p) (hmem q) e)).2
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ g '' ({0} ×ˢ univ)
    · obtain ⟨⟨a, v⟩, ⟨rfl, -⟩, rfl⟩ := hy
      exact Or.inr (mem_iUnion.2 ⟨0, (⟨0, mem_closedBall_self zero_le_one⟩, v), rfl⟩)
    · by_cases hx : i y ∈ T.exterior
      · exact Or.inl ⟨⟨i y, hx⟩, (hi y hy).2⟩
      · obtain ⟨k, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 (not_not.1 hx)
        obtain rfl : k = 0 := Subsingleton.elim k 0
        have hw0 : w ≠ 0 := by
          rintro rfl
          exact (hi y hy).1 (by rw [← e, T.core]; exact mem_range_self t)
        obtain ⟨p, hp, hp'⟩ := exists_handle_point (T := T) t hw0 (mem_ball_zero_iff.1 hw).le
        refine Or.inr (mem_iUnion.2 ⟨0, p, (hjg _ _ p.1.2 (norm_ne_zero_iff.1
          (hp.trans_ne (norm_ne_zero_iff.2 hw0)))).trans ?_⟩)
        rw [hp', e, (hi y hy).2]
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    refine Subset.antisymm ?_ fun y hy => ⟨image_subset_range _ _ hy, ?_⟩
    · rintro _ ⟨⟨x, rfl⟩, ⟨p, hp⟩⟩
      have hp' : g (p.1, p.2) = j x := hp
      have hp0 : (p.1 : ℂ) ≠ 0 := fun h =>
        (hj x (hext x)).1 (hp' ▸ ⟨((p.1 : ℂ), p.2), ⟨h, trivial⟩, rfl⟩)
      have hw0 : conj ((‖(p.1 : ℂ)‖ : ℂ) * p.2) ≠ 0 :=
        norm_ne_zero_iff.1 ((norm_conj_norm_mul p).trans_ne (norm_ne_zero_iff.2 hp0))
      have hoff : attach T (p.1, (‖(p.1 : ℂ)‖ : ℂ) * p.2) ∉ range (K 0) := by
        rintro ⟨s, hs⟩
        rw [← T.core] at hs
        exact hw0 (T.disc_eq_of_apply_eq hs).symm
      have hx : attach T (p.1, (‖(p.1 : ℂ)‖ : ℂ) * p.2) = x := by
        have h := congrArg i ((hjg _ _ p.1.2 hp0).symm.trans hp')
        rwa [(hj _ hoff).2.1, (hj x (hext x)).2.1] at h
      have hx1 : 1 ≤ ‖(p.1 : ℂ)‖ := by
        have h := x.2
        rw [← hx] at h
        exact (T.apply_mem_exterior_iff.1 h).trans_eq (norm_conj_norm_mul p)
      refine ⟨x, ?_, rfl⟩
      show (x : X.carrier) ∈ T.boundaryTorus 0
      rw [← hx]
      exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, (norm_conj_norm_mul p).trans
        (le_antisymm (mem_closedBall_zero_iff.1 p.1.2) hx1)⟩
    · rw [← htorus 0] at hy
      exact image_subset_range _ _ hy
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    refine (hjg _ _ (Manifold3.solidTorusMeridian u).1.2 (Circle.coe_ne_zero u)).trans
      (congrArg j ?_)
    simp [Manifold3.solidTorusMeridian, Manifold3.tubeCurve, attach, Circle.norm_coe]

/-- The three-sphere with a point. -/
abbrev basedSphere : BasedThreeManifold :=
  haveI : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast)
        0 zero_le_one)
  { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    orientation := Manifold.sphereOrientation 3
    basepoint := ⟨EuclideanSpace.single 0 1, by simp⟩ }

/-- **Surgery on the three-sphere along the framed circle of a tube** is the surgery on the framed
knot, if the parallel of the tube has the framing as its linking number with the knot. -/
theorem isSurgery_of_isSurgery_traceSphere
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Knot.Tube L.toLink} (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hL : (T.corePair 0).sphereLinkingNumber 0 1 = L.framing 0)
    (h : (traceSphere (X := basedSphere) T hT).IsSurgery o') : Kirby.IsSurgery L N o' := by
  obtain ⟨g, j, i, hgc, hgi, hjg, hi, hj⟩ := exists_gluing (X := basedSphere) hT h
  obtain ⟨e, he⟩ := Kirby.Trace.exists_homeomorph_boundary_tube T
    (isDehnSurgeryVia_of_gluing (X := basedSphere) hgc hgi hjg hi fun x hx =>
      ⟨(hj x hx).1, (hj x hx).2.1, (hj x hx).2.2.1.continuousAt⟩)
  have hoff : ∀ x ∉ T.closedTube, x ∉ range (L.toLink 0) := by
    rintro _ hx ⟨t, rfl⟩
    rw [← T.core] at hx
    exact hx (mem_iUnion.2 ⟨0, (t, 0), ⟨trivial, mem_closedBall_self zero_le_one⟩, rfl⟩)
  exact ⟨inferInstance, T, fun k => by rwa [Subsingleton.elim k 0], e, j,
    fun x hx => he ⟨x, hx⟩, fun x hx => (hj x (hoff x hx)).2.2.1.contMDiffWithinAt,
    fun x hx => (hj x (hoff x hx)).2.2.2⟩

/-- **Every framed knot of the three-sphere has a framed circle** with the knot as its core, the
surgery along which is the surgery on the framed knot. -/
theorem exists_embedding_isSurgery
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ S : Manifold.FramedSphere.Embedding (Manifold.sphereOrientation 3) 1 2,
      S.core = range (L.toLink 0) ∧
        ∀ (N : Type*) [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
          [IsManifold (𝓡 3) ∞ N] (o' : Manifold.Orientation (𝓡 3) N),
          S.IsSurgery o' → Kirby.IsSurgery L N o' := by
  obtain ⟨T, hT, hL⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  exact ⟨traceSphere (X := basedSphere) T hT, core_traceSphere (X := basedSphere) T hT,
    fun N _ _ _ _ o' h => isSurgery_of_isSurgery_traceSphere hT (hL 0) h⟩

end SharedLemmasB.FramedCircle

end
