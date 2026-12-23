import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.PuncturedSphere
import Canon.Other.Proofs.Lemmas.Manifold.PL.ConeExtension
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscImage
import Canon.Other.Proofs.Lemmas.Manifold.PL.LinkSurface
import Canon.Other.Proofs.Lemmas.Manifold.PL.SquareHemisphere
import Mathlib.Analysis.Convex.Join

/-!
# Charts at the vertices of a complex with discs and spheres as links

A complex of tetrahedra in which the triangles opposite every vertex form a disc or a sphere is a
piecewise-linear three-manifold: the link is carried piecewise affinely onto a half or the whole of
the boundary of a pyramid about the origin, and the open star follows along the segments from the
vertex.

## Main results

* `Canon.isPLManifoldSet_of_links`
-/

open Set Topology
open Canon.TriangleSurface

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a triangle the segments from its centre to the sides meet only there and fill it. -/
theorem exists_cone_triangle [DecidableEq E] {t : Finset E}
    (ht : AffineIndependent ℝ ((↑) : t → E)) (hc : t.card = 3) :
    ∃ (b : E) (Λ : Set (E →ᴬ[ℝ] ℝ)), Λ.Finite ∧
      (∀ y ∈ ⋃ e ∈ t.powersetCard 2, convexHull ℝ (e : Set E), ∃ ℓ ∈ Λ, ℓ b = 0 ∧ ℓ y = 1) ∧
      (∀ y ∈ ⋃ e ∈ t.powersetCard 2, convexHull ℝ (e : Set E),
        ∀ z ∈ ⋃ e ∈ t.powersetCard 2, convexHull ℝ (e : Set E),
          ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1,
            b + r • (y - b) = b + s • (z - b) → y = z ∧ r = s) ∧
      coneOver b (⋃ e ∈ t.powersetCard 2, convexHull ℝ (e : Set E)) = convexHull ℝ (t : Set E) := by
  classical
  choose c hc' using fun k : E =>
    exists_affine_interpolation ht fun p => if p = k then (1 : ℝ) else 0
  set b := ∑ p ∈ t, (1 / 3 : ℝ) • p with hb
  have hw : ∑ _p ∈ t, (1 / 3 : ℝ) = 1 := by simp [hc]
  have hcb : ∀ k ∈ t, c k b = 1 / 3 := fun k hk => by
    rw [hb, affine_sum_smul _ hw, Finset.sum_congr rfl fun p hp => by rw [hc' k p hp]]
    simp [hk]
  have hcnn : ∀ k ∈ t, ∀ y ∈ convexHull ℝ (t : Set E), 0 ≤ c k y := fun k _ y hy => by
    refine (convexHull_min (fun p hp => ?_)
      ((convex_Ici (0 : ℝ)).affine_preimage (c k : E →ᵃ[ℝ] ℝ)) hy : y ∈ _)
    show 0 ≤ c k p
    rw [hc' k p hp]
    split_ifs <;> norm_num
  have hside : ∀ y ∈ ⋃ e ∈ t.powersetCard 2, convexHull ℝ (e : Set E),
      y ∈ convexHull ℝ (t : Set E) ∧ ∃ k ∈ t, c k y = 0 := by
    intro y hy
    obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hy
    obtain ⟨het, hec⟩ := Finset.mem_powersetCard.1 he
    obtain ⟨k, hkt, hke⟩ := Finset.exists_mem_notMem_of_card_lt_card (show e.card < t.card by omega)
    refine ⟨convexHull_mono (Finset.coe_subset.2 het) hye, k, hkt, ?_⟩
    refine (convexHull_min (fun p hp => ?_)
      ((convex_singleton (0 : ℝ)).affine_preimage (c k : E →ᵃ[ℝ] ℝ)) hye : y ∈ _)
    show c k p = 0
    rw [hc' k p (het hp), if_neg]
    rintro rfl
    exact hke hp
  have hseg : ∀ k (y : E) (r : ℝ), c k (b + r • (y - b)) = c k b + r * (c k y - c k b) := by
    intro k y r
    have h := (c k : E →ᵃ[ℝ] ℝ).apply_lineMap b y r
    rwa [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', smul_eq_mul,
      add_comm _ b, add_comm (r * _)] at h
  refine ⟨b, (fun k => ContinuousAffineMap.const ℝ E 1 - (3 : ℝ) • c k) '' t,
    t.finite_toSet.image _, fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨-, k, hk, h0⟩ := hside y hy
    exact ⟨_, mem_image_of_mem _ hk, by simp [hcb k hk], by simp [h0]⟩
  · intro y hy z hz r hr s hs h
    obtain ⟨hyt, i, hi, hi0⟩ := hside y hy
    obtain ⟨hzt, j, hj, hj0⟩ := hside z hz
    have h1 := congrArg (c i) h
    have h2 := congrArg (c j) h
    rw [hseg, hseg, hi0, hcb i hi] at h1
    rw [hseg, hseg, hj0, hcb j hj] at h2
    have hrs : r = s := le_antisymm
      (by nlinarith [hcnn i hi z hzt, hs.1]) (by nlinarith [hcnn j hj y hyt, hr.1])
    refine ⟨?_, hrs⟩
    rw [hrs] at h
    exact sub_left_injective (smul_right_injective E hs.1.ne' (add_left_cancel h))
  · have hbt : b ∈ convexHull ℝ (t : Set E) :=
      Finset.mem_convexHull'.2 ⟨fun _ => 1 / 3, fun _ _ => by norm_num, hw, rfl⟩
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
      exact (convex_convexHull ℝ _).add_smul_sub_mem hbt (hside y hy).1 hr
    obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
    obtain ⟨k, hk, hmin⟩ := t.exists_min_image w (Finset.card_pos.1 (by omega))
    have hk3 : 3 * w k ≤ 1 := by
      rw [← hw1]
      calc 3 * w k = ∑ _p ∈ t, w k := by simp [hc]
        _ ≤ _ := Finset.sum_le_sum hmin
    rcases (sub_nonneg.2 hk3).eq_or_lt with h0 | hpos
    · have hall : ∀ p ∈ t, w p = w k := by
        have hsum : ∑ p ∈ t, (w p - w k) = 0 := by
          rw [Finset.sum_sub_distrib, hw1]
          simp [hc]
          linarith
        exact fun p hp => sub_eq_zero.1
          ((Finset.sum_eq_zero_iff_of_nonneg fun p hp => sub_nonneg.2 (hmin p hp)).1 hsum p hp)
      obtain ⟨e, het, hec⟩ := Finset.exists_subset_card_eq (show 2 ≤ t.card by omega)
      obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < e.card by omega)
      refine ⟨(y, 0), ⟨mem_biUnion (Finset.mem_powersetCard.2 ⟨het, hec⟩)
        (subset_convexHull ℝ _ hy), by simp⟩, ?_⟩
      show b + (0 : ℝ) • (y - b) = ∑ p ∈ t, w p • p
      rw [zero_smul, add_zero, hb]
      exact Finset.sum_congr rfl fun p hp => by rw [hall p hp]; congr 1; linarith
    · set r := 1 - 3 * w k with hr
      set u : E → ℝ := fun p => (w p - w k) / r
      have hu1 : ∑ p ∈ t, u p = 1 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, hw1]
        simp [hc, ← hr, hpos.ne']
      refine ⟨(∑ p ∈ t, u p • p, r), ⟨mem_biUnion (Finset.mem_powersetCard.2
        ⟨Finset.erase_subset k t, by rw [Finset.card_erase_of_mem hk, hc]⟩) ?_,
          hpos.le, by linarith [hw0 k hk]⟩, ?_⟩
      · have huk : u k = 0 := by simp [u]
        exact Finset.mem_convexHull'.2 ⟨u,
          fun p hp => div_nonneg (sub_nonneg.2 (hmin p (Finset.mem_of_mem_erase hp))) hpos.le,
          by rw [Finset.sum_erase _ huk, hu1],
          by rw [Finset.sum_erase _ (by rw [huk, zero_smul])]⟩
      · show b + r • (∑ p ∈ t, u p • p - b) = ∑ p ∈ t, w p • p
        rw [hb, smul_sub, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [smul_smul, smul_smul, ← sub_smul, ← add_smul]
        congr 1
        simp only [u]
        field_simp
        rw [hr]
        ring

variable [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} {v : E}

/-- A disc of triangles of a complex has piecewise-affine coordinates on the upper hemisphere, its
boundary going to the equator. -/
theorem exists_bijOn_hemisphere {D : Finset (Finset E)} (hD : IsDisc D)
    (hDK : ∀ q ∈ D, q ∈ K.faces) :
    ∃ φ : E → Fin 3 → ℝ, IsPiecewiseAffineBijOn φ (⋃ q ∈ D, convexHull ℝ (q : Set E))
        {y | squareGauge y = 1 ∧ 0 ≤ y 0} ∧
      φ '' (⋃ e ∈ boundary D, convexHull ℝ (e : Set E)) =
        {y | squareGauge y = 1 ∧ y 0 = 0} := by
  obtain ⟨j, hj, hrim⟩ := hD.exists_bijOn_plBall (g := id) (fun q hq => K.indep (hDK q hq))
    fun s hs t ht => by
      simpa only [image_id, Finset.coe_inter] using
        K.inter_subset_convexHull (hDK s hs) (hDK t ht)
  simp only [image_id] at hj hrim
  obtain ⟨-, g, -, -, hg, hgj⟩ :=
    exists_complex_image_plBall hj.isPiecewiseAffineOn hj.bijOn.injOn
  rw [hj.bijOn.image_eq] at hg
  have hgb : BijOn g (⋃ q ∈ D, convexHull ℝ (q : Set E)) (plBall 2) := by
    refine ⟨fun x hx => ?_, fun x hx y hy h => ?_,
      fun a ha => ⟨j a, hj.bijOn.mapsTo ha, hgj ha⟩⟩
    · obtain ⟨a, ha, rfl⟩ := hj.bijOn.surjOn hx
      rwa [hgj ha]
    · obtain ⟨a, ha, rfl⟩ := hj.bijOn.surjOn hx
      obtain ⟨a', ha', rfl⟩ := hj.bijOn.surjOn hy
      rw [hgj ha, hgj ha'] at h
      rw [h]
  refine ⟨hemisphereMap ∘ g, isPiecewiseAffineBijOn_hemisphereMap.comp ⟨hg, hgb⟩, ?_⟩
  rw [← hrim, ← image_comp]
  refine Subset.antisymm ?_ fun y ⟨hy1, hy0⟩ => ?_
  · rintro _ ⟨a, ha, rfl⟩
    have hab := plSphere_subset_plBall 1 ha
    simp only [Function.comp_apply, hgj hab]
    exact ⟨(isPiecewiseAffineBijOn_hemisphereMap.bijOn.mapsTo hab).1,
      (hemisphereMap_zero_iff hab).2 ha⟩
  · obtain ⟨a, ha, rfl⟩ := isPiecewiseAffineBijOn_hemisphereMap.bijOn.surjOn ⟨hy1, hy0.ge⟩
    exact ⟨a, (hemisphereMap_zero_iff ha).1 hy0, by simp only [Function.comp_apply, hgj ha]⟩

/-- A sphere of triangles of a complex has piecewise-affine coordinates on the unit sphere of the
gauge. -/
theorem exists_bijOn_gaugeSphere {L : Finset (Finset E)} (hL : IsSurface L) (hc : IsConnected L)
    (hb : boundary L = ∅) (hχ : eulerChar L = 2) (hLK : ∀ q ∈ L, q ∈ K.faces) :
    ∃ φ : E → Fin 3 → ℝ, IsPiecewiseAffineBijOn φ (⋃ q ∈ L, convexHull ℝ (q : Set E))
      {y | squareGauge y = 1} := by
  classical
  obtain ⟨t, ht⟩ := hc.1
  obtain ⟨hD, hbd⟩ := hL.isDisc_erase hc hb hχ ht
  obtain ⟨φ, hφ, hrim⟩ := exists_bijOn_hemisphere hD fun q hq => hLK q (Finset.mem_of_mem_erase hq)
  rw [hbd] at hrim
  obtain ⟨b, Λ, hΛ, hℓ, huniq, hcone⟩ := exists_cone_triangle (K.indep (hLK t ht)) (hL.card_eq t ht)
  set R := ⋃ e ∈ t.powersetCard 2, convexHull ℝ (e : Set E) with hR
  set D := ⋃ q ∈ L.erase t, convexHull ℝ (q : Set E) with hD'
  have hRc : IsCompact R := (t.powersetCard 2).finite_toSet.isCompact_biUnion fun e _ =>
    e.finite_toSet.isCompact_convexHull ℝ
  have hDt : D ∩ convexHull ℝ (t : Set E) = R := by
    refine Subset.antisymm ?_ fun x hx => ⟨?_, ?_⟩
    · rintro x ⟨hxD, hxt⟩
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hxD
      have hqc := hL.card_eq q (Finset.mem_of_mem_erase hq)
      have htc := hL.card_eq t ht
      have hne : q ∩ t ≠ t := fun h => (Finset.mem_erase.1 hq).1
        (Finset.eq_of_subset_of_card_le (Finset.inter_eq_right.1 h) (by omega)).symm
      have hlt := Finset.card_lt_card (Finset.inter_subset_right.ssubset_of_ne hne)
      obtain ⟨e, he1, he2, hec⟩ := Finset.exists_subsuperset_card_eq
        (Finset.inter_subset_right : q ∩ t ⊆ t) (show (q ∩ t).card ≤ 2 by omega) (by omega)
      refine mem_biUnion (Finset.mem_powersetCard.2 ⟨he2, hec⟩) (convexHull_mono
        (Finset.coe_subset.2 he1) ?_)
      rw [Finset.coe_inter]
      exact K.inter_subset_convexHull (hLK q (Finset.mem_of_mem_erase hq)) (hLK t ht) ⟨hxq, hxt⟩
    · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
      obtain ⟨-, u, hu, heu⟩ := mem_edges.1 (boundary_subset_edges (hbd ▸ he))
      exact mem_biUnion hu (convexHull_mono (Finset.coe_subset.2 heu) hxe)
    · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
      exact convexHull_mono (Finset.coe_subset.2 (Finset.mem_powersetCard.1 he).1) hxe
  have hRD : R ⊆ D := fun x hx => (hDt.ge hx).1
  obtain ⟨h, hh, hval⟩ := exists_isPiecewiseAffineOn_coneOver hRc
    (hφ.isPiecewiseAffineOn.mono hRD) b (![-1, 0, 0] : Fin 3 → ℝ) hΛ hℓ huniq
  rw [hcone] at hh
  have hφR : ∀ y ∈ R, squareGauge (φ y) = 1 ∧ φ y 0 = 0 := fun y hy =>
    hrim.subset (mem_image_of_mem φ hy)
  have hone : ∀ y, b + (1 : ℝ) • (y - b) = y := fun y => by rw [one_smul, add_sub_cancel]
  have hz0 : ∀ y ∈ R, ∀ s : ℝ, (![-1, 0, 0] + s • (φ y - ![-1, 0, 0]) : Fin 3 → ℝ) 0 = s - 1 := by
    intro y hy s
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Matrix.cons_val_zero, smul_eq_mul,
      (hφR y hy).2]
    ring
  have hz : ∀ y : E, ∀ s : ℝ, ![(![-1, 0, 0] + s • (φ y - ![-1, 0, 0]) : Fin 3 → ℝ) 1,
      (![-1, 0, 0] + s • (φ y - ![-1, 0, 0]) : Fin 3 → ℝ) 2] = s • ![φ y 1, φ y 2] := fun y s =>
    funext fun i => by fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
  have hlow : IsPiecewiseAffineBijOn h (convexHull ℝ (t : Set E))
      {y | squareGauge y = 1 ∧ y 0 ≤ 0} := by
    refine ⟨hh, ?_⟩
    rw [← hcone]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
      obtain ⟨h1, h0⟩ := hφR y hy
      rw [squareGauge, h0, abs_zero, zero_add] at h1
      rw [hval y hy s hs]
      refine ⟨?_, by rw [hz0 y hy]; linarith [hs.2]⟩
      rw [squareGauge, hz0 y hy, hz, norm_smul, h1, Real.norm_eq_abs, abs_of_nonneg hs.1,
        abs_of_nonpos (by linarith [hs.2])]
      ring
    · rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩ _ ⟨⟨z, r⟩, ⟨hw, hr⟩, rfl⟩ he
      simp only at he ⊢
      rw [hval y hy s hs, hval z hw r hr] at he
      have hsr : s = r := by
        have := congrFun he 0
        rw [hz0 y hy, hz0 z hw] at this
        linarith
      subst hsr
      rcases hs.1.eq_or_lt with rfl | hs0
      · simp
      · obtain rfl : y = z := hφ.bijOn.injOn (hRD hy) (hRD hw)
          (sub_left_injective (smul_right_injective _ hs0.ne' (add_left_cancel he)))
        rfl
    · rintro x ⟨hx1, hx0⟩
      rw [squareGauge, abs_of_nonpos hx0] at hx1
      have hx12 := norm_nonneg ![x 1, x 2]
      rcases (show (0 : ℝ) ≤ 1 + x 0 by linarith).eq_or_lt with h0 | hpos
      · have hz' : (![x 1, x 2] : Fin 2 → ℝ) = 0 := norm_eq_zero.1 (by linarith)
        obtain ⟨y, hy⟩ : R.Nonempty := by
          obtain ⟨y, hy, -⟩ : (![0, 1, 0] : Fin 3 → ℝ) ∈ φ '' R :=
            hrim.superset ⟨by
              rw [squareGauge, show (![(![0, 1, 0] : Fin 3 → ℝ) 1, (![0, 1, 0] : Fin 3 → ℝ) 2]) =
                Pi.single 0 1 from funext fun i => by fin_cases i <;> simp]
              simp [Pi.norm_single], rfl⟩
          exact ⟨y, hy⟩
        refine ⟨b + (0 : ℝ) • (y - b), add_smul_mem_coneOver hy (by simp), ?_⟩
        rw [hval y hy 0 (by simp), zero_smul, add_zero]
        funext i
        fin_cases i
        · simp; linarith
        · simpa using (congrFun hz' 0).symm
        · simpa using (congrFun hz' 1).symm
      · obtain ⟨y, hy, hye⟩ : (![0, x 1 / (1 + x 0), x 2 / (1 + x 0)] : Fin 3 → ℝ) ∈ φ '' R := by
          refine hrim.superset ⟨?_, rfl⟩
          rw [squareGauge, show (![(![0, x 1 / (1 + x 0), x 2 / (1 + x 0)] : Fin 3 → ℝ) 1,
              (![0, x 1 / (1 + x 0), x 2 / (1 + x 0)] : Fin 3 → ℝ) 2]) =
            (1 + x 0)⁻¹ • ![x 1, x 2] from funext fun i => by
              fin_cases i <;> simp [div_eq_inv_mul], norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.2 hpos)]
          simp only [Matrix.cons_val_zero, abs_zero, zero_add]
          rw [show ‖![x 1, x 2]‖ = 1 + x 0 by linarith, inv_mul_cancel₀ hpos.ne']
        refine ⟨b + (1 + x 0) • (y - b),
          add_smul_mem_coneOver hy ⟨hpos.le, by linarith⟩, ?_⟩
        rw [hval y hy _ ⟨hpos.le, by linarith⟩, hye]
        funext i
        fin_cases i <;> simp <;> field_simp
  have hDc : IsClosed D :=
    (L.erase t).finite_toSet.isClosed_biUnion fun q _ => q.finite_toSet.isClosed_convexHull ℝ
  obtain ⟨k, hk, -, -⟩ := hφ.exists_union hDc (t.finite_toSet.isClosed_convexHull ℝ) hlow
    (by
      rw [hDt]
      intro y hy
      have := hval y hy 1 (by simp)
      rw [hone, one_smul, add_sub_cancel] at this
      exact this.symm)
    (by
      rintro x ⟨⟨hx1, hx0⟩, -, hx0'⟩
      rw [hDt]
      exact hrim.superset ⟨hx1, le_antisymm hx0' hx0⟩)
  refine ⟨k, ?_⟩
  convert hk using 1
  · conv_lhs => rw [← Finset.insert_erase ht]
    rw [Finset.set_biUnion_insert, union_comm]
  · ext y
    simp only [mem_union, mem_ofPred_eq]
    rcases le_total 0 (y 0) with h | h <;> tauto

/-- With each vertex link carried onto a scale-invariant part of the gauge sphere, the open star is
a chart. -/
theorem exists_isPLChartOn_star (hK : K.faces.Finite)
    (htop : ∀ s ∈ K.faces, ∃ q ∈ topFaces hK 3, s ⊆ q) {φ : E → Fin 3 → ℝ}
    {P : (Fin 3 → ℝ) → Prop} (c : Fin 3 → ℝ) (hP0 : P 0)
    (hP : ∀ (y : Fin 3 → ℝ) (s : ℝ), 0 < s → (P (s • y) ↔ P y))
    (hPc : ∀ y, squareGauge y < 1 → (P y ↔ 0 ≤ (y + c) 0))
    (hφ : IsPiecewiseAffineBijOn φ (⋃ q ∈ linkTriangles hK v, convexHull ℝ (q : Set E))
      {y | squareGauge y = 1 ∧ P y})
    (hne : (⋃ q ∈ linkTriangles hK v, convexHull ℝ (q : Set E)).Nonempty) :
    ∃ U f, IsPLChartOn 3 K.space U f ∧ ∀ s ∈ K.faces, v ∈ s → openFace s ⊆ U := by
  classical
  set L := linkTriangles hK v
  set B := ⋃ q ∈ L, convexHull ℝ (q : Set E) with hB
  have hmem : ∀ q ∈ L, v ∉ q ∧ insert v q ∈ K.faces ∧ q ∈ K.faces := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := (mem_linkTriangles hK).1 hq
    exact ⟨h1, h2, K.down_closed h2 (Finset.subset_insert v q) (Finset.card_pos.1 (by omega))⟩
  choose ℓ hℓv hℓq using fun q : L =>
    have ⟨g, hg⟩ := exists_affine_interpolation (K.indep (hmem q.1 q.2).2.1)
      fun p => if p = v then (0 : ℝ) else 1
    (⟨g, by simpa using hg v (Finset.mem_insert_self v q.1), fun y hy =>
      (convexHull_min (fun p hp => by
        show g p = 1
        rw [hg p (Finset.mem_insert_of_mem hp), if_neg]
        rintro rfl
        exact (hmem q.1 q.2).1 hp)
        ((convex_singleton (1 : ℝ)).affine_preimage (g : E →ᵃ[ℝ] ℝ)) hy : y ∈ _)⟩ :
      ∃ g : E →ᴬ[ℝ] ℝ, g v = 0 ∧ ∀ y ∈ convexHull ℝ (q.1 : Set E), g y = 1)
  have hℓseg : ∀ (q : L), ∀ y ∈ convexHull ℝ (q.1 : Set E), ∀ s : ℝ,
      ℓ q (v + s • (y - v)) = s := fun q y hy s => by
    have h := (ℓ q : E →ᵃ[ℝ] ℝ).apply_lineMap v y s
    simp only [AffineMap.lineMap_apply_module', ContinuousAffineMap.coe_toAffineMap, hℓv q,
      hℓq q y hy, smul_eq_mul, sub_zero, mul_one, add_zero] at h
    rwa [add_comm]
  have hseg : ∀ q ∈ L, ∀ y ∈ convexHull ℝ (q : Set E), ∀ s ∈ Icc (0 : ℝ) 1,
      v + s • (y - v) ∈ convexHull ℝ (↑(insert v q) : Set E) := fun q _ y hy s hs =>
    (convex_convexHull ℝ _).add_smul_sub_mem
      (subset_convexHull ℝ _ (Finset.mem_insert_self v q))
      (convexHull_mono (Finset.coe_subset.2 (Finset.subset_insert v q)) hy) hs
  have huniq : ∀ y ∈ B, ∀ z ∈ B, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) 1,
      v + s • (y - v) = v + r • (z - v) → y = z ∧ s = r := by
    intro y hy z hz s hs r hr h
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy
    obtain ⟨q', hq', hzq⟩ := mem_iUnion₂.1 hz
    have hsr : s = r := by
      have hx := K.inter_subset_convexHull (hmem q hq).2.1 (hmem q' hq').2.1
        ⟨hseg q hq y hyq s (Ioc_subset_Icc_self hs),
          h ▸ hseg q' hq' z hzq r (Ioc_subset_Icc_self hr)⟩
      have heq : ℓ ⟨q, hq⟩ (v + s • (y - v)) = ℓ ⟨q', hq'⟩ (v + s • (y - v)) := by
        refine sub_eq_zero.1 (convexHull_min (fun p hp => ?_)
          ((convex_singleton (0 : ℝ)).affine_preimage
            ((ℓ ⟨q, hq⟩ : E →ᵃ[ℝ] ℝ) - (ℓ ⟨q', hq'⟩ : E →ᵃ[ℝ] ℝ))) hx : _ ∈ _)
        show ℓ ⟨q, hq⟩ p - ℓ ⟨q', hq'⟩ p = 0
        obtain ⟨hp, hp'⟩ := hp
        rcases eq_or_ne p v with rfl | hpv
        · rw [hℓv, hℓv, sub_self]
        · rw [hℓq _ p (subset_convexHull ℝ _ (by simpa [hpv] using hp)),
            hℓq _ p (subset_convexHull ℝ _ (by simpa [hpv] using hp')), sub_self]
      rwa [hℓseg ⟨q, hq⟩ y hyq, h, hℓseg ⟨q', hq'⟩ z hzq] at heq
    refine ⟨?_, hsr⟩
    rw [hsr] at h
    exact sub_left_injective (smul_right_injective E hr.1.ne' (add_left_cancel h))
  have hBc : IsCompact B :=
    L.finite_toSet.isCompact_biUnion fun q _ => q.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨h, hh, hval⟩ := exists_isPiecewiseAffineOn_coneOver hBc hφ.isPiecewiseAffineOn v
    (0 : Fin 3 → ℝ) (Λ := range ℓ) (finite_range ℓ)
    (fun y hy => by
      obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy
      exact ⟨_, mem_range_self ⟨q, hq⟩, hℓv _, hℓq _ y hyq⟩) huniq
  simp only [zero_add, sub_zero] at hval
  set U := (⋃ s ∈ {s ∈ K.faces | v ∉ s}, convexHull ℝ (s : Set E))ᶜ with hU
  have hUopen : IsOpen U := ((hK.sep _).isClosed_biUnion fun s _ =>
    s.finite_toSet.isClosed_convexHull ℝ).isOpen_compl
  have hface : ∀ s ∈ K.faces, v ∈ s → openFace s ⊆ U := by
    intro s hs hvs x hx hxU
    obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 hxU
    exact hr.2 (face_subset_of_mem hs hr.1 hx hxr hvs)
  have hstar : ∀ x, x ∈ K.space ∩ U ↔
      ∃ y ∈ B, ∃ s ∈ Ico (0 : ℝ) 1, v + s • (y - v) = x := by
    intro x
    constructor
    · rintro ⟨hx, hxU⟩
      obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx
      have hvs : v ∈ s := by
        by_contra hvs
        exact hxU (mem_biUnion ⟨hs, hvs⟩ (openFace_subset_convexHull s hxs))
      obtain ⟨q, hq, hsq⟩ := htop s hs
      obtain ⟨hqf, hqc⟩ := (mem_topFaces hK).1 hq
      have hqL : q.erase v ∈ L := (mem_linkTriangles hK).2 ⟨Finset.notMem_erase v q,
        by rwa [Finset.insert_erase (hsq hvs)],
        by rw [Finset.card_erase_of_mem (hsq hvs), hqc]⟩
      have hxq : x ∈ convexHull ℝ (insert v (↑(q.erase v) : Set E)) := by
        rw [← Finset.coe_insert, Finset.insert_erase (hsq hvs)]
        exact convexHull_mono (Finset.coe_subset.2 hsq) (openFace_subset_convexHull s hxs)
      rw [convexHull_insert ⟨_, (Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem (hsq hvs), hqc]; norm_num)).choose_spec⟩,
        mem_convexJoin] at hxq
      obtain ⟨_, rfl, y, hy, hxy⟩ := hxq
      rw [segment_eq_image'] at hxy
      obtain ⟨r, hr, rfl⟩ := hxy
      refine ⟨y, mem_biUnion hqL hy, r, ⟨hr.1, lt_of_le_of_ne hr.2 fun h1 => hxU ?_⟩, rfl⟩
      refine mem_biUnion ⟨(hmem _ hqL).2.2, (hmem _ hqL).1⟩ ?_
      simpa [h1] using hy
    · rintro ⟨y, hy, s, hs, rfl⟩
      obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy
      have hxq := hseg q hq y hyq s (Ico_subset_Icc_self hs)
      refine ⟨K.convexHull_subset_space (hmem q hq).2.1 hxq, fun hxU => ?_⟩
      obtain ⟨r, ⟨hr, hvr⟩, hxr⟩ := mem_iUnion₂.1 hxU
      have hx := convexHull_mono (fun p hp => show p ∈ (q : Set E) by
          rcases Finset.mem_insert.1 hp.1 with rfl | hpq
          · exact absurd hp.2 hvr
          · exact hpq)
        (K.inter_subset_convexHull (hmem q hq).2.1 hr ⟨hxq, hxr⟩)
      have h1 := hℓq ⟨q, hq⟩ _ hx
      rw [hℓseg ⟨q, hq⟩ y hyq] at h1
      exact hs.2.ne h1
  have hsub : K.space ∩ U ⊆ coneOver v B := fun x hx => by
    obtain ⟨y, hy, s, hs, rfl⟩ := (hstar x).1 hx
    exact add_smul_mem_coneOver hy (Ico_subset_Icc_self hs)
  have hgauge : ∀ y ∈ B, ∀ s ∈ Icc (0 : ℝ) 1, squareGauge (s • φ y) = s := fun y hy s hs => by
    rw [squareGauge_smul hs.1, (hφ.bijOn.mapsTo hy).1, mul_one]
  have hinj : InjOn (fun x => h x + c) (coneOver v B) := by
    rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩ _ ⟨⟨z, r⟩, ⟨hz, hr⟩, rfl⟩ he
    simp only [add_left_inj] at he ⊢
    rw [hval y hy s hs, hval z hz r hr] at he
    obtain rfl : s = r := by rw [← hgauge y hy s hs, he, hgauge z hz r hr]
    rcases hs.1.eq_or_lt with rfl | hs0
    · simp
    · obtain rfl : y = z := hφ.bijOn.injOn hy hz (smul_right_injective _ hs0.ne' he)
      rfl
  have hpa : IsPiecewiseAffineOn (fun x => h x + c) (coneOver v B) := by
    have := (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.id ℝ (Fin 3 → ℝ) + ContinuousAffineMap.const ℝ (Fin 3 → ℝ) c) univ).comp
        hh (mapsTo_univ _ _)
    simpa [Function.comp_def] using this
  have := (isCompact_coneOver v hBc)
  have hcs : CompactSpace (coneOver v B) := isCompact_iff_compactSpace.1 this
  refine ⟨U, fun x => h x + c, ⟨hUopen, hpa.mono hsub,
    ((hpa.1.domRestrict).isClosedEmbedding hinj.injective).isEmbedding.comp
      (IsEmbedding.inclusion hsub), ⟨{z | squareGauge (z - c) < 1},
        isOpen_lt (continuous_squareGauge.comp (continuous_sub_right c)) continuous_const, ?_⟩⟩,
    hface⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, s, hs, rfl⟩ := (hstar x).1 hx
    have hs' := Ico_subset_Icc_self hs
    show h _ + c ∈ _
    rw [hval y hy s hs']
    have hlt : squareGauge (s • φ y) < 1 := by rw [hgauge y hy s hs']; exact hs.2
    refine ⟨by rwa [mem_ofPred_eq, add_sub_cancel_right], (hPc _ hlt).1 ?_⟩
    rcases hs.1.eq_or_lt with rfl | hs0
    · rwa [zero_smul]
    · exact (hP _ s hs0).2 (hφ.bijOn.mapsTo hy).2
  · rintro ⟨hz1, hz0⟩
    have hz : P (z - c) := (hPc _ hz1).2 (by rwa [sub_add_cancel])
    rcases eq_or_ne (z - c) 0 with h0 | h0
    · obtain ⟨y, hy⟩ := hne
      refine ⟨v + (0 : ℝ) • (y - v), (hstar _).2 ⟨y, hy, 0, by simp, rfl⟩, ?_⟩
      show h _ + c = z
      rw [hval y hy 0 (by simp), zero_smul, zero_add, (sub_eq_zero.1 h0)]
    · have hs := squareGauge_pos h0
      set s := squareGauge (z - c)
      obtain ⟨y, hy, hye⟩ := hφ.bijOn.surjOn
        (show s⁻¹ • (z - c) ∈ {y | squareGauge y = 1 ∧ P y} from
          ⟨by rw [squareGauge_smul (inv_nonneg.2 hs.le), inv_mul_cancel₀ hs.ne'],
            (hP _ _ (inv_pos.2 hs)).2 hz⟩)
      refine ⟨v + s • (y - v), (hstar _).2 ⟨y, hy, s, ⟨hs.le, hz1⟩, rfl⟩, ?_⟩
      show h _ + c = z
      rw [hval y hy s ⟨hs.le, hz1.le⟩, hye, smul_inv_smul₀ hs.ne', sub_add_cancel]

/-- A complex of tetrahedra with discs and spheres as vertex links is a piecewise-linear
three-manifold with boundary. -/
theorem isPLManifoldSet_of_links (hK : K.faces.Finite)
    (htop : ∀ s ∈ K.faces, ∃ q ∈ topFaces hK 3, s ⊆ q)
    (hlink : ∀ v, {v} ∈ K.faces → IsDisc (linkTriangles hK v) ∨
      (IsSurface (linkTriangles hK v) ∧ IsConnected (linkTriangles hK v) ∧
        boundary (linkTriangles hK v) = ∅ ∧ eulerChar (linkTriangles hK v) = 2)) :
    IsPLManifoldSet 3 K.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  have hv' : {v} ∈ K.faces :=
    K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have hfaces : ∀ q ∈ linkTriangles hK v, q ∈ K.faces := fun q hq => by
    obtain ⟨-, h2, h3⟩ := (mem_linkTriangles hK).1 hq
    exact K.down_closed h2 (Finset.subset_insert v q) (Finset.card_pos.1 (by omega))
  have hne : IsConnected (linkTriangles hK v) →
      (⋃ q ∈ linkTriangles hK v, convexHull ℝ (q : Set E)).Nonempty := fun hc => by
    obtain ⟨q, hq⟩ := hc.1
    obtain ⟨p, hp⟩ := K.nonempty_of_mem_faces (hfaces q hq)
    exact ⟨p, mem_biUnion hq (subset_convexHull ℝ _ hp)⟩
  obtain ⟨U, f, hf, hU⟩ : ∃ U f, IsPLChartOn 3 K.space U f ∧
      ∀ s ∈ K.faces, v ∈ s → openFace s ⊆ U := by
    rcases hlink v hv' with hD | ⟨hS, hc, hb, hχ⟩
    · obtain ⟨φ, hφ, -⟩ := exists_bijOn_hemisphere hD hfaces
      exact exists_isPLChartOn_star hK htop (P := fun y => 0 ≤ y 0) 0 le_rfl
        (fun y s hs => mul_nonneg_iff_of_pos_left hs) (fun y _ => by rw [add_zero]) hφ
        (hne hD.connected)
    · obtain ⟨φ, hφ⟩ := exists_bijOn_gaugeSphere hS hc hb hχ hfaces
      refine exists_isPLChartOn_star hK htop (P := fun _ => True) (Pi.single 0 2) trivial
        (fun _ _ _ => Iff.rfl) (fun y hy => iff_of_true trivial ?_) (by simpa using hφ) (hne hc)
      have h1 := norm_nonneg ![y 1, y 2]
      have h2 := neg_abs_le (y 0)
      rw [squareGauge] at hy
      simp
      linarith
  exact ⟨U, f, hf, hU s hs hv hxs⟩

end Canon
