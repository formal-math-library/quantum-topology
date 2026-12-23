/-
Every multicurve of a marked surface consists of the curves of a flat link.
-/
import Canon.Lemmas.Checks.SurfaceCurves.BoundaryDiscs
import Canon.Lemmas.Links5.Proofs.Multicurves.FlatCurves
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart

/-!
# Flat links over given curves

Disjoint embedded curves of a surface are lifted to a link without crossings: the framing is
vertical, the closed curves are at one height, and the heights along the arcs are given.  On a
marked surface the heights of the ends can be chosen to increase along every boundary edge, and so
every multicurve of the surface consists of the curves of a flat link.

## Main results

* `Links5.isTangleBand_vertPoint`: the link over given curves.
* `Links5.exists_height`: heights that increase along the boundary.
* `Links5.exists_flatMulticurve`: the flat link over a multicurve.
-/

open Set TopologicalSpace Surface
open scoped Manifold ContDiff
open Canon Canon.Skein Canon.MarkedSurface

noncomputable section

namespace Links5

section Lift

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {U : Opens F} {n m : ℕ}

/-- The two ends of an arc have different parameters. -/
theorem endTime_injective : Function.Injective endTime := by
  rintro (_ | _) (_ | _) h <;> simp_all [endTime]

/-- **The link over given curves.**  Disjoint embedded curves in an open part of a surface with
vertical framing, the closed curves at the height `1 / 2` and the arcs at given heights, form a
tangle, if ends over one boundary edge have different heights. -/
theorem isTangleBand_vertPoint {c : Fin n → ℝ → U} {a : Fin m → ℝ → U} {h : Fin m → ℝ → ℝ}
    (hca : IsMovingCurves (fun i q => (c i q.2 : F)) fun i q => (a i q.2 : F))
    (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc 0 1))
    (hI : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, h i t ∈ Ioo (0 : ℝ) 1)
    (hne : ∀ p q : Fin m × Bool, p ≠ q →
      SameBoundaryEdge (a p.1 (endTime p.2)) (a q.1 (endTime q.2)) →
      h p.1 (endTime p.2) ≠ h q.1 (endTime q.2)) :
    IsTangleBand (fun i t => vertPoint (c i t) 2⁻¹ 1) fun i t => vertPoint (a i t) (h i t) 1 := by
  have hc : ∀ i, ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ (c i) := fun i t =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ t).1
      (((hca.loop_smooth i).comp (contMDiff_const (c := (0 : ℝ)).prodMk_space contMDiff_id)) t)
  have ha : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (a i) (Icc 0 1) := fun i t ht =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ t).1
      (((hca.arc_smooth i).comp (contMDiff_const (c := (0 : ℝ)).prodMk_space
        contMDiff_id).contMDiffOn fun t ht => ⟨mem_univ _, ht⟩) t ht)
  have hcd : ∀ i t, MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (c i) t := fun i =>
    (hc i).mdifferentiable (by simp)
  have had : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (a i) (Icc 0 1) t :=
    fun i => (ha i).mdifferentiableOn (by simp)
  have hhd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ) (h i) (Icc 0 1) t :=
    fun i => (contMDiffOn_iff_contDiffOn.2 (hh i)).mdifferentiableOn (by simp)
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (arcVelocity (fun u => (a i u, h i u)) t).1 =
      mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun u => (a i u : F)) (Icc 0 1) t (1 : ℝ) := fun i t ht =>
    (arcVelocity_prodMk_fst ht (had i t ht) (hhd i t ht)).trans (DFunLike.congr_fun
      (mfderivWithin_val_comp (had i t ht) (uniqueDiffOn_Icc zero_lt_one t ht)) (1 : ℝ)).symm
  have hb : ∀ i b, (𝓡∂ 2).IsBoundaryPoint (a i (endTime b) : F) := fun i b => by
    cases b
    exacts [(hca.arc_boundary i 0).1, (hca.arc_boundary i 0).2]
  refine
    { loops :=
        { smooth := fun i => contMDiff_vertPoint (hc i) contMDiff_const contMDiff_const
          periodic := fun i t => by
            show vertPoint _ _ _ = vertPoint _ _ _
            rw [show c i (t + 1) = c i t from Subtype.ext (hca.loop_periodic i 0 t)]
          injective := fun i j t u e =>
            hca.loop_injective i j 0 t u (congrArg (fun z : U × ℝ => (z.1 : F)) e)
          independent := fun i t => ?_ }
      smooth := fun i => contMDiffOn_vertPoint (ha i) (contMDiffOn_iff_contDiffOn.2 (hh i))
        contMDiffOn_const
      injective := fun i j t ht u hu e =>
        hca.arc_injective i j 0 t ht u hu (congrArg (fun z : U × ℝ => (z.1 : F)) e)
      disjoint := fun i j t u hu e =>
        hca.disjoint i j 0 t u hu (congrArg (fun z : U × ℝ => (z.1 : F)) e)
      loop_height := fun i t => ⟨by norm_num, by norm_num⟩
      arc_height := hI
      loop_interior := fun i t => (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2
        (hca.loop_interior i (0, t))
      arc_interior := fun i t ht => (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2
        (hca.arc_interior i 0 t ht)
      end_boundary := fun i b => (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hb i b)
      transverse := fun i b => ?_
      independent := fun i t ht => linearIndependent_vertical ?_ one_ne_zero
      vertical := fun i b => ⟨1, one_pos, rfl⟩
      heights_ne := hne }
  · refine linearIndependent_vertical (fun h0 => ?_) one_ne_zero
    have h1 := mfderivWithin_val_comp (hcd i t).mdifferentiableWithinAt uniqueDiffWithinAt_univ
    rw [mfderivWithin_univ, mfderivWithin_univ] at h1
    exact hca.loop_velocity i 0 t ((DFunLike.congr_fun h1 (1 : ℝ)).trans
      ((curveVelocity_prodMk_fst (hcd i t) mdifferentiableAt_const).symm.trans h0))
  · intro h0
    refine hca.arc_transverse i 0 (endTime b) (by cases b <;> simp [endTime])
      ((Manifold.mem_boundaryTangentSpace_iff (hb i b) _).2 ?_)
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
      (hvel i _ (endTime_mem b))).symm.trans h0
  · exact fun h0 => hca.arc_velocity i 0 t ht ((hvel i t ht).symm.trans h0)

end Lift

variable {S : MarkedSurface}

/-- The order along the edges of the circles with marked points is transitive. -/
theorem boundaryPrecedes_trans {x y z : S.punctured} (hx : HasMarkedCircle x)
    (hxy : S.BoundaryPrecedes x.1 y.1) (hyz : S.BoundaryPrecedes y.1 z.1) :
    S.BoundaryPrecedes x.1 z.1 := by
  have h1 := sameBoundaryEdge_of_boundaryPrecedes hxy
  have h2 := sameBoundaryEdge_of_boundaryPrecedes hyz
  obtain ⟨ψ, hψ, hs⟩ := exists_edgeChart_finite (o := S.puncturedOrientation) h1.mem_boundary
    (A := {y, z}) (toFinite _) (by
      rintro _ (rfl | rfl)
      exacts [h1, h1.trans h2])
  obtain ⟨u, hu⟩ := hψ.eq_edgePoint h1.mem_boundary (hs (by simp))
  obtain ⟨v, hv⟩ := hψ.eq_edgePoint h2.mem_boundary (hs (by simp))
  obtain ⟨w, hw⟩ := hψ.eq_edgePoint h2.symm.mem_boundary (hs (by simp))
  subst hu hv hw
  exact hψ.boundaryPrecedes (((hψ.boundaryPrecedes_iff (hx.of_sameBoundaryEdge h1)).1 hyz).trans
    ((hψ.boundaryPrecedes_iff hx).1 hxy))

/-- **Heights that increase along the boundary.**  Finitely many points on the edges of circles with
marked points have heights between `0` and `1` that increase along every edge. -/
theorem exists_height {E : Set S.punctured} (hE : E.Finite) (hm : ∀ x ∈ E, HasMarkedCircle x) :
    ∃ r : S.punctured → ℝ, (∀ x, r x ∈ Ioo (0 : ℝ) 1) ∧
      ∀ x ∈ E, ∀ y, S.BoundaryPrecedes x.1 y.1 → r x < r y := by
  let N : S.punctured → ℕ := fun x => {z ∈ E | S.BoundaryPrecedes z.1 x.1}.ncard
  have hN : ∀ x, (N x : ℝ) ≤ E.ncard := fun x =>
    Nat.cast_le.2 (ncard_le_ncard (sep_subset _ _) hE)
  refine ⟨fun x => (N x + 1) / (E.ncard + 2), fun x => ⟨by positivity, ?_⟩, fun x hx y hxy => ?_⟩
  · rw [div_lt_one (by positivity)]
    linarith [hN x]
  · have h : {z ∈ E | S.BoundaryPrecedes z.1 x.1} ⊆ {z ∈ E | S.BoundaryPrecedes z.1 y.1} :=
      fun z hz => ⟨hz.1, boundaryPrecedes_trans (hm z hz.1) hz.2 hxy⟩
    have h1 : (N x : ℝ) < N y := Nat.cast_lt.2 (ncard_lt_ncard ((ssubset_iff_of_subset h).2
      ⟨x, ⟨hx, hxy⟩, fun h' => not_boundaryPrecedes_self (hm x hx) h'.2⟩)
      (hE.subset (sep_subset _ _)))
    exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- The curves of a multicurve of a marked surface with its marked points on the boundary have
parametrisations in the surface without these points. -/
theorem exists_isMovingCurves (hS : S.BoundaryMarked)
    (D : _root_.Skein.Multicurve (S.marked : Set S.carrier)) :
    ∃ (n m : ℕ) (c : Fin n → ℝ → S.punctured) (a : Fin m → ℝ → S.punctured),
      IsMovingCurves (fun i q => (c i q.2 : S.carrier)) (fun j q => (a j q.2 : S.carrier)) ∧
      (∀ i, ¬BoundsDisk (range fun t => (c i t : S.carrier))) ∧
      D.carrier = (⋃ i, range fun t => (c i t : S.carrier)) ∪
        ⋃ j, (fun t => (a j t : S.carrier)) '' Icc 0 1 := by
  obtain ⟨-, n, m, K, γ, hK, hγ, hKK, hγγ, hKγ, hD, -⟩ :=
    SharedLemmasB.isMulticurve_iff_isSmoothRelMulticurve.1 D.isMulticurve
  choose c hcs hcp hcv hci hcint hcr using fun i => (hK i).1
  have hmem : ∀ x ∈ D.carrier, x ∈ S.punctured := fun x hx hxm => (D.end_mem x hx (hS hxm)).1 hxm
  let a : Fin m → ℝ → S.punctured := fun j t => ⟨γ j (projIcc 0 1 zero_le_one t),
    hmem _ (hD.ge (Or.inr (mem_iUnion.2 ⟨j, _, (projIcc (0 : ℝ) 1 zero_le_one t).2, rfl⟩)))⟩
  have ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (a j t : S.carrier) = γ j t := fun j t ht => by
    simp only [a, projIcc_of_mem zero_le_one ht]
  have hb : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (a j t : S.carrier) ↔ t = 0 ∨ t = 1 :=
    fun j t ht => by
      rw [ha j t ht]
      exact (hγ j).2.2.2.1 t ht
  have hv : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun t => (a j t : S.carrier))
      (Icc 0 1) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
        mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t :=
    fun j t ht => mfderivWithin_congr (ha j) (ha j t ht)
  refine ⟨n, m, fun i t => ⟨c i t, hmem _ (hD.ge (Or.inl (mem_iUnion.2
    ⟨i, hcr i ▸ mem_range_self t⟩)))⟩, a,
    { loop_smooth := fun i => (hcs i).comp contDiff_snd.contMDiff
      loop_periodic := fun i _ => hcp i
      loop_interior := fun i q => hcint i q.2
      loop_velocity := fun i _ t h0 =>
        one_ne_zero (α := ℝ) ((injective_iff_map_eq_zero _).1 (hcv i t) (1 : ℝ) h0)
      loop_injective := fun i j _ t u e => ?_
      arc_smooth := fun j => ((hγ j).1.comp contDiff_snd.contMDiff.contMDiffOn
        fun q hq => hq.2).congr fun q hq => ha j q.2 hq.2
      arc_interior := fun j _ t ht => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h =>
        ((hb j t (Ioo_subset_Icc_self ht)).1 h).elim ht.1.ne' ht.2.ne
      arc_boundary := fun j _ =>
        ⟨(hb j 0 (by simp)).2 (Or.inl rfl), (hb j 1 (by simp)).2 (Or.inr rfl)⟩
      arc_velocity := fun j _ t ht h0 => (hγ j).2.1 t ht (ContinuousLinearMap.ext_ring
        ((DFunLike.congr_fun (hv j t ht) (1 : ℝ)).symm.trans h0))
      arc_transverse := fun j _ t ht h0 => ?_
      arc_injective := fun j k _ t ht u hu e => ?_
      disjoint := fun i j _ t u hu e => disjoint_left.1 (hKγ i j) (hcr i ▸ mem_range_self t)
        ⟨u, hu, (ha j u hu).symm.trans e.symm⟩ }, fun i h => (hK i).2 ?_, ?_⟩
  · replace e : c i t = c j u := e
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hKK hij) (hcr i ▸ mem_range_self t) (e ▸ hcr j ▸ mem_range_self u)
    exact ⟨rfl, hci i t u e⟩
  · have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    refine (hγ j).2.2.2.2 t ht ((Manifold.mem_boundaryTangentSpace_iff
      (((hγ j).2.2.2.1 t htI).2 ht) _).2 ?_)
    have h1 := (Manifold.mem_boundaryTangentSpace_iff ((hb j t htI).2 ht) _).1 h0
    exact (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => A 1 0) (hv j t htI)).symm.trans h1
  · replace e : γ j t = γ k u := (ha j t ht).symm.trans (e.trans (ha k u hu))
    obtain rfl : j = k := by
      by_contra hjk
      exact disjoint_left.1 (hγγ hjk) (mem_image_of_mem _ ht) (e ▸ mem_image_of_mem _ hu)
    exact ⟨rfl, (hγ j).2.2.1 ht hu e⟩
  · exact (Checks.boundsSmoothDisk_iff_isContractibleCurve (hK i).1).2
      (Checks.boundsDisk_iff_isContractibleCurve.1 (hcr i ▸ h))
  · exact hD.trans (congrArg₂ _ (iUnion_congr fun i => (hcr i).symm)
      (iUnion_congr fun j => image_congr fun t ht => (ha j t ht).symm))

/-- **The flat link over a multicurve.**  Every multicurve of a marked surface with its marked
points on the boundary consists of the curves of a flat link. -/
theorem exists_flatMulticurve (hS : S.BoundaryMarked)
    (D : _root_.Skein.Multicurve (S.marked : Set S.carrier)) :
    ∃ C : S.FlatMulticurve, curves C.link.toTangle = D.carrier := by
  obtain ⟨n, m, c, a, hca, hc, hD⟩ := exists_isMovingCurves hS D
  have hm : ∀ p : Fin m × Bool, HasMarkedCircle (a p.1 (endTime p.2)) := fun p =>
    (D.end_mem _ (hD.ge (Or.inr (mem_iUnion.2 ⟨p.1, _, endTime_mem p.2, rfl⟩))) (by
      obtain ⟨j, _ | _⟩ := p
      exacts [(hca.arc_boundary j 0).1, (hca.arc_boundary j 0).2])).2
  obtain ⟨r, hr, hrE⟩ := exists_height (finite_range fun p : Fin m × Bool => a p.1 (endTime p.2))
    (forall_mem_range.2 hm)
  let h : Fin m → ℝ → ℝ := fun j t => (1 - t) * r (a j 0) + t * r (a j 1)
  have hh : ∀ p : Fin m × Bool, h p.1 (endTime p.2) = r (a p.1 (endTime p.2)) := by
    rintro ⟨j, _ | _⟩ <;> simp [h, endTime]
  have hT := isTangleBand_vertPoint hca (h := h) (fun j => by fun_prop)
    (fun j t ht => convex_Ioo (0 : ℝ) 1 (hr (a j 0)) (hr (a j 1)) (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t)) fun p q hpq hs => by
      rw [hh, hh]
      have hne : a p.1 (endTime p.2) ≠ a q.1 (endTime q.2) := fun e => by
        obtain ⟨h1, h2⟩ := hca.arc_injective p.1 q.1 0 _ (endTime_mem p.2) _ (endTime_mem q.2)
          (congrArg Subtype.val e)
        exact hpq (Prod.ext h1 (endTime_injective h2))
      rcases boundaryPrecedes_or hs hne with h | h
      exacts [(hrE _ (mem_range_self p) _ h).ne, (hrE _ (mem_range_self q) _ h).ne']
  refine ⟨⟨⟨⟨n, m, _, _, hT⟩, fun _ => 1⟩, ⟨fun _ => rfl, hm⟩,
    ⟨fun i t => ⟨1, one_pos, rfl⟩, fun i t ht => ⟨1, one_pos, rfl⟩,
      fun i j t u e => hca.loop_injective i j 0 t u (congrArg Subtype.val e),
      fun i j t u hu e => hca.disjoint i j 0 t u hu (congrArg Subtype.val e),
      fun i j t ht u hu e => hca.arc_injective i j 0 t ht u hu (congrArg Subtype.val e)⟩,
    fun i ⟨f, hf, hfr⟩ => hc i ⟨fun z => f z, Topology.IsEmbedding.subtypeVal.comp hf, ?_⟩,
    fun p q hpq => ?_⟩, ?_⟩
  · rw [← image_image (fun x : S.punctured => (x : S.carrier)), hfr, ← range_comp]
    rfl
  · show h p.1 (endTime p.2) < h q.1 (endTime q.2)
    rw [hh, hh]
    exact hrE _ (mem_range_self p) _ hpq
  · rw [hD]
    simp only [curves, Tangle.support, image_union, image_iUnion, ← range_comp, ← image_comp]
    rfl

end Links5
