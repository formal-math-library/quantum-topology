import Canon.Bridge.Proofs.Skein.Marked.Germs
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Thickenings
import Canon.Lemmas.Skein.Wall.ArcSlide

/-!
# Systems of framed curves of a marked surface

A system of framed curves `Skein.MarkedBridge.IsMarkedCurves B` of a surface with marked points `B`
consists of framed loops and arcs, the arcs with ends over marked points.  The official notion, a
`B`-tangle `Skein.MarkedTangle`, is the union of embedded annuli and rectangles.  The systems are
the framed cores of the `B`-tangles which meet the boundary transversally.

## Main results

* `Published3.Links.Tangles.isMarkedCurves_of_isTangleParam`: the framed cores of the bands of a
  `B`-tangle are a system of framed curves.
* `Published3.Links.Tangles.isMarkedCurves_iff_exists_markedTangle`: every system of framed curves
  is of this kind.
-/

open Set Function Canon Canon.Skein
open scoped Manifold ContDiff

namespace Published3.Links.Tangles

open Skein.MarkedBridge

/-- The image of a basis under an injective map of the plane is a pair of independent vectors, also
after the second vector is stretched. -/
private theorem linearIndependent_of_injective {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : ℝ × ℝ →ₗ[ℝ] V} (hL : Injective L) {κ : ℝ} (hκ : κ ≠ 0) :
    LinearIndependent ℝ ![L (1, 0), κ • L (0, 1)] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have e' : L (s, t * κ) = L 0 := by
    rw [map_zero, ← e, ← map_smul, ← map_smul, ← map_smul, ← map_add]
    simp
  obtain ⟨rfl, h⟩ := Prod.ext_iff.1 (hL e')
  exact ⟨rfl, (mul_eq_zero.1 h).resolve_right hκ⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {B : Set F} {n m : ℕ} {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
  {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- At its ends a band with vertical ends points upwards across its core. -/
theorem exists_bandAcross_end_eq (h : Skein.IsTangleParam (𝓡∂ 2) B c a) (j : Fin m) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) : ∃ d : ℝ, 0 < d ∧ bandAcross (a j) (t, 0) = (0, d) := by
  obtain ⟨d, hd, hH⟩ := h.hasDerivAt_end_height j ht (s₀ := 0) (by simp)
  refine ⟨d, hd, ?_⟩
  have ht01 : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have h1 := HasMFDerivWithinAt.comp (0 : ℝ)
    ((h.1.2.1 j (t, 0) ⟨ht01, h0⟩).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    ((hasFDerivAt_const t (0 : ℝ)).prodMk (hasFDerivAt_id 0)).hasMFDerivAt.hasMFDerivWithinAt
    (s := Icc (-1 : ℝ) 1) fun s hs => ⟨ht01, hs⟩
  have h2 : HasMFDerivWithinAt 𝓘(ℝ) thickeningModel (a j ∘ fun s => (t, s)) (Icc (-1 : ℝ) 1) 0
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.toSpanSingleton ℝ d)) :=
    ((hasMFDerivAt_const (a j (t, 0)).1 0).prodMk
      hH.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt.congr_of_eventuallyEq
      (Filter.mem_inf_of_right fun s hs => Prod.ext (h.2.1 j t ht s hs).2 rfl) rfl
  have e := DFunLike.congr_fun
    ((uniqueDiffOn_Icc (by norm_num) 0 h0).uniqueMDiffWithinAt.eq h1 h2) (1 : ℝ)
  exact e.trans (Prod.ext rfl (one_smul ℝ d))

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The framed cores of the bands of a `B`-tangle form a system of framed curves if they meet the
boundary transversally. -/
theorem isMarkedCurves_of_isTangleParam (h : Skein.IsTangleParam (𝓡∂ 2) B c a)
    (hal : IsAlong loop arc c a) (hloop : ∀ i, ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (loop i))
    (hper : ∀ i, Periodic (loop i) 1)
    (harc : ∀ j, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (arc j) (Icc 0 1))
    (htr : ∀ j b, (arcVelocity (fun u => (arc j u).proj) (endTime b)).1 0 ≠ 0) :
    IsMarkedCurves B loop arc := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have h0' : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hend : ∀ b, endTime b ∈ ({0, 1} : Set ℝ) := by rintro (_ | _) <;> simp [endTime]
  have hend' : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := by rintro (_ | _) <;> simp [endTime]
  -- the cores and the framings
  have hl : ∀ i t, (loop i t).proj = c i (t, 0) := fun i t => by
    obtain ⟨κ, -, e⟩ := hal.loop i t
    exact congrArg Bundle.TotalSpace.proj e.symm
  have ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).proj = a j (t, 0) := fun j t ht => by
    obtain ⟨κ, -, e⟩ := hal.arc j t ht
    exact congrArg Bundle.TotalSpace.proj e.symm
  have hav : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ κ > (0 : ℝ),
      (arc j t).vector = κ • bandAcross (a j) (t, 0) := fun j t ht => by
    obtain ⟨κ, hκ, e⟩ := hal.arc j t ht
    refine ⟨κ, hκ, ?_⟩
    rw [← e]
    exact (band_apply (a j) (t, 0) (0, κ)).trans (by simp; rfl)
  have hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      ((𝓡∂ 2).IsBoundaryPoint (arc j t).proj.1 ↔ t = 0 ∨ t = 1) := fun j t ht => by
    rw [ha j t ht]
    exact Skein.TangleStack.mem_boundary_prod_real_iff.symm.trans
      (h.1.2.2.2.2.1 j (t, 0) ⟨ht, h0'⟩)
  refine ⟨⟨hloop, hper, fun i j s t e => ?_, fun i t => ?_⟩, harc, fun i j s hs t ht e => ?_,
    fun i j s t ht e => ?_, fun i t => ?_, fun i t ht => ?_, fun i b => ?_, fun i b => ?_, htr,
    fun i t ht => ?_, fun i b => ?_⟩
  · rw [hl, hl] at e
    obtain ⟨hij, -, hk⟩ := h.1.1.2.2.2.1 i j s 0 t 0 h0 h0 e
    exact ⟨hij, hk⟩
  · obtain ⟨κ, hκ, e⟩ := hal.loop i t
    have hv : (curveVelocity thickeningModel (fun u => (loop i u).proj) t : Vec3) =
        loopVel (c i) (t, 0) := by
      have hd : HasDerivAt (fun u : ℝ => (u, (0 : ℝ))) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
      rw [funext fun u => hl i u, curveVelocity_comp_band (h.1.1.1 i) hd.differentiableAt, hd.deriv]
      exact (congrArg₂ (· + ·) (one_smul ℝ _) (zero_smul ℝ _)).trans (add_zero _)
    have hw : (loop i t).vector = κ • loopAcross (c i) (t, 0) := by
      rw [← e]
      exact (loop_apply (c i) (t, 0) (0, κ)).trans
        ((congrArg (· + _) (zero_smul ℝ _)).trans (zero_add _))
    change LinearIndependent ℝ (![(curveVelocity thickeningModel (fun u => (loop i u).proj) t : Vec3),
      (loop i t).vector] : Fin 2 → Vec3)
    rw [hv, hw]
    exact linearIndependent_of_injective (L := (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (t, 0) :
      ℝ × ℝ →L[ℝ] Vec3).toLinearMap) (h.1.1.2.2.1 i t 0 h0) hκ.ne'
  · rw [ha i s hs, ha j t ht] at e
    obtain ⟨hij, hst⟩ := h.1.2.2.2.1 i j (s, 0) ⟨hs, h0'⟩ (t, 0) ⟨ht, h0'⟩ e
    exact ⟨hij, congrArg Prod.fst hst⟩
  · rw [hl, ha j t ht] at e
    exact disjoint_left.1 h.1.2.2.2.2.2 ⟨i, s, 0, h0, rfl⟩
      (mem_iUnion.2 ⟨j, (t, 0), ⟨ht, h0'⟩, e.symm⟩)
  · rw [hl, ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun hb => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (h.1.1.2.2.2.2 i t 0 h0) (Skein.TangleStack.mem_boundary_prod_real_iff.2 hb)
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
      hbd i t (Ioo_subset_Icc_self ht), not_or]
    exact ⟨ht.1.ne', ht.2.ne⟩
  · exact (hbd i _ (hend' b)).2 (hend b)
  · rw [ha i _ (hend' b)]
    exact (h.2.1 i _ (hend b) 0 h0').1
  · obtain ⟨κ, hκ, e⟩ := hav i t ht
    have hv : arcVelocity (fun u => (arc i u).proj) t = bandVel (a i) (t, 0) := by
      have := arcVelocity_of_line (h.1.2.1 i) (e := 0) (fun _ => h0')
        (γ := fun u => (arc i u).proj) (fun u hu => by simpa [levelLine] using ha i u hu) ht
      simpa [levelLine] using this
    rw [hv, e]
    exact linearIndependent_of_injective (L := (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a i)
      Skein.bandRect (t, 0) : ℝ × ℝ →L[ℝ] Vec3).toLinearMap) (h.1.2.2.1 i (t, 0) ⟨ht, h0'⟩) hκ.ne'
  · obtain ⟨κ, hκ, e⟩ := hav i _ (hend' b)
    obtain ⟨d, hd, e'⟩ := exists_bandAcross_end_eq h i (hend b)
    exact ⟨κ * d, mul_pos hκ hd, by rw [e, e']; simp⟩

/-- **Systems of framed curves agree with `B`-tangles**: for a totally disconnected set `B` of
marked points, for instance a finite one, smooth framed loops and arcs, the arcs with transversal
ends, form a system of framed curves exactly when there is a `B`-tangle with one band along each of
them. -/
theorem isMarkedCurves_iff_exists_markedTangle [T2Space F] (hB : IsTotallyDisconnected B)
    (hloop : ∀ i, ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (loop i))
    (hper : ∀ i, Periodic (loop i) 1)
    (harc : ∀ j, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (arc j) (Icc 0 1))
    (htr : ∀ j b, (arcVelocity (fun u => (arc j u).proj) (endTime b)).1 0 ≠ 0) :
    IsMarkedCurves B loop arc ↔ ∃ (T : Skein.MarkedTangle (𝓡∂ 2) B) (c : Fin n → ℝ × ℝ → F × ℝ)
      (a : Fin m → ℝ × ℝ → F × ℝ), Skein.IsTangleParam (𝓡∂ 2) B c a ∧
        T.1.1 = Skein.bandSystemSet c a ∧ IsAlong loop arc c a := by
  refine ⟨fun h => ?_, fun ⟨_, c, a, hp, _, hal⟩ =>
    isMarkedCurves_of_isTangleParam hp hal hloop hper harc htr⟩
  have hend : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := by rintro (_ | _) <;> simp [endTime]
  obtain ⟨c, a, hp, hal⟩ := IsFramedTangle.exists_isAlong (X := B) (loop := loop) (arc := arc)
    { loops := h.loops
      smooth := h.smooth
      injective := h.injective
      disjoint := h.disjoint
      loop_interior := h.loop_interior
      arc_interior := h.arc_interior
      end_boundary := h.end_boundary
      end_mem := h.end_mem
      transverse := h.transverse
      independent := h.independent
      vertical := h.vertical
      end_height := fun p q hc hpq => by
        have e : (arc p.1 (endTime p.2)).proj.1 = (arc q.1 (endTime q.2)).proj.1 :=
          hB _ (connectedComponentIn_subset B _) isPreconnected_connectedComponentIn
            (mem_connectedComponentIn (h.end_mem p.1 p.2))
            (hc ▸ mem_connectedComponentIn (h.end_mem q.1 q.2))
        obtain ⟨e₁, e₂⟩ := h.injective p.1 q.1 _ (hend p.2) _ (hend q.2) (Prod.ext e hpq)
        refine Prod.ext e₁ ?_
        revert e₂
        cases p.2 <;> cases q.2 <;> simp [endTime] }
  exact ⟨Skein.StatedTangle.ofParam hp fun _ _ => (), c, a, hp, rfl, hal⟩

end Published3.Links.Tangles
