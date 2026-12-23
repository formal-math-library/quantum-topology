import Canon.Bridge.Proofs.Skein.Marked.Reparam
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.CoreTangle
import Canon.Lemmas.Skein.Wall.ArcSlide
import Canon.Lemmas.Skein.Wall.IsotopicTrans

/-!
# The cores of two parametrisations of the same rectangles

Two parametrisations of a system of embedded rectangles differ by changes of parameters.  After a
change of direction these keep each end and the lower side of the rectangle.  The middle line of the
first parametrisation then moves down to the lower side, and up again to the middle line of the
second; throughout, it is framed by vectors which point upwards at the ends.

## Main definitions and results

* `Published3.Links.Tangles.IsPlanarArc`: framed arcs in the rectangle of parameters.
* `Published3.Links.Tangles.IsAligned`: changes of parameters which keep the ends and the lower
  side.
* `Published3.Links.Tangles.exists_arcMoves`: the cores are isotopic inside the rectangles.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon Canon.Skein Skein.MarkedBridge

/-- A framed arc in the rectangle of parameters, from end to end, with upward framing at the
ends. -/
structure IsPlanarArc (p v : ℝ → ℝ × ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ p (Icc 0 1)
  contDiffOn_field : ContDiffOn ℝ ∞ v (Icc 0 1)
  mapsTo : MapsTo p (Icc 0 1) Skein.bandRect
  injOn : InjOn p (Icc 0 1)
  end_iff : ∀ t ∈ Icc (0 : ℝ) 1, ((p t).1 = 0 ∨ (p t).1 = 1) ↔ (t = 0 ∨ t = 1)
  det : ∀ t ∈ Icc (0 : ℝ) 1, (derivWithin p (Icc 0 1) t).1 * (v t).2 -
    (derivWithin p (Icc 0 1) t).2 * (v t).1 ≠ 0
  vertical : ∀ b, (v (endTime b)).1 = 0 ∧ 0 < (v (endTime b)).2

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {X : Set F} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- At its ends a rectangle points upwards across. -/
theorem exists_bandAcross_eq (h : Skein.IsTangleParam (𝓡∂ 2) X c a) (j : Fin m) {t : ℝ}
    (ht : t = 0 ∨ t = 1) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ∃ d : ℝ, 0 < d ∧ bandAcross (a j) (t, s) = (0, d) := by
  have ht' : t ∈ ({0, 1} : Set ℝ) := ht
  have hm : ∀ s ∈ Icc (-1 : ℝ) 1, ((t, s) : ℝ × ℝ) ∈ Skein.bandRect := fun s hs =>
    ⟨by rcases ht with rfl | rfl <;> simp, hs⟩
  have hu : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) s := uniqueDiffOn_Icc (by norm_num) s hs
  have h1 := HasMFDerivWithinAt.comp (g := a j) (f := fun s : ℝ => (t, s)) (s := Icc (-1) 1)
    (u := Skein.bandRect) s
    ((h.1.2.1 j (t, s) (hm s hs)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    (hasFDerivAt_prodMk_right t s).hasFDerivWithinAt.hasMFDerivWithinAt fun s hs => hm s hs
  have hfst : (bandAcross (a j) (t, s)).1 = 0 := by
    have h2 := (hasMFDerivAt_fst (a j (t, s))).comp_hasMFDerivWithinAt s h1
    have h3 : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (Prod.fst ∘ (a j ∘ fun s : ℝ => (t, s)))
        (Icc (-1) 1) s (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      (hasMFDerivWithinAt_const (a j (t, 0)).1 _ _).congr_of_eventuallyEq
        (Filter.mem_inf_of_right fun s hs => (h.2.1 j t ht' s hs).2) (h.2.1 j t ht' s hs).2
    exact DFunLike.congr_fun (hu.uniqueMDiffWithinAt.eq h2 h3) (1 : ℝ)
  have hsnd : 0 ≤ (bandAcross (a j) (t, s)).2 := by
    let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) Skein.bandRect (t, s)
    have h2 : HasFDerivWithinAt (fun s => (a j (t, s)).2)
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
          (A.comp (ContinuousLinearMap.inr ℝ ℝ ℝ))) (Icc (-1) 1) s :=
      ((hasMFDerivAt_snd (a j (t, s))).comp_hasMFDerivWithinAt s h1).hasFDerivWithinAt
    rw [show (bandAcross (a j) (t, s)).2 = derivWithin (fun s => (a j (t, s)).2) (Icc (-1) 1) s from
      (h2.hasDerivWithinAt.derivWithin hu).symm]
    exact (h.2.2.1 j t ht').monotoneOn.derivWithin_nonneg
  refine ⟨_, lt_of_le_of_ne hsnd fun h0 => ?_, Prod.ext hfst rfl⟩
  have h4 : bandAcross (a j) (t, s) = 0 := Prod.ext hfst h0.symm
  have h5 := h.1.2.2.1 j _ (hm s hs) (h4.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd h5)

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- Framed arcs in the rectangles of parameters give framed arcs on the rectangles of a tangle. -/
theorem isArcsIn_planar (h : Skein.IsTangleParam (𝓡∂ 2) X c a) (hgood : ∀ j, IsGood (a j))
    {p v : Fin m → ℝ → ℝ × ℝ} (hp : ∀ j, IsPlanarArc (p j) (v j)) :
    IsArcsIn X (Skein.arcBandSet a) fun j t => (⟨a j (p j t),
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) Skein.bandRect (p j t) (v j t)⟩ :
        FramedPoint F) := by
  have hend : ∀ b : Bool, endTime b ∈ Icc (0 : ℝ) 1 ∧ (endTime b = 0 ∨ endTime b = 1) := fun b => by
    cases b <;> simp [endTime]
  have hpe : ∀ j b, (p j (endTime b)).1 = 0 ∨ (p j (endTime b)).1 = 1 := fun j b =>
    ((hp j).end_iff _ (hend b).1).2 (hend b).2
  have hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (a j (p j t)).1 ↔ t = 0 ∨ t = 1 :=
    fun j t ht => by
      have := h.1.2.2.2.2.1 j (p j t) ((hp j).mapsTo ht)
      rw [ModelWithCorners.boundary_of_boundaryless_right] at this
      exact ((and_iff_left (mem_univ _)).symm.trans this).trans ((hp j).end_iff t ht)
  have hvel : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun t => a j (p j t)) t =
      (derivWithin (p j) (Icc 0 1) t).1 • bandVel (a j) (p j t) +
        (derivWithin (p j) (Icc 0 1) t).2 • bandAcross (a j) (p j t) := fun j t ht =>
    arcVelocity_comp (h.1.2.1 j) (hp j).contDiffOn (hp j).mapsTo ht
  refine ⟨fun j => contMDiffOn_field (h.1.2.1 j) Skein.uniqueDiffOn_bandRect (hp j).contDiffOn
    (hp j).contDiffOn_field (hp j).mapsTo, fun i j s hs t ht e => ?_, fun j t ht => ?_,
    fun j t ht => ?_, fun j b => ?_, fun j b => ?_, fun j b => ?_, fun j t ht => ?_, fun j b => ?_⟩
  · obtain ⟨rfl, e'⟩ := h.1.2.2.2.1 i j _ ((hp i).mapsTo hs) _ ((hp j).mapsTo ht) e
    exact ⟨rfl, (hp i).injOn hs ht e'⟩
  · exact mem_iUnion.2 ⟨j, _, (hp j).mapsTo ht, rfl⟩
  · refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    rcases (hbd j t (Ioo_subset_Icc_self ht)).1 hb with e | e
    exacts [ht.1.ne' e, ht.2.ne e]
  · exact (hbd j _ (hend b).1).2 (hend b).2
  · have hm := (hp j).mapsTo (hend b).1
    exact (h.2.1 j _ (hpe j b) _ hm.2).1
  · show (arcVelocity (fun t => a j (p j t)) (endTime b)).1 0 ≠ 0
    have hm := (hp j).mapsTo (hend b).1
    obtain ⟨d, -, hd⟩ := exists_bandAcross_eq h j (hpe j b) hm.2
    have hdet := (hp j).det _ (hend b).1
    rw [((hp j).vertical b).1, mul_zero, sub_zero] at hdet
    rw [hvel j _ (hend b).1, show bandAcross (a j) (p j (endTime b)) = (0, d) from hd]
    have := hgood j _ hm (hpe j b)
    simpa using ⟨left_ne_zero_of_mul hdet, this⟩
  · show LinearIndependent ℝ ![arcVelocity (fun t => a j (p j t)) t, _]
    rw [hvel j t ht, ← band_apply]
    exact linearIndependent_pair_of_injective (h.1.2.2.1 j _ ((hp j).mapsTo ht)) ((hp j).det t ht)
  · have hm := (hp j).mapsTo (hend b).1
    obtain ⟨d, hd0, hd⟩ := exists_bandAcross_eq h j (hpe j b) hm.2
    obtain ⟨h1, h2⟩ := (hp j).vertical b
    refine ⟨(v j (endTime b)).2 * d, mul_pos h2 hd0, (band_apply _ _ _).trans ?_⟩
    rw [h1, show bandAcross (a j) (p j (endTime b)) = (0, d) from hd]
    simp
    rfl

/-- Changes of parameters which keep each end, in the upward direction, and the lower side. -/
structure IsAligned (θ : ℝ × ℝ → ℝ × ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ θ Skein.bandRect
  mapsTo : MapsTo θ Skein.bandRect Skein.bandRect
  injOn : InjOn θ Skein.bandRect
  end_iff : ∀ p ∈ Skein.bandRect, (θ p).1 = 0 ∨ (θ p).1 = 1 ↔ p.1 = 0 ∨ p.1 = 1
  fst_zero : ∀ s ∈ Icc (-1 : ℝ) 1, (θ (0, s)).1 = 0
  fst_one : ∀ s ∈ Icc (-1 : ℝ) 1, (θ (1, s)).1 = 1
  snd_bottom : ∀ t ∈ Icc (0 : ℝ) 1, (θ (t, -1)).2 = -1
  injective_fderivWithin : ∀ p ∈ Skein.bandRect,
    Injective (fderivWithin ℝ θ Skein.bandRect p)
  monotoneOn : ∀ t ∈ ({0, 1} : Set ℝ), MonotoneOn (fun s => (θ (t, s)).2) (Icc (-1) 1)

/-- Smooth families of framed arcs in the rectangles of parameters give motions of arcs. -/
theorem arcMove_planar (h : Skein.IsTangleParam (𝓡∂ 2) X c a) (hgood : ∀ j, IsGood (a j))
    {p v : Fin m → ℝ × ℝ → ℝ × ℝ} (hps : ∀ j, ContDiffOn ℝ ∞ (p j) (Icc 0 1 ×ˢ Icc 0 1))
    (hvs : ∀ j, ContDiffOn ℝ ∞ (v j) (Icc 0 1 ×ˢ Icc 0 1))
    (hp : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, IsPlanarArc (fun t => p j (u, t)) fun t => v j (u, t))
    {A A' : Fin m → ℝ → FramedPoint F}
    (hA : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, A j t = ⟨a j (p j (0, t)),
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) Skein.bandRect (p j (0, t)) (v j (0, t))⟩)
    (hA' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, A' j t = ⟨a j (p j (1, t)),
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) Skein.bandRect (p j (1, t)) (v j (1, t))⟩) :
    ArcMove X (Skein.arcBandSet a) A A' :=
  ⟨fun j q => ⟨a j (p j q),
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) Skein.bandRect (p j q) (v j q)⟩,
    fun j => contMDiffOn_field (h.1.2.1 j) Skein.uniqueDiffOn_bandRect (hps j) (hvs j)
      fun q hq => (hp j q.1 hq.1).mapsTo hq.2,
    fun u hu => isArcsIn_planar h hgood fun j => hp j u hu,
    fun j t ht => (hA j t ht).symm, fun j t ht => (hA' j t ht).symm⟩

/-- The determinant of an injective linear map of the plane. -/
theorem det_ne_zero_of_injective {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hL : Injective L) {κ : ℝ} (hκ : κ ≠ 0) :
    (L (1, 0)).1 * (L (0, κ)).2 - (L (1, 0)).2 * (L (0, κ)).1 ≠ 0 := by
  intro h0
  have hs : ∀ x y : ℝ, L (x, κ * y) = x • L (1, 0) + y • L (0, κ) := fun x y => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp [mul_comm]
  have h1 : L ((L (0, κ)).2, κ * -(L (1, 0)).2) = L 0 := by
    rw [hs, map_zero]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]; linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]; ring
  have h2 : L ((L (0, κ)).1, κ * -(L (1, 0)).1) = L 0 := by
    rw [hs, map_zero]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]; linarith
  have e1 := congrArg Prod.snd (hL h1)
  have e2 := congrArg Prod.snd (hL h2)
  simp only [mul_neg, Prod.snd_zero, neg_eq_zero, mul_eq_zero, hκ, false_or] at e1 e2
  have h3 : L (1, 0) = L 0 := by
    rw [map_zero]
    exact Prod.ext e2 e1
  exact one_ne_zero (congrArg Prod.fst (hL h3))

/-- The velocity of a level of a change of parameters. -/
theorem derivWithin_level {θ : ℝ × ℝ → ℝ × ℝ} (hθ : ContDiffOn ℝ ∞ θ Skein.bandRect) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun t => θ (t, s)) (Icc 0 1) t =
      fderivWithin ℝ θ Skein.bandRect (t, s) (1, 0) := by
  have h1 := ((hθ.differentiableOn (by simp)) (t, s) ⟨ht, hs⟩).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun t : ℝ => (t, s)) ((1 : ℝ), (0 : ℝ)) (Icc 0 1) t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t s)).hasDerivWithinAt
  exact (h1.comp_hasDerivWithinAt t h2 fun t ht => mk_mem_prod ht hs).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)

/-- The velocity of a transversal of a change of parameters. -/
theorem derivWithin_transversal {θ : ℝ × ℝ → ℝ × ℝ} (hθ : ContDiffOn ℝ ∞ θ Skein.bandRect) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => θ (t, s)) (fderivWithin ℝ θ Skein.bandRect (t, s) (0, 1))
      (Icc (-1) 1) s := by
  have h1 := ((hθ.differentiableOn (by simp)) (t, s) ⟨ht, hs⟩).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) (Icc (-1) 1) s :=
    ((hasDerivAt_const s t).prodMk (hasDerivAt_id s)).hasDerivWithinAt
  exact h1.comp_hasDerivWithinAt s h2 fun s hs => ⟨ht, hs⟩

/-- At the ends a change of parameters points upwards across. -/
theorem IsAligned.vertical {θ : ℝ × ℝ → ℝ × ℝ} (hθ : IsAligned θ) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (b : Bool) :
    (fderivWithin ℝ θ Skein.bandRect (endTime b, s) (0, 1)).1 = 0 ∧
      0 < (fderivWithin ℝ θ Skein.bandRect (endTime b, s) (0, 1)).2 := by
  have hb : endTime b ∈ Icc (0 : ℝ) 1 ∧ endTime b ∈ ({0, 1} : Set ℝ) := by
    cases b <;> simp [endTime]
  have h := derivWithin_transversal hθ.contDiffOn hs hb.1
  have hu : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) s := uniqueDiffOn_Icc (by norm_num) s hs
  have h1 : (fderivWithin ℝ θ Skein.bandRect (endTime b, s) (0, 1)).1 = 0 := by
    have h2 : HasDerivWithinAt (fun s => (θ (endTime b, s)).1) 0 (Icc (-1) 1) s := by
      refine (hasDerivWithinAt_const s _ (endTime b)).congr_of_mem (fun s hs => ?_) hs
      cases b
      exacts [hθ.fst_zero s hs, hθ.fst_one s hs]
    exact hu.eq_deriv _ (hasFDerivAt_fst.comp_hasDerivWithinAt s h) h2
  have h2 : 0 ≤ (fderivWithin ℝ θ Skein.bandRect (endTime b, s) (0, 1)).2 := by
    have h3 : derivWithin (fun s => (θ (endTime b, s)).2) (Icc (-1) 1) s =
        (fderivWithin ℝ θ Skein.bandRect (endTime b, s) (0, 1)).2 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s h).derivWithin hu
    exact h3 ▸ (hθ.monotoneOn _ hb.2).derivWithin_nonneg
  refine ⟨h1, lt_of_le_of_ne h2 fun h0 => ?_⟩
  have h3 := hθ.injective_fderivWithin (endTime b, s) ⟨hb.1, hs⟩
    ((Prod.ext h1 h0.symm : _ = (0 : ℝ × ℝ)).trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd h3)

/-- The levels of a change of parameters are framed arcs. -/
theorem IsAligned.isPlanarArc_level {θ : ℝ × ℝ → ℝ × ℝ} (hθ : IsAligned θ) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : IsPlanarArc (fun t => θ (t, s))
      fun t => fderivWithin ℝ θ Skein.bandRect (t, s) (0, 1) := by
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ((t, s) : ℝ × ℝ) ∈ Skein.bandRect := fun t ht => ⟨ht, hs⟩
  have hl : ContDiffOn ℝ ∞ (fun t : ℝ => ((t, s) : ℝ × ℝ)) (Icc 0 1) := by fun_prop
  refine ⟨hθ.contDiffOn.comp hl hm,
    ((hθ.contDiffOn.fderivWithin (m := ∞) Skein.uniqueDiffOn_bandRect le_rfl).comp hl hm).clm_apply
      contDiffOn_const,
    fun t ht => hθ.mapsTo (hm t ht), fun t ht t' ht' e => congrArg Prod.fst
      (hθ.injOn (hm t ht) (hm t' ht') e), fun t ht => hθ.end_iff _ (hm t ht), fun t ht => ?_,
    hθ.vertical hs⟩
  rw [derivWithin_level hθ.contDiffOn hs ht]
  exact det_ne_zero_of_injective (hθ.injective_fderivWithin _ (hm t ht)) one_ne_zero

/-- On the lower side a change of parameters runs forwards. -/
theorem IsAligned.strictMonoOn_bottom {θ : ℝ × ℝ → ℝ × ℝ} (hθ : IsAligned θ) :
    StrictMonoOn (fun t => (θ (t, -1)).1) (Icc 0 1) := by
  have hs : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ((t, -1) : ℝ × ℝ) ∈ Skein.bandRect := fun t ht => ⟨ht, hs⟩
  refine ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one ?_ ?_ fun t ht t' ht' e => ?_
  · rw [hθ.fst_zero _ hs, hθ.fst_one _ hs]
    exact zero_le_one
  · exact continuousOn_fst.comp (hθ.contDiffOn.continuousOn.comp (by fun_prop) hm) (mapsTo_univ _ _)
  · exact congrArg Prod.fst (hθ.injOn (hm t ht) (hm t' ht') (Prod.ext e
      ((hθ.snd_bottom t ht).trans (hθ.snd_bottom t' ht').symm)))

/-- On the lower side a change of parameters runs forwards, and the transversals enter. -/
theorem IsAligned.bottom {θ : ℝ × ℝ → ℝ × ℝ} (hθ : IsAligned θ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (fderivWithin ℝ θ Skein.bandRect (t, -1) (1, 0)).1 ∧
      (fderivWithin ℝ θ Skein.bandRect (t, -1) (1, 0)).2 = 0 ∧
      0 < (fderivWithin ℝ θ Skein.bandRect (t, -1) (0, 1)).2 := by
  have hs : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ((t, -1) : ℝ × ℝ) ∈ Skein.bandRect := fun t ht => ⟨ht, hs⟩
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  have hd := hθ.contDiffOn.differentiableOn (by simp) _ (hm t ht)
  have hl : HasDerivWithinAt (fun t => θ (t, -1))
      (fderivWithin ℝ θ Skein.bandRect (t, -1) (1, 0)) (Icc 0 1) t :=
    hd.hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (-1 : ℝ))).hasDerivWithinAt
      fun t ht => mk_mem_prod ht hs
  have h2 : (fderivWithin ℝ θ Skein.bandRect (t, -1) (1, 0)).2 = 0 :=
    hu.eq_deriv _ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hl)
      ((hasDerivWithinAt_const t _ (-1 : ℝ)).congr_of_mem (fun t ht => hθ.snd_bottom t ht) ht)
  have h1 : 0 ≤ (fderivWithin ℝ θ Skein.bandRect (t, -1) (1, 0)).1 := by
    have h3 : derivWithin (fun t => (θ (t, -1)).1) (Icc 0 1) t =
        (fderivWithin ℝ θ Skein.bandRect (t, -1) (1, 0)).1 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hl).derivWithin hu
    exact h3 ▸ hθ.strictMonoOn_bottom.monotoneOn.derivWithin_nonneg
  have h3 : 0 ≤ (fderivWithin ℝ θ Skein.bandRect (t, -1) (0, 1)).2 := by
    have hmin : IsMinOn (fun p => (θ p).2) Skein.bandRect (t, -1) := fun p hp => by
      show (θ (t, -1)).2 ≤ (θ p).2
      rw [hθ.snd_bottom t ht]
      exact (hθ.mapsTo hp).2.1
    refine hmin.localize.hasFDerivWithinAt_nonneg
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasFDerivWithinAt _ hd.hasFDerivWithinAt)
      (mem_posTangentConeAt_of_segment_subset ?_)
    refine Convex.segment_subset ((convex_Icc _ _).prod (convex_Icc _ _)) (hm t ht) ?_
    exact ⟨by simpa using ht, by norm_num⟩
  have hdet := det_ne_zero_of_injective (hθ.injective_fderivWithin _ (hm t ht)) one_ne_zero
  rw [h2, zero_mul, sub_zero] at hdet
  exact ⟨lt_of_le_of_ne h1 (left_ne_zero_of_mul hdet).symm, h2,
    lt_of_le_of_ne h3 (right_ne_zero_of_mul hdet).symm⟩

/-- From the lower side to the middle. -/
theorem IsAligned.isPlanarArc_bottom {θ : ℝ × ℝ → ℝ × ℝ} (hθ : IsAligned θ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsPlanarArc (fun t => ((1 - u) * (θ (t, -1)).1 + u * t, -1 + u))
      fun t => (1 - u) • fderivWithin ℝ θ Skein.bandRect (t, -1) (0, 1) +
        u • ((0 : ℝ), (1 : ℝ)) := by
  have hs : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ((t, -1) : ℝ × ℝ) ∈ Skein.bandRect := fun t ht => ⟨ht, hs⟩
  have hlev := hθ.isPlanarArc_level hs
  have hx := hθ.strictMonoOn_bottom
  have hg : StrictMonoOn (fun t => (1 - u) * (θ (t, -1)).1 + u * t) (Icc 0 1) := by
    intro t ht t' ht' htt
    have := hx ht ht' htt
    simp only at this ⊢
    rcases hu.1.eq_or_lt with rfl | h0
    · simpa using this
    · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 this.le), mul_pos h0 (sub_pos.2 htt)]
  have hg0 : (1 - u) * (θ (0, -1)).1 + u * 0 = 0 := by rw [hθ.fst_zero _ hs]; ring
  have hg1 : (1 - u) * (θ (1, -1)).1 + u * 1 = 1 := by rw [hθ.fst_one _ hs]; ring
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨?_, ?_, fun t ht => ⟨⟨?_, ?_⟩, ?_, ?_⟩, fun t ht t' ht' e => ?_, fun t ht => ?_,
    fun t ht => ?_, fun b => ?_⟩
  · exact ((contDiffOn_const.mul hlev.contDiffOn.fst).add
      (contDiffOn_const.mul contDiffOn_id)).prodMk contDiffOn_const
  · exact (hlev.contDiffOn_field.const_smul (1 - u)).add contDiffOn_const
  · exact hg0.symm.trans_le (hg.monotoneOn i0 ht ht.1)
  · exact (hg.monotoneOn ht i1 ht.2).trans_eq hg1
  · linarith [hu.1]
  · linarith [hu.2]
  · exact hg.injOn ht ht' (congrArg Prod.fst e)
  · exact ⟨Or.imp (fun e => hg.injOn ht i0 (e.trans hg0.symm))
      fun e => hg.injOn ht i1 (e.trans hg1.symm), by
        rintro (rfl | rfl)
        exacts [.inl hg0, .inr hg1]⟩
  · obtain ⟨h1, -, h2⟩ := hθ.bottom ht
    have hd : HasDerivWithinAt (fun t => (((1 - u) * (θ (t, -1)).1 + u * t, -1 + u) : ℝ × ℝ))
        ((1 - u) * (fderivWithin ℝ θ Skein.bandRect (t, -1) (1, 0)).1 + u * 1, 0) (Icc 0 1) t := by
      have h3 := (hlev.contDiffOn.differentiableOn (by simp) t ht).hasDerivWithinAt
      rw [derivWithin_level hθ.contDiffOn hs ht] at h3
      exact ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h3).const_mul
        (1 - u)).add ((hasDerivWithinAt_id t _).const_mul u)).prodMk (hasDerivWithinAt_const t _ _)
    rw [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    simp only [mul_one, zero_mul, sub_zero, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have pos : ∀ x : ℝ, 0 < x → 0 < (1 - u) * x + u := fun x hx => by
      rcases hu.1.eq_or_lt with rfl | h0
      · simpa using hx
      · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) hx.le]
    exact (mul_pos (pos _ h1) (pos _ h2)).ne'
  · obtain ⟨h1, h2⟩ := hθ.vertical hs b
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h1, mul_zero,
      add_zero, mul_one, true_and]
    rcases hu.1.eq_or_lt with rfl | h0
    · simpa using h2
    · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) h2.le]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The image of a framed point under a rectangle. -/
theorem bandPoint_congr (g : ℝ × ℝ → F × ℝ) {q q' v v' : ℝ × ℝ} (hq : q = q') (hv : v = v') :
    (⟨g q, mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g Skein.bandRect q v⟩ : FramedPoint F) =
      ⟨g q', mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g Skein.bandRect q' v'⟩ := by
  subst hq hv
  rfl

/-- **Two parametrisations of the same rectangles have isotopic cores**, if each end and the lower
side are kept. -/
theorem arcMoves_of_isAligned (h : Skein.IsTangleParam (𝓡∂ 2) X c a) (hgood : ∀ j, IsGood (a j))
    {θ : Fin m → ℝ × ℝ → ℝ × ℝ} (hθ : ∀ j, IsAligned (θ j)) {a' : Fin m → ℝ × ℝ → F × ℝ}
    (ha' : ∀ j, ∀ p ∈ Skein.bandRect, a j (θ j p) = a' j p) :
    Relation.EqvGen (ArcMove X (Skein.arcBandSet a)) (fun j t => crossFrame 1 fun s => a' j (t, s))
      fun j t => crossFrame 1 fun s => a j (t, s) := by
  have hneg : ∀ u ∈ Icc (0 : ℝ) 1, -u ∈ Icc (-1 : ℝ) 1 := fun u hu =>
    ⟨neg_le_neg hu.2, (neg_nonpos.2 hu.1).trans zero_le_one⟩
  have hmap : MapsTo (fun q : ℝ × ℝ => (q.2, -q.1)) (Icc 0 1 ×ˢ Icc 0 1) Skein.bandRect :=
    fun q hq => ⟨hq.2, hneg _ hq.1⟩
  have hmap' : MapsTo (fun q : ℝ × ℝ => (q.2, (-1 : ℝ))) (Icc (0 : ℝ) 1 ×ˢ Icc 0 1)
      Skein.bandRect := fun q hq => ⟨hq.2, by norm_num⟩
  have hdθ : ∀ j, ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ (θ j) Skein.bandRect p (0, 1))
      Skein.bandRect := fun j =>
    ((hθ j).contDiffOn.fderivWithin Skein.uniqueDiffOn_bandRect le_rfl).clm_apply contDiffOn_const
  refine .trans _ (fun j t => ⟨a j (θ j (t, -1)), mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j)
    Skein.bandRect (θ j (t, -1)) (fderivWithin ℝ (θ j) Skein.bandRect (t, -1) (0, 1))⟩) _
    (.rel _ _ (arcMove_planar h hgood (p := fun j q => θ j (q.2, -q.1))
      (v := fun j q => fderivWithin ℝ (θ j) Skein.bandRect (q.2, -q.1) (0, 1)) (fun j => ?_)
      (fun j => ?_) (fun j u hu => (hθ j).isPlanarArc_level (hneg u hu)) (fun j t ht => ?_)
      fun j t ht => rfl))
    (.rel _ _ (arcMove_planar h hgood
      (p := fun j q => ((1 - q.1) * (θ j (q.2, -1)).1 + q.1 * q.2, -1 + q.1))
      (v := fun j q => (1 - q.1) • fderivWithin ℝ (θ j) Skein.bandRect (q.2, -1) (0, 1) +
        q.1 • ((0 : ℝ), (1 : ℝ))) (fun j => ?_)
      (fun j => ?_) (fun j u hu => (hθ j).isPlanarArc_bottom hu) (fun j t ht => ?_)
      fun j t ht => ?_))
  · exact (hθ j).contDiffOn.comp (by fun_prop) hmap
  · exact (hdθ j).comp (f := fun q : ℝ × ℝ => (q.2, -q.1)) (by fun_prop) hmap
  · have hm : ((t, 0) : ℝ × ℝ) ∈ Skein.bandRect := ⟨ht, by norm_num⟩
    have hd := (HasMFDerivWithinAt.comp (g := a j) (f := θ j) (s := Skein.bandRect)
      (u := Skein.bandRect) ((t, 0) : ℝ × ℝ)
      ((h.1.2.1 j _ ((hθ j).mapsTo hm)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
      ((hθ j).contDiffOn.differentiableOn (by simp) _ hm).hasFDerivWithinAt.hasMFDerivWithinAt
      (hθ j).mapsTo)
    rw [← crossFrame_congr_Icc (f := fun s => (a j ∘ θ j) (t, s))
        (fun s hs => ha' j (t, s) ⟨ht, hs⟩),
      ← tangentMapWithin_across ht hd.mdifferentiableWithinAt, neg_zero]
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun
      (hd.mfderivWithin (Skein.uniqueDiffOn_bandRect _ hm).uniqueMDiffWithinAt) _))
  · have h1 := ((hθ j).contDiffOn.comp (f := fun q : ℝ × ℝ => (q.2, (-1 : ℝ))) (by fun_prop)
      hmap').fst
    exact (((contDiffOn_const.sub contDiffOn_fst).mul h1).add
      (contDiffOn_fst.mul contDiffOn_snd)).prodMk (contDiffOn_const.add contDiffOn_fst)
  · have h1 := (hdθ j).comp (f := fun q : ℝ × ℝ => (q.2, (-1 : ℝ))) (by fun_prop) hmap'
    exact (ContDiffOn.smul (contDiffOn_const.sub contDiffOn_fst) h1).add
      (contDiffOn_fst.smul contDiffOn_const)
  · exact bandPoint_congr (a j) (Prod.ext (by simp) (by simp [(hθ j).snd_bottom t ht])) (by simp)
  · rw [← tangentMapWithin_across ht
      ((h.1.2.1 j (t, 0) ⟨ht, by norm_num⟩).mdifferentiableWithinAt (by simp))]
    exact bandPoint_congr (a j) (by simp) (by simp)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A change of parameters of the rectangle which runs upwards at the ends keeps each end and the
lower side, after a change of direction. -/
theorem exists_isAligned {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ : Skein.IsRectReparam Ψ) :
    ∃ r, IsAligned fun p => rectTurn r false (Ψ p) := by
  obtain ⟨r, s, h1, h2, h3, h4, h5, h6⟩ := (⟨hΨ.contDiffOn, hΨ.mapsTo, hΨ.injOn, hΨ.surjOn,
    hΨ.injective_fderivWithin, hΨ.end_iff⟩ : RectChange Ψ).exists_aligned_turn
  have hs : s = false := by
    by_contra hs
    rw [Bool.not_eq_false] at hs
    subst hs
    have e := h5 0 (by simp)
    have m := hΨ.strictMonoOn 0 (by simp) (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
      (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) (by norm_num)
    have b := (hΨ.mapsTo (show ((0, 1) : ℝ × ℝ) ∈ Skein.bandRect from ⟨by simp, by norm_num⟩)).2.2
    simp only [rectTurn, turnSign, cond_true] at e m b
    linarith
  subst hs
  refine ⟨r, h1, h2, fun p hp q hq e => hΨ.injOn hp hq (rectTurn_injective _ _ e),
    fun p hp => (rectTurn_fst_end _ _).trans (hΨ.end_iff p hp), h3, h4, h5, h6, fun t ht => ?_⟩
  simpa [rectTurn, turnSign] using (hΨ.strictMonoOn t ht).monotoneOn

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A change of direction is a change of parameters. -/
theorem isRectReparam_rectTurn (r : Bool) : Skein.IsRectReparam (rectTurn r false) where
  contDiffOn := (contDiff_rectTurn r false).contDiffOn
  mapsTo _ hp := rectTurn_mem hp r false
  injOn := (rectTurn_injective r false).injOn
  surjOn p hp := ⟨_, rectTurn_mem hp r false, rectTurn_rectTurn r false p⟩
  injective_fderivWithin p hp := by
    rw [((hasFDerivAt_rectTurn r false p).hasFDerivWithinAt).fderivWithin
      (Skein.uniqueDiffOn_bandRect p hp)]
    exact rectTurnLin_injective r false
  end_iff _ _ := rectTurn_fst_end r false
  end_fst t _ s _ := by rw [rectTurn_fst, rectTurn_fst]
  strictMonoOn t _ _ _ _ _ h := by simpa [rectTurn, turnSign] using h

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The ends are exchanged exactly when the direction is changed. -/
theorem IsAligned.endImage_eq {Ψ : ℝ × ℝ → ℝ × ℝ} {r : Bool}
    (h : IsAligned fun p => rectTurn r false (Ψ p)) (b : Bool) :
    Skein.endImage Ψ b = (r ^^ b) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h1 : revTime r (Ψ (endTime b, 0)).1 = endTime b := by
    rw [← rectTurn_fst r false]
    cases b
    exacts [h.fst_zero 0 h0, h.fst_one 0 h0]
  have h2 : (Ψ (endTime b, 0)).1 = endTime (r ^^ b) :=
    Eq.trans (by cases r <;> simp [revTime]) ((congrArg (revTime r) h1).trans (revTime_endTime r b))
  have h3 : Skein.endImage Ψ b = decide (endTime (r ^^ b) = 1) := by
    rw [← h2]
    cases b <;> rfl
  rw [h3]
  cases r ^^ b <;> simp [endTime]

/-- **Two parametrisations of the same rectangles have isotopic cores**, up to directions. -/
theorem exists_arcMoves {n' m' : ℕ} {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}
    (h' : Skein.IsTangleParam (𝓡∂ 2) X c' a') (hgood : ∀ j, IsGood (a' j)) {π : Fin n → Fin n'}
    (hπ : Bijective π) {ρ : Fin m → Fin m'} (hρ : Bijective ρ) {Φ : Fin n → ℝ × ℝ → ℝ × ℝ}
    (hΦ : ∀ i, Skein.IsAnnulusReparam (Φ i)) {Ψ : Fin m → ℝ × ℝ → ℝ × ℝ}
    (hΨ : ∀ j, Skein.IsRectReparam (Ψ j))
    (ha : ∀ j, ∀ p ∈ Skein.bandRect, a' (ρ j) (Ψ j p) = a j p) :
    ∃ r : Fin m → Bool, (∀ j b, Skein.endImage (Ψ j) b = (r j ^^ b)) ∧
      Relation.EqvGen (ArcMove X (Skein.arcBandSet a'))
        (fun j t => crossFrame 1 fun s => a j (t, s))
        fun j t => crossFrame 1 fun s => a' (ρ j) (revTime (r j) t, s) := by
  choose r hr using fun j => exists_isAligned (hΨ j)
  refine ⟨r, fun j => (hr j).endImage_eq, ?_⟩
  have h := h'.comp_reparam hπ hρ hΦ fun j => isRectReparam_rectTurn (r j)
  have hmv := arcMoves_of_isAligned h (fun j => isGood_turn ⟨h'.1.2.1 _, h'.1.2.2.1 _,
    fun p hp q hq e => (h'.1.2.2.2.1 _ _ p hp q hq e).2, h'.1.2.2.2.2.1 _⟩ (hgood (ρ j)) _ _) hr
    (a' := a) fun j p hp => (congrArg (a' (ρ j)) (rectTurn_rectTurn _ _ _)).trans (ha j p hp)
  rw [Skein.arcBandSet_comp_rectReparam a' hρ.2 fun j => isRectReparam_rectTurn (r j)] at hmv
  have e : ∀ j t s, (a' (ρ j) ∘ rectTurn (r j) false) (t, s) = a' (ρ j) (revTime (r j) t, s) :=
    fun j t s => congrArg (a' (ρ j)) (Prod.ext (rectTurn_fst _ _ _) (by simp [rectTurn, turnSign]))
  simpa only [e] using hmv

end Published3.Links.Tangles
