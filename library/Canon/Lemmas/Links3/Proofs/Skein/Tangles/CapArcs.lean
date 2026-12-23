import Canon.Bridge.Proofs.Skein.Marked.Curves
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.HalfPlaneCharts
import Canon.Lemmas.Skein.StackAbove
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.Wall.ArcSqueeze
import Canon.Other.Proofs.Lemmas.Skein.HalfPlaneArch
import Canon.Other.Proofs.Lemmas.Skein.Stated.Insertion

/-!
# Caps at the boundary

A cap is a band over an arc of an embedded half-plane from the boundary to itself, which runs in
the direction of the second coordinate and descends.  The caps with heights in an interval form a
convex set of data, so any two of them are isotopic, also beside a tangle which does not meet the
half-plane at these heights.

## Main definitions and results

* `Published3.Links.Tangles.IsCapArc`, `Published3.Links.Tangles.capBand`: caps.
* `Published3.Links.Tangles.IsCapArc.isTangleParam`: a cap is a tangle of bands.
* `Published3.Links.Tangles.IsCapArc.isotopicB`: caps are isotopic beside a moving tangle.
* `Published3.Links.Tangles.isCapArc_returnArc`, `Published3.Links.Tangles.isCapArc_halfCircle`:
  arcs of parabolas and half circles.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein Skein.MarkedBridge

/-- The data of a cap: the two coordinates of an arc of the half-plane from the edge to itself,
which runs in the direction of the second coordinate, and the heights of a band over this arc,
which lie in `J`, increase across the band, and are smaller at the last than at the first end. -/
structure IsCapArc (J : Set ℝ) (x y : ℝ → ℝ) (Z : ℝ × ℝ → ℝ) : Prop where
  smooth_fst : ContDiff ℝ ∞ x
  smooth_snd : ContDiff ℝ ∞ y
  smooth_height : ContDiff ℝ ∞ Z
  fst_zero : x 0 = 0
  fst_one : x 1 = 0
  fst_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < x t
  leaves : 0 < deriv x 0
  returns : deriv x 1 < 0
  forward : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv y t
  height_mem : ∀ p ∈ Skein.bandRect, Z p ∈ J
  upward : ∀ p ∈ Skein.bandRect, 0 < fderiv ℝ Z p (0, 1)
  descends : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, Z (1, s') < Z (0, s)

/-- The derivative of the heights across a band. -/
theorem hasDerivAt_height {Z : ℝ × ℝ → ℝ} (hZ : ContDiff ℝ ∞ Z) (t s : ℝ) :
    HasDerivAt (fun s => Z (t, s)) (fderiv ℝ Z (t, s) (0, 1)) s :=
  (hZ.differentiable (by simp) (t, s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))

namespace IsCapArc

variable {J : Set ℝ} {x y x' y' : ℝ → ℝ} {Z Z' : ℝ × ℝ → ℝ}

/-- A cap has its heights in every larger set. -/
theorem mono (h : IsCapArc J x y Z) {J' : Set ℝ} (hJ : J ⊆ J') : IsCapArc J' x y Z :=
  { h with height_mem := fun p hp => hJ (h.height_mem p hp) }

/-- The data of caps with heights in an interval are convex. -/
theorem combine (h : IsCapArc J x y Z) (h' : IsCapArc J x' y' Z') (hJ : Convex ℝ J) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsCapArc J (fun t => (1 - τ) * x t + τ * x' t) (fun t => (1 - τ) * y t + τ * y' t)
      fun p => (1 - τ) * Z p + τ * Z' p := by
  have pos : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - τ) * a + τ * b := fun ha hb =>
    convex_Ioi (0 : ℝ) ha hb (sub_nonneg.2 hτ.2) hτ.1 (by ring)
  have hd : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ t,
      deriv (fun t => (1 - τ) * f t + τ * g t) t = (1 - τ) * deriv f t + τ * deriv g t :=
    fun hf hg t => ((((hf.differentiable (by simp)) t).hasDerivAt.const_mul _).add
      (((hg.differentiable (by simp)) t).hasDerivAt.const_mul _)).deriv
  refine ⟨(contDiff_const.mul h.smooth_fst).add (contDiff_const.mul h'.smooth_fst),
    (contDiff_const.mul h.smooth_snd).add (contDiff_const.mul h'.smooth_snd),
    (contDiff_const.mul h.smooth_height).add (contDiff_const.mul h'.smooth_height),
    by simp [h.fst_zero, h'.fst_zero], by simp [h.fst_one, h'.fst_one],
    fun t ht => pos (h.fst_pos t ht) (h'.fst_pos t ht), ?_, ?_, fun t ht => ?_,
    fun p hp => hJ (h.height_mem p hp) (h'.height_mem p hp) (sub_nonneg.2 hτ.2) hτ.1 (by ring),
    fun p hp => ?_, fun s hs s' hs' => ?_⟩
  · rw [hd h.smooth_fst h'.smooth_fst]
    exact pos h.leaves h'.leaves
  · rw [hd h.smooth_fst h'.smooth_fst]
    linarith [pos (neg_pos.2 h.returns) (neg_pos.2 h'.returns)]
  · rw [hd h.smooth_snd h'.smooth_snd]
    exact pos (h.forward t ht) (h'.forward t ht)
  · have hf : fderiv ℝ (fun p => (1 - τ) * Z p + τ * Z' p) p =
        (1 - τ) • fderiv ℝ Z p + τ • fderiv ℝ Z' p :=
      ((((h.smooth_height.differentiable (by simp)) p).hasFDerivAt.const_mul _).add
        (((h'.smooth_height.differentiable (by simp)) p).hasFDerivAt.const_mul _)).fderiv
    rw [hf]
    exact pos (h.upward p hp) (h'.upward p hp)
  · linarith [pos (sub_pos.2 (h.descends s hs s' hs')) (sub_pos.2 (h'.descends s hs s' hs'))]

/-- The arc of a cap lies in the half-plane. -/
theorem fst_nonneg (h : IsCapArc J x y Z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ x t := by
  rcases ht.1.eq_or_lt with rfl | h0
  · exact h.fst_zero.ge
  rcases ht.2.eq_or_lt with rfl | h1
  · exact h.fst_one.ge
  exact (h.fst_pos t ⟨h0, h1⟩).le

/-- The second coordinate increases. -/
theorem strictMonoOn (h : IsCapArc J x y Z) : StrictMonoOn y (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) h.smooth_snd.continuous.continuousOn
    (by rw [interior_Icc]; exact h.forward)

/-- The heights increase across the band. -/
theorem height_strictMonoOn (h : IsCapArc J x y Z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun s => Z (t, s)) (Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (h.smooth_height.continuous.comp (by fun_prop)).continuousOn fun s hs => ?_
  rw [(hasDerivAt_height h.smooth_height t s).deriv]
  exact h.upward _ ⟨ht, interior_subset hs⟩

end IsCapArc

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Canon.ManifoldOrientation (𝓡∂ 2) F}
  {χ : EuclideanHalfSpace 2 → F} {J : Set ℝ} {x y : ℝ → ℝ} {Z : ℝ × ℝ → ℝ}

/-- The band of a cap in a half-plane of a surface. -/
def capBand (χ : EuclideanHalfSpace 2 → F) (x y : ℝ → ℝ) (Z : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : F × ℝ :=
  (χ (planeCoords (x p.1) (y p.1)), Z p)

namespace IsCapArc

variable (h : IsCapArc J x y Z) (hχ : IsPositiveHalfPlaneChart o χ)
include h hχ

/-- The arc of a cap is smooth. -/
theorem contMDiffOn_arc :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (fun t => χ (planeCoords (x t) (y t))) (Icc 0 1) :=
  hχ.2.1.comp_contMDiffOn (contMDiffOn_planeCoords h.smooth_fst.contDiffOn
    h.smooth_snd.contDiffOn fun _ ht => h.fst_nonneg ht)

/-- The velocity of the arc of a cap. -/
theorem velocity_arc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun t => χ (planeCoords (x t) (y t))) (Icc 0 1) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) =
      Canon.differential (𝓡∂ 2) (𝓡∂ 2) χ (planeCoords (x t) (y t)) !₂[deriv x t, deriv y t] := by
  have h1 : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun t => planeCoords (x t) (y t)) (Icc 0 1) t :=
    (contMDiffOn_planeCoords h.smooth_fst.contDiffOn h.smooth_snd.contDiffOn
      (fun _ ht => h.fst_nonneg ht) t ht).mdifferentiableWithinAt (by simp)
  have e := mfderivWithin_planeCoords ht (fun _ ht => h.fst_nonneg ht)
    (h.smooth_fst.differentiable (by simp) t).hasDerivAt
    (h.smooth_snd.differentiable (by simp) t).hasDerivAt
  rw [← e]
  exact congrArg (fun L => L (1 : ℝ)) (mfderiv_comp_mfderivWithin t
    (hχ.2.1.mdifferentiableAt (by simp)) h1
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt)

/-- The arc of a cap does not stop. -/
theorem velocity_arc_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun t => χ (planeCoords (x t) (y t))) (Icc 0 1) t ≠ 0 := fun h0 => by
  have h1 : (!₂[deriv x t, deriv y t] : EuclideanSpace ℝ (Fin 2)) = 0 :=
    (hχ.bijective_differential _).1 ((h.velocity_arc hχ ht).symm.trans
      ((congrArg (fun L => L (1 : ℝ)) h0).trans (map_zero _).symm))
  have e0 : deriv x t = 0 := congrArg (fun v => v 0) h1
  have e1 : deriv y t = 0 := congrArg (fun v => v 1) h1
  rcases ht.1.eq_or_lt with rfl | h0
  · exact h.leaves.ne' e0
  rcases ht.2.eq_or_lt with rfl | h1
  · exact h.returns.ne e0
  exact (h.forward t ⟨h0, h1⟩).ne' e1

/-- The arc of a cap is embedded. -/
theorem injOn_arc : InjOn (fun t => χ (planeCoords (x t) (y t))) (Icc 0 1) := fun _ ht _ ht' e =>
  h.strictMonoOn.injOn ht ht'
    (planeCoords_inj (h.fst_nonneg ht) (h.fst_nonneg ht') (hχ.1.injective e)).2

/-- The arc of a cap meets the boundary in its ends. -/
theorem mem_boundary_arc_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    χ (planeCoords (x t) (y t)) ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1 := by
  have h1 : χ (planeCoords (x t) (y t)) ∈ (𝓡∂ 2).boundary F ↔ x t = 0 :=
    hχ.isBoundaryPoint_iff.trans ((isBoundaryPoint_halfPlane _).trans
      (by rw [planeCoords_zero (h.fst_nonneg ht)]))
  rw [h1]
  constructor
  · intro h0
    by_contra hne
    obtain ⟨h2, h3⟩ := not_or.1 hne
    exact (h.fst_pos t ⟨ht.1.lt_of_ne' h2, ht.2.lt_of_ne h3⟩).ne' h0
  · rintro (rfl | rfl)
    exacts [h.fst_zero, h.fst_one]

/-- The differential of the band of a cap. -/
theorem hasMFDerivWithinAt {p : ℝ × ℝ} (hp : p ∈ Skein.bandRect) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel (capBand χ x y Z) Skein.bandRect p
      (((mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun t => χ (planeCoords (x t) (y t))) (Icc 0 1) p.1).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (fderiv ℝ Z p)) :=
  Skein.hasMFDerivWithinAt_curve_height Skein.bandRect_subset_fst
    (((h.contMDiffOn_arc hχ) p.1 hp.1).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    (h.smooth_height.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt

/-- A cap leaves the boundary transversally. -/
theorem isGood : IsGood (capBand χ x y Z) := fun p hp he => by
  have hv : (bandVel (capBand χ x y Z) p).1 = Canon.differential (𝓡∂ 2) (𝓡∂ 2) χ
      (planeCoords (x p.1) (y p.1)) !₂[deriv x p.1, deriv y p.1] := by
    rw [← h.velocity_arc hχ hp.1]
    exact congrArg (fun L => (L ((1 : ℝ), (0 : ℝ))).1)
      ((h.hasMFDerivWithinAt hχ hp).mfderivWithin (Skein.uniqueMDiffOn_bandRect p hp))
  rw [hv]
  refine hχ.apply_zero_ne_zero (hχ.isBoundaryPoint_iff.1 ((h.mem_boundary_arc_iff hχ hp.1).2 he)) ?_
  show deriv x p.1 ≠ 0
  rcases he with he | he
  · rw [he]
    exact h.leaves.ne'
  · rw [he]
    exact h.returns.ne

/-- **A cap is a tangle.** -/
theorem isTangleParam : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F)
    (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → F × ℝ)) fun _ : Fin 1 => capBand χ x y Z := by
  have hm : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    exacts [left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one]
  have hb : ∀ p ∈ Skein.bandRect,
      (capBand χ x y Z p ∈ thickeningModel.boundary (F × ℝ) ↔ p.1 = 0 ∨ p.1 = 1) := fun p hp =>
    Skein.TangleStack.mem_boundary_prod_real_iff.trans (h.mem_boundary_arc_iff hχ hp.1)
  refine ⟨⟨Skein.isBandFamily_fin_zero _ _, fun _ => ?_, fun _ p hp => ?_,
    fun i j p hp q hq e => ?_, fun _ => hb, ?_⟩, fun _ t ht s hs => ⟨?_, rfl⟩,
    fun _ t ht => h.height_strictMonoOn (hm t ht), ?_⟩
  · exact Skein.contMDiffOn_curve_height Skein.bandRect_subset_fst (h.contMDiffOn_arc hχ)
      h.smooth_height.contDiffOn
  · rw [(h.hasMFDerivWithinAt hχ hp).mfderivWithin (Skein.uniqueMDiffOn_bandRect p hp)]
    exact Skein.injective_prod_comp_fst _ _ (h.velocity_arc_ne_zero hχ hp.1) (h.upward p hp).ne'
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have e3 : p.1 = q.1 := h.injOn_arc hχ hp.1 hq.1 e1
    refine ⟨Subsingleton.elim _ _, Prod.ext e3 ((h.height_strictMonoOn hp.1).injOn hp.2 hq.2 ?_)⟩
    exact e2.trans (congrArg (fun t => Z (t, q.2)) e3.symm)
  · rw [Skein.bandSet_fin_zero]
    exact empty_disjoint _
  · exact (h.mem_boundary_arc_iff hχ (hm t ht)).2 ht
  · rw [Skein.bandSystemSet_fin_zero_one]
    rintro _ ⟨⟨t, s⟩, hp, rfl⟩ _ ⟨⟨t', s'⟩, hq, rfl⟩ hpb hqb - e
    replace e : Z (t, s) = Z (t', s') := e
    have key : t = t' → capBand χ x y Z (t, s) = capBand χ x y Z (t', s') := by
      rintro rfl
      exact congrArg (fun s => capBand χ x y Z (t, s))
        ((h.height_strictMonoOn hp.1).injOn hp.2 hq.2 e)
    rcases (hb _ hp).1 hpb with rfl | rfl <;> rcases (hb _ hq).1 hqb with rfl | rfl
    · exact key rfl
    · exact absurd e (h.descends s hp.2 s' hq.2).ne'
    · exact absurd e (h.descends s' hq.2 s hp.2).ne
    · exact key rfl

end IsCapArc

/-- The bands of a convex family of caps depend smoothly on the time. -/
theorem IsCapArc.isSmoothBandDeformation {x' y' : ℝ → ℝ} {Z' : ℝ × ℝ → ℝ}
    (h : IsCapArc J x y Z) (h' : IsCapArc J x' y' Z') (hχ : IsPositiveHalfPlaneChart o χ)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρI : ∀ u, ρ u ∈ Icc (0 : ℝ) 1) :
    Skein.IsSmoothBandDeformation thickeningModel
      (fun _ (i : Fin 0) => (i.elim0 : ℝ × ℝ → F × ℝ)) fun u (_ : Fin 1) =>
        capBand χ (fun t => (1 - ρ u) * x t + ρ u * x' t) (fun t => (1 - ρ u) * y t + ρ u * y' t)
          fun p => (1 - ρ u) * Z p + ρ u * Z' p := by
  have h1 : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {f g : P → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ {k : ℝ × ℝ × ℝ → P}, ContDiff ℝ ∞ k →
      ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (1 - ρ p.1) * f (k p) + ρ p.1 * g (k p) :=
    fun hf hg k hk => ((contDiff_const.sub (hρ.comp contDiff_fst)).mul (hf.comp hk)).add
      ((hρ.comp contDiff_fst).mul (hg.comp hk))
  refine ⟨fun i => i.elim0, fun _ => (hχ.2.1.comp_contMDiffOn (contMDiffOn_planeCoords
    (h1 h.smooth_fst h'.smooth_fst (contDiff_fst.comp contDiff_snd)).contDiffOn
    (h1 h.smooth_snd h'.smooth_snd (contDiff_fst.comp contDiff_snd)).contDiffOn
    fun p hp => ?_)).prodMk
    (h1 h.smooth_height h'.smooth_height contDiff_snd).contMDiff.contMDiffOn⟩
  exact add_nonneg (mul_nonneg (sub_nonneg.2 (hρI _).2) (h.fst_nonneg hp.2.1))
    (mul_nonneg (hρI _).1 (h'.fst_nonneg hp.2.1))

section Beside

variable {o : Manifold.Orientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F} {L : Type*} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- The part of the thickened surface over the half-disc `ψ`, and over the component of the
boundary at its centre, at the heights in `J`. -/
def capRoom (ψ : EuclideanHalfSpace 2 → F) (J : Set ℝ) : Set (F × ℝ) :=
  (ψ '' Skein.standardHalfDisc ∪ connectedComponentIn ((𝓡∂ 2).boundary F) (ψ 0)) ×ˢ J

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The compression of the half-plane keeps the centre of a half-disc. -/
theorem halfDiscCompress_zero (ψ : EuclideanHalfSpace 2 → F) :
    (ψ ∘ Skein.halfDiscCompress) 0 = ψ 0 :=
  congrArg ψ (Skein.halfDiscCompress_of_abs_le fun _ => abs_zero.trans_le zero_le_two)

/-- A cap beside a tangle which does not meet its room is a tangle. -/
theorem IsCapArc.isTangleParam_append (h : IsCapArc J x y Z) (hψ : Skein.IsOrientedHalfDisc o ψ)
    (hp : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hd : Disjoint (Skein.bandSystemSet c a) (capRoom ψ J)) :
    Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F)
      (Fin.append c fun i : Fin 0 => (i.elim0 : ℝ × ℝ → F × ℝ))
      (Fin.append a fun _ : Fin 1 => capBand (ψ ∘ Skein.halfDiscCompress) x y Z) := by
  have hχ := isPositiveHalfPlaneChart_comp_halfDiscCompress hψ
  refine Skein.TangleStack.isTangleParam_append_of_ends hp (h.isTangleParam hχ)
    (hd.mono_right ?_) ?_ <;> rw [Skein.bandSystemSet_fin_zero_one]
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨.inl ⟨_, Skein.halfDiscCompress_mem_standardHalfDisc _, rfl⟩, h.height_mem p hp⟩
  · rintro p hpT _ ⟨q, hq, rfl⟩ hpb hqb e hh
    refine hd.notMem_of_mem_left hpT ⟨.inr ?_, hh ▸ h.height_mem q hq⟩
    have hb := Skein.TangleStack.mem_boundary_prod_real_iff.1 hqb
    have h0 := hχ.sameBoundaryEdge (p := 0) rfl
      ((isBoundaryPoint_halfPlane _).1 (hχ.isBoundaryPoint_iff.1 hb))
    rw [← halfDiscCompress_zero ψ, connectedComponentIn_eq h0]
    exact e ▸ mem_connectedComponentIn (Skein.TangleStack.mem_boundary_prod_real_iff.1 hpb)

/-- **Caps are isotopic beside a moving tangle.** -/
theorem IsCapArc.isotopicB {x' y' : ℝ → ℝ} {Z' : ℝ × ℝ → ℝ}
    (h : IsCapArc J x y Z) (h' : IsCapArc J x' y' Z') (hψ : Skein.IsOrientedHalfDisc o ψ)
    (hJ : Convex ℝ J) {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hA : Skein.IsSmoothBandDeformation thickeningModel (fun _ => c) A)
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c (A u))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint (Skein.bandSystemSet c (A u)) (capRoom ψ J))
    (σ : Fin m → Bool → L) (τ : Fin 1 → Bool → L) (i₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    (i₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1) :
    (Skein.StatedTangle.ofParam (h.isTangleParam_append hψ (hp 0 i₀) (hd 0 i₀))
      (Fin.append σ τ)).IsotopicB
    (Skein.StatedTangle.ofParam (h'.isTangleParam_append hψ (hp 1 i₁) (hd 1 i₁))
      (Fin.append σ τ)) := by
  have hρ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨_, _, _, _, Fin.append σ τ, Skein.TangleStack.isSmoothBandDeformation_append hA
    (h.isSmoothBandDeformation h' (isPositiveHalfPlaneChart_comp_halfDiscCompress hψ)
      Real.smoothTransition.contDiff hρ), fun u hu =>
    (h.combine h' hJ (hρ u)).isTangleParam_append hψ (hp u hu) (hd u hu), ?_, ?_⟩ <;> simp

end Beside

/-- Heights which increase across a band. -/
theorem fderiv_height_pos {Z : ℝ × ℝ → ℝ} (hZ : ContDiff ℝ ∞ Z) {t s d : ℝ}
    (h : HasDerivAt (fun s => Z (t, s)) d s) (hd : 0 < d) : 0 < fderiv ℝ Z (t, s) (0, 1) := by
  rwa [(hasDerivAt_height hZ t s).unique h]

/-- The standard trivial arc at the boundary is a cap. -/
theorem isCapArc_returnArc {f : ℝ → ℝ} (hf : Skein.IsHeightChange f) :
    IsCapArc (Icc (f (-1 / 4)) (f (5 / 4))) (fun t => t * (1 - t)) (fun t => 2 * t - 1)
      fun p => f (1 + (0 - 1) * p.1 + 1 / 4 * p.2) := by
  have hm : StrictMono f := strictMono_of_deriv_pos hf.2
  have hx : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * t) t := fun t =>
    ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)).congr_deriv (by ring)
  have hs : ∀ t s : ℝ, HasDerivAt (fun s => 1 + (0 - 1) * t + 1 / 4 * s) (1 / 4) s := fun t s =>
    (((hasDerivAt_id' s).const_mul (1 / 4)).const_add _).congr_deriv (mul_one _)
  have hZ : ContDiff ℝ ∞ fun p : ℝ × ℝ => f (1 + (0 - 1) * p.1 + 1 / 4 * p.2) :=
    hf.1.comp (by fun_prop)
  refine ⟨by fun_prop, by fun_prop, hZ, by simp, by simp,
    fun t ht => mul_pos ht.1 (sub_pos.2 ht.2), ?_, ?_, fun t _ => ?_, fun p hp => ⟨?_, ?_⟩,
    fun p _ => fderiv_height_pos hZ ((hf.1.differentiable (by simp) _).hasDerivAt.comp p.2
      (hs p.1 p.2)) (mul_pos (hf.2 _) (by norm_num)), fun s hs s' hs' => hm ?_⟩
  · rw [(hx 0).deriv]
    norm_num
  · rw [(hx 1).deriv]
    norm_num
  · rw [(((hasDerivAt_id' t).const_mul 2).sub_const 1).deriv]
    norm_num
  · exact hm.monotone (by linarith [hp.1.2, hp.2.1])
  · exact hm.monotone (by linarith [hp.1.1, hp.2.2])
  · linarith [hs.1, hs'.2]

/-- Half circles are caps. -/
theorem isCapArc_halfCircle {R : ℝ} (hR : 0 < R) {Z : ℝ × ℝ → ℝ} (hZ : ContDiff ℝ ∞ Z)
    (hJ : ∀ p ∈ Skein.bandRect, Z p ∈ J) (hup : ∀ p ∈ Skein.bandRect, 0 < fderiv ℝ Z p (0, 1))
    (hd : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, Z (1, s') < Z (0, s)) :
    IsCapArc J (fun t => R * Real.sin (Real.pi * t)) (fun t => -(R * Real.cos (Real.pi * t)))
      Z := by
  have hπ := Real.pi_pos
  have hx : ∀ t : ℝ, HasDerivAt (fun t => R * Real.sin (Real.pi * t))
      (R * (Real.cos (Real.pi * t) * Real.pi)) t := fun t =>
    ((((hasDerivAt_id' t).const_mul Real.pi).congr_deriv (mul_one _)).sin).const_mul R
  have hy : ∀ t : ℝ, HasDerivAt (fun t => -(R * Real.cos (Real.pi * t)))
      (R * (Real.sin (Real.pi * t) * Real.pi)) t := fun t =>
    (((((hasDerivAt_id' t).const_mul Real.pi).congr_deriv (mul_one _)).cos).const_mul R).neg
      |>.congr_deriv (by ring)
  have hs : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < Real.sin (Real.pi * t) := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ ht.1) (by nlinarith [ht.2])
  refine ⟨by fun_prop, by fun_prop, hZ, by simp, by simp, fun t ht => mul_pos hR (hs t ht), ?_, ?_,
    fun t ht => ?_, hJ, hup, hd⟩
  · rw [(hx 0).deriv]
    simpa using mul_pos hR hπ
  · rw [(hx 1).deriv]
    simpa using mul_pos hR hπ
  · rw [(hy t).deriv]
    exact mul_pos hR (mul_pos (hs t ht) hπ)

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Its band. -/
theorem capBand_returnArc (ψ : EuclideanHalfSpace 2 → F) (f : ℝ → ℝ) :
    capBand (ψ ∘ Skein.halfDiscCompress) (fun t => t * (1 - t)) (fun t => 2 * t - 1)
      (fun p => f (1 + (0 - 1) * p.1 + 1 / 4 * p.2)) = Skein.returnBand ψ f :=
  rfl

end Published3.Links.Tangles
