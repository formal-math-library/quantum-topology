/-
A skein triple and a trivial union of relative oriented links in the slab.
-/
import Canon.Lemmas.Skein.RelativeSkein.Slab

/-!
# A skein triple of relative links in the slab

The braids of two strands with a positive crossing, with a negative crossing and without a
crossing, all with the same two inputs and the same two outputs, form a skein triple; the braid
without a crossing and its union with a small circle beside it form a trivial union.
-/

open Set Filter RibbonGraphB Module Skein.RelativeLink
open scoped Manifold ContDiff Topology

noncomputable section

namespace RelativeSkeinSlab

/-- Euclidean space of dimension three. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Maps of space into the slab -/

section Space

variable {g : Space → ℝ × ℝ × ℝ}

/-- A map of space into the open slab is unchanged by clamping. -/
theorem coe_slabClamp_space (hh : ∀ p, (g p).2.2 ∈ Ioo (0 : ℝ) 1) (p : Space) :
    (slabClamp (g p) : ℝ × ℝ × ℝ) = g p :=
  coe_slabClamp_of_mem (Ioo_subset_Icc_self (hh p))

/-- A smooth map of space into the open slab is smooth into the slab. -/
theorem contMDiff_space (hg : ContDiff ℝ ∞ g) (hh : ∀ p, (g p).2.2 ∈ Ioo (0 : ℝ) 1) :
    ContMDiff (𝓡 3) slabModel ∞ fun p => slabClamp (g p) :=
  contMDiffOn_univ.1 (contMDiffOn_slabClamp.comp (contMDiff_iff_contDiff.2 hg).contMDiffOn
    fun p _ => Ioo_subset_Icc_self (hh p))

/-- The differential of a map of space into the slab. -/
theorem mfderiv_space (hg : ContDiff ℝ ∞ g) (hh : ∀ p, (g p).2.2 ∈ Ioo (0 : ℝ) 1) (p : Space)
    (v : Space) :
    mfderiv (𝓡 3) slabModel (fun p => slabClamp (g p)) p v = fderiv ℝ g p v := by
  rw [(((contMDiff_space hg hh).mdifferentiable (by simp)) p).mfderiv]
  simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
  have h : (slabModel ∘ fun p => slabClamp (g p)) = g := funext fun q => coe_slabClamp_space hh q
  exact congrArg (fun F => fderiv ℝ F p v) h

end Space

/-- The change of coordinates of the ball with the crossing. -/
def crossMap (p : Space) : ℝ × ℝ × ℝ := (p 0 - p 1, -p 2, sigma (p 0 + p 1))

/-- The coordinate ball with the crossing. -/
def crossingBall (p : Space) : SlabSpace := slabClamp (crossMap p)

/-- The change of coordinates of the ball with the small circle. -/
def circleMap (p : Space) : ℝ × ℝ × ℝ := (p 0 + 50, p 1, sigma (p 2))

/-- The coordinate ball with the small circle, beside the strands. -/
def circleBall (p : Space) : SlabSpace := slabClamp (circleMap p)

/-- The coordinates of space are smooth. -/
theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun p : Space => p i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- `crossMap` is smooth. -/
theorem contDiff_crossMap : ContDiff ℝ ∞ crossMap :=
  ((contDiff_coord 0).sub (contDiff_coord 1)).prodMk
    ((contDiff_coord 2).neg.prodMk
      (contDiff_sigma.comp ((contDiff_coord 0).add (contDiff_coord 1))))

/-- `circleMap` is smooth. -/
theorem contDiff_circleMap : ContDiff ℝ ∞ circleMap :=
  ((contDiff_coord 0).add contDiff_const).prodMk
    ((contDiff_coord 1).prodMk (contDiff_sigma.comp (contDiff_coord 2)))

/-- `crossMap` maps into the open slab. -/
theorem crossMap_height (p : Space) : (crossMap p).2.2 ∈ Ioo (0 : ℝ) 1 := sigma_mem_Ioo _

/-- `circleMap` maps into the open slab. -/
theorem circleMap_height (p : Space) : (circleMap p).2.2 ∈ Ioo (0 : ℝ) 1 := sigma_mem_Ioo _

/-- `crossMap` is injective. -/
theorem crossMap_injective : Function.Injective crossMap := by
  intro p q h
  simp only [crossMap, Prod.mk.injEq] at h
  have hs := sigma_injective h.2.2
  ext i
  fin_cases i <;> simp <;> linarith [h.1, h.2.1, hs]

/-- `circleMap` is injective. -/
theorem circleMap_injective : Function.Injective circleMap := by
  intro p q h
  simp only [circleMap, Prod.mk.injEq] at h
  have hs := sigma_injective h.2.2
  ext i
  fin_cases i <;> simp <;> linarith [h.1, h.2.1, hs]

/-- The differential of `crossMap`. -/
theorem fderiv_crossMap (p v : Space) :
    fderiv ℝ crossMap p v = (v 0 - v 1, -v 2, deriv sigma (p 0 + p 1) * (v 0 + v 1)) := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := p)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := p)
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := p)
  have hs := (contDiff_sigma.differentiable (by simp) (p 0 + p 1)).hasDerivAt
  have h : HasFDerivAt crossMap _ p :=
    (h0.sub h1).prodMk (h2.neg.prodMk
      (hs.comp_hasFDerivAt (f := fun x : Space => x 0 + x 1) p (h0.add h1)))
  rw [h.fderiv]
  simp
  ring

/-- The differential of `circleMap`. -/
theorem fderiv_circleMap (p v : Space) :
    fderiv ℝ circleMap p v = (v 0, v 1, deriv sigma (p 2) * v 2) := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := p)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := p)
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := p)
  have hs := (contDiff_sigma.differentiable (by simp) (p 2)).hasDerivAt
  have h : HasFDerivAt circleMap _ p :=
    (h0.add_const 50).prodMk (h1.prodMk (hs.comp_hasFDerivAt (f := fun x : Space => x 2) p h2))
  rw [h.fderiv]
  simp

/-- An injective map into the open slab with positive Jacobian is an oriented ball. -/
theorem isOrientedBall_slab {g : Space → ℝ × ℝ × ℝ} (hg : ContDiff ℝ ∞ g)
    (hh : ∀ p, (g p).2.2 ∈ Ioo (0 : ℝ) 1) (hi : Function.Injective g)
    (hdet : ∀ p, 0 < (Basis.ofEquivFun spaceCoord).det
      fun i => fderiv ℝ g p ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) :
    Skein.IsOrientedBall slabOrientation fun p => slabClamp (g p) := by
  refine ⟨contMDiff_space hg hh, fun p => ?_, fun p _ q _ h => hi ?_⟩
  · refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) finrank_space
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Basis.ofEquivFun spaceCoord)
      (Basis.orientation_reindex _ _).symm rfl ?_
    refine lt_of_lt_of_eq (hdet p) ?_
    exact congrArg _ (funext fun i => (mfderiv_space hg hh p _).symm)
  · rw [← coe_slabClamp_space hh p, ← coe_slabClamp_space hh q]
    exact congrArg Subtype.val h

/-- The ball of the crossing is oriented. -/
theorem isOrientedBall_crossingBall : Skein.IsOrientedBall slabOrientation crossingBall :=
  isOrientedBall_slab contDiff_crossMap crossMap_height crossMap_injective fun p => by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, fderiv_crossMap, spaceCoord, EuclideanSpace.basisFun_apply]
    have := deriv_sigma_pos (p 0 + p 1)
    nlinarith

/-- The ball of the small circle is oriented. -/
theorem isOrientedBall_circleBall : Skein.IsOrientedBall slabOrientation circleBall :=
  isOrientedBall_slab contDiff_circleMap circleMap_height circleMap_injective fun p => by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, fderiv_circleMap, spaceCoord, EuclideanSpace.basisFun_apply]
    exact deriv_sigma_pos (p 2)

/-- The differential of an oriented ball is surjective. -/
theorem surjective_mfderiv (φ : Space → SlabSpace)
    (hφ : Skein.IsOrientedBall slabOrientation φ) (p : Space) :
    Function.Surjective (mfderiv (𝓡 3) slabModel φ p) := by
  obtain ⟨A, hA, -⟩ := hφ.2.1 p
  exact fun v => ⟨A.symm v, (hA _).symm.trans (A.apply_symm_apply v)⟩

/-- The differential of the ball of the crossing is surjective. -/
theorem surjective_mfderiv_crossingBall (p : Space) :
    Function.Surjective (mfderiv (𝓡 3) slabModel crossingBall p) :=
  surjective_mfderiv _ isOrientedBall_crossingBall p

/-! ### The three braids -/

/-- The strands of the positive crossing, in the horizontal coordinates. -/
def positiveCurve : Fin 2 → ℝ → ℝ × ℝ :=
  ![fun s => (s, -Skein.hill s), fun s => (-s, Skein.hill s)]

/-- The strands of the negative crossing, in the horizontal coordinates. -/
def negativeCurve : Fin 2 → ℝ → ℝ × ℝ :=
  ![fun s => (s, Skein.hill s), fun s => (-s, -Skein.hill s)]

/-- The strands of the smoothing, in the horizontal coordinates. -/
def smoothCurve : Fin 2 → ℝ → ℝ × ℝ :=
  ![fun s => (-Skein.smoothAbs s, 0), fun s => (Skein.smoothAbs s, 0)]

/-- The strands of the positive crossing are smooth. -/
theorem contDiff_positiveCurve (i : Fin 2) : ContDiff ℝ ∞ (positiveCurve i) := by
  fin_cases i
  · exact contDiff_id.prodMk Skein.contDiff_hill.neg
  · exact contDiff_id.neg.prodMk Skein.contDiff_hill

/-- The strands of the negative crossing are smooth. -/
theorem contDiff_negativeCurve (i : Fin 2) : ContDiff ℝ ∞ (negativeCurve i) := by
  fin_cases i
  · exact contDiff_id.prodMk Skein.contDiff_hill
  · exact contDiff_id.neg.prodMk Skein.contDiff_hill.neg

/-- The strands of the smoothing are smooth. -/
theorem contDiff_smoothCurve (i : Fin 2) : ContDiff ℝ ∞ (smoothCurve i) := by
  fin_cases i
  · exact Skein.contDiff_smoothAbs.neg.prodMk contDiff_const
  · exact Skein.contDiff_smoothAbs.prodMk contDiff_const

/-- The strands of the positive crossing are disjoint. -/
theorem positiveCurve_ne (s : ℝ) : positiveCurve 0 s ≠ positiveCurve 1 s := by
  intro h
  simp [positiveCurve] at h
  have : s = 0 := by linarith [h.1]
  subst this
  linarith [h.2, Skein.hill_zero]

/-- The strands of the negative crossing are disjoint. -/
theorem negativeCurve_ne (s : ℝ) : negativeCurve 0 s ≠ negativeCurve 1 s := by
  intro h
  simp [negativeCurve] at h
  have : s = 0 := by linarith [h.1]
  subst this
  linarith [h.2, Skein.hill_zero]

/-- The strands of the smoothing are disjoint. -/
theorem smoothCurve_ne (s : ℝ) : smoothCurve 0 s ≠ smoothCurve 1 s := by
  intro h
  simp [smoothCurve] at h
  linarith [Skein.smoothAbs_pos s]

/-- The bottom points `(-10, 0, 0)` and `(10, 0, 0)`. -/
def bottomPoints : Finset SlabSpace := by
  classical exact {slabClamp (-10, 0, 0), slabClamp (10, 0, 0)}

/-- The top points `(-10, 0, 1)` and `(10, 0, 1)`. -/
def topPoints : Finset SlabSpace := by
  classical exact {slabClamp (-10, 0, 1), slabClamp (10, 0, 1)}

/-- The ends of the positive braid. -/
theorem range_strand_positive :
    range (fun i => strand (positiveCurve i) 0) = bottomPoints ∧
      range (fun i => strand (positiveCurve i) 1) = topPoints := by
  have h1 : Skein.hill 10 = 0 := Skein.hill_of_one_le (by norm_num)
  have h2 : Skein.hill (-10) = 0 := Skein.hill_of_one_le (by norm_num)
  constructor <;> ext x <;>
    simp [bottomPoints, topPoints, Fin.exists_fin_two, strand, riseCurve, positiveCurve,
      level_zero, level_one, h1, h2, eq_comm]
  tauto

/-- The ends of the negative braid. -/
theorem range_strand_negative :
    range (fun i => strand (negativeCurve i) 0) = bottomPoints ∧
      range (fun i => strand (negativeCurve i) 1) = topPoints := by
  have h1 : Skein.hill 10 = 0 := Skein.hill_of_one_le (by norm_num)
  have h2 : Skein.hill (-10) = 0 := Skein.hill_of_one_le (by norm_num)
  constructor <;> ext x <;>
    simp [bottomPoints, topPoints, Fin.exists_fin_two, strand, riseCurve, negativeCurve,
      level_zero, level_one, h1, h2, eq_comm]
  tauto

/-- The ends of the braid without a crossing. -/
theorem range_strand_smooth :
    range (fun i => strand (smoothCurve i) 0) = bottomPoints ∧
      range (fun i => strand (smoothCurve i) 1) = topPoints := by
  have h1 : Skein.smoothAbs 10 = 10 := by rw [Skein.smoothAbs_eq_abs (by norm_num)]; norm_num
  have h2 : Skein.smoothAbs (-10) = 10 := by rw [Skein.smoothAbs_eq_abs (by norm_num)]; norm_num
  constructor <;> ext x <;>
    simp [bottomPoints, topPoints, Fin.exists_fin_two, strand, riseCurve, smoothCurve,
      level_zero, level_one, h1, h2, eq_comm]

/-- The relative links of two strands of the slab, oriented and not framed. -/
abbrev Braid : Type :=
  Skein.RelativeLink slabModel SlabSpace Skein.LinkStructure.orientedOnly bottomPoints topPoints
    fun _ => 0

/-- The empty link of the slab. -/
def noLoops : Knot.Link slabModel SlabSpace 0 where
  toFun i := i.elim0
  contMDiff' i := i.elim0
  periodic' i := i.elim0
  mfderiv_ne_zero' i := i.elim0
  injective' i := i.elim0

/-- The braid with a positive crossing. -/
def positiveBraid : Braid :=
  pairLink positiveCurve contDiff_positiveCurve positiveCurve_ne noLoops
    (fun _ _ _ j => j.elim0) (fun j => j.elim0) range_strand_positive.1 range_strand_positive.2

/-- The braid with a negative crossing. -/
def negativeBraid : Braid :=
  pairLink negativeCurve contDiff_negativeCurve negativeCurve_ne noLoops
    (fun _ _ _ j => j.elim0) (fun j => j.elim0) range_strand_negative.1 range_strand_negative.2

/-- The braid without a crossing. -/
def identityBraid : Braid :=
  pairLink smoothCurve contDiff_smoothCurve smoothCurve_ne noLoops
    (fun _ _ _ j => j.elim0) (fun j => j.elim0) range_strand_smooth.1 range_strand_smooth.2

/-- A link of space in the small ball, as a link of the slab. -/
def circle : Knot.Link slabModel SlabSpace 1 :=
  Knot.unknot.map circleBall (contMDiff_space contDiff_circleMap circleMap_height)
    (fun p q h => circleMap_injective (by
      rw [← coe_slabClamp_space circleMap_height p, ← coe_slabClamp_space circleMap_height q]
      exact congrArg Subtype.val h))
    (fun p v w h => by
      obtain ⟨A, hA, -⟩ := isOrientedBall_circleBall.2.1 p
      exact A.injective (((hA v).trans h).trans (hA w).symm))

/-- The coordinates of the standard unknot are bounded by `1`. -/
theorem abs_unknot_le (t : ℝ) (k : Fin 3) : |Knot.unknot 0 t k| ≤ 1 := by
  have h : Knot.unknot 0 t = !₂[Real.cos t, Real.sin t, 0] := rfl
  rw [h]
  fin_cases k <;> simp [Real.abs_cos_le_one, Real.abs_sin_le_one]

/-- The braid without a crossing misses the ball of the small circle. -/
theorem strand_smooth_notMem_circleBall (i : Fin 2) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (p : Space)
    (hp : p ∈ Skein.standardBall) : strand (smoothCurve i) u ≠ circleBall p := by
  intro h
  have e : riseCurve (smoothCurve i) u = circleMap p := by
    rw [← coe_strand hu, ← coe_slabClamp_space circleMap_height p]
    exact congrArg Subtype.val h
  have h0 := congrArg Prod.fst e
  have hb := (Skein.smoothAbs_le (level u)).trans (add_le_add (abs_level_le hu) le_rfl)
  have hp0 := abs_le.1 (hp 0)
  have hpos := Skein.smoothAbs_pos (level u)
  fin_cases i <;> simp [riseCurve, smoothCurve, circleMap] at h0 <;> linarith

/-- The standard unknot lies in the standard ball. -/
theorem unknot_mem_standardBall (t : ℝ) : Knot.unknot 0 t ∈ Skein.standardBall :=
  fun k => (abs_unknot_le t k).trans (by norm_num)

/-- The braid without a crossing together with a small circle beside it. -/
def identityBraidWithCircle : Braid :=
  pairLink smoothCurve contDiff_smoothCurve smoothCurve_ne circle
    (fun i u hu j t h => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact strand_smooth_notMem_circleBall i hu _ (unknot_mem_standardBall t) h)
    (fun j t => by
      rw [← ModelWithCorners.compl_boundary]
      intro h
      rw [mem_boundary_slab_iff] at h
      have e : (circle j t : ℝ × ℝ × ℝ) = circleMap (Knot.unknot j t) :=
        coe_slabClamp_space circleMap_height _
      rw [e] at h
      have hh := circleMap_height (Knot.unknot j t)
      rcases h with h | h <;> linarith [hh.1, hh.2])
    range_strand_smooth.1 range_strand_smooth.2

/-! ### Velocities -/

section Pairs

variable {inputs outputs : Finset SlabSpace} {f : Fin 2 → ℝ → ℝ × ℝ}
  {hf : ∀ i, ContDiff ℝ ∞ (f i)} {hne : ∀ s, f 0 s ≠ f 1 s} {n : ℕ}
  {L : Knot.Link slabModel SlabSpace n}
  {hL : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t, strand (f i) u ≠ L j t}
  {hLint : ∀ j t, L j t ∈ slabModel.interior SlabSpace}
  {h0 : range (fun i => strand (f i) 0) = inputs}
  {h1 : range (fun i => strand (f i) 1) = outputs}

/-- The positive velocities of a pair of strands and of its closed components. -/
theorem mem_velocities_pairLink {w : TangentBundle slabModel SlabSpace} :
    w ∈ (pairLink f hf hne L hL hLint h0 h1).velocities ↔
      (∃ i, ∃ u ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ),
        w = ⟨strand (f i) u, c • deriv (riseCurve (f i)) u⟩) ∨
      ∃ j t, ∃ c > (0 : ℝ), w = ⟨L j t, c • mfderiv 𝓘(ℝ, ℝ) slabModel (L j) t (1 : ℝ)⟩ := by
  refine or_congr (exists_congr fun i => exists_congr fun u => and_congr_right fun hu =>
    exists_congr fun c => and_congr_right fun _ => ?_) Iff.rfl
  show w = ⟨strand (f i) u,
    c • mfderivWithin 𝓘(ℝ, ℝ) slabModel (strand (f i)) (Icc 0 1) u (1 : ℝ)⟩ ↔ _
  rw [mfderivWithin_strand (hf i) hu]
  rfl

/-- A strand meets the ball with the crossing in the curve of the standard picture. -/
theorem hasPicture_pairLink (γ : Fin 2 → ℝ → Space) (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (heq : ∀ i s, crossMap (γ i s) = ((f i s).1, (f i s).2, sigma s))
    (hloop : ∀ j t, L j t ∉ crossingBall '' Skein.standardBall) :
    (pairLink f hf hne L hL hLint h0 h1).HasPicture crossingBall (Skein.orientedPicture γ) := by
  have hnear : ∀ i s, |s| < 7 → deriv sigma s • deriv (riseCurve (f i)) (sigma s) =
      fderiv ℝ crossMap (γ i s) (deriv (γ i) s) := by
    intro i s hs
    have ha : HasDerivAt (fun t => riseCurve (f i) (sigma t))
        (deriv sigma s • deriv (riseCurve (f i)) (sigma s)) s :=
      ((contDiff_riseCurve (hf i)).differentiable (by simp) _).hasDerivAt.scomp s
        (contDiff_sigma.differentiable (by simp) s).hasDerivAt
    have hb : HasDerivAt (fun t => crossMap (γ i t))
        (fderiv ℝ crossMap (γ i s) (deriv (γ i) s)) s :=
      (contDiff_crossMap.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        ((hγ i).differentiable (by simp) s).hasDerivAt
    refine ha.unique (hb.congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_abs.tendsto s).eventually (gt_mem_nhds hs)] with t ht
    rw [heq i t, riseCurve, level_sigma ht.le]
  refine hasPicture_of_velocities surjective_mfderiv_crossingBall ?_
  ext w
  constructor
  · rintro ⟨hw, q, hq, hqw⟩
    rcases mem_velocities_pairLink.1 hw with ⟨i, u, hu, c, hc, rfl⟩ | ⟨j, t, c, hc, rfl⟩
    · have e : crossMap q = riseCurve (f i) u := by
        rw [← coe_slabClamp_space crossMap_height q, ← coe_strand hu]
        exact congrArg Subtype.val hqw
      have hsu : sigma (q 0 + q 1) = u := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      have hs : |q 0 + q 1| < 7 :=
        lt_of_le_of_lt (abs_add_le _ _) (by linarith [hq 0, hq 1])
      generalize q 0 + q 1 = s at hsu hs
      subst hsu
      have hqe : γ i s = q := crossMap_injective (by
        rw [heq i s, e, riseCurve, level_sigma hs.le])
      refine ⟨⟨γ i s, (c / deriv sigma s) • deriv (γ i) s⟩,
        ⟨⟨i, s, c / deriv sigma s, div_pos hc (deriv_sigma_pos s), rfl⟩, hqe ▸ hq⟩, ?_⟩
      refine Bundle.TotalSpace.ext ((congrArg crossingBall hqe).trans hqw) (heq_of_eq ?_)
      show mfderiv (𝓡 3) slabModel crossingBall (γ i s)
          ((c / deriv sigma s) • deriv (γ i) s) = c • deriv (riseCurve (f i)) (sigma s)
      refine (mfderiv_space contDiff_crossMap crossMap_height _ _).trans ?_
      rw [map_smul, ← hnear i s hs, smul_smul, div_mul_cancel₀ _ (deriv_sigma_pos s).ne']
    · exact absurd ⟨q, hq, hqw⟩ (hloop j t)
  · rintro ⟨v, ⟨⟨i, s, c, hc, rfl⟩, hb⟩, rfl⟩
    have hs : |s| < 7 := by
      have e : sigma (γ i s 0 + γ i s 1) = sigma s :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (heq i s)
      rw [← sigma_injective e]
      exact lt_of_le_of_lt (abs_add_le _ _) (by linarith [hb 0, hb 1])
    have hu : sigma s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (sigma_mem_Ioo s)
    refine ⟨mem_velocities_pairLink.2 (Or.inl ⟨i, sigma s, hu, c * deriv sigma s,
      mul_pos hc (deriv_sigma_pos s), ?_⟩), γ i s, hb, rfl⟩
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show crossingBall (γ i s) = strand (f i) (sigma s)
      rw [crossingBall, strand, heq i s, riseCurve, level_sigma hs.le]
    · show mfderiv (𝓡 3) slabModel crossingBall (γ i s) (c • deriv (γ i) s) =
        (c * deriv sigma s) • deriv (riseCurve (f i)) (sigma s)
      refine (mfderiv_space contDiff_crossMap crossMap_height _ _).trans ?_
      rw [map_smul, ← hnear i s hs, smul_smul]

/-- The velocities outside the ball with the crossing of a pair of strands are among those of
another pair with the same closed components, if the curves agree away from the origin. -/
theorem velocities_outside_subset {f' : Fin 2 → ℝ → ℝ × ℝ} {hf' : ∀ i, ContDiff ℝ ∞ (f' i)}
    {hne' : ∀ s, f' 0 s ≠ f' 1 s} {hL' : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t, strand (f' i) u ≠ L j t}
    {h0' : range (fun i => strand (f' i) 0) = inputs}
    {h1' : range (fun i => strand (f' i) 1) = outputs}
    (hin : ∀ i s, |s| ≤ 2 → ∃ p ∈ Skein.standardBall,
      crossMap p = ((f i s).1, (f i s).2, sigma s))
    (hagree : ∀ i s, 2 < |s| → ∃ j, f i =ᶠ[𝓝 s] f' j)
    {w : TangentBundle slabModel SlabSpace}
    (hw : w ∈ (pairLink f hf hne L hL hLint h0 h1).velocities)
    (hout : w.1 ∉ crossingBall '' Skein.standardBall) :
    w ∈ (pairLink f' hf' hne' L hL' hLint h0' h1').velocities := by
  rcases mem_velocities_pairLink.1 hw with ⟨i, u, hu, c, hc, rfl⟩ | h
  · have h2 : 2 < |level u| := by
      by_contra hle
      obtain ⟨p, hp, hpe⟩ := hin i (level u) (not_lt.1 hle)
      refine hout ⟨p, hp, ?_⟩
      show crossingBall p = strand (f i) u
      rw [crossingBall, strand, hpe, riseCurve,
        sigma_level (lt_of_le_of_lt (not_lt.1 hle) (by norm_num))]
    obtain ⟨j, hj⟩ := hagree i _ h2
    have hr : riseCurve (f i) =ᶠ[𝓝 u] riseCurve (f' j) :=
      ((contDiff_level.continuous.tendsto u).eventually hj).mono fun v hv => by
        simp [riseCurve, hv]
    refine mem_velocities_pairLink.2 (Or.inl ⟨j, u, hu, c, hc, ?_⟩)
    rw [hr.deriv_eq, strand, strand, hr.self_of_nhds]
  · exact mem_velocities_pairLink.2 (Or.inr h)

end Pairs

/-- The over-arc in the coordinates of the slab. -/
theorem crossMap_overArc (s : ℝ) :
    crossMap (Knot.overArc s) = (s, -Skein.hill s, sigma s) := by
  simp [crossMap, Knot.overArc]

/-- The under-arc in the coordinates of the slab. -/
theorem crossMap_underArc (s : ℝ) :
    crossMap (Knot.underArc s) = (-s, Skein.hill s, sigma s) := by
  simp [crossMap, Knot.underArc]

/-- The positive crossing in the coordinates of the slab. -/
theorem heq_positive (i : Fin 2) (s : ℝ) : crossMap (Skein.positiveCrossing i s) =
    ((positiveCurve i s).1, (positiveCurve i s).2, sigma s) := by
  fin_cases i
  · exact crossMap_overArc s
  · exact crossMap_underArc s

/-- The negative crossing in the coordinates of the slab. -/
theorem heq_negative (i : Fin 2) (s : ℝ) : crossMap (Skein.negativeCrossing i s) =
    ((negativeCurve i s).1, (negativeCurve i s).2, sigma s) := by
  fin_cases i <;>
    simp [crossMap, Skein.negativeCrossing, negativeCurve, Knot.mirrorMap_apply, Knot.overArc,
      Knot.underArc]

/-- The smoothing in the coordinates of the slab. -/
theorem heq_smooth (i : Fin 2) (s : ℝ) : crossMap (Skein.orientedSmoothing i s) =
    ((smoothCurve i s).1, (smoothCurve i s).2, sigma s) := by
  fin_cases i <;>
    simp [crossMap, Skein.orientedSmoothing, Skein.orientedSmoothingArc, smoothCurve] <;>
    refine ⟨by ring, by ring_nf⟩

/-- The standard positive crossing is smooth. -/
theorem contDiff_positiveCrossing (i : Fin 2) : ContDiff ℝ ∞ (Skein.positiveCrossing i) := by
  fin_cases i <;> refine contDiff_euclidean.2 fun k => ?_ <;> fin_cases k <;>
    simp [Skein.positiveCrossing, Knot.overArc, Knot.underArc] <;>
    first
      | exact contDiff_id
      | exact contDiff_const
      | exact Skein.contDiff_hill.neg
      | exact Skein.contDiff_hill

/-- The standard negative crossing is smooth. -/
theorem contDiff_negativeCrossing (i : Fin 2) : ContDiff ℝ ∞ (Skein.negativeCrossing i) := by
  fin_cases i
  · exact Knot.mirrorMap.contDiff.comp (contDiff_positiveCrossing 0)
  · exact Knot.mirrorMap.contDiff.comp (contDiff_positiveCrossing 1)

/-- The standard smoothing is smooth. -/
theorem contDiff_orientedSmoothing (i : Fin 2) : ContDiff ℝ ∞ (Skein.orientedSmoothing i) := by
  fin_cases i <;> refine contDiff_euclidean.2 fun k => ?_ <;> fin_cases k <;>
    simp [Skein.orientedSmoothing, Skein.orientedSmoothingArc] <;>
    first
      | exact contDiff_const
      | exact (contDiff_id.sub Skein.contDiff_smoothAbs).div_const 2
      | exact (contDiff_id.add Skein.contDiff_smoothAbs).div_const 2

/-- The standard pictures with parameter at most `2` lie in the standard ball. -/
theorem smallPicture_mem_standardBall {i : Fin 2} {s : ℝ} (hs : |s| ≤ 2) :
    Skein.positiveCrossing i s ∈ Skein.standardBall ∧
      Skein.negativeCrossing i s ∈ Skein.standardBall ∧
      Skein.orientedSmoothing i s ∈ Skein.standardBall := by
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have hA := (Skein.smoothAbs_le s).trans (add_le_add hs le_rfl)
  have hA0 := Skein.smoothAbs_pos s
  have hh0 := Skein.hill_nonneg s
  have hh1 := Skein.hill_le_one s
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩ <;> rw [abs_le] <;> fin_cases i <;>
    fin_cases k <;>
    simp [Skein.positiveCrossing, Skein.negativeCrossing, Skein.orientedSmoothing,
      Skein.orientedSmoothingArc,
      Knot.overArc,
      Knot.underArc, Knot.mirrorMap_apply] <;> constructor <;> linarith

/-- Near a number of absolute value above `2` all numbers are above `2`, or all below `-2`. -/
theorem eventually_two_lt {s : ℝ} (h : 2 < |s|) :
    (∀ᶠ t in 𝓝 s, 2 < t) ∨ ∀ᶠ t in 𝓝 s, t < -2 := by
  rcases lt_or_ge 0 s with h0 | h0
  · exact Or.inl (lt_mem_nhds (by rwa [abs_of_pos h0] at h))
  · exact Or.inr (gt_mem_nhds (by rw [abs_of_nonpos h0] at h; linarith))

/-- The three braids form a skein triple. -/
theorem isSkeinTriple_braids :
    ∃ φ, Skein.IsOrientedBall slabOrientation φ ∧
      positiveBraid.HasPicture φ (Skein.orientedPicture Skein.positiveCrossing) ∧
      negativeBraid.HasPicture φ (Skein.orientedPicture Skein.negativeCrossing) ∧
      identityBraid.HasPicture φ (Skein.orientedPicture Skein.orientedSmoothing) ∧
      CoincideOutside φ positiveBraid negativeBraid ∧
      CoincideOutside φ positiveBraid identityBraid := by
  refine ⟨crossingBall, isOrientedBall_crossingBall,
    hasPicture_pairLink _ contDiff_positiveCrossing heq_positive fun j => j.elim0,
    hasPicture_pairLink _ contDiff_negativeCrossing heq_negative fun j => j.elim0,
    hasPicture_pairLink _ contDiff_orientedSmoothing heq_smooth fun j => j.elim0, ?_, ?_⟩
  · have key : ∀ {t : ℝ}, (2 < t ∨ t < -2) → ∀ i, positiveCurve i t = negativeCurve i t := by
      intro t ht i
      have hh : Skein.hill t = 0 := Skein.hill_of_one_le (by
        rcases ht with h | h
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith)
      fin_cases i <;> simp [positiveCurve, negativeCurve, hh]
    have ag : ∀ i s, 2 < |s| → positiveCurve i =ᶠ[𝓝 s] negativeCurve i := by
      intro i s hs
      rcases eventually_two_lt hs with h | h
      · exact h.mono fun t ht => key (Or.inl ht) i
      · exact h.mono fun t ht => key (Or.inr ht) i
    refine coincideOutside_of_velocities
      (Subset.antisymm (fun w hw => ⟨?_, hw.2⟩) (fun w hw => ⟨?_, hw.2⟩))
    · exact velocities_outside_subset
        (fun i s hs => ⟨_, (smallPicture_mem_standardBall hs).1, heq_positive i s⟩)
        (fun i s hs => ⟨i, ag i s hs⟩) hw.1 hw.2
    · exact velocities_outside_subset
        (fun i s hs => ⟨_, (smallPicture_mem_standardBall hs).2.1, heq_negative i s⟩)
        (fun i s hs => ⟨i, (ag i s hs).symm⟩) hw.1 hw.2
  · have key : ∀ {t : ℝ},
        (2 < t → positiveCurve 0 t = smoothCurve 1 t ∧ positiveCurve 1 t = smoothCurve 0 t) ∧
        (t < -2 → positiveCurve 0 t = smoothCurve 0 t ∧ positiveCurve 1 t = smoothCurve 1 t) := by
      intro t
      constructor <;> intro ht
      · have hh : Skein.hill t = 0 := Skein.hill_of_one_le (by rw [abs_of_pos] <;> linarith)
        have ha : Skein.smoothAbs t = t := by
          rw [Skein.smoothAbs_eq_abs (by nlinarith), abs_of_pos (by linarith)]
        simp [positiveCurve, smoothCurve, hh, ha]
      · have hh : Skein.hill t = 0 := Skein.hill_of_one_le (by rw [abs_of_neg] <;> linarith)
        have ha : Skein.smoothAbs t = -t := by
          rw [Skein.smoothAbs_eq_abs (by nlinarith), abs_of_neg (by linarith)]
        simp [positiveCurve, smoothCurve, hh, ha]
    refine coincideOutside_of_velocities
      (Subset.antisymm (fun w hw => ⟨?_, hw.2⟩) (fun w hw => ⟨?_, hw.2⟩))
    · refine velocities_outside_subset
        (fun i s hs => ⟨_, (smallPicture_mem_standardBall hs).1, heq_positive i s⟩)
        (fun i s hs => ?_) hw.1 hw.2
      rcases eventually_two_lt hs with h | h <;> fin_cases i
      · exact ⟨1, h.mono fun t ht => (key.1 ht).1⟩
      · exact ⟨0, h.mono fun t ht => (key.1 ht).2⟩
      · exact ⟨0, h.mono fun t ht => (key.2 ht).1⟩
      · exact ⟨1, h.mono fun t ht => (key.2 ht).2⟩
    · refine velocities_outside_subset
        (fun i s hs => ⟨_, (smallPicture_mem_standardBall hs).2.2, heq_smooth i s⟩)
        (fun i s hs => ?_) hw.1 hw.2
      rcases eventually_two_lt hs with h | h <;> fin_cases i
      · exact ⟨1, h.mono fun t ht => (key.1 ht).2.symm⟩
      · exact ⟨0, h.mono fun t ht => (key.1 ht).1.symm⟩
      · exact ⟨0, h.mono fun t ht => (key.2 ht).1.symm⟩
      · exact ⟨1, h.mono fun t ht => (key.2 ht).2.symm⟩

/-- The velocity of the small circle. -/
theorem mfderiv_circle (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) slabModel (circle 0) t (1 : ℝ) =
      mfderiv (𝓡 3) slabModel circleBall (Knot.unknot 0 t) (deriv (Knot.unknot 0) t) := by
  have h1 : MDifferentiableAt (𝓡 3) slabModel circleBall (Knot.unknot 0 t) :=
    ((contMDiff_space contDiff_circleMap circleMap_height).mdifferentiable (by simp)) _
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (Knot.unknot 0) t :=
    ((Knot.unknot.contMDiff 0).mdifferentiable (by simp)) _
  show mfderiv 𝓘(ℝ, ℝ) slabModel (circleBall ∘ Knot.unknot 0) t (1 : ℝ) = _
  rw [mfderiv_comp t h1 h2]
  show mfderiv (𝓡 3) slabModel circleBall _ (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.unknot 0) t (1 : ℝ)) = _
  rw [mfderiv_eq_fderiv]
  rfl

/-- The braid without a crossing and its union with the small circle form a trivial union. -/
theorem isTrivialUnion_braid :
    ∃ φ, Skein.IsOrientedBall slabOrientation φ ∧ identityBraid.HasPicture φ ∅ ∧
      identityBraidWithCircle.HasPicture φ
        (Skein.orientedPicture fun _ : Fin 1 => Knot.unknot 0) ∧
      CoincideOutside φ identityBraid identityBraidWithCircle := by
  have harc : ∀ w ∈ identityBraid.velocities, w.1 ∉ circleBall '' Skein.standardBall := by
    rintro w hw ⟨p, hp, hpe⟩
    rcases mem_velocities_pairLink.1 hw with ⟨i, u, hu, c, -, rfl⟩ | ⟨j, -⟩
    · exact strand_smooth_notMem_circleBall i hu p hp hpe.symm
    · exact j.elim0
  refine ⟨circleBall, isOrientedBall_circleBall, hasPicture_empty harc, ?_, ?_⟩
  · refine hasPicture_of_velocities (surjective_mfderiv _ isOrientedBall_circleBall) ?_
    ext w
    constructor
    · rintro ⟨hw, p, hp, hpe⟩
      rcases mem_velocities_pairLink.1 hw with ⟨i, u, hu, c, -, rfl⟩ | ⟨j, t, c, hc, rfl⟩
      · exact absurd hpe.symm (strand_smooth_notMem_circleBall i hu p hp)
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        refine ⟨⟨Knot.unknot 0 t, c • deriv (Knot.unknot 0) t⟩,
          ⟨⟨0, t, c, hc, rfl⟩, unknot_mem_standardBall t⟩, ?_⟩
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        exact (map_smul (mfderiv (𝓡 3) slabModel circleBall (Knot.unknot 0 t)) c _).trans
          (congrArg (c • ·) (mfderiv_circle t).symm)
    · rintro ⟨v, ⟨⟨i, t, c, hc, rfl⟩, hb⟩, rfl⟩
      refine ⟨mem_velocities_pairLink.2 (Or.inr ⟨0, t, c, hc, ?_⟩), _, hb, rfl⟩
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      exact (map_smul (mfderiv (𝓡 3) slabModel circleBall (Knot.unknot 0 t)) c _).trans
        (congrArg (c • ·) (mfderiv_circle t).symm)
  · refine coincideOutside_of_velocities
      (Subset.antisymm (fun w hw => ⟨?_, hw.2⟩) (fun w hw => ⟨?_, hw.2⟩))
    · rcases mem_velocities_pairLink.1 hw.1 with h | ⟨j, -⟩
      · exact mem_velocities_pairLink.2 (Or.inl h)
      · exact j.elim0
    · rcases mem_velocities_pairLink.1 hw.1 with h | ⟨j, t, c, -, rfl⟩
      · exact mem_velocities_pairLink.2 (Or.inl h)
      · exact absurd ⟨_, unknot_mem_standardBall t, congrArg (fun k => circleBall (Knot.unknot k t))
          (Subsingleton.elim (0 : Fin 1) j)⟩ hw.2

end RelativeSkeinSlab
