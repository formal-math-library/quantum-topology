/-
The side of the framing of webs with edges in a thickened line.
-/
import Canon.Lemmas.SLnSkein.FramingSign

/-!
# The side of the framing of edges in a thickened line

In `ℝ × ℝ` the framing of an edge is on one side of it, and an isotopy of webs keeps this side,
because it moves the edges smoothly and their framings continuously.  So the segment from `(0, 0)`
to `(1, 0)` framed upwards is not isotopic to the same segment framed downwards.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The framing of the edge `F` at the time `t` is to the left of the edge exactly when this is
positive. -/
def edgeSideAt (F : ℝ → TangentBundle lineModel (ℝ × ℝ)) (t : ℝ) : ℝ :=
  pairDet ⟨(F t).proj, curveVelocity F (Icc 0 1) t, (F t).2⟩

/-- The determinant of two independent vectors of the plane is not zero. -/
theorem det_ne_zero_of_linearIndependent {v f : ℝ × ℝ} (h : LinearIndependent ℝ ![v, f]) :
    v.1 * f.2 - v.2 * f.1 ≠ 0 := fun h0 => by
  have hp := LinearIndependent.pair_iff.1 h
  have h₁ := hp f.2 (-v.2) (Prod.ext (by simp; linarith) (by simp; ring))
  have h₂ := hp f.1 (-v.1) (Prod.ext (by simp; ring) (by simp; linarith))
  exact one_ne_zero (hp 0 1 (Prod.ext (by simp [h₂.1]) (by simp [h₁.1]))).2

/-- A regular framed edge has the framing on one of its sides. -/
theorem edgeSideAt_ne_zero {F : ℝ → TangentBundle lineModel (ℝ × ℝ)}
    (h : IsFramedCurve F (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : edgeSideAt F t ≠ 0 :=
  det_ne_zero_of_linearIndependent (h.2.2 t ht)

/-- In a family of edges that depends smoothly on the parameter, with continuous framings, the side
at a given time is a continuous function of the parameter. -/
theorem continuous_edgeSideAt {e : ℝ → ℝ → TangentBundle lineModel (ℝ × ℝ)}
    (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) lineModel ∞ (fun p : ℝ × ℝ => (e p.1 p.2).proj)
      (univ ×ˢ Icc 0 1))
    (hc : ContinuousOn (fun p : ℝ × ℝ => e p.1 p.2) (univ ×ˢ Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Continuous fun u => edgeSideAt (e u) t := by
  have hst : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)
  have h₁ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (e p.1 p.2).proj.1) (univ ×ˢ Icc 0 1) :=
    (contMDiff_fst.comp_contMDiffOn hs).contDiffOn
  have h₂ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (e p.1 p.2).proj.2) (univ ×ˢ Icc 0 1) :=
    (contMDiff_snd.comp_contMDiffOn hs).contDiffOn
  have hmem (u : ℝ) : (u, t) ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := ⟨trivial, ht⟩
  have hi : Continuous fun u : ℝ => (u, t) := continuous_id.prodMk continuous_const
  have hf := (contMDiff_equivTangentBundleProd (n := ∞) (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓘(ℝ, ℝ))
    (M' := ℝ)).continuous.comp (hc.comp_continuous hi hmem)
  have hf₁ : Continuous fun u : ℝ => ((e u t).2 : ℝ × ℝ).1 :=
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp hf.fst).snd
  have hf₂ : Continuous fun u : ℝ => ((e u t).2 : ℝ × ℝ).2 :=
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp hf.snd).snd
  have hv : ∀ u : ℝ, (curveVelocity (e u) (Icc 0 1) t : ℝ × ℝ) =
      (fderivWithin ℝ (fun p : ℝ × ℝ => (e p.1 p.2).proj.1) (univ ×ˢ Icc 0 1) (u, t) (0, 1),
        fderivWithin ℝ (fun p : ℝ × ℝ => (e p.1 p.2).proj.2) (univ ×ˢ Icc 0 1) (u, t) (0, 1)) :=
    fun u => by
    have hl : HasDerivWithinAt (fun r : ℝ => (u, r)) ((0 : ℝ), (1 : ℝ)) (Icc 0 1) t :=
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id' t)).hasDerivWithinAt
    have hm : MapsTo (fun r : ℝ => (u, r)) (Icc 0 1) ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
      fun r hr => ⟨trivial, hr⟩
    have d₁ := ((h₁.differentiableOn (by simp)) _ (hmem u)).hasFDerivWithinAt.comp_hasDerivWithinAt
      t hl hm
    have d₂ := ((h₂.differentiableOn (by simp)) _ (hmem u)).hasFDerivWithinAt.comp_hasDerivWithinAt
      t hl hm
    have hm := ((hasMFDerivWithinAt_iff_hasFDerivWithinAt).2 d₁.hasFDerivWithinAt).prodMk
      ((hasMFDerivWithinAt_iff_hasFDerivWithinAt).2 d₂.hasFDerivWithinAt)
    refine (congrArg (fun L => L (1 : ℝ))
      (hm.mfderivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht).uniqueMDiffWithinAt)).trans ?_
    refine Prod.ext ?_ ?_ <;> exact one_smul ℝ _
  have hd₁ := ((h₁.continuousOn_fderivWithin hst (by simp)).comp_continuous hi hmem).clm_apply
    (continuous_const (y := ((0 : ℝ), (1 : ℝ))))
  have hd₂ := ((h₂.continuousOn_fderivWithin hst (by simp)).comp_continuous hi hmem).clm_apply
    (continuous_const (y := ((0 : ℝ), (1 : ℝ))))
  refine ((hd₁.mul hf₂).sub (hd₂.mul hf₁)).congr fun u => ?_
  show _ = (curveVelocity (e u) (Icc 0 1) t : ℝ × ℝ).1 * _ -
    (curveVelocity (e u) (Icc 0 1) t : ℝ × ℝ).2 * _
  rw [hv u]
  rfl

/-- The framing of a curve is everywhere to its left exactly when all its oriented framed points
have a positive determinant. -/
theorem forall_framedPoints_pos_iff (F : ℝ → TangentBundle lineModel (ℝ × ℝ)) (s : Set ℝ) :
    (∀ x ∈ framedPoints F s, 0 < pairDet x) ↔
      ∀ t ∈ s, 0 < pairDet ⟨(F t).proj, curveVelocity F s t, (F t).2⟩ := by
  have key : ∀ (v f : ℝ × ℝ) (a b d : ℝ), (a • v).1 * (b • f + d • v).2 -
      (a • v).2 * (b • f + d • v).1 = a * b * (v.1 * f.2 - v.2 * f.1) := by
    intro v f a b d
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring
  constructor
  · intro h t ht
    have h1 := h _ ⟨t, ht, 1, 1, 0, one_pos, one_pos, rfl⟩
    have h2 := key (curveVelocity F s t) (F t).2 1 1 0
    rw [one_mul, one_mul] at h2
    exact lt_of_lt_of_eq h1 h2
  · rintro h _ ⟨t, ht, a, b, d, ha, hb, rfl⟩
    exact lt_of_lt_of_eq (mul_pos (mul_pos ha hb) (h t ht))
      (key (curveVelocity F s t) (F t).2 a b d).symm

namespace FramedWeb

variable {n : ℕ}

/-- A web of the thickened line whose framing is everywhere to the left. -/
def IsLeftEverywhere (W : FramedWeb 𝓘(ℝ, ℝ) ℝ n) : Prop :=
  ∀ x ∈ W.frames, 0 < pairDet x

/-- The framing stays on the left during a deformation, in both directions of the parameter. -/
theorem Deformation.isLeftEverywhere_iff {W W' : FramedWeb 𝓘(ℝ, ℝ) ℝ n} (h : Deformation W W') :
    W.IsLeftEverywhere ↔ W'.IsLeftEverywhere := by
  obtain ⟨nC, nE, c, e, s, hcs, hes, hP, hF₀, -, -, hF₁, -⟩ := h
  have hpos (u : ℝ) : (∀ x ∈ webFrames (c u) (e u), 0 < pairDet x) ↔
      (∀ i t, 0 < sideAt (c u i) t) ∧ ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < edgeSideAt (e u j) t := by
    simp only [webFrames, mem_union, mem_iUnion, or_imp, forall_and, forall_exists_index]
    refine and_congr ?_ ?_
    · exact forall_comm.trans (forall_congr' fun i =>
        (forall_framedPoints_pos_iff _ _).trans (by simp [sideAt]))
    · exact forall_comm.trans (forall_congr' fun i => forall_framedPoints_pos_iff _ _)
  have hsign {g : ℝ → ℝ} (hg : Continuous g) (hne : ∀ u ∈ Icc (0 : ℝ) 1, g u ≠ 0) :
      0 < g 0 ↔ 0 < g 1 := by
    constructor <;> intro h0 <;> by_contra h1 <;> rw [not_lt] at h1
    · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn ⟨h1, h0.le⟩
      exact hne u hu hu0
    · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc zero_le_one hg.continuousOn ⟨h1, h0.le⟩
      exact hne u hu hu0
  rw [IsLeftEverywhere, IsLeftEverywhere, hF₀, hF₁, hpos, hpos]
  refine and_congr
    (forall₂_congr fun i t => hsign ?_ fun u hu => sideAt_ne_zero ((hP u hu).1 i).1 t)
    (forall₃_congr fun j t ht => hsign (continuous_edgeSideAt (hes j).1 (hes j).2 ht)
      fun u hu => edgeSideAt_ne_zero ((hP u hu).2.1 j).1 ht)
  exact (continuous_sideAt (c := fun u => c u i) (hcs i).1 (hcs i).2).comp
    (continuous_id.prodMk (continuous_const (y := t)))

/-- Isotopic webs of the thickened line have their framings on the same side. -/
theorem Isotopic.isLeftEverywhere_iff {W W' : FramedWeb 𝓘(ℝ, ℝ) ℝ n} (h : W.Isotopic W') :
    W.IsLeftEverywhere ↔ W'.IsLeftEverywhere := by
  induction h with
  | rel _ _ h => exact h.isLeftEverywhere_iff
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end FramedWeb

/-- The segment `t ↦ (t, 0)` of the thickened line with the vertical framing `(0, r)`. -/
def lineSegment (r : ℝ) : ℝ → TangentBundle lineModel (ℝ × ℝ) :=
  fun t => ⟨(t, 0), ((0 : ℝ), r)⟩

/-- The velocity of the segment. -/
theorem curveVelocity_lineSegment (r : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (curveVelocity (lineSegment r) (Icc 0 1) t : ℝ × ℝ) = (1, 0) := by
  have hm := ((hasMFDerivAt_iff_hasFDerivAt).2 (hasDerivAt_id' t).hasFDerivAt).prodMk
    ((hasMFDerivAt_iff_hasFDerivAt).2 (hasDerivAt_const t (0 : ℝ)).hasFDerivAt)
  refine (congrArg (fun L => L (1 : ℝ)) (hm.hasMFDerivWithinAt.mfderivWithin
    ((uniqueDiffOn_Icc zero_lt_one) t ht).uniqueMDiffWithinAt)).trans ?_
  exact Prod.ext (one_smul ℝ _) (smul_zero _)

/-- The segment is a `1`-web of the thickened line, with a vertex at each end. -/
theorem isWebParam_lineSegment {r : ℝ} (hr : r ≠ 0) :
    IsWebParam 1 (Fin.elim0 : Fin 0 → ℝ → TangentBundle lineModel (ℝ × ℝ))
      fun _ : Fin 1 => lineSegment r := by
  have hint (z : ℝ) : z ∈ 𝓘(ℝ, ℝ).interior ℝ := BoundarylessManifold.isInteriorPoint
  have hbd (z : ℝ) : z ∉ 𝓘(ℝ, ℝ).boundary ℝ := by
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
  have hend (x y : Fin 1 × Bool)
      (h : (endFrame (fun _ : Fin 1 => lineSegment r) y).proj =
        (endFrame (fun _ : Fin 1 => lineSegment r) x).proj) : y = x := by
    obtain ⟨i, b⟩ := x
    obtain ⟨j, b'⟩ := y
    obtain rfl := Subsingleton.elim i j
    cases b <;> cases b' <;> simp [endFrame, endTime, lineSegment] at h ⊢
  refine ⟨fun i => i.elim0, fun j => ⟨⟨(contMDiff_id.prodMk contMDiff_const).contMDiffOn, ?_,
    fun t ht => ?_⟩, fun _ _ => hint _⟩, fun i => i.elim0, fun i => i.elim0,
    fun j j' t ht t' ht' h => Or.inl ⟨Subsingleton.elim _ _, congrArg Prod.fst h⟩,
    fun x hx => (hbd _ hx).elim, fun x _ hx => (hbd _ hx).elim, fun x _ => ⟨?_, fun y hy => ?_⟩⟩
  · exact ((contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓘(ℝ, ℝ))
      (M' := ℝ)).continuous.comp
      (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
          (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).prodMk
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
          ((continuous_const (y := (0 : ℝ))).prodMk (continuous_const (y := r)))))).continuousOn
  · change LinearIndependent ℝ ![(curveVelocity (lineSegment r) (Icc 0 1) t : ℝ × ℝ), ((0 : ℝ), r)]
    rw [curveVelocity_lineSegment r ht]
    have key (a b : ℝ) (h : a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), r) = 0) : a = 0 ∧ b = 0 := by
      simpa [hr] using h
    exact LinearIndependent.pair_iff.2 key
  · rw [show {y | (endFrame (fun _ : Fin 1 => lineSegment r) y).proj =
        (endFrame (fun _ : Fin 1 => lineSegment r) x).proj} = {x} from
      eq_singleton_iff_unique_mem.2 ⟨rfl, fun y hy => hend x y hy⟩, ncard_singleton]
  · obtain rfl := hend x y hy
    exact ⟨rfl, rfl, Or.inl rfl⟩

/-- The segment as a `1`-web of the thickened line. -/
def lineSegmentWeb {r : ℝ} (hr : r ≠ 0) : FramedWeb 𝓘(ℝ, ℝ) ℝ 1 where
  frames := _
  vertices := _
  states := _
  exists_param := ⟨_, _, _, _, fun _ _ => 0, isWebParam_lineSegment hr, rfl, rfl, rfl⟩

/-- An isotopy moves the framings of edges continuously: the segment framed upwards is not isotopic
to the segment framed downwards. -/
theorem not_isotopic_lineSegmentWeb :
    ¬ (lineSegmentWeb one_ne_zero).Isotopic (lineSegmentWeb (neg_ne_zero.2 one_ne_zero)) := by
  intro h
  have hside (r : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : edgeSideAt (lineSegment r) t = r := by
    have key : ∀ v : ℝ × ℝ, v = (1, 0) → v.1 * r - v.2 * 0 = r := by rintro v rfl; simp
    exact key _ (curveVelocity_lineSegment r ht)
  have h₁ : (lineSegmentWeb one_ne_zero).IsLeftEverywhere := by
    rintro x (hx | hx)
    · exact (mem_iUnion.1 hx).choose.elim0
    · obtain ⟨j, hx⟩ := mem_iUnion.1 hx
      exact (forall_framedPoints_pos_iff _ _).2
        (fun t ht => lt_of_lt_of_eq one_pos (hside 1 ht).symm) x hx
  have h₂ := (forall_framedPoints_pos_iff (lineSegment (-1)) (Icc 0 1)).1
    (fun x hx => h.isLeftEverywhere_iff.1 h₁ x (Or.inr (mem_iUnion.2 ⟨0, hx⟩))) 0
    ⟨le_rfl, zero_le_one⟩
  exact absurd (lt_of_lt_of_eq h₂ (hside (-1) ⟨le_rfl, zero_le_one⟩)) (by norm_num)

end Skein

end
