/-
Arcs in the domain of one corner chart are equivalent.
-/
import Canon.Lemmas.Skein.Relative.Rails.CornerArcs
import Canon.Lemmas.Skein.Relative.Rails.Plane
import Canon.Lemmas.Skein.Relative.Rails.Charts
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Arcs in one corner chart

Any two boundary arcs in the domain of a corner chart which miss a finite set are equivalent
through sub-arcs and longer arcs (`Skein.IsCornerBoxChart.arcEquiv`).

Every boundary arc has a sub-arc in one of the two open faces `y = 0`, `x = 0` of the corner
region, or it lies in the crease, the third coordinate axis.  An open face is a convex planar
domain, in which any two arcs are equivalent.  An arc in the crease and an arc in the open
face `y = 0` are sub-arcs of one arc inside the closed face: the arc
`τ ↦ (x₁ * smoothTransition (2 * τ), 0, z₀ ± η * (1 + 2 * τ))` runs along the crease for
`τ ≤ 0` and in the open face for `τ ≥ 1 / 2`.  The face `x = 0` is treated by exchanging the
first two coordinates.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The inclusion of the plane into `ℝ × ℝ × ℝ` as the coordinate plane `y = 0`. -/
def faceMap : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The value of `Skein.faceMap`. -/
@[simp]
theorem faceMap_apply (u : ℝ × ℝ) : faceMap u = (u.1, 0, u.2) := rfl

/-- The part of the open face `y = 0`, `x > 0` of the corner region inside the open box with
corners `a` and `b`, in the coordinates `(x, z)`. -/
def faceDomain (a b : ℝ × ℝ × ℝ) : Set (ℝ × ℝ) :=
  Ioo (max a.1 0) b.1 ×ˢ Ioo a.2.2 b.2.2

/-- The face domain is open. -/
theorem isOpen_faceDomain (a b : ℝ × ℝ × ℝ) : IsOpen (faceDomain a b) :=
  isOpen_Ioo.prod isOpen_Ioo

/-- The face domain is convex. -/
theorem convex_faceDomain (a b : ℝ × ℝ × ℝ) : Convex ℝ (faceDomain a b) :=
  (convex_Ioo _ _).prod (convex_Ioo _ _)

/-- When the plane `y = 0` meets the box, the points of the face domain lie in the part of the
corner region inside the box. -/
theorem faceMap_mem {a b : ℝ × ℝ × ℝ} (hface : a.2.1 < 0 ∧ 0 < b.2.1) {u : ℝ × ℝ}
    (hu : u ∈ faceDomain a b) : faceMap u ∈ openBox a b ∩ cornerRegion := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hu
  have h4 := max_lt_iff.1 h1
  exact ⟨⟨⟨h4.1, h2⟩, ⟨hface.1, hface.2⟩, h3⟩, h4.2.le, le_rfl⟩

/-- A planar arc in a set is a planar arc in every larger set. -/
theorem IsPlaneArc.mono {D D' : Set (ℝ × ℝ)} {g : ℝ → ℝ × ℝ} (hg : IsPlaneArc D g)
    (h : D ⊆ D') : IsPlaneArc D' g :=
  ⟨hg.1, hg.2.1, hg.2.2.1, fun _ ht => h (hg.2.2.2 ht)⟩

/-- A planar arc in the face domain gives a model arc on the face `y = 0`. -/
theorem isModelArc_faceMap_comp {a b : ℝ × ℝ × ℝ} (hface : a.2.1 < 0 ∧ 0 < b.2.1)
    {g : ℝ → ℝ × ℝ} (hg : IsPlaneArc (faceDomain a b) g) : IsModelArc a b (faceMap ∘ g) := by
  refine ⟨faceMap.contDiff.comp_contDiffOn hg.1, fun t ht h0 => ?_, fun t ht t' ht' h => ?_,
    fun t ht => ⟨faceMap_mem hface (hg.2.2.2 ht), Or.inr rfl⟩⟩
  · have hu : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) t := uniqueDiffOn_Icc (by norm_num) t ht
    have hd := (hg.1.differentiableOn (by simp) t ht).hasDerivWithinAt
    have h1 := (faceMap.hasFDerivWithinAt (s := univ) (x := g t)).comp_hasDerivWithinAt t hd
      (mapsTo_univ _ _)
    rw [h1.derivWithin hu] at h0
    apply hg.2.1 t ht
    have h2 := congrArg Prod.fst h0
    have h3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h0
    simp only [faceMap_apply] at h2 h3
    exact Prod.ext h2 h3
  · have h2 := congrArg Prod.fst h
    have h3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
    simp only [Function.comp_apply, faceMap_apply] at h2 h3
    exact hg.2.2.1 ht ht' (Prod.ext h2 h3)

/-- A model arc with positive first coordinate lies on the face `y = 0`; it is a planar arc in
the face domain. -/
theorem IsModelArc.isPlaneArc_of_pos {a b : ℝ × ℝ × ℝ} {c : ℝ → ℝ × ℝ × ℝ}
    (hm : IsModelArc a b c) (hpos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < (c t).1) :
    (a.2.1 < 0 ∧ 0 < b.2.1) ∧ IsPlaneArc (faceDomain a b) (fun t => ((c t).1, (c t).2.2)) ∧
      EqOn c (faceMap ∘ fun t => ((c t).1, (c t).2.2)) (Icc (-1) 1) := by
  have hy : ∀ t ∈ Icc (-1 : ℝ) 1, (c t).2.1 = 0 := fun t ht =>
    (hm.2.2.2 t ht).2.resolve_left (hpos t ht).ne'
  have heq : EqOn c (faceMap ∘ fun t => ((c t).1, (c t).2.2)) (Icc (-1) 1) := by
    intro t ht
    rw [Function.comp_apply, faceMap_apply]
    exact Prod.ext rfl (Prod.ext (hy t ht) rfl)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hbox := (hm.2.2.2 0 h0).1.1
  have hface : a.2.1 < 0 ∧ 0 < b.2.1 := by
    have := hbox.2.1
    rw [hy 0 h0] at this
    exact ⟨this.1, this.2⟩
  have hsm : ContDiffOn ℝ ∞ (fun t => ((c t).1, (c t).2.2)) (Icc (-1) 1) :=
    (contDiff_fst.comp_contDiffOn hm.1).prodMk
      (contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn hm.1))
  refine ⟨hface, ⟨hsm, fun t ht h0 => ?_, fun t ht t' ht' h => ?_, fun t ht => ?_⟩, heq⟩
  · have hu : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) t := uniqueDiffOn_Icc (by norm_num) t ht
    have hd := (hsm.differentiableOn (by simp) t ht).hasDerivWithinAt
    rw [h0] at hd
    have h1 := (faceMap.hasFDerivWithinAt (s := univ)
      (x := ((c t).1, (c t).2.2))).comp_hasDerivWithinAt t hd (mapsTo_univ _ _)
    have h2 : derivWithin c (Icc (-1) 1) t = faceMap 0 := by
      rw [derivWithin_congr heq (heq ht)]
      exact h1.derivWithin hu
    exact hm.2.1 t ht (by rw [h2, map_zero])
  · refine hm.2.2.1 ht ht' ?_
    rw [heq ht, heq ht']
    simp only [Function.comp_apply, h]
  · have hb := (hm.2.2.2 t ht).1.1
    exact ⟨⟨max_lt hb.1.1 (hpos t ht), hb.1.2⟩, hb.2.2⟩

/-- The points of the face domain whose image in `W` lies in the set `X`. -/
def faceObstacle (Ψ : ℝ × ℝ × ℝ → W) (X : Set W) (a b : ℝ × ℝ × ℝ) : Set (ℝ × ℝ) :=
  {u | u ∈ faceDomain a b ∧ Ψ (faceMap u) ∈ X}

namespace IsCornerBoxChart

variable {Ψ : ℝ × ℝ × ℝ → W} {Φ : W → ℝ × ℝ × ℝ} {a b : ℝ × ℝ × ℝ} {N : Set W} {X : Set W}

/-- Finitely many points of the face domain are sent into a finite set. -/
theorem finite_faceObstacle (hc : IsCornerBoxChart I Ψ Φ a b N) (hface : a.2.1 < 0 ∧ 0 < b.2.1)
    (hX : X.Finite) : (faceObstacle Ψ X a b).Finite := by
  refine (hX.image fun w => ((Φ w).1, (Φ w).2.2)).subset ?_
  rintro u ⟨hu, huX⟩
  refine ⟨_, huX, ?_⟩
  have h := hc.right_inv _ (faceMap_mem hface hu)
  change ((Φ (Ψ (faceMap u))).1, (Φ (Ψ (faceMap u))).2.2) = u
  rw [h]
  rfl

/-- A planar arc in the face domain which avoids the obstacles gives a boundary arc missing
`X`. -/
theorem isFramedArc_face (hc : IsCornerBoxChart I Ψ Φ a b N) (hface : a.2.1 < 0 ∧ 0 < b.2.1)
    {g : ℝ → ℝ × ℝ} (hg : IsPlaneArc (faceDomain a b \ faceObstacle Ψ X a b) g) :
    IsFramedArc I X (Ψ ∘ faceMap ∘ g) :=
  hc.isFramedArc_comp (isModelArc_faceMap_comp hface (hg.mono sdiff_subset)) fun _ ht h =>
    (hg.2.2.2 ht).2 ⟨(hg.2.2.2 ht).1, h⟩

/-- Any two boundary arcs in one open face of a corner chart which miss a finite set `X` are
equivalent. -/
theorem arcEquiv_face (hc : IsCornerBoxChart I Ψ Φ a b N) (hface : a.2.1 < 0 ∧ 0 < b.2.1)
    (hX : X.Finite) {g g' : ℝ → ℝ × ℝ}
    (hg : IsPlaneArc (faceDomain a b \ faceObstacle Ψ X a b) g)
    (hg' : IsPlaneArc (faceDomain a b \ faceObstacle Ψ X a b) g') :
    ArcEquiv I X (Ψ ∘ faceMap ∘ g) (Ψ ∘ faceMap ∘ g') := by
  have key : ∀ g g', Relation.EqvGen
      (PlaneSubArcStep (faceDomain a b \ faceObstacle Ψ X a b)) g g' →
      ArcEquiv I X (Ψ ∘ faceMap ∘ g) (Ψ ∘ faceMap ∘ g') := by
    intro g g' h
    induction h with
    | rel x y hxy =>
      obtain ⟨hx, hy, φ, hφ, heq⟩ := hxy
      exact Relation.EqvGen.rel _ _ ⟨hc.isFramedArc_face hface hx, hc.isFramedArc_face hface hy,
        φ, hφ, fun t ht => by simp only [Function.comp_apply, heq ht]⟩
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  exact key g g' (eqvGen_planeSubArcStep_of_convex (isOpen_faceDomain a b)
    (convex_faceDomain a b) (hc.finite_faceObstacle hface hX) hg hg')

/-- A boundary arc in the domain of a corner chart one of whose points has positive first
coordinate is equivalent to an arc in the open face `y = 0`. -/
theorem exists_face_of_pos (hc : IsCornerBoxChart I Ψ Φ a b N) {α : ℝ → W}
    (hα : IsFramedArc I X α) (hαN : MapsTo α (Icc (-1) 1) N) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (-1 : ℝ) 1) (hpos : 0 < (Φ (α t₀)).1) :
    (a.2.1 < 0 ∧ 0 < b.2.1) ∧ ∃ g, IsPlaneArc (faceDomain a b \ faceObstacle Ψ X a b) g ∧
      ArcEquiv I X α (Ψ ∘ faceMap ∘ g) := by
  have hm := hc.isModelArc_comp hα hαN
  have hx : ContinuousOn (fun t => (Φ (α t)).1) (Icc (-1) 1) :=
    continuous_fst.comp_continuousOn hm.1.continuousOn
  obtain ⟨U, hU, hUeq⟩ := (continuousOn_iff'.1 hx) (Ioi 0) isOpen_Ioi
  have ht₀U : t₀ ∈ U := by
    have : t₀ ∈ U ∩ Icc (-1 : ℝ) 1 := by
      rw [← hUeq]
      exact ⟨hpos, ht₀⟩
    exact this.1
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU t₀ ht₀U
  set r' : ℝ := min r 1 with hr'
  have hr'0 : 0 < r' := lt_min hr one_pos
  have hr'1 : r' ≤ 1 := min_le_right _ _
  have hr'r : r' ≤ r := min_le_left _ _
  set t₁ : ℝ := t₀ * (1 - r' / 2) with ht₁
  have habs : |t₀| ≤ 1 := abs_le.2 ht₀
  have ht₁abs : |t₁| ≤ 1 - r' / 2 := by
    rw [ht₁, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - r' / 2)]
    nlinarith
  have hdist : |t₁ - t₀| ≤ r' / 2 := by
    have : t₁ - t₀ = -(t₀ * (r' / 2)) := by rw [ht₁]; ring
    rw [this, abs_neg, abs_mul, abs_of_pos (half_pos hr'0)]
    nlinarith
  have hη : (0 : ℝ) < r' / 4 := by linarith
  have hφ : IsSubArcParam fun t => t₁ + r' / 4 * t :=
    IsSubArcParam.affine hη (by linarith [(abs_le.1 ht₁abs).1])
      (by linarith [(abs_le.1 ht₁abs).2])
  have hα₁ := hα.comp hφ
  have hα₁N : MapsTo (α ∘ fun t => t₁ + r' / 4 * t) (Icc (-1) 1) N := fun t ht =>
    hαN (hφ.2.2 ht)
  have hm₁ := hc.isModelArc_comp hα₁ hα₁N
  have hpos₁ : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < ((Φ ∘ α ∘ fun t => t₁ + r' / 4 * t) t).1 := by
    intro t ht
    have hmem : t₁ + r' / 4 * t ∈ U ∩ Icc (-1 : ℝ) 1 := by
      refine ⟨hrU ?_, hφ.2.2 ht⟩
      rw [Metric.mem_ball, Real.dist_eq]
      have h1 : |r' / 4 * t| ≤ r' / 4 := by
        rw [abs_mul, abs_of_pos hη]
        exact mul_le_of_le_one_right hη.le (abs_le.2 ht)
      have h2 : t₁ + r' / 4 * t - t₀ = (t₁ - t₀) + r' / 4 * t := by ring
      rw [h2]
      linarith [abs_add_le (t₁ - t₀) (r' / 4 * t)]
    rw [← hUeq] at hmem
    exact hmem.1
  obtain ⟨hface, hg, heq⟩ := hm₁.isPlaneArc_of_pos hpos₁
  have hkey : ∀ t ∈ Icc (-1 : ℝ) 1,
      Ψ (faceMap ((Φ (α (t₁ + r' / 4 * t))).1, (Φ (α (t₁ + r' / 4 * t))).2.2)) =
        α (t₁ + r' / 4 * t) := by
    intro t ht
    have h2 : Φ (α (t₁ + r' / 4 * t)) =
        faceMap ((Φ (α (t₁ + r' / 4 * t))).1, (Φ (α (t₁ + r' / 4 * t))).2.2) := heq ht
    rw [← h2]
    exact hc.left_inv _ (hα₁N ht)
  refine ⟨hface, _, ⟨hg.1, hg.2.1, hg.2.2.1, fun t ht => ⟨hg.2.2.2 ht, fun hobs => ?_⟩⟩, ?_⟩
  · have h1 : Ψ (faceMap ((Φ (α (t₁ + r' / 4 * t))).1, (Φ (α (t₁ + r' / 4 * t))).2.2)) ∈ X :=
      hobs.2
    rw [hkey t ht] at h1
    exact (hα₁.2.2.2 t ht).2 h1
  · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hα.arcEquiv_comp hφ))
      (Relation.EqvGen.symm _ _ (hα₁.arcEquiv_congr fun t ht => hkey t ht))

/-- A boundary arc in the crease of a corner chart is equivalent to an arc in the open face
`y = 0`: the two are sub-arcs of one arc inside the closed face, which leaves the crease with
all derivatives of its first coordinate vanishing. -/
theorem exists_face_of_crease [T1Space W] (hc : IsCornerBoxChart I Ψ Φ a b N) (hX : X.Finite)
    {α : ℝ → W} (hα : IsFramedArc I X α) (hαN : MapsTo α (Icc (-1) 1) N)
    (hcr : ∀ t ∈ Icc (-1 : ℝ) 1, (Φ (α t)).1 = 0 ∧ (Φ (α t)).2.1 = 0) :
    (a.2.1 < 0 ∧ 0 < b.2.1) ∧ ∃ g, IsPlaneArc (faceDomain a b \ faceObstacle Ψ X a b) g ∧
      ArcEquiv I X α (Ψ ∘ faceMap ∘ g) := by
  have hm := hc.isModelArc_comp hα hαN
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have huniq : ∀ t ∈ Icc (-1 : ℝ) 1, UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) t :=
    uniqueDiffOn_Icc (by norm_num)
  set z : ℝ → ℝ := fun t => (Φ (α t)).2.2 with hz
  have hceq : ∀ t ∈ Icc (-1 : ℝ) 1, Φ (α t) = (0, 0, z t) := fun t ht =>
    Prod.ext (hcr t ht).1 (Prod.ext (hcr t ht).2 rfl)
  have hbox : Φ (α 0) ∈ openBox a b := (hm.2.2.2 0 h0).1.1
  have hface : a.2.1 < 0 ∧ 0 < b.2.1 := by
    have := hbox.2.1
    rw [(hcr 0 h0).2] at this
    exact ⟨this.1, this.2⟩
  -- the third coordinate along the arc
  have hzs : ContDiffOn ℝ ∞ z (Icc (-1) 1) :=
    contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn hm.1)
  have hzinj : InjOn z (Icc (-1) 1) := fun t ht t' ht' h =>
    hm.2.2.1 ht ht' (by simp only [Function.comp_apply, hceq t ht, hceq t' ht', h])
  have hzd : ∀ t ∈ Icc (-1 : ℝ) 1, derivWithin z (Icc (-1) 1) t ≠ 0 := by
    intro t ht hd0
    apply hm.2.1 t ht
    have hd := (hzs.differentiableOn (by simp) t ht).hasDerivWithinAt
    rw [hd0] at hd
    have h1 : HasDerivWithinAt (fun t => ((0 : ℝ), (0 : ℝ), z t)) (0, 0, 0) (Icc (-1) 1) t :=
      HasDerivWithinAt.prodMk (hasDerivWithinAt_const t _ (0 : ℝ))
        (HasDerivWithinAt.prodMk (hasDerivWithinAt_const t _ (0 : ℝ)) hd)
    have h2 : derivWithin (Φ ∘ α) (Icc (-1) 1) t =
        derivWithin (fun t => ((0 : ℝ), (0 : ℝ), z t)) (Icc (-1) 1) t :=
      derivWithin_congr (fun t ht => hceq t ht) (hceq t ht)
    rw [h2, h1.derivWithin (huniq t ht)]
    rfl
  obtain ⟨ε, hε, hmono⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, 0 < ε * derivWithin z (Icc (-1) 1) t := by
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by norm_num : (-1 : ℝ) ≤ 1)
      hzs.continuousOn hzinj with hmo | han
    · refine ⟨1, Or.inl rfl, fun t ht => ?_⟩
      have := hmo.monotoneOn.derivWithin_nonneg (x := t)
      rw [one_mul]
      exact lt_of_le_of_ne this (hzd t ht).symm
    · refine ⟨-1, Or.inr rfl, fun t ht => ?_⟩
      have := han.antitoneOn.derivWithin_nonpos (x := t)
      have h2 := lt_of_le_of_ne this (hzd t ht)
      linarith
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- a small neighbourhood of the centre in the model, inside the box and off `X`
  set q₀ : ℝ × ℝ × ℝ := (0, 0, z 0) with hq₀
  have hq₀R : q₀ ∈ openBox a b ∩ cornerRegion := by
    rw [hq₀, ← hceq 0 h0]
    exact hc.mapsTo (hαN h0)
  have hΨq₀ : Ψ q₀ = α 0 := by
    rw [hq₀, ← hceq 0 h0]
    exact hc.left_inv _ (hαN h0)
  have hcw : ContinuousWithinAt Ψ (openBox a b ∩ cornerRegion) q₀ :=
    hc.contMDiffOn_symm.continuousOn q₀ hq₀R
  have hmem := hcw.preimage_mem_nhdsWithin
    (hX.isClosed.isOpen_compl.mem_nhds (by rw [hΨq₀]; exact (hα.2.2.2 0 h0).2))
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.mem_nhdsWithin_iff.1 hmem
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.isOpen_iff.1 (isOpen_openBox a b) q₀ hq₀R.1
  set r : ℝ := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  have hgood : ∀ x z' : ℝ, 0 ≤ x → |x| < r → |z' - z 0| < r →
      (x, (0 : ℝ), z') ∈ openBox a b ∩ cornerRegion ∧ Ψ (x, 0, z') ∉ X := by
    intro x z' hx0 hx hz'
    have hball : ∀ r' : ℝ, r ≤ r' → (x, (0 : ℝ), z') ∈ Metric.ball q₀ r' := by
      intro r' hr'
      rw [Metric.mem_ball, hq₀, Prod.dist_eq, Prod.dist_eq]
      simp only [Real.dist_eq, sub_zero, sub_self, abs_zero]
      exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
    have hR : (x, (0 : ℝ), z') ∈ openBox a b ∩ cornerRegion :=
      ⟨hsub₂ (hball r₂ (min_le_right _ _)), hx0, le_rfl⟩
    exact ⟨hR, hsub₁ ⟨hball r₁ (min_le_left _ _), hR⟩⟩
  -- the rail
  set ρ : ℝ → ℝ × ℝ × ℝ := fun τ =>
    (r / 2 * Real.smoothTransition (2 * τ), 0, z 0 + ε * (r / 8) * (1 + 2 * τ)) with hρ
  have hρgood : ∀ τ ∈ Icc (-1 : ℝ) 1, ρ τ ∈ openBox a b ∩ cornerRegion ∧ Ψ (ρ τ) ∉ X := by
    intro τ hτ
    have hst0 := Real.smoothTransition.nonneg (2 * τ)
    have hst1 := Real.smoothTransition.le_one (2 * τ)
    refine hgood _ _ (mul_nonneg (by linarith) hst0) ?_ ?_
    · rw [abs_of_nonneg (mul_nonneg (by linarith) hst0)]
      nlinarith
    · have h1 : z 0 + ε * (r / 8) * (1 + 2 * τ) - z 0 = ε * ((r / 8) * (1 + 2 * τ)) := by ring
      rw [h1, abs_mul, hεabs, one_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < r / 8)]
      have h2 : |1 + 2 * τ| ≤ 3 := abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      nlinarith
  have hρm : IsModelArc a b ρ := by
    refine ⟨?_, fun τ hτ h0 => ?_, fun τ hτ τ' hτ' h => ?_,
      fun τ hτ => ⟨(hρgood τ hτ).1, Or.inr rfl⟩⟩
    · have h1 : ContDiff ℝ ∞ fun τ : ℝ => Real.smoothTransition (2 * τ) :=
        Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
      exact ((contDiff_const.mul h1).prodMk
        (contDiff_const.prodMk (by fun_prop))).contDiffOn
    · have h1c : ContDiff ℝ ∞ fun τ : ℝ => r / 2 * Real.smoothTransition (2 * τ) :=
        contDiff_const.mul (Real.smoothTransition.contDiff.comp
          (contDiff_const.mul contDiff_id))
      have h1 : Differentiable ℝ fun τ : ℝ => r / 2 * Real.smoothTransition (2 * τ) :=
        h1c.differentiable (by simp)
      have h3 : HasDerivAt (fun τ : ℝ => z 0 + ε * (r / 8) * (1 + 2 * τ)) (ε * (r / 8) * 2) τ := by
        have := ((((hasDerivAt_id τ).const_mul 2).const_add 1).const_mul (ε * (r / 8))).const_add
          (z 0)
        simpa using this
      have h := HasDerivAt.prodMk (h1 τ).hasDerivAt
        (HasDerivAt.prodMk (hasDerivAt_const τ (0 : ℝ)) h3)
      rw [h.hasDerivWithinAt.derivWithin (huniq τ hτ)] at h0
      have h4 : ε * (r / 8) * 2 = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h0
      have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      have : ε * (r / 8) * 2 ≠ 0 := by positivity
      exact this h4
    · have h4 : z 0 + ε * (r / 8) * (1 + 2 * τ) = z 0 + ε * (r / 8) * (1 + 2 * τ') :=
        congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
      have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      have h5 : ε * (r / 8) ≠ 0 := by positivity
      have h6 := mul_left_cancel₀ h5 (add_left_cancel h4)
      linarith
  have hρf : IsFramedArc I X (Ψ ∘ ρ) := hc.isFramedArc_comp hρm fun τ hτ => (hρgood τ hτ).2
  -- a short sub-arc of `α` about its centre
  have hzc : ContinuousWithinAt z (Icc (-1) 1) 0 := hzs.continuousOn 0 h0
  obtain ⟨θ₀, hθ₀, hθsub⟩ := Metric.mem_nhdsWithin_iff.1
    (hzc (Metric.ball_mem_nhds (z 0) (by linarith : (0 : ℝ) < r / 8)))
  set θ : ℝ := min θ₀ 1 / 2 with hθ
  have hθ0 : 0 < θ := by
    have : 0 < min θ₀ 1 := lt_min hθ₀ one_pos
    rw [hθ]
    linarith
  have hθ1 : θ ≤ 1 := by
    have : min θ₀ 1 ≤ 1 := min_le_right _ _
    rw [hθ]
    linarith
  have hθθ : θ < θ₀ := by
    have h1 : min θ₀ 1 ≤ θ₀ := min_le_left _ _
    have h2 : 0 < min θ₀ 1 := lt_min hθ₀ one_pos
    rw [hθ]
    linarith
  have hφθ : IsSubArcParam fun t => θ * t := by
    have := IsSubArcParam.affine (c := θ) (d := 0) hθ0 (by linarith) (by linarith)
    simpa using this
  have hzθ : ∀ t ∈ Icc (-1 : ℝ) 1, |z (θ * t) - z 0| < r / 8 := by
    intro t ht
    have h1 : θ * t ∈ Metric.ball (0 : ℝ) θ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hθ0]
      have : |t| ≤ 1 := abs_le.2 ht
      nlinarith
    have := hθsub ⟨h1, hφθ.2.2 ht⟩
    simpa [Real.dist_eq] using this
  have hα₁ := hα.comp hφθ
  -- the sub-arc of `α` is a sub-arc of the rail
  set φ' : ℝ → ℝ := fun t => (ε * (z (θ * t) - z 0) / (r / 8) - 1) / 2 with hφ'
  have hη : (0 : ℝ) < r / 8 := by linarith
  have hbd : ∀ t ∈ Icc (-1 : ℝ) 1, -1 < ε * (z (θ * t) - z 0) / (r / 8) ∧
      ε * (z (θ * t) - z 0) / (r / 8) < 1 := by
    intro t ht
    have h2 : |ε * (z (θ * t) - z 0)| < r / 8 := by
      rw [abs_mul, hεabs, one_mul]
      exact hzθ t ht
    rw [lt_div_iff₀ hη, div_lt_iff₀ hη]
    constructor <;> linarith [(abs_lt.1 h2).1, (abs_lt.1 h2).2]
  have hφ'p : IsSubArcParam φ' := by
    refine ⟨?_, fun t ht => ?_, fun t ht => ?_⟩
    · have h1 : ContDiffOn ℝ ∞ (fun t => z (θ * t)) (Icc (-1) 1) :=
        hzs.comp (contDiff_const.mul contDiff_id).contDiffOn hφθ.2.2
      exact (((contDiffOn_const.mul (h1.sub contDiffOn_const)).div_const _).sub
        contDiffOn_const).div_const _
    · have hd := (hzs.differentiableOn (by simp) (θ * t) (hφθ.2.2 ht)).hasDerivWithinAt
      have hin : HasDerivWithinAt (fun t => θ * t) θ (Icc (-1) 1) t := by
        simpa using ((hasDerivAt_id t).const_mul θ).hasDerivWithinAt
      have h2 := hd.comp t hin hφθ.2.2
      have h3 := ((((h2.sub_const (z 0)).const_mul ε).div_const (r / 8)).sub_const 1).div_const 2
      have h4 := h3.derivWithin (huniq t ht)
      have h5 : derivWithin φ' (Icc (-1) 1) t =
          ε * (derivWithin z (Icc (-1) 1) (θ * t) * θ) / (r / 8) / 2 := h4
      rw [h5]
      have h6 := hmono (θ * t) (hφθ.2.2 ht)
      have h7 : ε * (derivWithin z (Icc (-1) 1) (θ * t) * θ) / (r / 8) / 2 =
          ε * derivWithin z (Icc (-1) 1) (θ * t) * (θ / (r / 8) / 2) := by ring
      rw [h7]
      positivity
    · have := hbd t ht
      simp only [hφ']
      constructor <;> linarith [this.1, this.2]
  have heq1 : EqOn (α ∘ fun t => θ * t) ((Ψ ∘ ρ) ∘ φ') (Icc (-1) 1) := by
    intro t ht
    have h1 : 2 * φ' t ≤ 0 := by
      have := hbd t ht
      simp only [hφ']
      linarith [this.2]
    have h2 : ρ (φ' t) = (0, 0, z (θ * t)) := by
      simp only [hρ]
      rw [Real.smoothTransition.zero_of_nonpos h1, mul_zero]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only [hφ']
      have h3 : ε * (r / 8) * (1 + 2 * ((ε * (z (θ * t) - z 0) / (r / 8) - 1) / 2)) =
          (ε * ε) * (z (θ * t) - z 0) := by
        field_simp
        ring
      rw [h3, hεε]
      ring
    change α (θ * t) = Ψ (ρ (φ' t))
    rw [h2, ← hceq _ (hφθ.2.2 ht)]
    exact (hc.left_inv _ (hαN (hφθ.2.2 ht))).symm
  have step1 : ArcEquiv I X (α ∘ fun t => θ * t) (Ψ ∘ ρ) :=
    Relation.EqvGen.rel _ _ ⟨hα₁, hρf, φ', hφ'p, heq1⟩
  -- the part of the rail in the open face
  set g : ℝ → ℝ × ℝ := fun τ => (r / 2, z 0 + ε * (r / 8) * (5 / 2 + τ / 2)) with hg
  have hψ : IsSubArcParam fun τ : ℝ => 3 / 4 + 1 / 4 * τ :=
    IsSubArcParam.affine (by norm_num) (by norm_num) (by norm_num)
  have hρg : ∀ τ ∈ Icc (-1 : ℝ) 1, faceMap (g τ) = ρ (3 / 4 + 1 / 4 * τ) := by
    intro τ hτ
    have h1 : (1 : ℝ) ≤ 2 * (3 / 4 + 1 / 4 * τ) := by linarith [hτ.1]
    simp only [hρ, hg, faceMap_apply]
    rw [Real.smoothTransition.one_of_one_le h1, mul_one]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ring
  have hgP : IsPlaneArc (faceDomain a b \ faceObstacle Ψ X a b) g := by
    refine ⟨by fun_prop, fun τ hτ h0 => ?_, fun τ hτ τ' hτ' h => ?_, fun τ hτ => ?_⟩
    · have h3 : HasDerivAt (fun τ : ℝ => z 0 + ε * (r / 8) * (5 / 2 + τ / 2))
          (ε * (r / 8) * (1 / 2)) τ := by
        have := ((((hasDerivAt_id τ).div_const 2).const_add (5 / 2)).const_mul
          (ε * (r / 8))).const_add (z 0)
        simpa using this
      have h := HasDerivAt.prodMk (hasDerivAt_const τ (r / 2)) h3
      rw [h.hasDerivWithinAt.derivWithin (huniq τ hτ)] at h0
      have h4 : ε * (r / 8) * (1 / 2) = 0 := congrArg Prod.snd h0
      have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      have : ε * (r / 8) * (1 / 2) ≠ 0 := by positivity
      exact this h4
    · have h4 : z 0 + ε * (r / 8) * (5 / 2 + τ / 2) = z 0 + ε * (r / 8) * (5 / 2 + τ' / 2) :=
        congrArg Prod.snd h
      have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      have h5 : ε * (r / 8) ≠ 0 := by positivity
      have h6 := mul_left_cancel₀ h5 (add_left_cancel h4)
      linarith
    · have h1 := hρgood _ (hψ.2.2 hτ)
      rw [← hρg τ hτ] at h1
      have h2 : faceMap (g τ) ∈ openBox a b := h1.1.1
      have hgd : g τ ∈ faceDomain a b :=
        ⟨⟨max_lt h2.1.1 (by simp only [hg]; linarith), h2.1.2⟩, h2.2.2⟩
      exact ⟨hgd, fun hobs => h1.2 hobs.2⟩
  have heq2 : EqOn (Ψ ∘ faceMap ∘ g) ((Ψ ∘ ρ) ∘ fun τ => 3 / 4 + 1 / 4 * τ) (Icc (-1) 1) := by
    intro τ hτ
    change Ψ (faceMap (g τ)) = Ψ (ρ (3 / 4 + 1 / 4 * τ))
    rw [hρg τ hτ]
  have step2 : ArcEquiv I X (Ψ ∘ faceMap ∘ g) (Ψ ∘ ρ) :=
    Relation.EqvGen.rel _ _ ⟨hc.isFramedArc_face hface hgP, hρf, _, hψ, heq2⟩
  exact ⟨hface, g, hgP, Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (hα.arcEquiv_comp hφθ))
    (Relation.EqvGen.trans _ _ _ step1 (Relation.EqvGen.symm _ _ step2))⟩

/-- When the crease meets the box of a corner chart, there is a boundary arc in the crease
which misses a given finite set. -/
theorem exists_crease_arc [T1Space W] (hc : IsCornerBoxChart I Ψ Φ a b N) (hX : X.Finite)
    (hx : a.1 < 0 ∧ 0 < b.1) (hy : a.2.1 < 0 ∧ 0 < b.2.1) (hz : a.2.2 < b.2.2) :
    ∃ κ : ℝ → W, IsFramedArc I X κ ∧ MapsTo κ (Icc (-1) 1) N ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, (Φ (κ t)).1 = 0 ∧ (Φ (κ t)).2.1 = 0 := by
  have hR : ∀ z ∈ Ioo a.2.2 b.2.2, ((0 : ℝ), (0 : ℝ), z) ∈ openBox a b ∩ cornerRegion :=
    fun z hz => ⟨⟨⟨hx.1, hx.2⟩, ⟨hy.1, hy.2⟩, hz⟩, le_rfl, le_rfl⟩
  set Z : Set ℝ := {z | z ∈ Ioo a.2.2 b.2.2 ∧ Ψ (0, 0, z) ∈ X} with hZ
  have hZf : Z.Finite := by
    refine (hX.image fun w => (Φ w).2.2).subset ?_
    rintro z ⟨hz, hzX⟩
    refine ⟨_, hzX, ?_⟩
    change (Φ (Ψ (0, 0, z))).2.2 = z
    rw [hc.right_inv _ (hR z hz)]
  have hopen : IsOpen (Ioo a.2.2 b.2.2 \ Z) := isOpen_Ioo.sdiff hZf.isClosed
  obtain ⟨z₀, hz₀⟩ := ((Ioo_infinite hz).sdiff hZf).nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen z₀ hz₀
  have hmem : ∀ τ ∈ Icc (-1 : ℝ) 1, z₀ + r / 2 * τ ∈ Ioo a.2.2 b.2.2 \ Z := by
    intro τ hτ
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul,
      abs_of_pos (half_pos hr)]
    have : |τ| ≤ 1 := abs_le.2 hτ
    nlinarith
  have huniq : ∀ t ∈ Icc (-1 : ℝ) 1, UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) t :=
    uniqueDiffOn_Icc (by norm_num)
  have hm : IsModelArc a b fun τ : ℝ => ((0 : ℝ), (0 : ℝ), z₀ + r / 2 * τ) := by
    refine ⟨by fun_prop, fun τ hτ h0 => ?_, fun τ hτ τ' hτ' h => ?_,
      fun τ hτ => ⟨hR _ (hmem τ hτ).1, Or.inl rfl⟩⟩
    · have h3 : HasDerivAt (fun τ : ℝ => z₀ + r / 2 * τ) (r / 2) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (r / 2)).const_add z₀
      have h := HasDerivAt.prodMk (hasDerivAt_const τ (0 : ℝ))
        (HasDerivAt.prodMk (hasDerivAt_const τ (0 : ℝ)) h3)
      rw [h.hasDerivWithinAt.derivWithin (huniq τ hτ)] at h0
      have h4 : r / 2 = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h0
      linarith
    · have h4 : z₀ + r / 2 * τ = z₀ + r / 2 * τ' := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
      have h5 : r / 2 ≠ 0 := by positivity
      exact mul_left_cancel₀ h5 (add_left_cancel h4)
  refine ⟨Ψ ∘ fun τ : ℝ => ((0 : ℝ), (0 : ℝ), z₀ + r / 2 * τ),
    hc.isFramedArc_comp hm fun τ hτ hX' => (hmem τ hτ).2 ⟨(hmem τ hτ).1, hX'⟩,
    fun τ hτ => hc.mapsTo_symm (hR _ (hmem τ hτ).1), fun τ hτ => ?_⟩
  simp only [Function.comp_apply, hc.right_inv _ (hR _ (hmem τ hτ).1), and_self]

/-- A boundary arc in the domain of a corner chart is equivalent to an arc in one of the two
open faces. -/
theorem exists_face_or_swap [T1Space W] (hc : IsCornerBoxChart I Ψ Φ a b N) (hX : X.Finite)
    {α : ℝ → W} (hα : IsFramedArc I X α) (hαN : MapsTo α (Icc (-1) 1) N) :
    ((a.2.1 < 0 ∧ 0 < b.2.1) ∧ ∃ g, IsPlaneArc (faceDomain a b \ faceObstacle Ψ X a b) g ∧
      ArcEquiv I X α (Ψ ∘ faceMap ∘ g)) ∨
    ((a.1 < 0 ∧ 0 < b.1) ∧ ∃ g, IsPlaneArc
      (faceDomain (a.2.1, a.1, a.2.2) (b.2.1, b.1, b.2.2) \
        faceObstacle (fun q => Ψ (q.2.1, q.1, q.2.2)) X (a.2.1, a.1, a.2.2)
          (b.2.1, b.1, b.2.2)) g ∧
      ArcEquiv I X α ((fun q => Ψ (q.2.1, q.1, q.2.2)) ∘ faceMap ∘ g)) := by
  by_cases h1 : ∃ t ∈ Icc (-1 : ℝ) 1, 0 < (Φ (α t)).1
  · obtain ⟨t, ht, hpos⟩ := h1
    exact Or.inl (hc.exists_face_of_pos hα hαN ht hpos)
  by_cases h2 : ∃ t ∈ Icc (-1 : ℝ) 1, 0 < (Φ (α t)).2.1
  · obtain ⟨t, ht, hpos⟩ := h2
    exact Or.inr (hc.swap.exists_face_of_pos hα hαN ht hpos)
  refine Or.inl (hc.exists_face_of_crease hX hα hαN fun t ht => ?_)
  have hcr := (hc.mapsTo (hαN ht)).2
  exact ⟨le_antisymm (not_lt.1 fun h => h1 ⟨t, ht, h⟩) hcr.1,
    le_antisymm (not_lt.1 fun h => h2 ⟨t, ht, h⟩) hcr.2⟩

/-- A boundary arc equivalent to an arc in the open face `y = 0` and one equivalent to an arc
in the open face `x = 0` are equivalent: both faces are then met by the box, hence so is the
crease, and an arc in the crease is equivalent to arcs in both faces. -/
theorem arcEquiv_of_face_of_swap [T1Space W] (hc : IsCornerBoxChart I Ψ Φ a b N) (hX : X.Finite)
    {α β : ℝ → W} (hz : a.2.2 < b.2.2) (hf : a.2.1 < 0 ∧ 0 < b.2.1) {g : ℝ → ℝ × ℝ}
    (hg : IsPlaneArc (faceDomain a b \ faceObstacle Ψ X a b) g)
    (hαg : ArcEquiv I X α (Ψ ∘ faceMap ∘ g)) (hf' : a.1 < 0 ∧ 0 < b.1) {g' : ℝ → ℝ × ℝ}
    (hg' : IsPlaneArc
      (faceDomain (a.2.1, a.1, a.2.2) (b.2.1, b.1, b.2.2) \
        faceObstacle (fun q => Ψ (q.2.1, q.1, q.2.2)) X (a.2.1, a.1, a.2.2)
          (b.2.1, b.1, b.2.2)) g')
    (hβg : ArcEquiv I X β ((fun q => Ψ (q.2.1, q.1, q.2.2)) ∘ faceMap ∘ g')) :
    ArcEquiv I X α β := by
  obtain ⟨κ, hκ, hκN, hκcr⟩ := hc.exists_crease_arc hX hf' hf hz
  obtain ⟨-, k, hk, hκk⟩ := hc.exists_face_of_crease hX hκ hκN hκcr
  obtain ⟨-, k', hk', hκk'⟩ := hc.swap.exists_face_of_crease hX hκ hκN
    fun t ht => ⟨(hκcr t ht).2, (hκcr t ht).1⟩
  have e1 := hc.arcEquiv_face hf hX hg hk
  have e2 := hc.swap.arcEquiv_face hf' hX hk' hg'
  exact Relation.EqvGen.trans _ _ _ hαg (Relation.EqvGen.trans _ _ _ e1
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hκk)
      (Relation.EqvGen.trans _ _ _ hκk' (Relation.EqvGen.trans _ _ _ e2
        (Relation.EqvGen.symm _ _ hβg)))))

/-- **Arcs in one corner chart.**  Any two boundary arcs inside the domain of a corner chart
which miss a finite set `X` are equivalent through sub-arcs and longer arcs missing `X`. -/
theorem arcEquiv [T1Space W] (hc : IsCornerBoxChart I Ψ Φ a b N) (hX : X.Finite)
    {α β : ℝ → W} (hα : IsFramedArc I X α) (hαN : MapsTo α (Icc (-1) 1) N)
    (hβ : IsFramedArc I X β) (hβN : MapsTo β (Icc (-1) 1) N) : ArcEquiv I X α β := by
  have hz : a.2.2 < b.2.2 := by
    have := (hc.mapsTo (hαN (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-1 : ℝ) 1))).1.2.2
    exact this.1.trans this.2
  rcases hc.exists_face_or_swap hX hα hαN with ⟨hf, g, hg, hαg⟩ | ⟨hf, g, hg, hαg⟩ <;>
    rcases hc.exists_face_or_swap hX hβ hβN with ⟨hf', g', hg', hβg⟩ | ⟨hf', g', hg', hβg⟩
  · exact Relation.EqvGen.trans _ _ _ hαg (Relation.EqvGen.trans _ _ _
      (hc.arcEquiv_face hf hX hg hg') (Relation.EqvGen.symm _ _ hβg))
  · exact hc.arcEquiv_of_face_of_swap hX hz hf hg hαg hf' hg' hβg
  · exact Relation.EqvGen.symm _ _ (hc.arcEquiv_of_face_of_swap hX hz hf' hg' hβg hf hg hαg)
  · exact Relation.EqvGen.trans _ _ _ hαg (Relation.EqvGen.trans _ _ _
      (hc.swap.arcEquiv_face hf hX hg hg') (Relation.EqvGen.symm _ _ hβg))

end IsCornerBoxChart

end Skein
